#!/usr/bin/env python3
# -*- coding: utf-8 -*-

"""
BFILMY Movie JSON Builder — GitHub Actions edition
====================================================

Two run modes:

  FULL        First run (or after --fresh / interrupted run):
              fetch every day from START_DATE through today plus
              the 45-day advance horizon. Filter by state.json so
              already-fetched days are skipped.

  INCREMENTAL Once every historical day is present in state.json:
              fetch only the last INCREMENTAL_PAST_DAYS daily
              files plus today and the next ADVANCE_FUTURE_DAYS
              in both daily and advance mode.

JSON rebuild is change-driven in both modes: only movies that had
data written during the current run get their JSON file rewritten.

Output metric format (positional arrays, no repeated keys):

  Standard metric — 8 values:
      [g, o, sh, ff, hf, t, se, z]
      g  = gross          o  = occupancy %       sh = shows
      ff = fast-filling   hf = housefull         t  = tickets
      se = total seats    z  = zero-gross shows

  Timewise metric — 7 values:
      [sh, ff, hf, t, g, o, atp]

Venue data (top-5 lifetime per variant):
  * Parsed from daily detailed files (source has a `venue` field).
  * Stored as dim='th' in `metrics`.
  * After 30 days, rows roll into `venue_monthly` (compaction) so the
    hot table stays small.
  * build_movie() emits `th` (name → id) and per-variant `tt`
    (top-5 [venue_id, city_id, state_id, gross, tickets, shows]).
  * Cannot be derived from existing JSON — venues are not in the
    compact schema today, which is why they are persisted.

Movie identity:
  * Movies are keyed by SLUG (slugify of the canonical name) and always
    written as `movie-slug.json` (never `Movie Slug.json`).
  * Multiple raw spellings that slug to the same value
    (e.g. "Maatrubhumi: May War Rest In Peace" vs
     "Maatrubhumi - May War Rest In Peace" vs
     "MaatruBhumi: May War Rest in Peace") automatically merge into one
    movie by summing their metrics (both during parsing and during DB
    migration of legacy non-slug keys) and emit one output JSON.
  * The display name is stored once in `movie_names` (first-seen wins),
    optionally pinned via MOVIE_DISPLAY_OVERRIDES.

Run:
    python3 bfilmy_builder.py
    python3 bfilmy_builder.py --fresh
    python3 bfilmy_builder.py --rebuild
    python3 bfilmy_builder.py --refetch-month 2026-05
    python3 bfilmy_builder.py --force-full
"""

from __future__ import annotations

import argparse
import asyncio
import concurrent.futures
import contextlib
import datetime as dt
import gc
import json
import logging
import os
import re
import resource
import signal
import sqlite3
import subprocess
import sys
import threading
import time
import unicodedata
import uuid
from collections import defaultdict
from pathlib import Path
from typing import Any, Iterator

import aiohttp

try:
    import ijson  # type: ignore
except ImportError:
    ijson = None

try:
    import uvloop  # type: ignore
    uvloop.install()
    _HAS_UVLOOP = True
except ImportError:
    _HAS_UVLOOP = False


# ============================================================
# CONFIG
# ============================================================

# GitHub Actions runners: 7 GB RAM, 2 cores, ephemeral disk.
MAX_CONCURRENCY = 80
PARSE_THREADS = 6
DB_QUEUE_DEPTH = 24

FLUSH_EVERY_N_FILES = 40
FLUSH_MAX_ROWS = 75_000

# Live checkpoint publishing: build/push dirty movie JSONs every N completed fetch jobs.
LIVE_PUSH_EVERY = 20
LIVE_BUILD_WORKERS = 2

REQUEST_TIMEOUT = 90
CONNECT_TIMEOUT = 20
RETRIES = 3
DOWNLOAD_CHUNK_SIZE = 512 * 1024

START_DATE = dt.date(2023, 1, 1)
ADVANCE_FUTURE_DAYS = 45

# In incremental mode, refetch this many past days. Data for recent
# days can still be revised by the source.
INCREMENTAL_PAST_DAYS = 5

FILE_WRITE_BUFFER = 256 * 1024

OUTPUT_DIR = Path("data")
TMP_DIR = OUTPUT_DIR / "_tmp"
STATE_PATH = TMP_DIR / "state.json"
DB_PATH = TMP_DIR / "bfilmy.sqlite3"
LOG_PATH = TMP_DIR / "bfilmy_builder.log"

TMP_DIR.mkdir(parents=True, exist_ok=True)

IST = dt.timezone(dt.timedelta(hours=5, minutes=30))
STATE_VERSION = 1


# ============================================================
# LOGGING
# ============================================================

log = logging.getLogger("bfilmy")


def setup_logging(verbose: bool = False) -> None:
    OUTPUT_DIR.mkdir(parents=True, exist_ok=True)
    TMP_DIR.mkdir(parents=True, exist_ok=True)
    log.setLevel(logging.DEBUG)
    for h in list(log.handlers):
        log.removeHandler(h)

    fh = logging.FileHandler(LOG_PATH, encoding="utf-8")
    fh.setLevel(logging.DEBUG)
    fh.setFormatter(logging.Formatter(
        "%(asctime)s [%(levelname)s] %(message)s",
        datefmt="%Y-%m-%d %H:%M:%S",
    ))
    log.addHandler(fh)

    ch = logging.StreamHandler(sys.stdout)
    ch.setLevel(logging.DEBUG if verbose else logging.INFO)
    ch.setFormatter(logging.Formatter("%(message)s"))
    log.addHandler(ch)


def now_iso() -> str:
    return dt.datetime.now(IST).isoformat(timespec="seconds")


def rss_mb() -> float:
    try:
        with open("/proc/self/status") as f:
            for line in f:
                if line.startswith("VmRSS:"):
                    return int(line.split()[1]) / 1024.0
    except Exception:
        pass
    try:
        import resource as _r
        return _r.getrusage(_r.RUSAGE_SELF).ru_maxrss / (1024.0 * 1024.0)
    except Exception:
        return 0.0


def detect_ijson_backend() -> str:
    if ijson is None:
        return "not installed"
    for name, label in (
        ("yajl2_c", "yajl2_c (fastest)"),
        ("yajl2", "yajl2 (fast)"),
        ("yajl", "yajl (fast)"),
    ):
        try:
            __import__(f"ijson.backends.{name}")
            return label
        except ImportError:
            continue
    return "python (SLOW)"


# ============================================================
# DATE / TIME HELPERS
# ============================================================

def today_ist() -> dt.date:
    return dt.datetime.now(IST).date()


def get_time_slot(value: Any) -> str | None:
    """
    Match FinalDetailedJson.js getTimeSlot() + canonSlot() exactly:

      04:00-11:59 -> M  (Early Morning + Morning)
      12:00-14:59 -> A  (Noon)
      15:00-18:59 -> E  (Evening)
      19:00-03:59 -> N  (Night + Late Night)

    Invalid/missing showtimes are ignored.
    """
    if value is None:
        return None
    text = str(value).strip().upper()
    minute: int | None = None

    for fmt in ("%I:%M %p", "%H:%M", "%I %p"):
        try:
            parsed = dt.datetime.strptime(text, fmt)
            minute = parsed.hour * 60 + parsed.minute
            break
        except ValueError:
            pass

    if minute is None:
        return None

    if 4 * 60 <= minute < 12 * 60:
        return "M"
    if 12 * 60 <= minute < 15 * 60:
        return "A"
    if 15 * 60 <= minute < 19 * 60:
        return "E"
    return "N"


# ============================================================
# STATE
# ============================================================

class State:
    def __init__(self, path: Path):
        self.path = path
        self.created = now_iso()
        self.last_run = self.created
        self.days: dict[str, dict[str, bool]] = {}
        self.dirty: set[str] = set()

    def load(self) -> None:
        if not self.path.exists():
            return
        try:
            with self.path.open("r", encoding="utf-8") as f:
                data = json.load(f)
            if data.get("version") != STATE_VERSION:
                log.warning("State version mismatch; starting fresh")
                return
            self.created = data.get("created", self.created)
            self.last_run = data.get("last_run", self.last_run)
            self.days = data.get("days", {}) or {}
            self.dirty = set(data.get("dirty", []) or [])
        except Exception as e:
            log.warning("Could not load state (%s); starting fresh", e)
            self.days = {}
            self.dirty = set()

    def save(self) -> None:
        self.last_run = now_iso()
        self.path.parent.mkdir(parents=True, exist_ok=True)
        tmp = self.path.with_suffix(".json.tmp")
        with tmp.open("w", encoding="utf-8") as f:
            json.dump({
                "version": STATE_VERSION,
                "created": self.created,
                "last_run": self.last_run,
                "days": self.days,
                "dirty": sorted(self.dirty),
            }, f, indent=1, sort_keys=True)
        os.replace(tmp, self.path)

    @staticmethod
    def _letter(mode: str) -> str:
        return "d" if mode == "daily" else "a"

    def has(self, date: dt.date, mode: str) -> bool:
        rec = self.days.get(date.isoformat())
        return bool(rec and rec.get(self._letter(mode), False))

    def mark_many(self, items: list[tuple[dt.date, str]]) -> None:
        for date, mode in items:
            rec = self.days.setdefault(date.isoformat(), {})
            rec[self._letter(mode)] = True

    def clear_month(self, year: int, month: int) -> int:
        prefix = f"{year:04d}-{month:02d}-"
        removed = 0
        for k in list(self.days.keys()):
            if k.startswith(prefix):
                del self.days[k]
                removed += 1
        return removed


    def mark_dirty(self, movies: set[str]) -> None:
        if movies:
            self.dirty.update(movies)

    def clear_dirty(self, movies: set[str]) -> None:
        if movies:
            self.dirty.difference_update(movies)


# ============================================================
# HISTORICAL COMPLETENESS CHECK
# ============================================================

def is_historical_complete(state: State, today: dt.date) -> bool:
    """
    True when every fetchable daily date from START_DATE up to yesterday
    is present in state.json. Used to decide full vs. incremental mode.
    """
    end = today - dt.timedelta(days=1)
    d = START_DATE
    missing = 0
    while d <= end:
        if source_url(d, "daily") and not state.has(d, "daily"):
            missing += 1
            if missing > 25:   # short-circuit — no need to count the whole gap
                return False
        d += dt.timedelta(days=1)
    if missing:
        log.debug("historical check: %d daily dates missing", missing)
        return False
    return True


# ============================================================
# SOURCE ROUTER
# ============================================================

def source_url(d: dt.date, mode: str) -> str | None:
    """
    Canonical source map based on the two supplied JS readers.

    DAILY:
      <= 2025-12-31 : finalsummary archive
      2026-01       : finalsummary archive
      2026-02 onward:
          recent (yesterday/today) -> live finaldetailed
          older             -> yearly archive finaldetailed

    ADVANCE:
      <= 2025-12-31 : not available
      2026-01       : finaldetailed archive
      2026-02 onward:
          recent/future -> live finaldetailed
          older         -> yearly archive finaldetailed
    """
    today = today_ist()

    # No advance archive exists for <= 2025 in the supplied routing model.
    if mode == "advance" and d.year <= 2025:
        return None

    # 2025 and earlier: daily is summary format.
    if mode == "daily" and d.year <= 2025:
        return (
            "https://bfilmyapi2025.pages.dev/"
            f"daily/data/{d.year}/{d:%m-%d}_finalsummary.json"
        )

    # January 2026 is the special archive:
    # daily = finalsummary, advance = finaldetailed.
    if d == dt.date(2026, 1, 1) or (d.year == 2026 and d.month == 1):
        if mode == "daily":
            return (
                "https://bfilmyapi2026.pages.dev/"
                f"daily/data/2026/{d:%m-%d}_finalsummary.json"
            )
        return (
            "https://bfilmyapi2026.pages.dev/"
            f"advance/data/2026/{d:%m-%d}_finaldetailed.json"
        )

    # The supplied detailed reader keeps the live endpoint for dates
    # within the recent 30-day window and switches to the yearly archive
    # only once the date is more than one month old.
    if (today - d).days <= 30:
        return (
            "https://bfilmyapi.pages.dev/"
            f"{mode}/data/{d:%Y%m%d}/finaldetailed.json"
        )

    # Historical 2026 archive uses year/MM-DD_finaldetailed.
    return (
        "https://bfilmyapi2026.pages.dev/"
        f"{mode}/data/2026/{d:%m-%d}_finaldetailed.json"
    )


# ============================================================
# NUMBER HELPERS
# ============================================================

def to_float(v: Any) -> float:
    try:
        if v in (None, ""):
            return 0.0
        if isinstance(v, str):
            v = v.replace(",", "").strip()
        return float(v)
    except Exception:
        return 0.0


def to_int(v: Any) -> int:
    try:
        if v in (None, ""):
            return 0
        if isinstance(v, str):
            v = v.replace(",", "").strip()
        return int(float(v))
    except Exception:
        return 0


def occupancy(t, s) -> float:
    return 0.0 if s <= 0 else round(t / s * 100, 2)


def atp(g, t) -> float:
    return 0.0 if t <= 0 else round(g / t, 2)


# ============================================================
# SLUG / VARIANT
# ============================================================

def slugify(text: str) -> str:
    text = unicodedata.normalize("NFKD", text)
    text = "".join(c for c in text if not unicodedata.combining(c))
    text = text.lower().strip()
    text = re.sub(r"\[[^\]]*\]", "", text)
    text = re.sub(r"[^a-z0-9]+", "-", text)
    text = re.sub(r"-+", "-", text)
    return text.strip("-")


# Optional manual canonical display names. Key = slug, value = display name.
# Use this when you want a *specific* spelling to win regardless of which
# variant appeared first in the source. First-seen wins if not listed here.
MOVIE_DISPLAY_OVERRIDES: dict[str, str] = {
    # "nagabandham-the-secret-treasure": "Nagabandham - The Secret Treasure",
    # "toxic-a-fairy-tale-for-grown-ups": "Toxic: A Fairy Tale for Grown-ups",
    # "mayan-beyond-the-shadows": "Mayan - Beyond The Shadows",
    # "maatrubhumi-may-war-rest-in-peace": "Maatrubhumi: May War Rest In Peace",
}


def resolve_movie_slug(raw_name: str) -> tuple[str, str]:
    """Return (slug, display_name) for a raw movie name.

    The slug is the DB/file identity (always lowercase kebab-case `movie-slug`).
    The display name is what the JSON `m` field will show, resolved at build
    time via MOVIE_DISPLAY_OVERRIDES or the first-seen name in `movie_names`.
    """
    display = str(raw_name).strip()
    return slugify(display), display


def movie_json_path(output_dir: Path, raw_or_slug: str) -> Path | None:
    """Return the canonical `movie-slug.json` output path, or None if invalid."""
    slug = slugify(str(raw_or_slug))
    if not slug:
        return None
    return output_dir / f"{slug}.json"


_BRACKET_RE = re.compile(r"\[([^\]]+)\]\s*$")


def parse_movie_variant(raw: str) -> tuple[str, str, str]:
    raw = str(raw).strip()
    m = _BRACKET_RE.search(raw)
    if not m:
        return raw, "", ""
    movie = raw[: m.start()].strip()
    parts = [x.strip() for x in m.group(1).strip().split("|", 1)]
    return (movie, parts[0], parts[1]) if len(parts) == 2 else (movie, parts[0], "")


# ============================================================
# FF / HF
# ============================================================
# IMPORTANT: FinalDetialedJson.js does NOT use the raw "s" field or
# arbitrary status strings for FF/HF. It computes them only from:
#
#   occ = sold / totalSeats * 100
#   HF if occ >= 98
#   FF if 50 <= occ < 98
#
# Keep this identical for detailed input.
# ============================================================

def get_ff_hf(sold: int, seats: int) -> tuple[int, int]:
    if seats <= 0:
        return 0, 0
    occ = sold / seats * 100.0
    if occ >= 98.0:
        return 0, 1
    if occ >= 50.0:
        return 1, 0
    return 0, 0

# ============================================================
# COMPACT METRIC
# ============================================================
# Standard metric order — DO NOT REORDER without bumping the schema.
#     [g, o, sh, ff, hf, t, se, z]
# Timewise metric order.
#     [sh, ff, hf, t, g, o, atp]
# ============================================================


def compact_metric(v) -> list:
    g, t, sh, ff, hf, se, z = v
    return [round(g, 2), int(t), int(sh), int(ff), int(hf), int(se), int(z)]


def write_metric(f, v) -> None:
    f.write(json.dumps(compact_metric(v), **_J))


def compact_timewise(g, t, sh, ff, hf, se) -> list:
    return [round(g, 2), int(t), int(sh), int(ff), int(hf), int(se)]


# ============ END PART 1 ============


# ============================================================
# DB
# ============================================================

def open_database(path: Path) -> sqlite3.Connection:
    path.parent.mkdir(parents=True, exist_ok=True)

    conn = sqlite3.connect(
        path,
        timeout=180,
        isolation_level=None,
        check_same_thread=False,
    )
    conn.execute("PRAGMA journal_mode=WAL").fetchone()
    conn.execute("PRAGMA synchronous=NORMAL").fetchone()
    conn.execute("PRAGMA temp_store=FILE").fetchone()
    conn.execute("PRAGMA cache_size=-65536").fetchone()
    conn.execute("PRAGMA wal_autocheckpoint=1000").fetchone()
    conn.execute("PRAGMA mmap_size=536870912").fetchone()
    conn.execute("PRAGMA busy_timeout=180000").fetchone()

    conn.executescript("""
        CREATE TABLE IF NOT EXISTS variants (
            movie TEXT NOT NULL,
            format TEXT NOT NULL,
            language TEXT NOT NULL,
            PRIMARY KEY (movie, format, language)
        );

        CREATE TABLE IF NOT EXISTS movie_names (
            slug TEXT PRIMARY KEY,
            display_name TEXT NOT NULL
        );

        CREATE TABLE IF NOT EXISTS metrics (
            mode TEXT NOT NULL,
            dim TEXT NOT NULL,
            date TEXT NOT NULL,
            movie TEXT NOT NULL,
            format TEXT NOT NULL,
            language TEXT NOT NULL,
            entity TEXT NOT NULL DEFAULT '',
            state TEXT NOT NULL DEFAULT '',
            gross REAL NOT NULL DEFAULT 0,
            tickets INTEGER NOT NULL DEFAULT 0,
            shows INTEGER NOT NULL DEFAULT 0,
            ff INTEGER NOT NULL DEFAULT 0,
            hf INTEGER NOT NULL DEFAULT 0,
            seats INTEGER NOT NULL DEFAULT 0,
            zero_gross INTEGER NOT NULL DEFAULT 0,
            PRIMARY KEY (mode, dim, date, movie, format, language, entity)
        );

        CREATE INDEX IF NOT EXISTS idx_metrics_lookup
            ON metrics (movie, format, language, mode, dim, entity, date);

        CREATE TABLE IF NOT EXISTS venue_monthly (
            movie TEXT NOT NULL,
            format TEXT NOT NULL,
            language TEXT NOT NULL,
            entity TEXT NOT NULL,
            month TEXT NOT NULL,
            state TEXT NOT NULL DEFAULT '',
            gross REAL NOT NULL DEFAULT 0,
            tickets INTEGER NOT NULL DEFAULT 0,
            shows INTEGER NOT NULL DEFAULT 0,
            ff INTEGER NOT NULL DEFAULT 0,
            hf INTEGER NOT NULL DEFAULT 0,
            seats INTEGER NOT NULL DEFAULT 0,
            zero_gross INTEGER NOT NULL DEFAULT 0,
            PRIMARY KEY (movie, format, language, entity, month)
        );

        CREATE INDEX IF NOT EXISTS idx_venue_monthly_movie
            ON venue_monthly (movie);
    """)
    return conn


def _chunked(seq: list[str], size: int = 400) -> Iterator[list[str]]:
    for i in range(0, len(seq), size):
        yield seq[i : i + size]


def migrate_movie_slugs(
    conn: sqlite3.Connection,
    state: State | None = None,
    output_dir: Path | None = None,
) -> tuple[int, int, set[str], dict[str, list[Path]]]:
    """Normalize legacy non-slug movie keys in SQLite and merge collisions.

    If an older DB (or state.json) contains raw titles such as
    "Movie Slug" or two variants like "Maatrubhumi: May War Rest In Peace"
    and "Maatrubhumi - May War Rest In Peace", this migrates all rows into
    their canonical slug (`movie-slug`) inside one transaction and SUMs
    metrics when multiple entries collide on the same slug.

    Returns (migrated_keys, merged_collisions, affected_slugs, legacy_files).
    """
    # Collect distinct movie keys across all four tables.
    raw_keys: set[str] = set()
    for sql in (
        "SELECT movie FROM variants GROUP BY movie",
        "SELECT slug FROM movie_names",
        "SELECT DISTINCT movie FROM metrics",
        "SELECT DISTINCT movie FROM venue_monthly",
    ):
        for (val,) in conn.execute(sql).fetchall():
            if val is not None:
                raw_keys.add(str(val))

    # Group non-slug keys by canonical slug.
    groups_to_fix: dict[str, list[str]] = defaultdict(list)
    empty_slug_keys: list[str] = []
    for key in sorted(raw_keys):
        canon = slugify(key)
        if not canon:
            empty_slug_keys.append(key)
        elif key != canon:
            groups_to_fix[canon].append(key)

    # Also normalize state.dirty even if the DB itself is already clean.
    dirty_changed = False
    if state is not None and state.dirty:
        normalized_dirty: set[str] = set()
        for entry in state.dirty:
            canon = slugify(str(entry))
            if canon:
                normalized_dirty.add(canon)
            if canon != entry:
                dirty_changed = True
        if dirty_changed:
            state.dirty = normalized_dirty

    migrated_keys = sum(len(v) for v in groups_to_fix.values()) + len(empty_slug_keys)
    merged_collisions = 0
    affected_slugs: set[str] = set()
    legacy_files: dict[str, list[Path]] = defaultdict(list)

    if groups_to_fix or empty_slug_keys:
        conn.execute("BEGIN IMMEDIATE")
        try:
            # Remove unusable keys whose slug is completely empty.
            for chunk in _chunked(empty_slug_keys):
                ph = ",".join("?" * len(chunk))
                conn.execute(f"DELETE FROM metrics WHERE movie IN ({ph})", chunk)
                conn.execute(f"DELETE FROM venue_monthly WHERE movie IN ({ph})", chunk)
                conn.execute(f"DELETE FROM variants WHERE movie IN ({ph})", chunk)
                conn.execute(f"DELETE FROM movie_names WHERE slug IN ({ph})", chunk)

            for canon, legacy_list in sorted(groups_to_fix.items()):
                affected_slugs.add(canon)
                canon_exists = canon in raw_keys
                source_keys = sorted(set(legacy_list) | ({canon} if canon_exists else set()))
                if len(source_keys) > 1:
                    merged_collisions += 1

                if output_dir is not None:
                    for old_name in legacy_list:
                        candidate = output_dir / f"{old_name}.json"
                        if candidate != (output_dir / f"{canon}.json") and candidate.exists():
                            legacy_files[canon].append(candidate)

                # 1) Canonical display name in movie_names.
                override = MOVIE_DISPLAY_OVERRIDES.get(canon)
                chosen_display: str | None = override if override else None
                if not chosen_display and canon_exists:
                    row = conn.execute(
                        "SELECT display_name FROM movie_names WHERE slug=?",
                        (canon,),
                    ).fetchone()
                    if row and row[0]:
                        chosen_display = str(row[0]).strip()
                if not chosen_display:
                    for chunk in _chunked(legacy_list):
                        ph = ",".join("?" * len(chunk))
                        rows_dn = conn.execute(
                            f"SELECT slug, display_name FROM movie_names "
                            f"WHERE slug IN ({ph}) ORDER BY slug",
                            chunk,
                        ).fetchall()
                        for _, dn in rows_dn:
                            if dn and str(dn).strip():
                                chosen_display = str(dn).strip()
                                break
                        if chosen_display:
                            break
                if not chosen_display:
                    chosen_display = legacy_list[0].strip() or canon

                for chunk in _chunked(legacy_list):
                    ph = ",".join("?" * len(chunk))
                    conn.execute(f"DELETE FROM movie_names WHERE slug IN ({ph})", chunk)
                conn.execute(
                    "INSERT INTO movie_names (slug, display_name) VALUES (?, ?) "
                    "ON CONFLICT (slug) DO UPDATE SET display_name=excluded.display_name",
                    (canon, chosen_display),
                )

                # 2) Deduplicate variants into canonical slug.
                variant_pairs: set[tuple[str, str]] = set()
                for chunk in _chunked(source_keys):
                    ph = ",".join("?" * len(chunk))
                    for fmt, lang in conn.execute(
                        f"SELECT format, language FROM variants WHERE movie IN ({ph})",
                        chunk,
                    ).fetchall():
                        variant_pairs.add((fmt, lang))
                for chunk in _chunked(legacy_list):
                    ph = ",".join("?" * len(chunk))
                    conn.execute(f"DELETE FROM variants WHERE movie IN ({ph})", chunk)
                if variant_pairs:
                    conn.executemany(
                        "INSERT OR IGNORE INTO variants (movie, format, language) "
                        "VALUES (?, ?, ?)",
                        [(canon, f, l) for f, l in sorted(variant_pairs)],
                    )

                # 3) Merge metrics by summing colliding rows.
                agg_metrics: dict[tuple, list] = {}
                for chunk in _chunked(source_keys):
                    ph = ",".join("?" * len(chunk))
                    for (
                        mode, dim, date, fmt, lang, entity, st,
                        g, t, sh, ff, hf, se, z,
                    ) in conn.execute(
                        f"""
                        SELECT mode, dim, date, format, language, entity, MAX(state),
                               SUM(gross), SUM(tickets), SUM(shows),
                               SUM(ff), SUM(hf), SUM(seats), SUM(zero_gross)
                        FROM metrics
                        WHERE movie IN ({ph})
                        GROUP BY mode, dim, date, format, language, entity
                        """,
                        chunk,
                    ).fetchall():
                        mk = (mode, dim, date, fmt, lang, entity)
                        acc = agg_metrics.get(mk)
                        if acc is None:
                            agg_metrics[mk] = [st or "", g or 0.0, t or 0, sh or 0, ff or 0, hf or 0, se or 0, z or 0]
                        else:
                            if not acc[0] and st:
                                acc[0] = st
                            acc[1] += g or 0.0
                            acc[2] += t or 0
                            acc[3] += sh or 0
                            acc[4] += ff or 0
                            acc[5] += hf or 0
                            acc[6] += se or 0
                            acc[7] += z or 0

                for chunk in _chunked(source_keys):
                    ph = ",".join("?" * len(chunk))
                    conn.execute(f"DELETE FROM metrics WHERE movie IN ({ph})", chunk)

                if agg_metrics:
                    conn.executemany(
                        UPSERT_SQL,
                        [
                            (
                                mode, dim, date, canon, fmt, lang, entity,
                                vals[0], vals[1], int(vals[2]), int(vals[3]),
                                int(vals[4]), int(vals[5]), int(vals[6]), int(vals[7]),
                            )
                            for (mode, dim, date, fmt, lang, entity), vals in agg_metrics.items()
                        ],
                    )

                # 4) Merge venue_monthly by summing colliding rows.
                agg_venues: dict[tuple, list] = {}
                for chunk in _chunked(source_keys):
                    ph = ",".join("?" * len(chunk))
                    for (
                        fmt, lang, entity, month, st,
                        g, t, sh, ff, hf, se, z,
                    ) in conn.execute(
                        f"""
                        SELECT format, language, entity, month, MAX(state),
                               SUM(gross), SUM(tickets), SUM(shows),
                               SUM(ff), SUM(hf), SUM(seats), SUM(zero_gross)
                        FROM venue_monthly
                        WHERE movie IN ({ph})
                        GROUP BY format, language, entity, month
                        """,
                        chunk,
                    ).fetchall():
                        vk = (fmt, lang, entity, month)
                        acc = agg_venues.get(vk)
                        if acc is None:
                            agg_venues[vk] = [st or "", g or 0.0, t or 0, sh or 0, ff or 0, hf or 0, se or 0, z or 0]
                        else:
                            if not acc[0] and st:
                                acc[0] = st
                            acc[1] += g or 0.0
                            acc[2] += t or 0
                            acc[3] += sh or 0
                            acc[4] += ff or 0
                            acc[5] += hf or 0
                            acc[6] += se or 0
                            acc[7] += z or 0

                for chunk in _chunked(source_keys):
                    ph = ",".join("?" * len(chunk))
                    conn.execute(f"DELETE FROM venue_monthly WHERE movie IN ({ph})", chunk)

                if agg_venues:
                    conn.executemany(
                        """
                        INSERT INTO venue_monthly
                            (movie, format, language, entity, month, state,
                             gross, tickets, shows, ff, hf, seats, zero_gross)
                        VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
                        """,
                        [
                            (
                                canon, fmt, lang, entity, month,
                                vals[0], vals[1], int(vals[2]), int(vals[3]),
                                int(vals[4]), int(vals[5]), int(vals[6]), int(vals[7]),
                            )
                            for (fmt, lang, entity, month), vals in agg_venues.items()
                        ],
                    )

            conn.execute("COMMIT")
        except BaseException:
            with contextlib.suppress(sqlite3.OperationalError):
                conn.execute("ROLLBACK")
            raise

    if state is not None and (affected_slugs or dirty_changed):
        if affected_slugs:
            state.mark_dirty(affected_slugs)
        state.save()

    return migrated_keys, merged_collisions, affected_slugs, dict(legacy_files)


def find_non_slug_json_files(output_dir: Path) -> dict[str, list[Path]]:
    """Map canonical slug -> any existing non-slug JSON files in output_dir."""
    found: dict[str, list[Path]] = defaultdict(list)
    if not output_dir.exists():
        return {}
    for p in output_dir.glob("*.json"):
        stem = p.stem
        canon = slugify(stem)
        if canon and stem != canon:
            found[canon].append(p)
    return dict(found)


def cleanup_legacy_json_files(
    output_dir: Path,
    slug: str,
    legacy_paths: list[Path] | None = None,
) -> list[Path]:
    """Delete stale non-slug JSON files once `movie-slug.json` exists."""
    canon = slugify(slug)
    if not canon:
        return []
    canonical_path = output_dir / f"{canon}.json"
    if not canonical_path.exists():
        return []

    removed: list[Path] = []
    candidates = legacy_paths or []
    for old_path in candidates:
        if old_path == canonical_path:
            continue
        try:
            if old_path.exists():
                old_path.unlink()
                removed.append(old_path)
        except OSError as e:
            log.warning("Could not remove legacy JSON %s: %s", old_path, e)
    return removed


def compact_venue_data(conn: sqlite3.Connection, today: dt.date) -> int:
    """Roll venue rows older than 30 days into venue_monthly.

    metrics.dim='th' grows fast (~venues × days × variants). After 30 days
    the per-day granularity is no longer used anywhere, so we aggregate to
    monthly and delete the raw rows. Re-fetch of an old month clears both
    sides cleanly via --refetch-month, so there is no drift.
    """
    threshold = (today - dt.timedelta(days=30)).isoformat()

    conn.execute("BEGIN IMMEDIATE")
    try:
        cur = conn.execute("""
            INSERT INTO venue_monthly
                (movie, format, language, entity, month, state,
                 gross, tickets, shows, ff, hf, seats, zero_gross)
            SELECT movie, format, language, entity, substr(date,1,7), MAX(state),
                   SUM(gross), SUM(tickets), SUM(shows),
                   SUM(ff), SUM(hf), SUM(seats), SUM(zero_gross)
            FROM metrics
            WHERE dim='th' AND mode='daily' AND date < ?
            GROUP BY movie, format, language, entity, substr(date,1,7)
            ON CONFLICT (movie, format, language, entity, month) DO UPDATE SET
                gross      = venue_monthly.gross      + excluded.gross,
                tickets    = venue_monthly.tickets    + excluded.tickets,
                shows      = venue_monthly.shows      + excluded.shows,
                ff         = venue_monthly.ff         + excluded.ff,
                hf         = venue_monthly.hf         + excluded.hf,
                seats      = venue_monthly.seats      + excluded.seats,
                zero_gross = venue_monthly.zero_gross + excluded.zero_gross
        """, (threshold,))
        aggregated = cur.rowcount

        conn.execute(
            "DELETE FROM metrics WHERE dim='th' AND mode='daily' AND date < ?",
            (threshold,),
        )
        conn.execute("COMMIT")
    except BaseException:
        with contextlib.suppress(sqlite3.OperationalError):
            conn.execute("ROLLBACK")
        raise
    return aggregated


UPSERT_SQL = """
INSERT INTO metrics (
    mode, dim, date, movie, format, language, entity, state,
    gross, tickets, shows, ff, hf, seats, zero_gross
)
VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
ON CONFLICT (mode, dim, date, movie, format, language, entity)
DO UPDATE SET
    gross=excluded.gross, tickets=excluded.tickets, shows=excluded.shows,
    ff=excluded.ff, hf=excluded.hf, seats=excluded.seats,
    zero_gross=excluded.zero_gross,
    state = CASE WHEN excluded.state <> '' THEN excluded.state ELSE state END
"""


def _write_batch_sync(conn, lock, items):
    if not items:
        return 0
    total_rows = 0
    with lock:
        conn.execute("BEGIN IMMEDIATE")
        try:
            seen: set = set()
            uniq_variants: list[tuple] = []
            display_names: dict[str, str] = {}
            for _, _, _, variants in items:
                for raw_slug, display_name, fmt, lang in variants:
                    slug = slugify(str(raw_slug))
                    if not slug:
                        continue
                    key = (slug, fmt, lang)
                    if key not in seen:
                        seen.add(key)
                        uniq_variants.append(key)
                    if display_name:
                        display_names.setdefault(slug, str(display_name).strip())

            if uniq_variants:
                conn.executemany(
                    "INSERT OR IGNORE INTO variants (movie, format, language) "
                    "VALUES (?, ?, ?)",
                    uniq_variants,
                )

            if display_names:
                conn.executemany(
                    "INSERT OR IGNORE INTO movie_names (slug, display_name) "
                    "VALUES (?, ?)",
                    list(display_names.items()),
                )

            delete_pairs = [(m, d.isoformat()) for d, m, _, _ in items]
            conn.executemany(
                "DELETE FROM metrics WHERE mode = ? AND date = ?",
                delete_pairs,
            )

            # Merge colliding keys across rows in the same batch instead of overwriting.
            merged_rows: dict[tuple, list] = {}
            for _, _, rows, _ in items:
                for row in rows:
                    mode, dim, date, raw_slug, fmt, lang, entity, state_val = row[:8]
                    slug = slugify(str(raw_slug))
                    if not slug:
                        continue
                    g, t, sh, ff, hf, se, z = row[8:15]
                    pk = (mode, dim, date, slug, fmt, lang, entity)
                    acc = merged_rows.get(pk)
                    if acc is None:
                        merged_rows[pk] = [
                            state_val or "", float(g), int(t), int(sh),
                            int(ff), int(hf), int(se), int(z),
                        ]
                    else:
                        if not acc[0] and state_val:
                            acc[0] = state_val
                        acc[1] += float(g)
                        acc[2] += int(t)
                        acc[3] += int(sh)
                        acc[4] += int(ff)
                        acc[5] += int(hf)
                        acc[6] += int(se)
                        acc[7] += int(z)

            all_rows: list[tuple] = [
                (*pk, vals[0], vals[1], vals[2], vals[3], vals[4], vals[5], vals[6], vals[7])
                for pk, vals in merged_rows.items()
            ]
            total_rows = len(all_rows)

            if all_rows:
                conn.executemany(UPSERT_SQL, all_rows)

            conn.execute("COMMIT")
        except BaseException:
            with contextlib.suppress(sqlite3.OperationalError):
                conn.execute("ROLLBACK")
            raise
    return total_rows


# ============================================================
# METRIC BUFFER
# ============================================================

def metric_zero() -> list:
    return [0.0, 0, 0, 0, 0, 0, 0]


def add_metric(t, g, ti, sh, ff, hf, se, z) -> None:
    t[0] += g; t[1] += ti; t[2] += sh; t[3] += ff
    t[4] += hf; t[5] += se; t[6] += z


# ============ END PART 2 ============


# ============================================================
# SOURCE PARSERS
# ============================================================

def _iter_detailed(path: str) -> Iterator[dict]:
    """Streaming iterator for {data:[...]} finaldetailed.json."""
    if ijson is not None:
        with open(path, "rb") as f:
            yield from ijson.items(f, "data.item")
        return

    with open(path, "r", encoding="utf-8") as f:
        payload = json.load(f)
    for row in payload.get("data", []) or []:
        yield row


def _iter_summary(path: str) -> Iterator[tuple[str, dict]]:
    """Streaming iterator for {movies:{...}} finalsummary.json."""
    if ijson is not None:
        with open(path, "rb") as f:
            yield from ijson.kvitems(f, "movies")
        return

    with open(path, "r", encoding="utf-8") as f:
        payload = json.load(f)
    for key, value in (payload.get("movies", {}) or {}).items():
        yield key, value


def _city_entity(city: str, state: str) -> str:
    """
    Use city||state internally so duplicate city names from different
    states never collapse in SQLite. The public JSON writer decodes it.
    """
    return f"{city}||{state}" if state else city


def _split_city_entity(entity: str, state: str = "") -> tuple[str, str]:
    if "||" in entity:
        city, embedded_state = entity.split("||", 1)
        return city, embedded_state or state
    return entity, state


def _venue_entity(venue: str, city: str, state: str) -> str | None:
    """Venue identity: venue||city||state (city names repeat across states)."""
    if not venue:
        return None
    if city and state:
        return f"{venue}||{city}||{state}"
    if city:
        return f"{venue}||{city}"
    return venue


def _split_venue_entity(entity: str) -> tuple[str, str, str]:
    parts = entity.split("||", 2)
    if len(parts) == 3:
        return parts[0], parts[1], parts[2]
    if len(parts) == 2:
        return parts[0], parts[1], ""
    return parts[0], "", ""


def parse_detailed_sync(path: str, date: dt.date) -> tuple[list, list]:
    """
    Parse finaldetailed.json exactly at show/session level.

    Every raw show contributes:
      - movie/format/language daily metric
      - city+state metric
      - chain metric
      - venue metric   (new — feeds top-5 lifetime venues)
      - M/A/E/N timewise metric

    Rows are keyed by movie SLUG (not raw name), so different spellings
    that slugify to the same value merge into one movie.

    Returns rows and 4-tuple variants (slug, display_name, format, language).
    """
    date_str = date.isoformat()
    buckets: dict[tuple[str, str, str], dict[str, Any]] = {}
    display_names: dict[str, str] = {}
    raw_names_by_slug: dict[str, set[str]] = defaultdict(set)

    for row in _iter_detailed(path):
        if not isinstance(row, dict):
            continue

        raw_movie = row.get("movie")
        if not raw_movie:
            continue

        raw_name, fmt, lang = parse_movie_variant(str(raw_movie))
        slug, display_name = resolve_movie_slug(raw_name)
        # Match FinalDetailed client: invalid movie variant strings are ignored.
        if not slug or not fmt or not lang:
            continue

        display_names.setdefault(slug, display_name)
        raw_names_by_slug[slug].add(display_name)

        key = (slug, fmt, lang)
        bucket = buckets.get(key)
        if bucket is None:
            bucket = {
                "daily": metric_zero(),
                "cities": {},
                "chains": {},
                "venues": {},
                "times": {slot: metric_zero() for slot in "MAEN"},
            }
            buckets[key] = bucket

        gross = to_float(row.get("gross"))
        tickets = to_int(row.get("sold"))
        seats = to_int(row.get("totalSeats"))
        ff, hf = get_ff_hf(tickets, seats)

        # Keep z because it is already part of the declared compact schema.
        zero_gross = int(gross == 0)
        add_metric(bucket["daily"], gross, tickets, 1, ff, hf, seats, zero_gross)

        city = str(row.get("city") or "").strip()
        state = str(row.get("state") or "").strip()
        if city:
            entity = _city_entity(city, state)
            city_rec = bucket["cities"].get(entity)
            if city_rec is None:
                city_rec = {"state": state, "metric": metric_zero()}
                bucket["cities"][entity] = city_rec
            add_metric(
                city_rec["metric"],
                gross, tickets, 1, ff, hf, seats, zero_gross
            )

        chain = str(row.get("chain") or "").strip()
        if chain:
            chain_rec = bucket["chains"].get(chain)
            if chain_rec is None:
                chain_rec = metric_zero()
                bucket["chains"][chain] = chain_rec
            add_metric(
                chain_rec,
                gross, tickets, 1, ff, hf, seats, zero_gross
            )

        venue = str(row.get("venue") or "").strip()
        if venue:
            v_entity = _venue_entity(venue, city, state)
            if v_entity:
                venue_rec = bucket["venues"].get(v_entity)
                if venue_rec is None:
                    venue_rec = {"state": state, "metric": metric_zero()}
                    bucket["venues"][v_entity] = venue_rec
                add_metric(
                    venue_rec["metric"],
                    gross, tickets, 1, ff, hf, seats, zero_gross,
                )

        slot = get_time_slot(row.get("time"))
        if slot:
            add_metric(
                bucket["times"][slot],
                gross, tickets, 1, ff, hf, seats, zero_gross
            )

    rows: list[tuple] = []
    variants: list[tuple[str, str, str, str]] = []  # (slug, display_name, fmt, lang)

    for (slug, fmt, lang), bucket in buckets.items():
        variants.append((slug, display_names[slug], fmt, lang))

        rows.append((
            "__MODE__", "d", date_str, slug, fmt, lang, "", "",
            *bucket["daily"]
        ))

        for city_entity, city_rec in bucket["cities"].items():
            rows.append((
                "__MODE__", "c", date_str, slug, fmt, lang,
                city_entity, city_rec["state"], *city_rec["metric"]
            ))

        for chain, values in bucket["chains"].items():
            rows.append((
                "__MODE__", "ch", date_str, slug, fmt, lang,
                chain, "", *values
            ))

        for venue_entity, venue_rec in bucket["venues"].items():
            rows.append((
                "__MODE__", "th", date_str, slug, fmt, lang,
                venue_entity, venue_rec["state"], *venue_rec["metric"]
            ))

        for slot in "MAEN":
            values = bucket["times"][slot]
            if values[2]:  # shows
                rows.append((
                    "__MODE__", "tm", date_str, slug, fmt, lang,
                    slot, "", *values
                ))

    for slug, names in raw_names_by_slug.items():
        if len(names) > 1:
            log.debug(
                "[slug merge] %s detailed: merged %d names into '%s' (%s)",
                date_str, len(names), slug, " | ".join(sorted(names)),
            )

    return rows, variants


def parse_summary_sync(path: str, date: dt.date, mode: str = "daily") -> tuple[list, list]:
    """
    Parse finalsummary.json exactly as the supplied FinalSummary reader expects:
      root.movies[rawMovie] -> movie-level aggregate
      details[]              -> city/state aggregate
      Chain_details[]        -> chain aggregate

    The source already contains FF/HF/shows/seats totals, so those are trusted
    instead of being reconstructed from city rows.

    Rows are keyed by movie SLUG and bucketed so multiple raw movie names that
    collide onto the same slug are automatically MERGED (summed) instead of
    overwriting each other.

    Returns 4-tuple variants (slug, display_name, format, language).
    """
    date_str = date.isoformat()
    buckets: dict[tuple[str, str, str], dict[str, Any]] = {}
    display_names: dict[str, str] = {}
    raw_names_by_slug: dict[str, set[str]] = defaultdict(set)

    for raw_movie, data in _iter_summary(path):
        if not isinstance(data, dict):
            continue

        raw_name, fmt, lang = parse_movie_variant(str(raw_movie))
        slug, display_name = resolve_movie_slug(raw_name)
        if not slug:
            continue

        display_names.setdefault(slug, display_name)
        raw_names_by_slug[slug].add(display_name)

        key = (slug, fmt, lang)
        bucket = buckets.get(key)
        if bucket is None:
            bucket = {
                "daily": metric_zero(),
                "cities": {},
                "chains": {},
            }
            buckets[key] = bucket

        add_metric(
            bucket["daily"],
            to_float(data.get("gross")),
            to_int(data.get("sold")),
            to_int(data.get("shows")),
            to_int(data.get("fastfilling")),
            to_int(data.get("housefull")),
            to_int(data.get("totalSeats")),
            0,
        )

        for item in data.get("details") or []:
            if not isinstance(item, dict):
                continue
            city = str(item.get("city") or "").strip()
            if not city:
                continue
            state = str(item.get("state") or "").strip()
            entity = _city_entity(city, state)
            city_rec = bucket["cities"].get(entity)
            if city_rec is None:
                city_rec = {"state": state, "metric": metric_zero()}
                bucket["cities"][entity] = city_rec
            elif not city_rec["state"] and state:
                city_rec["state"] = state
            add_metric(
                city_rec["metric"],
                to_float(item.get("gross")),
                to_int(item.get("sold")),
                to_int(item.get("shows")),
                to_int(item.get("fastfilling")),
                to_int(item.get("housefull")),
                to_int(item.get("totalSeats")),
                0,
            )

        for item in data.get("Chain_details") or []:
            if not isinstance(item, dict):
                continue
            chain = str(item.get("chain") or "").strip()
            if not chain:
                continue
            chain_rec = bucket["chains"].get(chain)
            if chain_rec is None:
                chain_rec = metric_zero()
                bucket["chains"][chain] = chain_rec
            add_metric(
                chain_rec,
                to_float(item.get("gross")),
                to_int(item.get("sold")),
                to_int(item.get("shows")),
                to_int(item.get("fastfilling")),
                to_int(item.get("housefull")),
                to_int(item.get("totalSeats")),
                0,
            )

    rows: list[tuple] = []
    variants: list[tuple[str, str, str, str]] = []

    for (slug, fmt, lang), bucket in buckets.items():
        variants.append((slug, display_names[slug], fmt, lang))

        rows.append((
            mode, "d", date_str, slug, fmt, lang, "", "",
            *bucket["daily"],
        ))

        for city_entity, city_rec in bucket["cities"].items():
            rows.append((
                mode, "c", date_str, slug, fmt, lang,
                city_entity, city_rec["state"], *city_rec["metric"],
            ))

        for chain, values in bucket["chains"].items():
            rows.append((
                mode, "ch", date_str, slug, fmt, lang,
                chain, "", *values,
            ))

    for slug, names in raw_names_by_slug.items():
        if len(names) > 1:
            log.debug(
                "[slug merge] %s summary: merged %d names into '%s' (%s)",
                date_str, len(names), slug, " | ".join(sorted(names)),
            )

    return rows, variants


def patch_mode(rows: list[tuple], mode: str) -> None:
    """Replace the temporary __MODE__ marker with daily/advance."""
    target = "daily" if mode == "daily" else "advance"
    for i, row in enumerate(rows):
        if row and row[0] == "__MODE__":
            rows[i] = (target,) + row[1:]


def parse_sync(path: str, date: dt.date, mode: str) -> tuple[list, list]:
    """
    Correct parser dispatch:
      * 2025 and earlier daily -> finalsummary
      * January 2026 daily      -> finalsummary
      * everything else         -> finaldetailed

    Venue rows are daily-only (advance bookings duplicate once the date
    arrives, so we drop dim='th' from advance mode to avoid double-counting).
    """
    if mode == "daily" and date <= dt.date(2026, 1, 31):
        return parse_summary_sync(path, date, mode=mode)

    rows, variants = parse_detailed_sync(path, date)
    patch_mode(rows, mode)
    if mode == "advance":
        rows = [r for r in rows if r[1] != "th"]
    return rows, variants


# ============ END PART 3 ============

# ============================================================
# ASYNC DOWNLOAD
# ============================================================

async def download_one(session, date, mode, url):
    TMP_DIR.mkdir(parents=True, exist_ok=True)
    filename = f"{date.isoformat()}_{mode}_{uuid.uuid4().hex}.json"
    path = TMP_DIR / filename

    for attempt in range(1, RETRIES + 1):
        try:
            async with session.get(url) as r:
                if r.status == 404:
                    return date, mode, None
                if r.status >= 400:
                    raise aiohttp.ClientResponseError(
                        r.request_info, r.history,
                        status=r.status, message=r.reason,
                    )
                with path.open("wb", buffering=FILE_WRITE_BUFFER) as f:
                    async for chunk in r.content.iter_chunked(DOWNLOAD_CHUNK_SIZE):
                        f.write(chunk)
            return date, mode, str(path)
        except (aiohttp.ClientError, asyncio.TimeoutError):
            with contextlib.suppress(OSError):
                path.unlink(missing_ok=True)
            if attempt < RETRIES:
                await asyncio.sleep(0.5 * attempt)
        except Exception:
            with contextlib.suppress(OSError):
                path.unlink(missing_ok=True)
            if attempt < RETRIES:
                await asyncio.sleep(0.5 * attempt)
    return date, mode, None


# ============================================================
# STATS
# ============================================================

class Stats:
    __slots__ = ("ok", "miss", "fail", "done", "rows", "batches", "affected_movies")
    def __init__(self):
        self.ok = 0
        self.miss = 0
        self.fail = 0
        self.done = 0
        self.rows = 0
        self.batches = 0
        self.affected_movies: set[str] = set()


# Special queue control item: flush all pending DB writes immediately.
DB_FLUSH = object()


# ============================================================
# DB WRITER TASK
# ============================================================

async def db_writer_task(
    queue, conn, lock, loop, state, state_lock, stats,
    flush_every, flush_max_rows,
):
    pending: list = []
    pending_rows = 0

    async def flush_db():
        nonlocal pending, pending_rows
        if not pending:
            return

        batch = pending
        pending = []
        pending_rows = 0

        try:
            n = await loop.run_in_executor(
                None, _write_batch_sync, conn, lock, batch,
            )
        except Exception as e:
            log.warning(
                "DB write failed (%d jobs): %s: %s",
                len(batch), type(e).__name__, e,
            )
            for _ in batch:
                queue.task_done()
            return

        affected: set[str] = set()
        for _, _, _, variants in batch:
            for slug, _, _, _ in variants:
                canon = slugify(str(slug))
                if canon:
                    affected.add(canon)

        async with state_lock:
            state.mark_many([(d, m) for d, m, _, _ in batch])
            state.mark_dirty(affected)
            state.save()

        stats.batches += 1
        stats.affected_movies.update(affected)

        log.debug(
            "writer batch #%d jobs=%d rows=%d affected_movies=%d",
            stats.batches, len(batch), n, len(affected),
        )

        for _ in batch:
            queue.task_done()

    while True:
        item = await queue.get()
        if item is None:
            await flush_db()
            queue.task_done()
            return

        if item is DB_FLUSH:
            await flush_db()
            queue.task_done()
            continue

        pending.append(item)
        pending_rows += len(item[2])

        if len(pending) >= flush_every or pending_rows >= flush_max_rows:
            await flush_db()


# ============================================================
# LIVE CHECKPOINT / GIT PUBLISH
# ============================================================

def git_publish_movie_files(paths: list[Path], checkpoint_no: int) -> bool:
    if not paths:
        return False

    try:
        probe = subprocess.run(
            ["git", "rev-parse", "--is-inside-work-tree"],
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            check=False,
            timeout=15,
        )
        if probe.returncode != 0:
            log.info(
                "Live checkpoint #%d: not a git worktree; kept JSONs locally.",
                checkpoint_no,
            )
            return False

        existing_paths: list[str] = []
        removed_paths: list[str] = []
        cwd = Path.cwd().resolve()
        for p in paths:
            try:
                rel = str(p.resolve().relative_to(cwd))
            except ValueError:
                rel = str(p)
            if p.exists():
                existing_paths.append(rel)
            else:
                removed_paths.append(rel)

        if existing_paths:
            subprocess.run(
                ["git", "add", "--", *existing_paths],
                check=True,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
                timeout=60,
            )

        if removed_paths:
            subprocess.run(
                ["git", "rm", "--ignore-unmatch", "--", *removed_paths],
                check=True,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
                timeout=60,
            )

        rel_paths = existing_paths + removed_paths

        diff = subprocess.run(
            ["git", "diff", "--cached", "--quiet"],
            check=False,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            timeout=30,
        )

        if diff.returncode != 0:
            subprocess.run(
                ["git", "commit", "-m",
                 f"chore: live movie JSON checkpoint {checkpoint_no}"],
                check=True,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
                timeout=120,
            )

        # Always push. This also recovers from a previous checkpoint where
        # commit succeeded but push failed.
        subprocess.run(
            ["git", "push"],
            check=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            timeout=180,
        )

        log.info(
            "Live checkpoint #%d: git push successful (%d movie JSON paths).",
            checkpoint_no,
            len(rel_paths),
        )
        return True

    except subprocess.CalledProcessError as e:
        detail = (e.stderr or e.stdout or "").strip().replace("\n", " ")
        log.warning(
            "Live checkpoint #%d git push failed: %s",
            checkpoint_no,
            detail[:500],
        )
        return False
    except Exception as e:
        log.warning(
            "Live checkpoint #%d git publish error: %s: %s",
            checkpoint_no,
            type(e).__name__,
            e,
        )
        return False


# ============================================================
# FETCH PHASE
# ============================================================

async def run_fetch_phase(
    session,
    conn,
    db_lock,
    plan,
    state,
    today,
    live_checkpoint=None,
    live_push_every=LIVE_PUSH_EVERY,
):
    loop = asyncio.get_running_loop()

    parse_pool = concurrent.futures.ThreadPoolExecutor(
        max_workers=PARSE_THREADS,
        thread_name_prefix="parse",
    )

    db_queue: asyncio.Queue = asyncio.Queue(maxsize=DB_QUEUE_DEPTH)
    stats = Stats()
    state_lock = asyncio.Lock()

    writer = asyncio.create_task(
        db_writer_task(
            db_queue,
            conn,
            db_lock,
            loop,
            state,
            state_lock,
            stats,
            FLUSH_EVERY_N_FILES,
            FLUSH_MAX_ROWS,
        )
    )

    sem = asyncio.Semaphore(MAX_CONCURRENCY)
    total = len(plan)
    t0 = time.perf_counter()
    last_report = t0

    checkpoint_queue: asyncio.Queue = asyncio.Queue()
    checkpoint_task = None
    last_checkpoint_bucket = 0

    async def checkpoint_monitor():
        checkpoint_no = 0
        while True:
            item = await checkpoint_queue.get()
            if item is None:
                checkpoint_queue.task_done()
                return
            checkpoint_no += 1
            try:
                # Force the writer to flush its in-memory batch first.
                # DB_FLUSH is FIFO after already-queued jobs, so the following
                # join cannot deadlock behind FLUSH_EVERY_N_FILES.
                await db_queue.put(DB_FLUSH)
                await db_queue.join()
                if live_checkpoint is not None:
                    await live_checkpoint(checkpoint_no)
            except Exception as e:
                # Never kill the fetch run because of a checkpoint/push problem.
                log.warning(
                    "Live checkpoint #%d failed (non-fatal): %s: %s",
                    checkpoint_no,
                    type(e).__name__,
                    e,
                )
            finally:
                checkpoint_queue.task_done()

    async def report_progress(force=False):
        now = time.perf_counter()
        elapsed = now - t0
        rate = stats.done / elapsed if elapsed > 0 else 0.0
        eta = (total - stats.done) / rate if rate > 0 else 0.0
        log.info(
            "  progress ok=%d miss=%d fail=%d %d/%d "
            "(%.1f jobs/s, ETA %.0fs, dbq=%d/%d, rss=%.0fMB)",
            stats.ok, stats.miss, stats.fail,
            stats.done, total, rate, eta,
            db_queue.qsize(), DB_QUEUE_DEPTH, rss_mb(),
        )

    async def heartbeat():
        # Independent from worker completion. This guarantees visible output
        # even while the initial batch of HTTP downloads/parsers is still busy.
        while True:
            await asyncio.sleep(5)
            await report_progress()

    checkpoint_task = asyncio.create_task(checkpoint_monitor())
    heartbeat_task = asyncio.create_task(heartbeat())

    log.info(
        "  fetch workers started: %d tasks, concurrency=%d; "
        "heartbeat=5s",
        total, MAX_CONCURRENCY,
    )

    async def worker(date, mode, url):
        async with sem:
            path = None
            try:
                _, _, path = await download_one(session, date, mode, url)
                if not path:
                    stats.miss += 1
                    return

                rows, variants = await loop.run_in_executor(
                    parse_pool, parse_sync, path, date, mode,
                )

                await db_queue.put((date, mode, rows, variants))
                stats.ok += 1
                stats.rows += len(rows)

            except Exception as e:
                stats.fail += 1
                log.debug(
                    "[fail] %s %s: %s: %s",
                    date, mode, type(e).__name__, e,
                )
            finally:
                if path:
                    with contextlib.suppress(OSError):
                        os.remove(path)
                stats.done += 1

                if live_checkpoint is not None and live_push_every > 0:
                    bucket = stats.done // live_push_every
                    if bucket > last_checkpoint_bucket:
                        for _ in range(last_checkpoint_bucket + 1, bucket + 1):
                            await checkpoint_queue.put(True)
                        last_checkpoint_bucket = bucket


    try:
        tasks = [asyncio.create_task(worker(d, m, u)) for d, m, u in plan]
        await report_progress(force=True)
        await asyncio.gather(*tasks, return_exceptions=True)

        # Finish queued 20-job checkpoints.
        await checkpoint_queue.join()

        # Publish the tail too, even when the run ends between boundaries.
        if live_checkpoint is not None and stats.done and (
            stats.done % max(live_push_every, 1) != 0
        ):
            await checkpoint_queue.put(True)
            await checkpoint_queue.join()

    finally:
        if heartbeat_task is not None:
            heartbeat_task.cancel()
            with contextlib.suppress(asyncio.CancelledError):
                await heartbeat_task

        if checkpoint_task is not None:
            await checkpoint_queue.put(None)
            await checkpoint_task

        await db_queue.join()
        await db_queue.put(None)
        await writer
        parse_pool.shutdown(wait=True)
        async with state_lock:
            state.save()
        await report_progress(force=True)

    log.info(
        "Fetch complete: ok=%d miss=%d fail=%d rows=%d batches=%d "
        "affected_movies=%d in %.1fs rss=%.0fMB",
        stats.ok, stats.miss, stats.fail, stats.rows, stats.batches,
        len(stats.affected_movies), time.perf_counter() - t0, rss_mb(),
    )
    return stats


# ============ END PART 4 ============



# ============================================================
# JSON WRITER — positional array metrics
# ============================================================

_J = {"ensure_ascii": False, "separators": (",", ":")}


def jdump(o: Any) -> str:
    return json.dumps(o, **_J)


def _write_comma_key(f, key: str, value_text: str, first: bool) -> bool:
    if not first:
        f.write(",")
    f.write(jdump(key))
    f.write(":")
    f.write(value_text)
    return False


def _rows_for_movie(conn: sqlite3.Connection, slug: str) -> tuple[list[tuple], list[tuple[str, str, str]]]:
    """
    One SELECT for the complete movie history. This replaces the previous
    dozens of per-dimension/per-variant SQL queries.
    """
    variants = conn.execute(
        "SELECT format, language FROM variants WHERE movie=? ORDER BY format, language",
        (slug,),
    ).fetchall()

    rows = conn.execute(
        """
        SELECT mode, dim, date, format, language, entity, state,
               gross, tickets, shows, ff, hf, seats, zero_gross
        FROM metrics
        WHERE movie=?
        ORDER BY mode, dim, format, language, entity, date
        """,
        (slug,),
    ).fetchall()

    variant_list = [(slug, f, l) for f, l in variants]
    return rows, variant_list


def _venue_totals(
    conn: sqlite3.Connection, slug: str, fmt: str, lang: str
) -> list[tuple]:
    """Top-5 lifetime venues for a single variant.

    UNION of hot (metrics, last 30 days) and cold (venue_monthly, older)
    so compaction never loses accuracy for the all-time ranking.
    """
    return conn.execute("""
        SELECT entity, MAX(state), SUM(gross), SUM(tickets), SUM(shows)
        FROM (
            SELECT entity, state, gross, tickets, shows
            FROM metrics
            WHERE movie=? AND format=? AND language=?
              AND dim='th' AND mode='daily'
            UNION ALL
            SELECT entity, state, gross, tickets, shows
            FROM venue_monthly
            WHERE movie=? AND format=? AND language=?
        )
        GROUP BY entity
        ORDER BY SUM(gross) DESC
        LIMIT 5
    """, (slug, fmt, lang, slug, fmt, lang)).fetchall()


def _resolve_display_name(conn: sqlite3.Connection, slug: str) -> str:
    """Display name precedence: MOVIE_DISPLAY_OVERRIDES > movie_names > slug."""
    override = MOVIE_DISPLAY_OVERRIDES.get(slug)
    if override:
        return override
    row = conn.execute(
        "SELECT display_name FROM movie_names WHERE slug=?", (slug,)
    ).fetchone()
    return row[0] if row else slug


def build_movie(conn: sqlite3.Connection, slug: str) -> Path | None:
    """Build an ultra-compact movie JSON using shared IDs and date indexes.

    `slug` is the DB identity (already slugified). All raw spellings that
    share the slug are merged; the `m` field is the display name resolved
    via MOVIE_DISPLAY_OVERRIDES or the first-seen name in `movie_names`.

    Schema:
      m  movie title (display name)
      d  dates as YYYYMMDD integers, stored once; arrays use this index
      ci city-name -> integer ID
      st state-name -> integer ID
      ch chain-name -> integer ID
      th venue-name -> integer ID          (NEW — top-5 lifetime only)
      v  variants

    Variant fields:
      f/l format/language
      b daily boxoffice city rows: date -> [[city_id,state_id,metric], ...]
      a advance city rows: same structure
      k daily chain rows: date -> [[chain_id,metric], ...]
      q advance chain rows
      t daily timewise: date -> [M,A,E,N] metrics
      u advance timewise: date -> [M,A,E,N] metrics
      tt top-5 lifetime venues: [[venue_id,city_id,state_id,g,t,sh], ...]  (NEW)

    Metric = [gross,tickets,shows,ff,hf,seats,zero_gross].
    Occupancy, ATP, top cities/chains/days, weekly/milestone summaries
    are intentionally NOT persisted — all of them are derivable from
    the arrays above.
    """
    slug = slugify(str(slug))
    if not slug:
        return None

    raw_rows, variants = _rows_for_movie(conn, slug)
    if not variants or not raw_rows:
        return None

    display_name = _resolve_display_name(conn, slug)

    all_dates_str = sorted({r[2] for r in raw_rows})
    date_id = {d: i for i, d in enumerate(all_dates_str)}
    # YYYYMMDD integer is smaller than repeated ISO strings in the payload.
    all_dates = [int(d.replace("-", "")) for d in all_dates_str]

    cities: dict[str, int] = {}
    states: dict[str, int] = {}
    chains: dict[str, int] = {}
    venues: dict[str, int] = {}

    def assign_id(mapping: dict[str, int], name: str) -> int:
        x = mapping.get(name)
        if x is None:
            x = len(mapping) + 1
            mapping[name] = x
        return x

    # Shared dictionaries across all variants/modes of this movie.
    for mode, dim, date, fmt, lang, entity, state, *_ in raw_rows:
        if dim == "c":
            city, state2 = _split_city_entity(entity, state)
            if city:
                assign_id(cities, city)
            if state2:
                assign_id(states, state2)
        elif dim == "ch" and entity:
            assign_id(chains, entity)

    variant_data: dict[tuple[str, str], dict[str, dict[int, Any]]] = {
        (fmt, lang): {
            "b": {}, "a": {}, "k": {}, "q": {}, "t": {}, "u": {}
        }
        for _, fmt, lang in variants
    }

    slot_id = {"M": 0, "A": 1, "E": 2, "N": 3}

    for (
        mode, dim, date, fmt, lang, entity, state,
        gross, tickets, shows, ff, hf, seats, zero_gross
    ) in raw_rows:
        key = (fmt, lang)
        data = variant_data.setdefault(
            key, {"b": {}, "a": {}, "k": {}, "q": {}, "t": {}, "u": {}}
        )
        di = date_id[date]
        metric = [
            round(gross, 2), int(tickets), int(shows),
            int(ff), int(hf), int(seats), int(zero_gross)
        ]

        def _merge_metric(target_map: dict, k: Any, m: list) -> None:
            prev = target_map.get(k)
            if prev is None:
                target_map[k] = m
            else:
                prev[0] = round(prev[0] + m[0], 2)
                prev[1] += m[1]
                prev[2] += m[2]
                prev[3] += m[3]
                prev[4] += m[4]
                prev[5] += m[5]
                prev[6] += m[6]

        if dim == "c":
            city, state2 = _split_city_entity(entity, state)
            if not city:
                continue
            ci = cities[city]
            si = states.get(state2, 0) if state2 else 0
            bucket = data["b" if mode == "daily" else "a"]
            _merge_metric(bucket.setdefault(di, {}), (ci, si), metric)

        elif dim == "ch":
            if entity:
                chi = chains[entity]
                bucket = data["k" if mode == "daily" else "q"]
                _merge_metric(bucket.setdefault(di, {}), chi, metric)

        elif dim == "tm":
            if entity in slot_id:
                bucket = data["t" if mode == "daily" else "u"]
                _merge_metric(bucket.setdefault(di, {}), slot_id[entity], metric)

        # dim == d deliberately ignored: daily totals are derived from cities.
        # dim == th handled in the venue pre-pass below.

    # ---------- Venue pre-pass: top-5 lifetime per variant ----------
    # Runs before variants are rendered so the ci/st dictionaries include
    # every venue's city/state even if the city block never appears in b/a.
    variant_venues: dict[tuple[str, str], list[list]] = {}
    for _, fmt, lang in variants:
        key = (fmt, lang)
        if key in variant_venues:
            continue
        rows_v = _venue_totals(conn, slug, fmt, lang)
        prepared: list[list] = []
        for entity, v_state, g, t, sh in rows_v:
            if not entity:
                continue
            th_id = venues.get(entity)
            if th_id is None:
                th_id = len(venues) + 1
                venues[entity] = th_id
            _venue, city, state2 = _split_venue_entity(entity)
            ci_id = assign_id(cities, city) if city else 0
            st_id = assign_id(states, state2) if state2 else 0
            prepared.append(
                [th_id, ci_id, st_id, round(g, 2), int(t), int(sh)]
            )
        if prepared:
            variant_venues[key] = prepared

    def render_city(bucket: dict[int, dict[tuple[int, int], list]]) -> list:
        out = [[] for _ in all_dates]
        for di, rows in bucket.items():
            out[di] = [
                [ci, si, metric]
                for (ci, si), metric in sorted(rows.items())
            ]
        return out

    def render_chain(bucket: dict[int, dict[int, list]]) -> list:
        out = [[] for _ in all_dates]
        for di, rows in bucket.items():
            out[di] = [[chi, metric] for chi, metric in sorted(rows.items())]
        return out

    def render_time(bucket: dict[int, dict[int, list]]) -> list:
        out = [None] * len(all_dates)
        for di, rows in bucket.items():
            slots = [None, None, None, None]
            for si, metric in rows.items():
                if 0 <= si < 4:
                    slots[si] = metric
            out[di] = slots
        return out

    versions = []
    seen_variants = set()
    for _, fmt, lang in variants:
        key = (fmt, lang)
        if key in seen_variants:
            continue
        seen_variants.add(key)
        data = variant_data[key]
        v: dict[str, Any] = {}
        if fmt:
            v["f"] = fmt
        if lang:
            v["l"] = lang
        if data["b"]:
            v["b"] = render_city(data["b"])
        if data["a"]:
            v["a"] = render_city(data["a"])
        if data["k"]:
            v["k"] = render_chain(data["k"])
        if data["q"]:
            v["q"] = render_chain(data["q"])
        if data["t"]:
            v["t"] = render_time(data["t"])
        if data["u"]:
            v["u"] = render_time(data["u"])
        v_venues = variant_venues.get(key)
        if v_venues:
            v["tt"] = v_venues
        versions.append(v)

    payload: dict[str, Any] = {
        "m": display_name,
        "d": all_dates,
        "v": versions,
    }
    if cities:
        payload["ci"] = {name: i for name, i in sorted(cities.items(), key=lambda x: x[1])}
    if states:
        payload["st"] = {name: i for name, i in sorted(states.items(), key=lambda x: x[1])}
    if chains:
        payload["ch"] = {name: i for name, i in sorted(chains.items(), key=lambda x: x[1])}
    if venues:
        payload["th"] = {name: i for name, i in sorted(venues.items(), key=lambda x: x[1])}

    OUTPUT_DIR.mkdir(parents=True, exist_ok=True)
    out = movie_json_path(OUTPUT_DIR, slug)
    if out is None:
        return None
    tmp = OUTPUT_DIR / f"{out.stem}.json.tmp.{os.getpid()}.{threading.get_ident()}"
    try:
        with tmp.open("w", encoding="utf-8", newline="\n", buffering=FILE_WRITE_BUFFER) as f:
            json.dump(payload, f, ensure_ascii=False, separators=(",", ":"))
            f.flush()
            os.fsync(f.fileno())
        os.replace(tmp, out)
    finally:
        with contextlib.suppress(OSError):
            tmp.unlink()
    return out


# ============ END PART 5 ============

def generate_jobs(state: State, today: dt.date, force_full: bool):
    """
    Returns (jobs, mode) where mode ∈ {"full", "incremental"}.

      FULL:        every daily date from START_DATE → today plus every
                   advance date from 2026-01-01 → today+ADVANCE_FUTURE_DAYS.
                   Caller filters by state so only missing days are fetched.

      INCREMENTAL: last INCREMENTAL_PAST_DAYS daily dates, plus every
                   day from today → today+ADVANCE_FUTURE_DAYS in both
                   daily and advance mode. Caller does NOT filter by
                   state — recent data can be revised by the source.
    """
    if not force_full and is_historical_complete(state, today):
        jobs: list[tuple[dt.date, str, str]] = []

        # Recent past — daily only
        for i in range(INCREMENTAL_PAST_DAYS, 0, -1):
            d = today - dt.timedelta(days=i)
            u = source_url(d, "daily")
            if u:
                jobs.append((d, "daily", u))

        # Today + future — both daily and advance
        end = today + dt.timedelta(days=ADVANCE_FUTURE_DAYS)
        d = today
        while d <= end:
            for mode in ("daily", "advance"):
                u = source_url(d, mode)
                if u:
                    jobs.append((d, mode, u))
            d += dt.timedelta(days=1)

        return jobs, "incremental"

    # FULL
    jobs = []
    d = START_DATE
    while d <= today:
        u = source_url(d, "daily")
        if u:
            jobs.append((d, "daily", u))
        d += dt.timedelta(days=1)

    d = dt.date(2026, 1, 1)
    end = today + dt.timedelta(days=ADVANCE_FUTURE_DAYS)
    while d <= end:
        u = source_url(d, "advance")
        if u:
            jobs.append((d, "advance", u))
        d += dt.timedelta(days=1)

    return jobs, "full"


def should_fetch(date, mode, state, today) -> bool:
    """Full-mode filter: skip anything already in state (except current month)."""
    if date >= today.replace(day=1):
        return True
    return not state.has(date, mode)


# ============================================================
# MONTH STATUS
# ============================================================

def report_month_status(plan, state, today) -> None:
    months = defaultdict(lambda: {"daily": [0, 0], "advance": [0, 0]})
    for d, mode, _ in plan:
        k = f"{d.year:04d}-{d.month:02d}"
        months[k][mode][0] += 1
        if state.has(d, mode):
            months[k][mode][1] += 1

    current_key = f"{today.year:04d}-{today.month:02d}"
    log.info("")
    log.info("================================================")
    log.info(" MONTH STATUS (state.json)")
    log.info("================================================")
    incomplete = []
    for month in sorted(months):
        parts = []
        for mode in ("daily", "advance"):
            p, dn = months[month][mode]
            if p == 0:
                parts.append(f"{mode}=n/a")
            elif dn >= p:
                parts.append(f"{mode}=done({dn}/{p})")
            elif dn == 0:
                parts.append(f"{mode}=missing(0/{p})")
                if mode == "daily" and month < current_key:
                    incomplete.append((month, mode, dn, p))
            else:
                parts.append(f"{mode}=partial({dn}/{p})")
                if mode == "daily" and month < current_key:
                    incomplete.append((month, mode, dn, p))
        tag = "  <- current" if month == current_key else ""
        log.info("  %s  %s%s", month, "  ".join(parts), tag)
    log.info("")
    if incomplete:
        log.info("INCOMPLETE PAST MONTHS:")
        for month, mode, dn, p in incomplete:
            log.info("  !! %s  %s  %d/%d", month, mode, dn, p)
    else:
        log.info("All past months are complete.")


# ============================================================
# CLI
# ============================================================

def parse_args() -> argparse.Namespace:
    p = argparse.ArgumentParser(description="BFILMY builder")
    p.add_argument("--fresh", action="store_true",
                   help="Wipe state, DB, existing movie JSONs, then full run.")
    p.add_argument("--rebuild", action="store_true",
                   help="Skip fetch; rebuild all movie JSONs from DB.")
    p.add_argument("--force-full", action="store_true",
                   help="Ignore state; treat as full historical fetch.")
    p.add_argument("--refetch-month", metavar="YYYY-MM",
                   help="Clear that month from state and DB, then refetch.")
    p.add_argument("--concurrency", type=int, default=MAX_CONCURRENCY)
    p.add_argument("--parse-workers", type=int, default=PARSE_THREADS)
    p.add_argument("--flush-files", type=int, default=FLUSH_EVERY_N_FILES)
    p.add_argument("--flush-rows", type=int, default=FLUSH_MAX_ROWS)
    p.add_argument("--queue-depth", type=int, default=DB_QUEUE_DEPTH)
    p.add_argument(
        "--push-every",
        type=int,
        default=LIVE_PUSH_EVERY,
        help="Build/push dirty movie JSONs after every N completed fetch jobs; 0 disables live publishing.",
    )
    p.add_argument("--low-memory", action="store_true",
                   help="Ultra-low-memory preset (Replit free tier).")
    p.add_argument("-v", "--verbose", action="store_true")
    return p.parse_args()


# ============================================================
# MAIN
# ============================================================

async def amain(args: argparse.Namespace) -> None:
    global MAX_CONCURRENCY, PARSE_THREADS, DB_QUEUE_DEPTH
    global FLUSH_EVERY_N_FILES, FLUSH_MAX_ROWS, LIVE_PUSH_EVERY

    if args.low_memory:
        MAX_CONCURRENCY = 6
        PARSE_THREADS = 1
        DB_QUEUE_DEPTH = 3
        FLUSH_EVERY_N_FILES = 10
        FLUSH_MAX_ROWS = 10_000
        LIVE_PUSH_EVERY = max(0, args.push_every)
    else:
        MAX_CONCURRENCY = args.concurrency
        PARSE_THREADS = args.parse_workers
        DB_QUEUE_DEPTH = args.queue_depth
        FLUSH_EVERY_N_FILES = args.flush_files
        FLUSH_MAX_ROWS = args.flush_rows
        LIVE_PUSH_EVERY = max(0, args.push_every)

    started = time.perf_counter()
    OUTPUT_DIR.mkdir(parents=True, exist_ok=True)
    today = today_ist()

    log.info("")
    log.info("================================================")
    log.info(" BFILMY MOVIE JSON GENERATOR")
    log.info("================================================")
    log.info("Today IST       : %s", today)
    log.info("Concurrency     : %d downloads", MAX_CONCURRENCY)
    log.info("Parse threads   : %d", PARSE_THREADS)
    log.info("Flush policy    : %d files OR %d rows",
             FLUSH_EVERY_N_FILES, FLUSH_MAX_ROWS)
    log.info("Incremental past: %d days", INCREMENTAL_PAST_DAYS)
    log.info("Live push every: %d fetches", LIVE_PUSH_EVERY)
    log.info("uvloop          : %s", _HAS_UVLOOP)
    log.info("ijson backend   : %s", detect_ijson_backend())
    log.info("RSS start       : %.0f MB", rss_mb())

    if args.fresh:
        log.warning("--fresh: wiping state, DB, existing movie JSONs")
        with contextlib.suppress(Exception):
            STATE_PATH.unlink(missing_ok=True)
        for suffix in ("", "-wal", "-shm"):
            f = DB_PATH.with_name(DB_PATH.name + suffix)
            with contextlib.suppress(Exception):
                f.unlink(missing_ok=True)
        for f in OUTPUT_DIR.glob("*.json"):
            with contextlib.suppress(Exception):
                f.unlink()
        for f in OUTPUT_DIR.glob("*.json.tmp"):
            with contextlib.suppress(Exception):
                f.unlink()

    state = State(STATE_PATH)
    state.load()
    log.info("Days in state   : %d", len(state.days))

    if args.refetch_month:
        try:
            y, m = args.refetch_month.split("-")
            year, month = int(y), int(m)
        except Exception:
            log.error("Invalid --refetch-month; use YYYY-MM")
            sys.exit(2)
        removed = state.clear_month(year, month)
        log.warning("--refetch-month %04d-%02d: cleared %d state entries",
                    year, month, removed)
        conn0 = open_database(DB_PATH)
        try:
            cur = conn0.execute("DELETE FROM metrics WHERE date LIKE ?",
                                (f"{year:04d}-{month:02d}-%",))
            log.warning("--refetch-month: removed %d metric rows", cur.rowcount)
            cur2 = conn0.execute(
                "DELETE FROM venue_monthly WHERE month = ?",
                (f"{year:04d}-{month:02d}",),
            )
            log.warning("--refetch-month: removed %d venue_monthly rows",
                        cur2.rowcount)
        finally:
            conn0.commit()
            conn0.close()

    # ---- Decide run mode ---------------------------------------------
    plan_all, mode = generate_jobs(state, today, args.force_full)
    log.info("Run mode        : %s", mode.upper())
    log.info("Planned jobs    : %d", len(plan_all))

    report_month_status(plan_all, state, today)

    conn = open_database(DB_PATH)
    db_lock = threading.RLock()
    pending_legacy_files: dict[str, list[Path]] = {}

    try:
        # Automatically migrate any legacy non-slug movie keys (e.g. "Movie Slug")
        # and merge colliding slugs inside SQLite before fetching or rebuilding.
        with db_lock:
            n_migrated, n_merged, migrated_slugs, db_legacy_files = migrate_movie_slugs(
                conn, state=state, output_dir=OUTPUT_DIR,
            )
        if n_migrated or migrated_slugs:
            log.info(
                "Slug migration: normalized %d legacy keys, merged %d collisions, "
                "queued %d movie-slug rebuilds.",
                n_migrated, n_merged, len(migrated_slugs),
            )
        for s_key, paths in db_legacy_files.items():
            pending_legacy_files.setdefault(s_key, []).extend(paths)
        for s_key, paths in find_non_slug_json_files(OUTPUT_DIR).items():
            existing = pending_legacy_files.setdefault(s_key, [])
            for p in paths:
                if p not in existing:
                    existing.append(p)
        if not args.rebuild:
            if mode == "full":
                # Skip days already in state (except current month).
                pending = [j for j in plan_all
                           if should_fetch(j[0], j[1], state, today)]
            else:
                # Incremental — always fetch, data may have been revised.
                pending = plan_all

            log.info("")
            log.info("================================================")
            log.info(" FETCH PHASE  [%s]", mode)
            log.info("================================================")
            log.info("Pending jobs    : %d of %d", len(pending), len(plan_all))

            if pending:
                connector = aiohttp.TCPConnector(
                    limit=MAX_CONCURRENCY,
                    limit_per_host=MAX_CONCURRENCY,
                    ttl_dns_cache=600,
                    keepalive_timeout=90,
                    enable_cleanup_closed=True,
                )
                timeout = aiohttp.ClientTimeout(
                    total=REQUEST_TIMEOUT,
                    connect=CONNECT_TIMEOUT,
                    sock_read=REQUEST_TIMEOUT,
                )
                headers = {
                    "User-Agent": "Mozilla/5.0 (BFILMY GitHub Actions)",
                    "Accept": "application/json,text/plain,*/*",
                    "Accept-Encoding": "gzip, deflate",
                    "Connection": "keep-alive",
                }
                async with aiohttp.ClientSession(
                    connector=connector, timeout=timeout, headers=headers,
                ) as session:
                    try:
                        async def live_checkpoint(checkpoint_no):
                            # Only movies currently marked dirty are rebuilt.
                            # Successful rebuilds clear the dirty bit, so a movie
                            # changed again later will be rebuilt at a later checkpoint.
                            with db_lock:
                                dirty_movies = sorted({
                                    s for raw in state.dirty if (s := slugify(str(raw)))
                                })

                            if not dirty_movies:
                                log.info(
                                    "Live checkpoint #%d: nothing dirty.",
                                    checkpoint_no,
                                )
                                return

                            thread_local_live = threading.local()

                            def get_live_read_conn():
                                c = getattr(thread_local_live, "conn", None)
                                if c is None:
                                    c = sqlite3.connect(
                                        DB_PATH,
                                        timeout=180,
                                        check_same_thread=True,
                                    )
                                    c.execute("PRAGMA journal_mode=WAL")
                                    c.execute("PRAGMA synchronous=NORMAL")
                                    c.execute("PRAGMA busy_timeout=180000")
                                    c.execute("PRAGMA cache_size=-32768")
                                    c.execute("PRAGMA mmap_size=268435456")
                                    thread_local_live.conn = c
                                return c

                            def build_live_one(slug):
                                try:
                                    out = build_movie(
                                        get_live_read_conn(),
                                        slug,
                                    )
                                    return slug, out, None
                                except Exception as e:
                                    return (
                                        slug,
                                        None,
                                        f"{type(e).__name__}: {e}",
                                    )

                            built_paths = []
                            failed = set()
                            t_live = time.perf_counter()

                            with concurrent.futures.ThreadPoolExecutor(
                                max_workers=max(
                                    1,
                                    min(LIVE_BUILD_WORKERS, os.cpu_count() or 2),
                                ),
                                thread_name_prefix=f"live-json-{checkpoint_no}",
                            ) as pool:
                                futures = [
                                    pool.submit(build_live_one, slug)
                                    for slug in dirty_movies
                                ]
                                for fut in concurrent.futures.as_completed(futures):
                                    slug, out, err = fut.result()
                                    if out is not None:
                                        built_paths.append(out)
                                        removed_legacy = cleanup_legacy_json_files(
                                            OUTPUT_DIR, slug, pending_legacy_files.pop(slug, None),
                                        )
                                        built_paths.extend(removed_legacy)
                                    else:
                                        failed.add(slug)
                                        log.warning(
                                            "[live movie error] %s: %s",
                                            slug,
                                            err,
                                        )

                            successful = set(dirty_movies) - failed

                            push_ok = True
                            if built_paths and os.getenv("GITHUB_ACTIONS", "").lower() == "true":
                                push_ok = await asyncio.get_running_loop().run_in_executor(
                                    None,
                                    git_publish_movie_files,
                                    built_paths,
                                    checkpoint_no,
                                )

                            # On GitHub, only clear dirty after the checkpoint
                            # is actually pushed. A failed push therefore gets
                            # retried at the next checkpoint/run.
                            if push_ok:
                                state.clear_dirty(successful)
                            else:
                                state.mark_dirty(successful)

                            if failed:
                                state.mark_dirty(failed)

                            state.save()

                            log.info(
                                "Live checkpoint #%d: dirty=%d built=%d failed=%d pushed=%s in %.1fs rss=%.0fMB",
                                checkpoint_no,
                                len(dirty_movies),
                                len(built_paths),
                                len(failed),
                                push_ok,
                                time.perf_counter() - t_live,
                                rss_mb(),
                            )

                        stats = await run_fetch_phase(
                            session,
                            conn,
                            db_lock,
                            pending,
                            state,
                            today,
                            live_checkpoint=live_checkpoint,
                            live_push_every=LIVE_PUSH_EVERY,
                        )
                    except asyncio.CancelledError:
                        log.warning("Fetch cancelled")
                        state.save()
                        raise
            else:
                log.info("Nothing to fetch.")
        else:
            log.info("--rebuild: skipping fetch phase")

        # ---- Venue compaction (safe on every run) ----
        try:
            with db_lock:
                n_rolled = compact_venue_data(conn, today)
            if n_rolled:
                log.info(
                    "Venue compaction: rolled %d rows into venue_monthly",
                    n_rolled,
                )
        except Exception as e:
            log.warning("Venue compaction failed (non-fatal): %s: %s",
                        type(e).__name__, e)

        with db_lock:
            with contextlib.suppress(sqlite3.OperationalError):
                conn.execute("PRAGMA wal_checkpoint(PASSIVE)").fetchall()

            t = time.perf_counter()
            log.info("Running ANALYZE…")
            try:
                conn.execute("ANALYZE")
            except sqlite3.OperationalError as e:
                log.warning("ANALYZE failed (non-fatal): %s", e)
            log.info("ANALYZE finished in %.1fs", time.perf_counter() - t)

        # ---- FINAL BUILD PHASE -------------------------------------
        # Rebuild only dirty movies. In --rebuild, rebuild every known movie.
        # Dirty state makes this crash-safe: DB/state can survive an interrupted
        # run without requiring a refetch just to regenerate movie JSONs.
        with db_lock:
            all_movies = sorted({
                s for (raw,) in conn.execute(
                    "SELECT movie FROM variants GROUP BY movie ORDER BY movie"
                ).fetchall()
                if (s := slugify(str(raw)))
            })

        if args.rebuild:
            to_build = all_movies
            missing_movies = []
        else:
            # State dirty set is authoritative; also include movies affected
            # by this run in case the in-memory fetch phase is newer than a
            # persisted state save.
            dirty_movies = {
                s for raw in (
                    set(state.dirty) | set(
                        getattr(locals().get("stats", None), "affected_movies", set())
                        if "stats" in locals() else set()
                    )
                )
                if (s := slugify(str(raw)))
            }

            # ONE-TIME REPOSITORY BOOTSTRAP:
            # A movie can already exist in SQLite/state but still have no
            # movie-slug JSON in the checked-out repository. Build it once.
            # On later runs, the file exists and is skipped unless dirty.
            missing_movies = []
            for slug in all_movies:
                if not slug:
                    continue
                out_path = movie_json_path(OUTPUT_DIR, slug)
                if out_path is not None and not out_path.exists():
                    missing_movies.append(slug)

            to_build = sorted(dirty_movies | set(missing_movies))

        log.info("")
        log.info("================================================")
        log.info(" FINAL BUILD PHASE")
        log.info("================================================")
        if args.rebuild:
            log.info(
                "Movies total=%d dirty=%d missing_bootstrap=%d to_build=%d",
                len(all_movies), len(state.dirty), 0, len(to_build),
            )
        else:
            log.info(
                "Movies total=%d dirty=%d missing_bootstrap=%d to_build=%d",
                len(all_movies), len(state.dirty), len(missing_movies), len(to_build),
            )
            if missing_movies:
                log.info(
                    "Bootstrap rule: %d movie JSON files do not exist in repo/local output; "
                    "building them once now.",
                    len(missing_movies),
                )

        build_workers = max(1, min(PARSE_THREADS, os.cpu_count() or 2))
        built = 0
        failed_builds: set[str] = set()
        tb = time.perf_counter()

        thread_local = threading.local()

        def get_read_conn() -> sqlite3.Connection:
            c = getattr(thread_local, "conn", None)
            if c is None:
                c = sqlite3.connect(
                    DB_PATH,
                    timeout=180,
                    check_same_thread=True,
                )
                c.execute("PRAGMA journal_mode=WAL")
                c.execute("PRAGMA synchronous=NORMAL")
                c.execute("PRAGMA busy_timeout=180000")
                c.execute("PRAGMA cache_size=-65536")
                c.execute("PRAGMA mmap_size=536870912")
                thread_local.conn = c
            return c

        def build_one(slug: str) -> tuple[str, bool, str | None]:
            try:
                out = build_movie(get_read_conn(), slug)
                return slug, bool(out), None
            except Exception as e:
                return slug, False, f"{type(e).__name__}: {e}"

        if to_build:
            with concurrent.futures.ThreadPoolExecutor(
                max_workers=build_workers,
                thread_name_prefix="json",
            ) as pool:
                futures = [pool.submit(build_one, slug) for slug in to_build]
                for i, fut in enumerate(
                    concurrent.futures.as_completed(futures), 1
                ):
                    slug, ok, err = fut.result()
                    if ok:
                        built += 1
                        removed_legacy = cleanup_legacy_json_files(
                            OUTPUT_DIR, slug, pending_legacy_files.pop(slug, None),
                        )
                        if removed_legacy:
                            log.debug(
                                "Removed %d legacy JSON file(s) replaced by %s.json",
                                len(removed_legacy), slug,
                            )
                    else:
                        failed_builds.add(slug)
                        log.warning("[movie error] %s: %s", slug, err)

                    if i % 200 == 0 or i == len(futures):
                        elapsed = time.perf_counter() - tb
                        rate = i / elapsed if elapsed > 0 else 0.0
                        eta = (len(futures) - i) / rate if rate > 0 else 0.0
                        log.info(
                            "Final build: %d/%d (%.1f/s, ETA %.0fs, rss=%.0fMB)",
                            i, len(futures), rate, eta, rss_mb(),
                        )

        successful_dirty = set(to_build) - failed_builds
        state.clear_dirty(successful_dirty)
        if failed_builds:
            state.mark_dirty(failed_builds)

        state.save()
        with db_lock:
            conn.commit()

        elapsed = time.perf_counter() - started
        log.info("")
        log.info("================================================")
        log.info(" DONE")
        log.info("================================================")
        log.info("Run mode                  : %s", mode)
        log.info("Movies rebuilt             : %d", built)
        if not args.rebuild:
            log.info("Missing JSONs bootstrapped : %d", len(set(missing_movies) - failed_builds))
        log.info("Movies still dirty         : %d", len(state.dirty))
        log.info("Time                      : %.2fs", elapsed)
        log.info("RSS final                 : %.0f MB", rss_mb())
        log.info("Output dir                : %s", OUTPUT_DIR.resolve())
        log.info("")
    finally:
        conn.close()


def main() -> None:
    args = parse_args()
    setup_logging(verbose=args.verbose)

    with contextlib.suppress(Exception):
        signal.signal(signal.SIGPIPE, signal.SIG_IGN)

    try:
        asyncio.run(amain(args))
    except KeyboardInterrupt:
        log.warning("Interrupted by user")


if __name__ == "__main__":
    main()

# ============ END PART 6 ============

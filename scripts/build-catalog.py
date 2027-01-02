#!/usr/bin/env python3
"""Build catalog.json (logo-cache merge + generic-logo auto-fix) for RadioWave from Radio Browser.

Runs on a schedule in GitHub Actions (see .github/workflows/catalog.yml),
so the app downloads one already-cleaned, deduped JSON file instead of
needing a Play Store update whenever the catalog needs refreshing.

Cleaning mirrors the app's own v219 rules:
- broken stations dropped (hidebroken + lastcheckok, plus our own
  automatic stream-health probing: HLS app-compatibility every run,
  direct streams in rotation, repeated confirmed failures dropped,
  working alternates promoted, HLS redirects without CORS rewritten)
- display name cleaned ("ORF Hitradio Ö3 | HQ" -> "Hitradio Ö3")
- quality/broadcaster variants merged into ONE entry, keeping the best
  stream (bitrate/HQ/https/clicks/votes), logo and homepage of the group,
  with every runner-up stream kept as multi-URL failover candidates
  ("a" = first alternate for older app versions, "e" = all alternates)
- distinct stations stay distinct (Kiss FM RO != Kiss FM DE)

Output is compact (short keys) and capped per country so the file stays
small enough for phones; the app falls back to the live Radio Browser
mirrors for anything not in this file.
"""
import base64
import concurrent.futures
import hashlib
import html
import json
import os
import math
import re
import struct
import subprocess
import sys
import time
import socket
import ssl
import unicodedata
import urllib.error
import zlib
import urllib.request
from datetime import datetime, timezone
from urllib.parse import parse_qs, unquote, urljoin, urlparse

MIRRORS = [
    "https://de1.api.radio-browser.info",
    "https://nl1.api.radio-browser.info",
    "https://at1.api.radio-browser.info",
]
PAGE = 10000
PER_COUNTRY_CAP = 300
OUT = "catalog.json"


def fetch_page(offset):
    last_err = None
    for mirror in MIRRORS:
        url = (
            f"{mirror}/json/stations/search?hidebroken=true"
            f"&order=clickcount&reverse=true&limit={PAGE}&offset={offset}"
        )
        try:
            req = urllib.request.Request(
                url, headers={"User-Agent": "RadioWave-catalog/1.0"}
            )
            with urllib.request.urlopen(req, timeout=60) as resp:
                return json.load(resp)
        except Exception as err:  # try next mirror
            last_err = err
    raise RuntimeError(f"all mirrors failed at offset {offset}: {last_err}")


def fetch_all():
    rows, offset = [], 0
    while True:
        page = fetch_page(offset)
        rows.extend(page)
        print(f"offset {offset}: +{len(page)} (total {len(rows)})", flush=True)
        if len(page) < PAGE:
            return rows
        offset += PAGE


def norm_txt(x):
    x = unicodedata.normalize("NFD", str(x or "").lower())
    return "".join(c for c in x if not unicodedata.combining(c))


def clean_name(name):
    n = str(name or "").strip()
    n = re.sub(r"\s*\([^)]*\b(hq|hd|hls|\d{2,3}\s*kbps|\d{2,3}k|mp3|aac)\b[^)]*\)\s*$", "", n, flags=re.I)
    parts = [p for p in re.split(r"\s*[|–—]\s*", n) if p]
    while len(parts) > 1 and re.fullmatch(
        r"(hq|hd|uhd|orf|high quality|\d{2,3}\s*kbps|mp3|aac|opus|flac)",
        parts[-1].strip(), flags=re.I,
    ):
        parts.pop()
    n = " | ".join(parts)
    n = re.sub(r"^orf\s+", "", n, flags=re.I)
    n = re.sub(r"\s*[-–]\s*(hq|hd)$", "", n, flags=re.I).strip()
    # Andrei 2027-01-02: decorative punctuation ("..:: CLUB MUSIC
    # RADIO ::....:: ExYU POP-ROCK ::..", ".977 80s", "..87,5!.")
    # truncates to identical-looking cards and hides the part that
    # makes subchannels distinct. Strip decoration runs, keep words.
    n = re.sub(r"[.:]{2,}", " – ", n)
    n = re.sub(r"\s*[–—-]\s*(?=[–—-]\s*)", " ", n)
    n = re.sub(r"^[^\w]+", "", n, flags=re.UNICODE)
    n = re.sub(r"[^\w]+$", "", n, flags=re.UNICODE)
    n = re.sub(r"\s+", " ", n).strip(" –—-")
    return n or str(name or "").strip()


DROP_TOKENS = {"hq", "hd", "uhd", "orf", "kbps", "mp3", "aac", "opus", "flac", "stream", "hls"}


def canon_key(name):
    n = str(name or "").lower()
    n = n.replace("ä", "ae").replace("ö", "oe").replace("ü", "ue").replace("ß", "ss")
    # Decades in every spelling are one token: 70's / 70’s / '70s / 70s
    # ("CLUB MUSIC RADIO 70s 80s 90s" vs "Club Music Radio - 70's
    # 80's 90's" were two cards for one channel).
    n = re.sub(r"['’`]", "", n)
    # Keep non-Latin letters: Chinese/Russian/Arabic names used to
    # canon to "" and could never merge with their own variants.
    n = re.sub(r"[^\w]+", " ", norm_txt(n), flags=re.UNICODE).strip()
    toks = [t for t in n.split(" ") if t and t not in DROP_TOKENS]
    kept = [t for t in toks if not re.fullmatch(r"\d{2,3}k?", t)]
    # A purely numeric name (357, 987) keeps its number: dropping it
    # left an empty key and duplicate cards.
    return " ".join(kept if kept else toks)


def host(url):
    try:
        h = urlparse(url or "").hostname or ""
    except ValueError:
        return ""
    return h[4:] if h.startswith("www.") else h


def variant_score(r):
    sc = min(320, r.get("bitrate") or 0)
    if re.search(r"\b(hq|hd)\b", r.get("name") or "", flags=re.I):
        sc += 40
    if (r.get("favicon") or "").strip():
        sc += 25
    if (r.get("homepage") or "").strip():
        sc += 15
    if str(r.get("url_resolved") or "").lower().startswith("https:"):
        sc += 10
    sc += min(30, math.log10(1 + (r.get("clickcount") or 0)) * 8)
    sc += min(20, math.log10(1 + (r.get("votes") or 0)) * 6)
    return sc


GENERIC_NAME = {
    "radio", "fm", "am", "tv", "hit", "hits", "top", "pop", "rock",
    "dance", "news", "sport", "sports", "classic", "gold", "oldies",
    "jazz", "blues", "country", "latin", "latino", "international",
    "national", "regional", "local", "city", "music", "musica", "the",
    "live", "stream", "online", "web", "digital", "plus", "energy",
    "kiss", "magic", "life", "star", "stars", "sun", "sunny", "one",
    "two", "love", "heart", "virgin", "europa", "europe", "antena",
    "antenna", "capital", "party", "club", "mix", "best", "power",
    "fresh", "hot", "cool", "big", "mega", "super", "extra", "main",
    "first", "voice", "sound", "wave", "waves", "beat", "beats",
    "groove", "disco", "funk", "soul", "urban", "adult", "easy",
    "light", "soft", "smooth", "chill", "relax", "happy", "good",
    "feel", "real", "true", "pure", "free", "open", "new", "nova",
}


def same_variant(a, b, key):
    """v225 Zucca Radio GR/CY: same station, two country rows."""
    cc_a = (a.get("countrycode") or "").strip().upper()
    cc_b = (b.get("countrycode") or "").strip().upper()
    if not cc_a or not cc_b or cc_a == cc_b:
        return True
    for field in ("homepage", "url_resolved", "favicon"):
        h = host(a.get(field))
        if h and h == host(b.get(field)):
            return True
    if not (a.get("homepage") or "").strip() or not (b.get("homepage") or "").strip():
        return any(len(t) >= 4 and t not in GENERIC_NAME for t in key.split(" "))
    return False


def collect_alts(dst, src):
    """v229: keep EVERY variant stream as a failover candidate."""
    alts = dst.setdefault("_alts", [])
    for u in [src.get("url_resolved"), src.get("url")] + list(src.get("_alts") or []):
        u = (u or "").strip()
        if u and u != (dst.get("url_resolved") or "").strip() and u not in alts and len(alts) < 6:
            alts.append(u)


def dedupe(rows):
    groups, by_key, seen_uuid, seen_url = [], {}, set(), {}
    for r in rows:
        uuid = r.get("stationuuid") or ""
        url = (r.get("url_resolved") or "").strip()
        if not uuid or uuid in seen_uuid or not re.match(r"https?://", url, flags=re.I):
            continue
        if r.get("lastcheckok") not in (1, "1", True):
            continue
        seen_uuid.add(uuid)
        key = canon_key(r.get("name"))
        url_key = re.sub(r"^https?://", "", url.lower()).rstrip("/")
        group = seen_url.get(url_key)
        if group is None and len(key) > 1:
            for cand in by_key.get(key, []):
                a = cand["best"]
                if same_variant(a, r, key):
                    group = cand
                    break
        if group is None:
            r = dict(r)
            r["_alts"] = []
            collect_alts(r, r)
            group = {"best": r, "pos": len(groups)}
            groups.append(group)
            if len(key) > 1:
                by_key.setdefault(key, []).append(group)
        else:
            cur = group["best"]
            if variant_score(r) > variant_score(cur):
                merged = dict(r)
                merged["_alts"] = []
                if not (merged.get("favicon") or "").strip() and (cur.get("favicon") or "").strip():
                    merged["favicon"] = cur["favicon"]
                if not (merged.get("homepage") or "").strip() and (cur.get("homepage") or "").strip():
                    merged["homepage"] = cur["homepage"]
                collect_alts(merged, cur)
                collect_alts(merged, r)
                group["best"] = merged
            else:
                if not (cur.get("favicon") or "").strip() and (r.get("favicon") or "").strip():
                    cur["favicon"] = r["favicon"]
                if not (cur.get("homepage") or "").strip() and (r.get("homepage") or "").strip():
                    cur["homepage"] = r["homepage"]
                collect_alts(cur, r)
        if url_key:
            seen_url[url_key] = group
    return [g["best"] for g in groups]


LOGO_CACHE = {}
try:
    with open(os.path.join(os.path.dirname(__file__), "..", "logo-cache.json"),
              encoding="utf-8") as fh:
        LOGO_CACHE = json.load(fh)
except Exception:
    LOGO_CACHE = {}


def usable_logo(url):
    u = (url or "").strip()
    return bool(u) and "ui-avatars.com" not in u and "googleusercontent.com" not in u


def weak_logo(url):
    """Tiny/generic favicons the app rejects (initials shown instead):
    .ico files and favicon-service URLs. A verified logo-cache entry
    (real image >=64px) must win over these."""
    u = (url or "").strip().lower()
    return (not u or u.split("?")[0].endswith(".ico")
            or "google.com/s2/favicons" in u
            or "icons.duckduckgo.com" in u
            or "ui-avatars.com" in u)


def is_rautemusik(s):
    """Andrei 2027-01-01: rautemusik (rm.fm) stations removed.
    Matched by name or by stream/homepage/logo host, mirroring
    rwIsRautemusik in the app."""
    name = (s.get("n") or "").lower()
    if "rautemusik" in name or "rm.fm" in name:
        return True
    urls = [s.get("u"), s.get("a"), s.get("p"), s.get("f")]
    urls += s.get("e") or []
    for u in urls:
        u = (u or "").lower()
        if not u:
            continue
        if "domain=rm.fm" in u or "domain=rautemusik" in u:
            return True
        h = host(u)
        if h == "rm.fm" or h.endswith(".rm.fm") or "rautemusik" in h:
            return True
    return False


_DECADE_BAD_TAGS = {"news", "talk", "sports", "sport", "comedy",
                    "religion", "weather"}


def _ordered_tags(raw):
    """Decade and bad-genre tags first, then the rest, deduped.

    The catalog keeps only the first 6 tags; without this a
    station tagged with many genres could lose its decade tag
    (Time Machine) or its news/talk tag (exclusion) to the
    truncation, and the app would judge it on partial data.
    """
    seen, front, rest = set(), [], []
    for t in (raw or "").split(","):
        t = t.strip().lower()
        if not t or t in seen:
            continue
        seen.add(t)
        if (re.fullmatch(r"(19|20)\d0s", t) or re.fullmatch(r"\d0s", t)
                or t in _DECADE_BAD_TAGS):
            front.append(t)
        else:
            rest.append(t)
    return front + rest


def _time_decade_verdict(name, tags, dec):
    """Strict decade admission, mirroring the app.

    Explicit decade form in the name admits; a bare year only
    with a corroborating decade tag; a name saying other
    decade(s) only is excluded; tag-only requires this decade
    to be the station's only decade tag. Multi-decade names
    lose 40 per extra decade. Returns (admit, score).
    """
    n = (name or "").lower()
    explicit, bare, tag_decs = [], [], []
    for d in range(1950, 2030, 10):
        short = str(d)[2:]
        if (re.search(rf"(?<!\d){d}\s*['’]?\s*s(?![a-z])", n)
                or re.search(rf"(?<!\d){d}er(?![a-z])", n)
                or re.search(rf"(?<!\d){d}-(es|e|te|x)\b", n)
                or re.search(rf"(?<![a-z0-9])['’]?{short}\s*['’]?\s*s(?![a-z])", n)
                or re.search(rf"(?<![a-z0-9])['’]?{short}er(?![a-z])", n)):
            explicit.append(d)
        if re.search(rf"(?<!\d){d}(?!\d)", n):
            bare.append(d)
    for t in tags:
        t = t.strip().lower()
        if re.fullmatch(r"(19|20)\d0s", t):
            tag_decs.append(int(t[:4]))
        elif re.fullmatch(r"\d0s", t):
            v = int(t[:2])
            tag_decs.append(1900 + v if v >= 50 else 2000 + v)
    tag_set = sorted(set(tag_decs))
    if dec in explicit:
        kind = "explicit"
    elif explicit:
        kind = ""
    elif dec in bare and dec in tag_set:
        kind = "bare"
    elif tag_set == [dec] and not bare:
        kind = "tag"
    else:
        kind = ""
    if not kind:
        return False, -9999
    score = (0 if kind == "tag" else 100)
    score -= 40 * max(0, len(explicit) - 1)
    score -= 8 * max(0, len(tag_set) - 1)
    return True, score


def compact(r):
    tags = _ordered_tags(r.get("tags"))[:6]
    out = {
        "i": r["stationuuid"],
        "n": clean_name(r.get("name")),
        "u": (r.get("url_resolved") or "").strip(),
        "c": (r.get("countrycode") or "").strip().upper(),
        "k": r.get("clickcount") or 0,
        "v": r.get("votes") or 0,
    }
    alts = [u for u in (r.get("_alts") or []) if u and u != out["u"]][:6]
    if not alts:
        alt = (r.get("url") or "").strip()
        if alt and alt != out["u"]:
            alts = [alt]
    if alts:
        out["a"] = alts[0]  # older app versions: single alternate
        if len(alts) > 1:
            out["e"] = alts  # v229+: every alternate, failover order
        # one alternate: "a" alone is enough (app unions a+e);
        # dropping the duplicate "e" shrinks the 30-min catalog
        # download/parse on the phone.
    if tags:
        out["t"] = tags
    if r.get("bitrate"):
        out["b"] = r["bitrate"]
    if r.get("hls") in (1, "1", True):
        out["h"] = 1
    if (r.get("codec") or "").strip():
        out["x"] = r["codec"].strip()
    fav = (r.get("favicon") or "").strip()
    cached = (LOGO_CACHE.get(r["stationuuid"]) or "").strip()
    if cached and (not usable_logo(fav) or weak_logo(fav)):
        fav = cached
    if fav:
        out["f"] = fav
    if (r.get("homepage") or "").strip():
        out["p"] = r["homepage"].strip()
    if (r.get("language") or "").strip():
        out["l"] = r["language"].strip()
    if (r.get("country") or "").strip():
        out["y"] = r["country"].strip()
    return out



# --- Duplicate auto-merge (Andrei 2027-01-02, server-side, no Play) ---
# The raw dedupe merges by canonical raw name, but variants whose raw
# names differ yet clean to the same display name ("BBC Radio 1" /
# "BBC Radio One"-style rows, FIP, Chinese/Russian rows that used to
# canon to "") survived as identical cards. This second pass runs on
# the compact catalog every rebuild and merges, automatically:
#   * same cleaned name + same country, when homepage/stream/favicon
#     hosts agree or one side has no homepage (distinct same-name
#     stations with different sites AND streams stay distinct), and
#   * same stream identity (scheme/query/nocache/;stream mount
#     ignored), whatever the name spelling.
# Distinct subchannels (CLUB MUSIC RADIO – ExYU / – CRO HITS /
# – TAMBURA) have different names and streams and stay separate;
# their cleaned names now show the distinguishing part.
def stream_key(url):
    try:
        u = urlparse(str(url or "").strip())
    except ValueError:
        return ""
    h = (u.hostname or "").lower()
    if not h:
        return ""
    port = u.port or 0
    if port in (80, 443):
        port = 0  # http/https twins of one stream are one station
    path = re.sub(r"/+$", "", u.path or "")
    if path.lower() in ("", "/;stream.mp3", "/;stream/1", "/;stream",
                        "/stream", "/;"):
        path = ""
    # Keep meaningful query: proxy/platform streams carry the station
    # identity there (?sid=, ?url=, ?uri=) and must never merge.
    # Only cache-busters are dropped.
    q = [(k, v) for k, v in parse_qs(u.query).items()
         if k.lower() not in ("nocache", "_", "t", "timestamp",
                              "cachebuster", "type")]
    query = "&".join(f"{k}={','.join(sorted(v))}"
                     for k, v in sorted(q))
    return f"{h}:{port}{path.lower()}" + (f"?{query}" if query else "")


def _compact_score(s):
    sc = min(320, s.get("b") or 0)
    if str(s.get("u") or "").lower().startswith("https:"):
        sc += 10
    if s.get("f") and "/img/gen/" not in s["f"]:
        sc += 25
    elif s.get("f"):
        sc += 5
    if s.get("p"):
        sc += 15
    sc += min(30, math.log10(1 + (s.get("k") or 0)) * 8)
    sc += min(20, math.log10(1 + (s.get("v") or 0)) * 6)
    return sc


def _merge_compact(dst, src):
    alts = [u for u in [dst.get("a")] + list(dst.get("e") or []) if u]
    for u in [src.get("u"), src.get("a")] + list(src.get("e") or []):
        u = (u or "").strip()
        if u and u != dst.get("u") and u not in alts and len(alts) < 6:
            alts.append(u)
    if alts:
        dst["a"] = alts[0]
        dst["e"] = alts[:6]
    for field in ("f", "p", "t", "l", "y", "x", "b", "h"):
        if not dst.get(field) and src.get(field):
            dst[field] = src[field]
    # A real logo beats a generated wordmark.
    if ("/img/gen/" in (dst.get("f") or "")
            and src.get("f") and "/img/gen/" not in src["f"]):
        dst["f"] = src["f"]
    dst["k"] = max(dst.get("k") or 0, src.get("k") or 0)
    dst["v"] = max(dst.get("v") or 0, src.get("v") or 0)
    return dst


def _home_root(s):
    """Homepage root domain, or '' for platform/redirect homepages
    (zeno.fm, facebook, google.com/url?...) that say nothing about
    which station this is."""
    p = str(s.get("p") or "")
    h = host(p)
    if h == "google.com":
        target = (parse_qs(urlparse(p).query).get("url") or [""])[0]
        h = host(target)
    if not h or root_host(h) in FAVICON_PLATFORM_ROOTS \
            or root_host(h) in ("facebook.com", "instagram.com",
                                "youtube.com", "google.com"):
        return ""
    return root_host(h)


def merge_duplicates(stations):
    groups, by_name, by_stream = [], {}, {}
    merged = 0
    for s in stations:
        key = canon_key(s.get("n"))
        name_key = (key, (s.get("c") or "").upper()) if len(key) > 1 else None
        skey = stream_key(s.get("u"))
        group = by_stream.get(skey) if skey else None
        if group is not None:
            # A wrong alternate-stream entry must not hijack a
            # different station: same stream but different name and
            # different home sites stays a separate card.
            a = group["best"]
            if (canon_key(a.get("n")) != key and _home_root(a)
                    and _home_root(s)
                    and _home_root(a) != _home_root(s)):
                group = None
        if group is None and name_key:
            for cand in by_name.get(name_key, []):
                a = cand["best"]
                home_a, home_b = _home_root(a), _home_root(s)
                stream_a, stream_b = host(a.get("u")), host(s.get("u"))
                if (not home_a or not home_b or home_a == home_b
                        or (stream_a and stream_a == stream_b
                            and root_host(stream_a)
                            not in FAVICON_PLATFORM_ROOTS)
                        or (a.get("f") and a["f"] == s.get("f")
                            and "/img/gen/" not in a["f"])):
                    group = cand
                    break
        if group is None:
            group = {"best": s}
            groups.append(group)
        if name_key and group not in by_name.get(name_key, []):
            by_name.setdefault(name_key, []).append(group)
        if group["best"] is not s:
            merged += 1
            cur = group["best"]
            if _compact_score(s) > _compact_score(cur):
                group["best"] = _merge_compact(dict(s), cur)
            else:
                group["best"] = _merge_compact(cur, s)
        if skey:
            by_stream[skey] = group
        for alt in [s.get("a")] + list(s.get("e") or []):
            ak = stream_key(alt)
            if ak:
                by_stream.setdefault(ak, group)
    if merged:
        print(f"duplicate stations auto-merged: {merged}")
    return [g["best"] for g in groups]


# --- Generic-logo auto-fix (Andrei 2027-01-02, server-side, no Play) ---
# Some catalog "logos" are not the station's artwork at all: a favicon
# service asked for a public suffix (favicon.im/co.ug) or a streaming
# platform (favicon.im/streamguys1.com, google s2 domain=musicradio.com)
# answers with a grey disc/arrow placeholder, and platform touch icons
# (zeno.fm / laut.fm apple-touch-icon) are the platform's mark. The app
# shows those grey arrows. Every rebuild now detects them automatically
# and swaps in a hosted wordmark (img/gen/<uuid>.svg, same style as the
# existing generated logos), so no station needs a manual fix and no
# Play update is involved. A real logo found later (logo-cache / Radio
# Browser favicon that is not generic) wins again on the next rebuild.
GEN_BASE = "https://cirsteaandrei86-pixel.github.io/RadioWave/img/gen/"
KNOWN_REAL_LOGOS = {
    # 91.9 Prime Radio Kampala: official brand logo (was favicon.im/co.ug)
    "b3527e79-5a7a-4f80-87e5-4db6bb9659e5":
        "https://api.primeradio.co.ug/files/images/brand/prime-logo.png",
    # 630 CHED: official tile (app put it last as an uploads jpg, so a
    # generic homepage favicon won; config override also pins it first)
    "0b4b5555-2525-4c1d-9854-51fa9e6e95a5":
        "https://globalnews.ca/wp-content/uploads/2021/01/"
        "630-CHED-Oilers-Radio-300x300-Tile-CLEAN.jpg",
    # Lele Male: real logo, PNG extracted from img/lele-male.svg by
    # publish_lele_png() (the SVG itself is rejected on the phone).
    "4aac8516-6177-4eb6-afc1-a53ea41a5958":
        "https://cirsteaandrei86-pixel.github.io/RadioWave/img/lele-male.png",
    "5e76d031-7a10-48de-b9ff-0043246c5e9c":
        "https://cirsteaandrei86-pixel.github.io/RadioWave/img/lele-male.png",
}
FAVICON_PLATFORM_ROOTS = {
    "streamguys1.com", "streamguys.com", "radioking.com", "zenolive.com",
    "laut.fm", "zeno.fm", "myradio24.org", "myradio24.com",
    "fastcast4u.com", "shoutcast.com", "icecast.org", "tunein.com",
    "radio.net", "streema.com", "onlineradiobox.com", "mytuner-radio.com",
    "caster.fm", "radiojar.com", "airtime.pro", "live365.com",
    "securenetsystems.net", "infomaniak.ch", "qtfm.cn", "qingting.fm",
    "musicradio.com", "serverroom.us", "my-control-panel.com", "iono.fm",
    "surfernetwork.com", "addrad.io", "leanstream.co", "awr.live",
}
# v263: white logo on transparency, invisible on the app's white
# artwork background (Andrei Samsung screenshot 2027-01-02: Heart
# 70's Time Machine card blank). Catalog logo becomes the hosted
# wordmark and pool pinning must not re-host the white favicon.
# The app also shows white logos on a dark background (v263), but
# older installed versions need the wordmark to see anything.
WHITE_LOGO_UUIDS = {
    "702a65d7-3fec-405d-b224-b6c47b87c407",  # Heart 70's (GB)
}
WHITE_LOGO_URLS = {
    "https://www.heart.co.uk/assets_v4r/heart/img/favicon-196x196.png",
}
PLATFORM_EXACT_LOGOS = {
    "https://laut.fm/assets/images/touch-icons/apple-touch-icon.png",
    "https://zeno.fm/apple-touch-icon.png",
    "https://www.hamropatro.com/images/hamropatro.png",
    "https://you.radio/youradio-logo.png",
}
GENERIC_BAD_PAT = re.compile(
    r"(placeholder|no[-_ ]?image|noimage|no[-_ ]?logo|nologo|"
    r"generic[-_ ]?(logo|image|icon|station|radio|arrow)|"
    r"grey[-_ ]?arrow|gray[-_ ]?arrow|missing[-_ ]?(logo|image)|"
    r"og-default|default[-_ ](logo|image|icon|avatar|station|radio)\.|"
    r"track-placeholders?/|/placeholders?/)",
    re.I)


def root_host(h):
    parts = [x for x in str(h or "").split(".") if x]
    if len(parts) <= 2:
        return h
    if parts[-2] in ("co", "com", "org", "net", "ac", "gov", "edu",
                     "or", "ne", "go") and len(parts[-1]) == 2:
        return ".".join(parts[-3:])
    return ".".join(parts[-2:])


def embedded_favicon_domain(url):
    """Domain a favicon-service URL actually asks about, else ''."""
    try:
        u = urlparse(url or "")
    except ValueError:
        return ""
    h = (u.hostname or "").lower()
    q = parse_qs(u.query)
    if h.endswith("favicon.im"):
        return u.path.strip("/")
    if h.endswith("google.com") and u.path.startswith("/s2/favicons"):
        return (q.get("domain") or [""])[0]
    if h.endswith("gstatic.com") and "favicon" in u.path:
        return host(unquote((q.get("url") or [""])[0]))
    if h.endswith("duckduckgo.com") and u.path.startswith("/ip3/"):
        return u.path.rsplit("/", 1)[-1].removesuffix(".ico")
    return ""


def generic_logo_reason(station, shared):
    """Why this compact station's logo is generic, or None."""
    fav = (station.get("f") or "").strip()
    if not fav or "/img/gen/" in fav:
        return None
    if station.get("i") in KNOWN_REAL_LOGOS:
        return "known-real"
    if station.get("i") in WHITE_LOGO_UUIDS or fav in WHITE_LOGO_URLS:
        return "white-on-transparent"
    if host(fav).endswith("favicon.im"):
        # favicon.im answers a grey disc/arrow SVG for domains with
        # no icon of their own (play.easy.radio, co.ug, ...); the
        # WebView renders that SVG large and native analysis calls
        # it "unknown", so the arrow stays on the card. Never keep
        # a favicon-service logo: wordmark (or known real) instead.
        return "favicon-service-arrow"
    embedded = embedded_favicon_domain(fav)
    if embedded:
        parts = embedded.split(".")
        if len(parts) == 2 and parts[0] in (
                "co", "com", "org", "net", "gov", "ac", "or", "ne",
                "go", "edu"):
            return "favicon-public-suffix"
        if root_host(embedded) in FAVICON_PLATFORM_ROOTS:
            return "favicon-platform"
        home_root = root_host(host(station.get("p")))
        if home_root and root_host(embedded) != home_root:
            return "favicon-domain-mismatch"
    if GENERIC_BAD_PAT.search(fav):
        return "placeholder-pattern"
    if host(fav) == "static.xx.fbcdn.net":
        return "facebook-sprite"
    if fav in PLATFORM_EXACT_LOGOS:
        return "platform-touch-icon"
    group = shared.get(fav) or []
    if len(group) >= 8:
        roots = {root_host(host(x.get("p"))) for x in group if x.get("p")}
        roots.discard("")
        if len(roots) >= 5 and root_host(host(fav)) not in roots:
            return "shared-unrelated-logo"
    return None


WORDMARK_PALETTES = [
    ("#164e63", "#22d3ee"), ("#0f766e", "#14b8a6"), ("#14532d", "#4ade80"),
    ("#881337", "#fb7185"), ("#713f12", "#facc15"), ("#1e3a8a", "#60a5fa"),
    ("#581c87", "#c084fc"), ("#7c2d12", "#fb923c"), ("#134e4a", "#2dd4bf"),
    ("#500724", "#f472b6"),
]


# Wordmarks are PNG, never SVG (Andrei 2027-01-02: ".977" initials
# still on Samsung). The app validates logos natively with
# BitmapFactory, which cannot decode SVG and reports it "blank", so
# every generated SVG wordmark was rejected on the phone and the
# coloured initials stayed. A PNG decodes, validates and shows.
# Pure-stdlib rasteriser (no Pillow in Actions): solid palette
# background, radio arcs, station name in a 5x7 bitmap font.
_FONT_5X7 = {
    "A": ("01110", "10001", "10001", "11111", "10001", "10001", "10001"),
    "B": ("11110", "10001", "10001", "11110", "10001", "10001", "11110"),
    "C": ("01110", "10001", "10000", "10000", "10000", "10001", "01110"),
    "D": ("11100", "10010", "10001", "10001", "10001", "10010", "11100"),
    "E": ("11111", "10000", "10000", "11110", "10000", "10000", "11111"),
    "F": ("11111", "10000", "10000", "11110", "10000", "10000", "10000"),
    "G": ("01110", "10001", "10000", "10111", "10001", "10001", "01111"),
    "H": ("10001", "10001", "10001", "11111", "10001", "10001", "10001"),
    "I": ("01110", "00100", "00100", "00100", "00100", "00100", "01110"),
    "J": ("00111", "00010", "00010", "00010", "00010", "10010", "01100"),
    "K": ("10001", "10010", "10100", "11000", "10100", "10010", "10001"),
    "L": ("10000", "10000", "10000", "10000", "10000", "10000", "11111"),
    "M": ("10001", "11011", "10101", "10101", "10001", "10001", "10001"),
    "N": ("10001", "11001", "10101", "10011", "10001", "10001", "10001"),
    "O": ("01110", "10001", "10001", "10001", "10001", "10001", "01110"),
    "P": ("11110", "10001", "10001", "11110", "10000", "10000", "10000"),
    "Q": ("01110", "10001", "10001", "10001", "10101", "10010", "01101"),
    "R": ("11110", "10001", "10001", "11110", "10100", "10010", "10001"),
    "S": ("01111", "10000", "10000", "01110", "00001", "00001", "11110"),
    "T": ("11111", "00100", "00100", "00100", "00100", "00100", "00100"),
    "U": ("10001", "10001", "10001", "10001", "10001", "10001", "01110"),
    "V": ("10001", "10001", "10001", "10001", "10001", "01010", "00100"),
    "W": ("10001", "10001", "10001", "10101", "10101", "10101", "01010"),
    "X": ("10001", "01010", "00100", "00100", "00100", "01010", "10001"),
    "Y": ("10001", "01010", "00100", "00100", "00100", "00100", "00100"),
    "Z": ("11111", "00001", "00010", "00100", "01000", "10000", "11111"),
    "0": ("01110", "10001", "10011", "10101", "11001", "10001", "01110"),
    "1": ("00100", "01100", "00100", "00100", "00100", "00100", "01110"),
    "2": ("01110", "10001", "00001", "00110", "01000", "10000", "11111"),
    "3": ("01110", "10001", "00001", "00110", "00001", "10001", "01110"),
    "4": ("00010", "00110", "01010", "10010", "11111", "00010", "00010"),
    "5": ("11111", "10000", "11110", "00001", "00001", "10001", "01110"),
    "6": ("00110", "01000", "10000", "11110", "10001", "10001", "01110"),
    "7": ("11111", "00001", "00010", "00100", "01000", "01000", "01000"),
    "8": ("01110", "10001", "10001", "01110", "10001", "10001", "01110"),
    "9": ("01110", "10001", "10001", "01111", "00001", "00010", "01100"),
    " ": ("00000",) * 7,
    "-": ("00000", "00000", "00000", "01110", "00000", "00000", "00000"),
    "&": ("01100", "10010", "10100", "01000", "10101", "10010", "01101"),
    ".": ("00000", "00000", "00000", "00000", "00000", "01100", "01100"),
    "'": ("00100", "00100", "01000", "00000", "00000", "00000", "00000"),
    "+": ("00000", "00100", "00100", "01110", "00100", "00100", "00000"),
    "/": ("00001", "00010", "00010", "00100", "01000", "01000", "10000"),
}


def _hex_rgb(h):
    return tuple(int(h[i:i + 2], 16) for i in (1, 3, 5))


def _png_bytes(width, height, rows):
    def chunk(tag, data):
        body = tag + data
        return (struct.pack(">I", len(data)) + body
                + struct.pack(">I", zlib.crc32(body) & 0xFFFFFFFF))
    raw = b"".join(b"\x00" + row for row in rows)
    return (b"\x89PNG\r\n\x1a\n"
            + chunk(b"IHDR", struct.pack(">IIBBBBB", width, height,
                                         8, 2, 0, 0, 0))
            + chunk(b"IDAT", zlib.compress(raw, 9))
            + chunk(b"IEND", b""))


_WORDMARK_TEMPLATES = {}


def _wordmark_template(dark, light):
    key = (dark, light)
    if key in _WORDMARK_TEMPLATES:
        return _WORDMARK_TEMPLATES[key]
    bg, accent = _hex_rgb(dark), _hex_rgb(light)
    size = 256
    rows = [bytearray(bytes(bg) * size) for _ in range(size)]
    cx, cy = size // 2, 62
    for y in range(cy + 14):
        for x in range(size):
            d = math.hypot(x - cx, y - cy)
            if d <= 13 or (30 <= d <= 37 and y <= cy) \
                    or (52 <= d <= 58 and y <= cy):
                rows[y][x * 3:x * 3 + 3] = bytes(accent)
    _WORDMARK_TEMPLATES[key] = rows
    return rows


def wordmark_png(name, uuid):
    digest = hashlib.md5(str(uuid).encode()).digest()
    dark, light = WORDMARK_PALETTES[digest[0] % len(WORDMARK_PALETTES)]
    text = norm_txt(str(name or "Radio")).upper()
    text = "".join(c if c in _FONT_5X7 else " " for c in text)
    words = [w for w in text.split() if w] or ["RADIO"]
    lines, cur = [], ""
    for w in words:
        if cur and len(cur) + 1 + len(w) > 12 and len(lines) < 2:
            lines.append(cur)
            cur = w[:12]
        else:
            cur = (cur + " " + w).strip()[:12]
    if cur:
        lines.append(cur)
    lines = lines[:3]
    size = 256
    rows = [bytearray(r) for r in _wordmark_template(dark, light)]
    fg = bytes((255, 255, 255))
    longest = max(len(x) for x in lines)
    scale = max(2, min(6, (size - 32) // (longest * 6)))
    line_h = 7 * scale + 14
    y0 = 128 + (3 - len(lines)) * line_h // 2
    for li, line in enumerate(lines):
        w = len(line) * 6 * scale - scale
        x0 = (size - w) // 2
        for ci, ch in enumerate(line):
            glyph = _FONT_5X7.get(ch, _FONT_5X7[" "])
            for gy, row in enumerate(glyph):
                for gx, bit in enumerate(row):
                    if bit != "1":
                        continue
                    xx = x0 + (ci * 6 + gx) * scale
                    yy = y0 + li * line_h + gy * scale
                    seg = fg * scale
                    for dy in range(scale):
                        if 0 <= yy + dy < size and 0 <= xx < size:
                            rows[yy + dy][xx * 3:(xx + scale) * 3] = seg
    return _png_bytes(size, size, [bytes(r) for r in rows])


def _write_if_changed(path, data):
    try:
        with open(path, "rb") as fh:
            if fh.read() == data:
                return
    except OSError:
        pass
    with open(path, "wb") as fh:
        fh.write(data)


def fix_generic_logos(stations):
    """Swap every generic/SVG logo for a hosted PNG wordmark.

    SVG and ICO logos are included: the app's native logo check
    cannot decode them and rejects them as blank, which is exactly
    the initials Andrei kept seeing (.977, Quran, beautiful
    recitation). A non-generated SVG/ICO with a homepage becomes
    that site's favicon-service PNG instead, so the app can still
    discover the station's real icon from its homepage.
    """
    shared = {}
    for s in stations:
        shared.setdefault(s.get("f") or "", []).append(s)
    gen_dir = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                           "..", "img", "gen")
    fixed = {}
    for s in stations:
        fav = (s.get("f") or "").strip()
        fav_path = fav.split("?")[0].lower()
        reason = generic_logo_reason(s, shared)
        if not reason and "/img/gen/" in fav and fav_path.endswith(".svg"):
            reason = "gen-svg-to-png"
        if not reason and fav_path.endswith((".svg", ".ico")):
            reason = "svg-ico-logo"
        if not reason:
            continue
        fixed[reason] = fixed.get(reason, 0) + 1
        real = KNOWN_REAL_LOGOS.get(s.get("i"))
        if real:
            s["f"] = real
            continue
        # svg-ico-logo: hosted wordmark below. The old google-s2
        # substitute could itself be the service default icon.
        os.makedirs(gen_dir, exist_ok=True)
        _write_if_changed(os.path.join(gen_dir, s["i"] + ".png"),
                          wordmark_png(s.get("n"), s["i"]))
        s["f"] = GEN_BASE + s["i"] + ".png"
    if fixed:
        print(f"generic logos auto-fixed: {sum(fixed.values())} {fixed}")
    return stations


# --- Shared-hosting homepage generic-arrow auto-fix (Gachi, 2027-01-02) ---
# The app demotes uploaded/photo-risk logos (images.zeno.fm, uploads
# jpg/webp, off-site jpg/webp) behind homepage site-icon candidates.
# When the homepage is a shared-hosting subdomain (neocities.org,
# blogspot, wordpress.com, wixsite, sites.google.com...) those
# candidates are the platform's generic favicon (grey arrow/globe
# from the favicon service), which loads fine and stops the chain
# before the station's real logo. Dropping such a homepage from the
# catalog leaves the real logo as the only candidate. A real
# station homepage is kept: its own icon winning over a photo-risk
# upload is intentional (selfie protection).
SHARED_HOME_ROOTS = {
    "neocities.org", "blogspot.com", "wordpress.com", "wixsite.com",
    "github.io", "gitlab.io", "netlify.app", "vercel.app",
    "weebly.com", "jimdosite.com", "yolasite.com", "strikingly.com",
    "tumblr.com", "medium.com", "substack.com", "systeme.io",
    "pages.dev", "web.app", "firebaseapp.com", "glitch.me",
    "replit.app", "surge.sh", "bitbucket.io", "sourceforge.io",
    "notion.site", "carrd.co", "linktr.ee", "beacons.ai",
    "taplink.cc", "solo.to", "bio.link", "webnode.com",
    "webnode.page", "ucoz.com", "ucoz.net", "ucoz.ru", "narod.ru",
    "tripod.com", "angelfire.com", "geocities.ws", "readthedocs.io",
}
SHARED_HOME_HOSTS = {"sites.google.com", "groups.google.com"}
_PHOTO_UPLOAD_PAT = re.compile(
    r"(images\.zeno\.fm|proxy\.zeno\.fm|zeno\.fm/_ipx|"
    r"/content/stations/|scontent[\w.-]*\.fbcdn\.net|"
    r"cdninstagram\.com|fbcdn\.net|/profile_images/|"
    r"/(avatar|avatars|cover|photo|photos|selfie)[/_.-])", re.I)


def logo_demoted_in_app(station):
    """Mirror imgPhotoUpload/imgPhotoRisk in the app."""
    fav = (station.get("f") or "").strip()
    if not fav:
        return False
    if _PHOTO_UPLOAD_PAT.search(fav):
        return True
    if (re.search(r"/(wp-content/)?uploads/", fav, re.I)
            and re.search(r"\.(jpe?g|webp)(\?|$)", fav, re.I)
            and not re.search(r"logo|icon|favicon", fav, re.I)):
        return True
    if (re.search(r"\.(jpe?g|webp)(\?|$)", fav, re.I)
            and not re.search(
                r"logo|icon|favicon|apple-touch|android-chrome",
                fav, re.I)
            and host(fav) != host(station.get("p"))):
        return True
    return False


def fix_shared_homepage_logos(stations):
    fixed = 0
    for s in stations:
        home = host(s.get("p"))
        if not home or not logo_demoted_in_app(s):
            continue
        root = root_host(home)
        if (home in SHARED_HOME_HOSTS or root in SHARED_HOME_ROOTS
                or re.fullmatch(r"blogspot\.[a-z.]+", root or "")):
            del s["p"]
            fixed += 1
    if fixed:
        print(f"shared-hosting homepages dropped so the real logo "
              f"shows instead of the generic arrow: {fixed}")
    return stations


def fix_demoted_logos(stations):
    """Real catalog logos the app demotes behind homepage icons.

    imgPhotoRisk/imgPhotoUpload demote off-site/uploads jpg/webp
    logos (Greatest Hits Radio bauerradio jpg) behind homepage
    site-icon candidates; when those are missing/generic, the
    generic arrow/globe loads first and stops the chain before
    the real logo. A URL fragment is never sent to the server
    (a ?query broke some WordPress hosts in testing) but makes
    the app treat the verified catalog artwork as a logo, so it
    is tried first. Photo-upload hosts (zeno/fbcdn/avatar paths,
    the selfie risk the demotion exists for) stay demoted.
    """
    fixed = 0
    for s in stations:
        fav = (s.get("f") or "").strip()
        if not fav or "#" in fav or _PHOTO_UPLOAD_PAT.search(fav):
            continue
        if logo_demoted_in_app(s):
            s["f"] = fav + "#rw-logo"
            fixed += 1
    if fixed:
        print(f"demoted real logos un-demoted via fragment: {fixed}")
    return stations


# --- Automatic broken-stream filtering (Andrei 2027-01-02) ---
# Radio Browser hidebroken/lastcheckok is not enough: a stream can
# answer their checker yet never play in the app. 1170 SEN Sydney:
# the HLS master playlist 302-redirects to another CloudFront host
# and the redirect response has no CORS header, so hls.js (XHR from
# the app origin) rejects it and the player sits on "Connecting...".
# Every rebuild now probes streams server-side, automatically:
#   * every HLS station, every run: playlist -> variant -> segment,
#     CORS required on each hop (hls.js needs it); a redirect hop
#     without CORS is rewritten to the final clean URL when that
#     works; no-CORS / ENDLIST / empty = app-broken;
#   * direct streams in rotation (oldest-checked first, popular
#     first among never-checked), reading only a few KB and
#     validating status + audio content/magic;
#   * a working alternate is promoted over a broken primary;
#   * a station is dropped only after repeated confirmed failures
#     across separate runs (hard: 404/410/DNS/refused/TLS/HTML/
#     empty; soft geo/bot/timeout/5xx needs many more, spanning
#     days), and it returns automatically when it answers again.
# Health state persists in stream-health.json, committed by the
# same self-publish step, so no manual work and no Play update.
STREAM_HEALTH_FILE = os.path.join(
    os.path.dirname(os.path.abspath(__file__)), "..",
    "stream-health.json")
_PROBE_UA = ("Mozilla/5.0 (Linux; Android 14; SM-A576B) "
             "AppleWebKit/537.36 (KHTML, like Gecko) "
             "Chrome/120.0 Mobile Safari/537.36 RadioWave/1.0")
_TOKEN_QUERY = {"token", "auth", "expires", "expire", "sig",
                "signature", "key", "session", "skey", "hash",
                "policy", "awsaccesskeyid", "x-amz-signature"}


class _NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


_PROBE_OPENER = urllib.request.build_opener(_NoRedirect)


def _cors_ok(headers):
    value = (headers.get("Access-Control-Allow-Origin") or "").strip()
    return value in ("*", "null")


def _probe_fetch(url, max_bytes, deadline, range_bytes=False):
    """One GET following redirects manually, recording CORS per hop.

    Returns dict(status, final_url, headers, body, no_cors_hop,
    error) where error is None or (kind, detail), kind hard/soft.
    """
    current = url
    no_cors_hop = False
    for _hop in range(6):
        remaining = deadline - time.time()
        if remaining <= 0.5:
            return {"error": ("soft", "probe-deadline")}
        headers = {"User-Agent": _PROBE_UA, "Origin": "null",
                   "Accept": "*/*", "Icy-MetaData": "0"}
        if range_bytes:
            headers["Range"] = f"bytes=0-{max_bytes - 1}"
        req = urllib.request.Request(current, headers=headers)
        try:
            resp = _PROBE_OPENER.open(req, timeout=min(8, remaining))
            status, hdrs = resp.status, resp.headers
            body = resp.read(max_bytes + 1)
            resp.close()
            return {"status": status, "final_url": current,
                    "headers": hdrs, "body": body,
                    "no_cors_hop": no_cors_hop}
        except urllib.error.HTTPError as err:
            hdrs = err.headers
            if err.code in (301, 302, 303, 307, 308):
                location = hdrs.get("Location") or ""
                try:
                    err.close()
                except Exception:
                    pass
                if not location:
                    return {"error": ("hard", f"http-{err.code}-no-location")}
                if not _cors_ok(hdrs):
                    no_cors_hop = True
                current = urljoin(current, location)
                if not re.match(r"https?://", current, re.I):
                    return {"error": ("hard", "redirect-non-http")}
                continue
            try:
                body = err.read(2048)
                err.close()
            except Exception:
                body = b""
            kind = "hard" if err.code in (404, 410) else "soft"
            return {"status": err.code, "final_url": current,
                    "headers": hdrs, "body": body,
                    "no_cors_hop": no_cors_hop,
                    "error": (kind, f"http-{err.code}")}
        except (socket.gaierror,) as err:
            return {"error": ("hard", f"dns:{err}")}
        except (ConnectionRefusedError,) as err:
            return {"error": ("hard", f"refused:{err}")}
        except (ssl.SSLError,) as err:
            return {"error": ("hard", f"tls:{err}")}
        except Exception as err:  # timeout, reset, proxy, ...
            return {"error": ("soft", f"{type(err).__name__}:{err}")}
    return {"error": ("hard", "too-many-redirects")}


def _clean_rewrite_url(url):
    """Final URL safe to store: no token/session query that expires."""
    try:
        q = parse_qs(urlparse(url).query)
    except ValueError:
        return False
    return not any(k.lower() in _TOKEN_QUERY for k in q)


_AUDIO_MAGIC = (b"ID3", b"fLaC", b"OggS", b"RIFF", b"\xff\xfb",
                b"\xff\xf3", b"\xff\xf2", b"\xff\xf1", b"\xff\xf9")


def _looks_like_audio(body, content_type):
    ct = (content_type or "").lower()
    if ct.startswith(("audio/", "video/")) or "ogg" in ct:
        return len(body) >= 256
    if ct.startswith(("text/html", "application/json",
                      "application/xml", "text/xml")):
        return False
    if body[:15].lower().startswith((b"<!doctype html", b"<html")):
        return False
    return len(body) >= 256 and body.startswith(_AUDIO_MAGIC)


def _probe_hls(url, deadline, depth=0):
    """HLS as hls.js in the app meets it: CORS on playlist, variant
    and segment; live segments present; no ENDLIST."""
    got = _probe_fetch(url, 65536, deadline)
    if got.get("error"):
        return got["error"][0], got["error"][1], None
    if not _cors_ok(got["headers"]) and not got.get("no_cors_hop"):
        return "hard", "hls-no-cors", None
    text = got["body"].decode("utf-8", "ignore")
    if "#EXTM3U" not in text:
        return "hard", "hls-not-playlist", None
    lines = [x.strip() for x in text.splitlines() if x.strip()]
    rewrite = None
    if got.get("no_cors_hop") and got["final_url"] != url \
            and _clean_rewrite_url(got["final_url"]):
        rewrite = got["final_url"]
    if "#EXT-X-STREAM-INF" in text:
        variants = [x for x in lines if not x.startswith("#")]
        if not variants:
            return "hard", "hls-no-variant", None
        kind, detail, _rw = _probe_hls(
            urljoin(got["final_url"], variants[0]), deadline, depth + 1) \
            if depth < 2 else ("hard", "hls-too-deep", None)
        return kind, detail, rewrite if kind == "ok" else None
    if "#EXT-X-ENDLIST" in text:
        return "hard", "hls-endlist", None
    segments = [x for x in lines if not x.startswith("#")]
    if not segments:
        return "hard", "hls-no-segments", None
    for seg in reversed(segments[-2:]):
        seg_url = urljoin(got["final_url"], seg)
        got_seg = _probe_fetch(seg_url, 4096, deadline,
                               range_bytes=True)
        if got_seg.get("error"):
            continue
        if not _cors_ok(got_seg["headers"]):
            return "hard", "hls-segment-no-cors", None
        if len(got_seg["body"]) >= 256:
            return "ok", "hls-ok", rewrite
    return "soft", "hls-segment-unreachable", None


def _probe_stream(url, deadline):
    """Returns (kind, detail, rewrite_url): kind ok/hard/soft."""
    url = (url or "").strip()
    if not re.match(r"https?://", url, re.I):
        return "hard", "non-http-url", None
    if re.search(r"\.m3u8(\?|#|$)", url, re.I):
        return _probe_hls(url, deadline)
    got = _probe_fetch(url, 8192, deadline)
    if got.get("error"):
        return got["error"][0], got["error"][1], None
    ct = got["headers"].get_content_type() \
        if hasattr(got["headers"], "get_content_type") else ""
    body = got["body"]
    if "mpegurl" in ct or body[:7] == b"#EXTM3U":
        return _probe_hls(got["final_url"], deadline)
    if re.search(r"\.(pls|m3u)(\?|#|$)", url, re.I) \
            or ct in ("audio/x-scpls", "audio/mpegurl",
                      "application/pls+xml"):
        text = body.decode("utf-8", "ignore")
        entries = re.findall(r"(?im)^File\d+=(https?://\S+)", text) \
            or [x.strip() for x in text.splitlines()
                if x.strip().startswith(("http://", "https://"))]
        if not entries:
            return "hard", "playlist-empty", None
        kind, detail, _rw = _probe_stream(entries[0], deadline)
        rewrite = entries[0] if kind == "ok" \
            and _clean_rewrite_url(entries[0]) else None
        return kind, f"playlist:{detail}", rewrite
    if _looks_like_audio(body, ct):
        return "ok", "audio-ok", None
    # Shoutcast root "/" answers an HTML status page; the app
    # derives /; and /;stream.nsv mounts (v210). Probe those too
    # and rewrite to the working mount instead of dropping a
    # station that plays fine on the phone.
    try:
        parsed = urlparse(got["final_url"])
        origin = f"{parsed.scheme}://{parsed.netloc}"
        mounts = []
        if parsed.path in ("", "/"):
            mounts = ["/;", "/;stream.nsv", "/stream", "/live"]
        elif re.search(r"\.(pls|m3u)$", parsed.path, re.I):
            mounts = ["/;", "/;stream.nsv", "/stream", "/live"]
        for mount in mounts:
            m_kind, _m_detail, _m_rw = _probe_stream(
                origin + mount, deadline)
            if m_kind == "ok":
                return "ok", "derived-mount-ok", origin + mount
    except ValueError:
        pass
    if len(body) < 256:
        return "hard", "empty-body", None
    return "hard", f"not-audio:{ct or 'unknown'}", None


def _is_hls_station(s):
    return bool(s.get("h")) or bool(
        re.search(r"\.m3u8(\?|#|$)", s.get("u") or "", re.I))


def _load_stream_health():
    try:
        with open(STREAM_HEALTH_FILE, encoding="utf-8") as fh:
            data = json.load(fh)
        if isinstance(data, dict) and isinstance(
                data.get("stations"), dict):
            return data["stations"]
    except Exception:
        pass
    return {}


def _save_stream_health(health):
    payload = {"version": 1, "stations": health}
    text = json.dumps(payload, separators=(",", ":"), sort_keys=True)
    try:
        with open(STREAM_HEALTH_FILE, encoding="utf-8") as fh:
            if fh.read() == text:
                return
    except OSError:
        pass
    with open(STREAM_HEALTH_FILE, "w", encoding="utf-8") as fh:
        fh.write(text)


def filter_broken_streams(stations):
    """Probe, promote working alternates, drop confirmed-dead.

    Health entry per station uuid:
    [url_hash, last_probe, last_ok, hard_fails, soft_fails,
     first_fail, reason]
    """
    try:
        limit = int(os.environ.get("RW_STREAM_PROBE_LIMIT", "4000"))
        budget = float(os.environ.get("RW_STREAM_PROBE_SECONDS", "480"))
    except ValueError:
        limit, budget = 4000, 480.0
    if limit <= 0:
        print("stream probing disabled by RW_STREAM_PROBE_LIMIT=0")
        return stations
    health = _load_stream_health()
    now = int(time.time())
    by_id = {s["i"]: s for s in stations}
    # Prune health for stations no longer in the catalog.
    health = {k: v for k, v in health.items() if k in by_id}

    def entry(s):
        url_hash = hashlib.md5(
            (s.get("u") or "").encode()).hexdigest()[:12]
        e = health.get(s["i"])
        if not isinstance(e, list) or len(e) < 7 or e[0] != url_hash:
            e = [url_hash, 0, 0, 0, 0, 0, ""]
            health[s["i"]] = e
        return e

    for s in stations:
        entry(s)
    # Selection: every HLS station (app-compatibility, SEN class),
    # previously-failing stations (confirm or heal), then the
    # oldest-checked direct streams, popular first when never
    # checked, so the whole catalog rotates through automatically.
    hls = [s for s in stations if _is_hls_station(s)]
    hls_ids = {s["i"] for s in hls}
    failing = [s for s in stations
               if s["i"] not in hls_ids
               and (health[s["i"]][3] or health[s["i"]][4])]
    failing_ids = {s["i"] for s in failing}
    rest = [s for s in stations
            if s["i"] not in hls_ids and s["i"] not in failing_ids]
    rest.sort(key=lambda s: (health[s["i"]][1],
                             -(s.get("k") or 0)))
    failing.sort(key=lambda s: health[s["i"]][1])
    selected = (hls + failing + rest)[:limit]
    print(f"stream probing {len(selected)} of {len(stations)} "
          f"({len(hls)} HLS, {len(failing)} recheck, "
          f"budget {budget:.0f}s)")

    def probe_one(s):
        deadline = time.time() + 25
        kind, detail, rewrite = _probe_stream(s.get("u"), deadline)
        promoted = None
        if kind != "ok":
            for alt in (s.get("e") or [])[:3]:
                if alt == s.get("u"):
                    continue
                a_kind, _a_detail, a_rewrite = _probe_stream(
                    alt, time.time() + 25)
                if a_kind == "ok":
                    promoted = a_rewrite or alt
                    kind, detail = "ok", f"alternate-promoted:{detail}"
                    break
        return s["i"], kind, detail, rewrite, promoted

    results = {}
    started = time.time()
    with concurrent.futures.ThreadPoolExecutor(max_workers=96) as pool:
        futures = {pool.submit(probe_one, s): s for s in selected}
        try:
            for fut in concurrent.futures.as_completed(
                    futures, timeout=budget):
                try:
                    sid, kind, detail, rewrite, promoted = fut.result()
                    results[sid] = (kind, detail, rewrite, promoted)
                except Exception as exc:
                    s = futures[fut]
                    results[s["i"]] = ("soft", f"probe-error:{exc}",
                                       None, None)
        except concurrent.futures.TimeoutError:
            print(f"stream probe budget reached: "
                  f"{len(results)}/{len(selected)} done, "
                  f"rest rotate to the next run")
            for fut in futures:
                fut.cancel()

    counts = {"ok": 0, "hard": 0, "soft": 0}
    rewritten = promoted_count = 0
    for sid, (kind, detail, rewrite, promoted) in results.items():
        s = by_id[sid]
        e = health[sid]
        e[1] = now
        counts[kind] = counts.get(kind, 0) + 1
        if kind == "ok":
            e[2] = now
            e[3] = e[4] = e[5] = 0
            e[6] = detail
            if promoted:
                alts = [u for u in [s.get("u")] + list(s.get("e") or [])
                        if u and u != promoted]
                s["u"] = promoted
                if alts:
                    s["a"] = alts[0]
                    s["e"] = alts[:6]
                if re.search(r"\.m3u8(\?|#|$)", promoted, re.I):
                    s["h"] = 1
                promoted_count += 1
                e[0] = hashlib.md5(promoted.encode()).hexdigest()[:12]
            elif rewrite and rewrite != s.get("u"):
                s["u"] = rewrite
                rewritten += 1
                e[0] = hashlib.md5(rewrite.encode()).hexdigest()[:12]
        else:
            if not e[5]:
                e[5] = now
            if kind == "hard":
                e[3] += 1
            else:
                e[4] += 1
            e[6] = detail
    print(f"stream probe results {counts} in "
          f"{time.time() - started:.0f}s; HLS/playlist URLs "
          f"rewritten {rewritten}, alternates promoted "
          f"{promoted_count}")

    kept, dropped = [], []
    for s in stations:
        e = health[s["i"]]
        hard_dead = e[3] >= 3 and e[5] and now - e[5] >= 3600
        soft_dead = e[4] >= 8 and e[5] and now - e[5] >= 48 * 3600
        if hard_dead or soft_dead:
            dropped.append((s["n"], e[6], e[3], e[4]))
            del health[s["i"]]
        else:
            kept.append(s)
    if dropped:
        print(f"broken streams auto-dropped: {len(dropped)} "
              f"{dropped[:10]}")
    _save_stream_health(health)
    return kept


# --- Compare must show 3 stations, with logos (Andrei 2027-01-02) ---
# Compare picks 3 stations from 3 countries, then the app's
# hide-without-logo filter can silently drop one whose raw Radio
# Browser favicon is missing/generic, leaving 2 cards and no
# backfill. Pinning the catalog artwork fixed the count, but the
# cards still showed initials (FM4, Hitradio O3, City Jazz...):
# a pin pointing at the station's own external logo is slow to
# clear the initials placeholder, because most logo hosts send
# no CORS header, so the app cannot blank-check the image in
# JS and must re-download it natively for a verdict (capped
# concurrency), and some pinned logos are dead (Fun Radio Chill
# proxy 400), plain http (RMF FM) or huge (2500px / 147KB).
# So every Compare pick/runner-up is now pinned to artwork
# hosted on our own Pages site (CORS *, CDN, small): a validated
# copy of the real logo when it downloads as a sane image, else
# the hosted wordmark. Hosted artwork validates in JS the moment
# it loads, so initials clear at once. Maintained automatically
# here on every rebuild; stale pins/files are pruned and manual
# overrides (different from the catalog artwork) are never
# touched. The config version is deliberately NOT bumped: a
# bump purges every logo cache and forces a full catalog
# download on the phone, which is what froze the app and
# brought the initials back in the first place.
COMPARE_GENRES = ("pop", "rock", "jazz", "news", "dance")
POOL_STATE_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                               "pool-logo-state.json")
POOL_ART_STATE_FILE = os.path.join(
    os.path.dirname(os.path.abspath(__file__)), "pool-art-state.json")
POOL_BASE = "https://cirsteaandrei86-pixel.github.io/RadioWave/img/pool/"
HOSTED_BASE = "https://cirsteaandrei86-pixel.github.io/RadioWave/"


def _pool_artwork(row, by_uuid, gen_dir):
    """Artwork to pin for a pool station: catalog logo if we have
    the station, else its raw favicon when that is a real logo,
    else a hosted wordmark PNG (generated here, published with
    the catalog)."""
    uuid = row.get("stationuuid") or ""
    cat = by_uuid.get(uuid)
    if cat and cat.get("f"):
        return cat["f"]
    fav = (row.get("favicon") or "").strip()
    probe = {"i": uuid, "n": row.get("name"), "f": fav,
             "p": row.get("homepage")}
    if (fav and not generic_logo_reason(probe, {})
            and not fav.split("?")[0].lower().endswith((".svg", ".ico"))
            and not logo_demoted_in_app(probe)):
        return fav
    os.makedirs(gen_dir, exist_ok=True)
    _write_if_changed(os.path.join(gen_dir, uuid + ".png"),
                      wordmark_png(clean_name(row.get("name")), uuid))
    return GEN_BASE + uuid + ".png"


def _logo_at_risk(row, by_uuid):
    """Raw RB favicon may show initials/arrow or be dropped by
    hide-without-logo, or differ from the catalog artwork a stale
    phone cache (Time 6h / Compare pool) still holds."""
    uuid = row.get("stationuuid") or ""
    fav = (row.get("favicon") or "").strip()
    cat = by_uuid.get(uuid)
    if not fav or cat is None:
        return True
    if cat.get("f") and cat["f"] != fav:
        return True
    probe = {"i": uuid, "n": row.get("name"), "f": fav,
             "p": row.get("homepage")}
    if generic_logo_reason(probe, {}):
        return True
    if fav.split("?")[0].lower().endswith((".svg", ".ico")):
        return True
    if logo_demoted_in_app(probe):
        return True
    # Platform-uploaded artwork (uber/zeno/laut/...): the app can
    # demote it behind homepage/stream-host candidates, whose
    # generic icon then wins (Easy 70s grey arrow).
    if root_host(host(fav)) in FAVICON_PLATFORM_ROOTS | {
            "uber.radio", "exclusive.radio", "you.radio"}:
        return True
    return False


def _image_kind_dims(data):
    """(extension, width, height) from magic bytes, pure Python.
    (None, 0, 0) when the bytes are not a PNG/JPEG/GIF/WebP the
    phone can decode (SVG/ICO are rejected natively as blank)."""
    if data[:8] == b"\x89PNG\r\n\x1a\n" and len(data) >= 24:
        w, h = struct.unpack(">II", data[16:24])
        return "png", w, h
    if data[:6] in (b"GIF87a", b"GIF89a") and len(data) >= 10:
        w, h = struct.unpack("<HH", data[6:10])
        return "gif", w, h
    if data[:2] == b"\xff\xd8":
        i = 2
        while i + 9 < len(data):
            if data[i] != 0xFF:
                i += 1
                continue
            marker = data[i + 1]
            if marker in (0xC0, 0xC1, 0xC2):
                h, w = struct.unpack(">HH", data[i + 5:i + 9])
                return "jpg", w, h
            if marker in (0xD8, 0xD9) or 0xD0 <= marker <= 0xD7:
                i += 2
                continue
            seg = struct.unpack(">H", data[i + 2:i + 4])[0]
            if seg < 2:
                break
            i += 2 + seg
        return "jpg", 0, 0
    if data[:4] == b"RIFF" and data[8:12] == b"WEBP" and len(data) >= 30:
        chunk = data[12:16]
        if chunk == b"VP8X":
            w = 1 + int.from_bytes(data[24:27], "little")
            h = 1 + int.from_bytes(data[27:30], "little")
            return "webp", w, h
        if chunk == b"VP8L" and len(data) >= 25:
            bits = int.from_bytes(data[21:25], "little")
            return "webp", 1 + (bits & 0x3FFF), 1 + ((bits >> 14) & 0x3FFF)
        if chunk == b"VP8 " and len(data) >= 30:
            w = struct.unpack("<H", data[26:28])[0] & 0x3FFF
            h = struct.unpack("<H", data[28:30])[0] & 0x3FFF
            return "webp", w, h
        return "webp", 0, 0
    return None, 0, 0


def _png_blank_or_white(data):
    """True when a PNG decodes to blank / white-shape / solid
    pixels (invisible on the app's white artwork background).
    Pure-stdlib decoder for common 8-bit PNGs; unknown formats
    return False (keep), never guess. v263 server audit: pool
    artwork was validated by magic bytes + size only, so a
    white/transparent favicon could be hosted as validated."""
    try:
        if data[:8] != b"\x89PNG\r\n\x1a\n":
            return False
        import zlib as _zlib
        pos, idat, plte, trns = 8, b"", None, None
        w = h = depth = ctype = interlace = 0
        while pos + 8 <= len(data):
            ln = int.from_bytes(data[pos:pos + 4], "big")
            typ = data[pos + 4:pos + 8]
            chunk = data[pos + 8:pos + 8 + ln]
            if typ == b"IHDR" and ln >= 13:
                w = int.from_bytes(chunk[0:4], "big")
                h = int.from_bytes(chunk[4:8], "big")
                depth, ctype, interlace = chunk[8], chunk[9], chunk[12]
            elif typ == b"PLTE":
                plte = chunk
            elif typ == b"tRNS":
                trns = chunk
            elif typ == b"IDAT":
                idat += chunk
            elif typ == b"IEND":
                break
            pos += 12 + ln
        if depth != 8 or interlace or not w or not h or w > 4096 or h > 4096:
            return False
        ch = {0: 1, 2: 3, 3: 1, 4: 2, 6: 4}.get(ctype)
        if not ch:
            return False
        raw = _zlib.decompress(idat)
        stride = w * ch
        if len(raw) < h * (stride + 1):
            return False
        # Sample a 32x32 grid, unfiltering rows as needed.
        rows = []
        prev = bytearray(stride)
        off = 0
        for _y in range(h):
            ft = raw[off]; off += 1
            line = bytearray(raw[off:off + stride]); off += stride
            if ft == 1:
                for i in range(ch, stride):
                    line[i] = (line[i] + line[i - ch]) & 0xFF
            elif ft == 2:
                for i in range(stride):
                    line[i] = (line[i] + prev[i]) & 0xFF
            elif ft == 3:
                for i in range(stride):
                    a = line[i - ch] if i >= ch else 0
                    line[i] = (line[i] + ((a + prev[i]) >> 1)) & 0xFF
            elif ft == 4:
                for i in range(stride):
                    a = line[i - ch] if i >= ch else 0
                    b = prev[i]
                    c = prev[i - ch] if i >= ch else 0
                    pa, pb, pc = abs(b - c), abs(a - c), abs(a + b - 2 * c)
                    pr = a if (pa <= pb and pa <= pc) else (b if pb <= pc else c)
                    line[i] = (line[i] + pr) & 0xFF
            rows.append(bytes(line)); prev = line
        opaque = white = 0
        colors = {}
        for sy in range(32):
            row = rows[min(h - 1, sy * h // 32)]
            for sx in range(32):
                x = min(w - 1, sx * w // 32)
                px = row[x * ch:(x + 1) * ch]
                if ctype == 6:
                    r, g, b, a = px
                elif ctype == 2:
                    r, g, b, a = px[0], px[1], px[2], 255
                elif ctype == 4:
                    r = g = b = px[0]; a = px[1]
                elif ctype == 0:
                    r = g = b = px[0]; a = 255
                else:  # palette
                    idx = px[0]
                    if not plte or idx * 3 + 2 >= len(plte):
                        continue
                    r, g, b = plte[idx * 3:idx * 3 + 3]
                    a = trns[idx] if trns and idx < len(trns) else 255
                if a < 16:
                    continue
                opaque += 1
                if r > 242 and g > 242 and b > 242:
                    white += 1
                k = (r >> 4, g >> 4, b >> 4)
                colors[k] = colors.get(k, 0) + 1
        if opaque < 20:
            return True
        if white > opaque * 0.90:
            return True
        if opaque > 900 and colors and max(colors.values()) > opaque * 0.995:
            return True  # full-frame solid colour, no logo shape
        return False
    except Exception:
        return False


def _fetch_artwork(url):
    """Download a logo candidate; https twin first for http URLs.
    Returns (bytes, ext, width, height) or None when dead, not an
    image, tiny (app skips <=32px / <48px logos -> initials), or
    huge (slow download + decode on the phone -> initials)."""
    tries = []
    clean = url.split("#")[0]
    if clean.lower().startswith("http://"):
        tries.append("https://" + clean[7:])
    tries.append(clean)
    for target in tries:
        try:
            req = urllib.request.Request(target, headers={
                "User-Agent": "Mozilla/5.0 (Linux; Android 14) "
                              "AppleWebKit/537.36 Chrome/120 "
                              "Mobile Safari/537.36",
                "Accept": "image/png,image/jpeg,image/gif,"
                          "image/webp,*/*"})
            with urllib.request.urlopen(req, timeout=8) as resp:
                if resp.status != 200:
                    continue
                data = resp.read(320001)
        except Exception:
            continue
        ext, w, h = _image_kind_dims(data)
        if not ext or max(w, h) < 48:
            return None
        if ext == "png" and _png_blank_or_white(data):
            return None  # blank/white/solid: wordmark instead
        if len(data) > 320000:
            return ("keep", ext, w, h) if ext == "gif" else None
        if len(data) > 200000 or max(w, h) > 2600:
            # Animated logos keep their external URL: a wordmark
            # would kill the animation Andrei asked to preserve.
            return ("keep", ext, w, h) if ext == "gif" else None
        return data, ext, w, h
    return None


def _hosted_pool_artwork(row, artwork, gen_dir, pool_dir, art_state):
    """Pin URL for a pool station: hosted copy of the real logo,
    else hosted wordmark. Cached by source URL in art_state so a
    30-minute rebuild does not re-download every pool logo."""
    uuid = row.get("stationuuid") or ""
    if uuid in WHITE_LOGO_UUIDS or artwork in WHITE_LOGO_URLS:
        os.makedirs(gen_dir, exist_ok=True)
        _write_if_changed(os.path.join(gen_dir, uuid + ".png"),
                          wordmark_png(clean_name(row.get("name")), uuid))
        art_state[uuid] = {"src": artwork,
                           "pin": GEN_BASE + uuid + ".png"}
        return GEN_BASE + uuid + ".png"
    if artwork.startswith(HOSTED_BASE):
        return artwork
    cached = art_state.get(uuid) or {}
    if cached.get("src") == artwork and cached.get("pin"):
        pin = cached["pin"]
        if pin.startswith(POOL_BASE):
            name = pin[len(POOL_BASE):]
            if os.path.exists(os.path.join(pool_dir, name)):
                return pin
        elif pin.startswith(GEN_BASE):
            if os.path.exists(os.path.join(gen_dir, uuid + ".png")):
                return pin
        else:
            return pin  # kept external animated logo, still valid
    fetched = _fetch_artwork(artwork)
    if fetched and fetched[0] == "keep":
        pin = artwork
    elif fetched:
        data, ext = fetched[0], fetched[1]
        os.makedirs(pool_dir, exist_ok=True)
        _write_if_changed(os.path.join(pool_dir, f"{uuid}.{ext}"), data)
        pin = f"{POOL_BASE}{uuid}.{ext}"
    else:
        os.makedirs(gen_dir, exist_ok=True)
        _write_if_changed(os.path.join(gen_dir, uuid + ".png"),
                          wordmark_png(clean_name(row.get("name")), uuid))
        pin = GEN_BASE + uuid + ".png"
    art_state[uuid] = {"src": artwork, "pin": pin}
    return pin


def update_pool_logo_overrides(stations, rows):
    """Pin logoOverrides for the exact pools the app picks from.

    Compare/Time/Top fetch Radio Browser directly, bypassing our
    catalog, and phone caches of those pools live for hours, so
    catalog artwork alone never reaches them. The previous pin
    used our catalog's top-per-country, which is NOT the app pool
    (dedupe/cap/click drift): 4-15 pool stations per genre had no
    pin, several with an empty raw favicon, so hide-without-logo
    dropped the third Compare card (Andrei: still 2). Now the
    pool is rebuilt from the same RB rows the app queries:
    Compare = tagExact genre, clickcount, limit 200, first per
    country plus runners-up, EVERY one pinned (a non-at-risk
    external logo still showed initials while the phone waited
    for its native blank-check verdict); Time = decade tags,
    votes, EVERY top-30/decade pinned too (v260: Heart 70's
    showed HS initials on Samsung). Pins point at hosted artwork
    (img/pool copy of the real logo, else img/gen wordmark), so
    they load from our CDN with CORS and clear the initials at
    once. Tracking state lives in scripts/pool-logo-state.json
    and scripts/pool-art-state.json, NOT in app-config.json:
    the old _autoCompareLogoIds block was 32KB of the 107KB
    config the phone downloads and parses every few minutes.
    """
    root = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                        "..")
    config_path = os.path.join(root, "app-config.json")
    gen_dir = os.path.join(root, "img", "gen")
    pool_dir = os.path.join(root, "img", "pool")
    try:
        with open(config_path, encoding="utf-8") as fh:
            config = json.load(fh)
    except Exception as exc:
        print(f"pool logo overrides skipped: {exc}")
        return
    overrides = config.get("logoOverrides")
    if not isinstance(overrides, dict):
        overrides = {}
        config["logoOverrides"] = overrides
    auto_prev = {}
    try:
        with open(POOL_STATE_FILE, encoding="utf-8") as fh:
            auto_prev = json.load(fh)
    except Exception:
        # migrate tracking out of the served config (one time)
        auto_prev = config.get("_autoCompareLogoIds") or {}
    if not isinstance(auto_prev, dict):
        auto_prev = {}
    art_state = {}
    try:
        with open(POOL_ART_STATE_FILE, encoding="utf-8") as fh:
            art_state = json.load(fh)
    except Exception:
        art_state = {}
    if not isinstance(art_state, dict):
        art_state = {}
    by_uuid = {s["i"]: s for s in stations}
    pool_rows = {}

    def pin(row):
        uuid = row.get("stationuuid") or ""
        if uuid:
            pool_rows[uuid] = row

    live = [r for r in rows
            if r.get("stationuuid") and r.get("url_resolved")
            and r.get("lastcheckok") in (1, "1", True)]
    for genre in COMPARE_GENRES:
        pool = [r for r in live
                if genre in [t.strip().lower() for t in
                             (r.get("tags") or "").split(",")]]
        pool.sort(key=lambda r: -(r.get("clickcount") or 0))
        seen_cc = {}
        for r in pool[:200]:
            cc = (r.get("countrycode") or "").strip().upper()
            if not cc or seen_cc.get(cc, 0) >= 3:
                continue
            seen_cc[cc] = seen_cc.get(cc, 0) + 1
            # First per country is the pool pick; the app may skip
            # it (country-mismatch / genre name guard) and take the
            # next. Pin every pick/runner-up to hosted artwork:
            # pinning only at-risk ones left FM4/Hitradio O3/City
            # Jazz on initials while their external logos waited
            # for a native blank-check verdict (Andrei 08:26).
            pin(r)
    # Time Machine: mirror the app strict decade admission and
    # ranking (explicit decade name first, multi-decade names
    # penalised), pin at-risk artwork in the top 30/decade.
    for dec in (1970, 1980, 1990, 2000, 2010, 2020):
        pool = []
        for r in live:
            tags = [x.strip().lower() for x in
                    (r.get("tags") or "").split(",") if x.strip()]
            if any(t in _DECADE_BAD_TAGS for t in tags):
                continue
            admit, base = _time_decade_verdict(r.get("name"), tags, dec)
            if not admit:
                continue
            sc = base
            sc += math.log10(1 + (r.get("votes") or 0)) * 4
            sc += math.log10(1 + (r.get("clickcount") or 0))
            pool.append((sc, r))
        pool.sort(key=lambda x: -x[0])
        # v260 (Andrei Samsung video): pin EVERY Time pool
        # station, not only at-risk ones. Heart 70's favicon
        # looked safe here, but on the phone its logo chain
        # exhausted and initials (HS) showed; external logos
        # also wait for a native blank-check verdict. Hosted
        # artwork loads fast with CORS, like Compare.
        for _sc, r in pool[:30]:
            pin(r)
    for r in live:
        if r.get("stationuuid") in WHITE_LOGO_UUIDS:
            pin(r)
    # v263: the app Time pool comes from OUR catalog top-18/decade
    # (rwTimePoolsFromCatalog), which only overlapped the RB
    # top-30 pin set 33/87 -- Heart 70's (#5 catalog 1970s) had
    # no pin and showed blank. Pin the catalog pool too, same
    # admission/score as the app.
    for dec in (1970, 1980, 1990, 2000, 2010):
        pool = []
        seen_keys = set()
        for st in stations:
            if not st.get("i") or not st.get("u") or not st.get("f"):
                continue
            tags = [str(t).lower() for t in (st.get("t") or [])]
            if any(t in _DECADE_BAD_TAGS for t in tags):
                continue
            admit, base = _time_decade_verdict(st.get("n"), tags, dec)
            if not admit:
                continue
            key = re.sub(r"[^a-z0-9]+", " ",
                         (st.get("n") or "").lower()).strip()
            if not key or key in seen_keys:
                continue
            seen_keys.add(key)
            sc = base + math.log10(1 + (st.get("v") or 0)) * 4 \
                + math.log10(1 + (st.get("k") or 0))
            pool.append((sc, st))
        pool.sort(key=lambda x: -x[0])
        for _sc, st in pool[:18]:
            pin({"stationuuid": st["i"], "name": st.get("n"),
                 "favicon": st.get("f"), "homepage": st.get("p")})
    # Resolve hosted artwork in parallel (logo downloads are the
    # slow part; cached sources skip the network entirely).
    artwork_by_uuid = {uuid: _pool_artwork(row, by_uuid, gen_dir)
                       for uuid, row in pool_rows.items()}
    wanted = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=24) as ex:
        futures = {ex.submit(_hosted_pool_artwork, row,
                             artwork_by_uuid[uuid], gen_dir,
                             pool_dir, art_state): uuid
                   for uuid, row in pool_rows.items()}
        for fut in concurrent.futures.as_completed(futures):
            uuid = futures[fut]
            try:
                wanted["rb-" + uuid] = fut.result()
            except Exception:
                wanted["rb-" + uuid] = artwork_by_uuid[uuid]
    # Prune hosted copies / art state for stations that left the
    # pool, so img/pool cannot grow without bound.
    try:
        for name in os.listdir(pool_dir):
            stem = name.rsplit(".", 1)[0]
            if stem not in pool_rows:
                os.remove(os.path.join(pool_dir, name))
    except OSError:
        pass
    art_state = {u: v for u, v in art_state.items() if u in pool_rows}
    changed = 0
    for key, url in list(auto_prev.items()):
        if key not in wanted and overrides.get(key) == url:
            del overrides[key]
            changed += 1
    auto_now = {}
    for key, url in wanted.items():
        existing = overrides.get(key)
        uuid = key[3:]
        if (existing and key not in auto_prev
                and existing != artwork_by_uuid.get(uuid)
                and not existing.startswith(POOL_BASE)
                and existing != GEN_BASE + uuid + ".png"):
            continue  # manual override wins, never tracked/pruned
        # An untracked pin equal to the catalog artwork (FM4,
        # Radyo Sputnik, Ibiza Chillout, Energy Osterreich) is an
        # old auto pin, not a manual choice: replace it with the
        # hosted copy so the initials clear fast.
        if existing != url:
            overrides[key] = url
            changed += 1
        auto_now[key] = url
    # Slim the served config (phone downloads/parses it on a
    # timer; size is touch lag): tracking state out, duplicate
    # station_overrides copy out (app reads stationOverrides).
    slimmed = prune_station_overrides(config)
    for dead in ("_autoCompareLogoIds", "station_overrides"):
        if dead in config:
            del config[dead]
            slimmed += 1
    try:
        with open(POOL_STATE_FILE, "w", encoding="utf-8") as fh:
            json.dump(auto_now, fh, ensure_ascii=False, sort_keys=True)
            fh.write("\n")
        with open(POOL_ART_STATE_FILE, "w", encoding="utf-8") as fh:
            json.dump(art_state, fh, ensure_ascii=False, sort_keys=True)
            fh.write("\n")
    except OSError as exc:
        print(f"pool logo state not saved: {exc}")
    if changed or slimmed:
        with open(config_path, "w", encoding="utf-8") as fh:
            json.dump(config, fh, ensure_ascii=False, separators=(",", ":"))
            fh.write("\n")
    print(f"pool logo overrides: {len(auto_now)} pinned, "
          f"{changed} changed, config slimmed {slimmed}")


def publish_lele_png():
    """img/lele-male.svg embeds a PNG; the app rejects SVG logos, so
    publish the embedded PNG next to it for the config override."""
    root = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
    try:
        with open(os.path.join(root, "img", "lele-male.svg"),
                  encoding="utf-8") as fh:
            m = re.search(r"data:image/png;base64,([A-Za-z0-9+/=]+)",
                          fh.read())
        if m:
            _write_if_changed(os.path.join(root, "img", "lele-male.png"),
                              base64.b64decode(m.group(1)))
    except OSError:
        pass


def publish_catalog_and_wordmarks():
    """In Actions, commit catalog + new wordmarks together.

    The workflow step only commits catalog.json, so generated
    img/gen/*.svg files would be lost and the catalog would point at
    404s. Commit both here; the workflow step then sees no diff.
    A push race must not fail the build: the next scheduled run
    rebuilds and retries."""
    if not os.environ.get("GITHUB_ACTIONS"):
        return
    try:
        subprocess.run(["git", "add", "catalog.json", "img/gen",
                        "img/pool", "img/lele-male.png",
                        "stream-health.json", "app-config.json",
                        "scripts/pool-logo-state.json",
                        "scripts/pool-art-state.json"], check=True)
        staged = subprocess.run(["git", "diff", "--cached", "--quiet"])
        if staged.returncode == 0:
            return
        subprocess.run(["git", "config", "user.name", "RadioWave catalog"],
                       check=True)
        subprocess.run(["git", "config", "user.email",
                        "actions@github.com"], check=True)
        subprocess.run(["git", "commit", "-m",
                        "Update station catalog (cleaned, deduped, "
                        "generic logos auto-fixed)"], check=True)
        subprocess.run(["git", "push"], check=True)
        print("published catalog + wordmarks")
    except Exception as exc:
        print(f"catalog self-publish skipped ({exc}); "
              "workflow step / next run will retry")


def sync_to_latest_main():
    # Queued Actions runs start from an older commit while main has moved
    # on, so the workflow's plain git push is rejected (non-fast-forward)
    # and the run fails. In Actions, first jump to the latest main (newest
    # script + logo cache) and re-run once from there.
    if not os.environ.get("GITHUB_ACTIONS"):
        return
    if os.environ.get("RW_CATALOG_SYNCED"):
        return
    try:
        subprocess.run(["git", "fetch", "origin", "main"], check=True)
        subprocess.run(["git", "reset", "--hard", "origin/main"], check=True)
    except Exception as exc:
        print(f"sync to latest main skipped: {exc}")
        return
    os.environ["RW_CATALOG_SYNCED"] = "1"
    os.execv(sys.executable, [sys.executable, os.path.abspath(__file__)])


def slim_station(s):
    """Phone payload copy (Andrei 2027-01-02: app freezes).

    The internal row keeps homepage/codec for dedupe, health and
    logo work, but the served catalog drops them: every station
    already carries verified artwork in "f", and "p" only fed
    extra homepage-icon candidates per card (generic arrows +
    network tries) and logo-discovery page fetches on the phone.
    "x" (codec) is never displayed. Zero clicks/votes are the
    app default. ~12% smaller JSON to download/parse/map.
    """
    out = {k: v for k, v in s.items() if k not in ("p", "x")}
    if not out.get("k"):
        out.pop("k", None)
    if not out.get("v"):
        out.pop("v", None)
    return out


def prune_station_overrides(config):
    """Drop stationOverrides the app cannot use / already has.

    mapCatalogStation reads only url/favicon/homepage; a favicon
    identical to the logoOverrides entry for the same key and
    logo-only entries are dead weight in the config the phone
    downloads, parses and saves to localStorage on a timer.
    """
    so = config.get("stationOverrides")
    if not isinstance(so, dict):
        return 0
    lo = config.get("logoOverrides") or {}
    kept = {}
    for key, val in so.items():
        if not isinstance(val, dict):
            continue
        entry = {k: val[k] for k in ("url", "favicon", "homepage")
                 if val.get(k)}
        if entry.get("favicon") and lo.get(key) == entry["favicon"]:
            del entry["favicon"]
        if entry:
            kept[key] = entry
    removed = len(so) - len(kept)
    if kept:
        config["stationOverrides"] = kept
    else:
        config.pop("stationOverrides", None)
    return removed


def main():
    sync_to_latest_main()
    started = time.time()
    rows = fetch_all()
    print(f"fetched {len(rows)} stations")
    cleaned = dedupe(rows)
    print(f"after dedupe: {len(cleaned)}")
    # Cap per country (rows arrive clickcount-desc, so first = most played)
    per_country, kept = {}, []
    for r in cleaned:
        cc = (r.get("countrycode") or "").strip().upper()
        if per_country.get(cc, 0) >= PER_COUNTRY_CAP:
            continue
        per_country[cc] = per_country.get(cc, 0) + 1
        kept.append(r)
    stations = [compact(r) for r in kept]
    # Andrei 2027-01-01: hide stations without a logo. Every kept
    # station must carry artwork (real logo or generated wordmark
    # from logo-cache); logo-less entries are dropped from the
    # catalog so they never show initials in the app.
    before = len(stations)
    stations = [s for s in stations if s.get("f")]
    print(f"hid {before - len(stations)} stations without logo")
    # Andrei 2027-01-01: rautemusik (rm.fm) stations removed.
    before = len(stations)
    stations = [s for s in stations if not is_rautemusik(s)]
    print(f"removed {before - len(stations)} rautemusik stations")
    stations = merge_duplicates(stations)
    stations = fix_generic_logos(stations)
    stations = fix_shared_homepage_logos(stations)
    stations = fix_demoted_logos(stations)
    stations = filter_broken_streams(stations)
    update_pool_logo_overrides(stations, rows)
    publish_lele_png()
    payload = {
        "generatedAt": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "source": "Radio Browser (hidebroken), cleaned + deduped by RadioWave",
        "count": len(stations),
        "stations": [slim_station(s) for s in stations],
    }
    with open(OUT, "w", encoding="utf-8") as fh:
        json.dump(payload, fh, ensure_ascii=False, separators=(",", ":"))
    print(f"wrote {OUT}: {len(stations)} stations, "
          f"{len(per_country)} countries, {time.time() - started:.0f}s")
    publish_catalog_and_wordmarks()
    # Sanity: the ORF variants that started this must be single entries.
    for probe in ("Hitradio Ö3", "FM4"):
        hits = [s["n"] for s in stations if s["c"] == "AT" and probe.lower() in s["n"].lower()]
        print(f"AT {probe!r}: {hits}")


if __name__ == "__main__":
    sys.exit(main())

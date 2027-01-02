#!/usr/bin/env python3
"""Build catalog.json (logo-cache merge + generic-logo auto-fix) for RadioWave from Radio Browser.

Runs on a schedule in GitHub Actions (see .github/workflows/catalog.yml),
so the app downloads one already-cleaned, deduped JSON file instead of
needing a Play Store update whenever the catalog needs refreshing.

Cleaning mirrors the app's own v219 rules:
- broken stations dropped (hidebroken + lastcheckok)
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
import hashlib
import html
import json
import os
import math
import re
import subprocess
import sys
import time
import unicodedata
import urllib.request
from datetime import datetime, timezone
from urllib.parse import parse_qs, unquote, urlparse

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
    return n or str(name or "").strip()


DROP_TOKENS = {"hq", "hd", "uhd", "orf", "kbps", "mp3", "aac", "opus", "flac", "stream", "hls"}


def canon_key(name):
    n = str(name or "").lower()
    n = n.replace("ä", "ae").replace("ö", "oe").replace("ü", "ue").replace("ß", "ss")
    n = re.sub(r"[^a-z0-9]+", " ", norm_txt(n)).strip()
    return " ".join(
        t for t in n.split(" ")
        if t and t not in DROP_TOKENS and not re.fullmatch(r"\d{2,3}k?", t)
    )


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


def compact(r):
    tags = [t.strip().lower() for t in (r.get("tags") or "").split(",") if t.strip()][:6]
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
        out["e"] = alts     # v229+: every alternate, failover order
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
    r"og-default|default[-_ ](logo|image|icon|avatar|station|radio)\.)",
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


def wordmark_svg(name, uuid):
    digest = hashlib.md5(str(uuid).encode()).digest()
    dark, light = WORDMARK_PALETTES[digest[0] % len(WORDMARK_PALETTES)]
    words = str(name or "Radio").strip().split() or ["Radio"]
    lines, cur = [], ""
    for w in words:
        if cur and len(cur) + 1 + len(w) > 14 and len(lines) < 2:
            lines.append(cur)
            cur = w
        else:
            cur = (cur + " " + w).strip()
    if cur:
        lines.append(cur)
    lines = lines[:3]
    longest = max(len(x) for x in lines)
    size = 64 if longest <= 9 else 52 if longest <= 12 else 42
    start_y = 256 - (len(lines) - 1) * 32
    tspans = "".join(
        f'<tspan x="256" y="{start_y + i * 64}">{html.escape(line)}</tspan>'
        for i, line in enumerate(lines))
    return (
        '<svg xmlns="http://www.w3.org/2000/svg" width="512" height="512" '
        'viewBox="0 0 512 512"><defs><linearGradient id="g" x1="0" y1="0" '
        f'x2="1" y2="1"><stop offset="0" stop-color="{dark}"/>'
        f'<stop offset="1" stop-color="{light}"/></linearGradient></defs>'
        '<rect width="512" height="512" rx="96" fill="url(#g)"/>'
        '<circle cx="256" cy="118" r="34" fill="none" stroke="#ffffff" '
        'stroke-opacity=".85" stroke-width="10"/>'
        '<path d="M196 82a86 86 0 0 1 120 0M172 58a120 120 0 0 1 168 0" '
        'fill="none" stroke="#ffffff" stroke-opacity=".55" '
        'stroke-width="10" stroke-linecap="round"/>'
        f'<text font-family="Arial,Helvetica,sans-serif" font-size="{size}" '
        f'font-weight="800" fill="#ffffff" text-anchor="middle">{tspans}'
        '</text></svg>')


def fix_generic_logos(stations):
    """Swap every generic logo for a hosted wordmark, automatically."""
    shared = {}
    for s in stations:
        shared.setdefault(s.get("f") or "", []).append(s)
    gen_dir = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                           "..", "img", "gen")
    fixed = {}
    for s in stations:
        reason = generic_logo_reason(s, shared)
        if not reason:
            continue
        fixed[reason] = fixed.get(reason, 0) + 1
        real = KNOWN_REAL_LOGOS.get(s.get("i"))
        if real:
            s["f"] = real
            continue
        os.makedirs(gen_dir, exist_ok=True)
        path = os.path.join(gen_dir, s["i"] + ".svg")
        svg = wordmark_svg(s.get("n"), s["i"])
        try:
            with open(path, encoding="utf-8") as fh:
                current = fh.read()
        except OSError:
            current = None
        if current != svg:
            with open(path, "w", encoding="utf-8") as fh:
                fh.write(svg)
        s["f"] = GEN_BASE + s["i"] + ".svg"
    if fixed:
        print(f"generic logos auto-fixed: {sum(fixed.values())} {fixed}")
    return stations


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
        subprocess.run(["git", "add", "catalog.json", "img/gen"],
                       check=True)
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
    stations = fix_generic_logos(stations)
    payload = {
        "generatedAt": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "source": "Radio Browser (hidebroken), cleaned + deduped by RadioWave",
        "count": len(stations),
        "stations": stations,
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

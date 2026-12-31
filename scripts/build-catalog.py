#!/usr/bin/env python3
"""Build catalog.json for RadioWave from Radio Browser.

Runs on a schedule in GitHub Actions (see .github/workflows/catalog.yml),
so the app downloads one already-cleaned, deduped JSON file instead of
needing a Play Store update whenever the catalog needs refreshing.

Cleaning mirrors the app's own v219 rules:
- broken stations dropped (hidebroken + lastcheckok)
- display name cleaned ("ORF Hitradio Ö3 | HQ" -> "Hitradio Ö3")
- quality/broadcaster variants merged into ONE entry, keeping the best
  stream (bitrate/HQ/https/clicks/votes), logo and homepage of the group,
  with the runner-up stream kept as altUrl fallback
- distinct stations stay distinct (Kiss FM RO != Kiss FM DE)

Output is compact (short keys) and capped per country so the file stays
small enough for phones; the app falls back to the live Radio Browser
mirrors for anything not in this file.
"""
import json
import math
import re
import sys
import time
import unicodedata
import urllib.request
from datetime import datetime, timezone
from urllib.parse import urlparse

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
                cc_a = (a.get("countrycode") or "").strip().upper()
                cc_b = (r.get("countrycode") or "").strip().upper()
                same_host = host(a.get("homepage")) and host(a.get("homepage")) == host(r.get("homepage"))
                if not cc_a or not cc_b or cc_a == cc_b or same_host:
                    group = cand
                    break
        if group is None:
            group = {"best": r, "pos": len(groups)}
            groups.append(group)
            if len(key) > 1:
                by_key.setdefault(key, []).append(group)
        else:
            cur = group["best"]
            if variant_score(r) > variant_score(cur):
                merged = dict(r)
                if not (merged.get("favicon") or "").strip() and (cur.get("favicon") or "").strip():
                    merged["favicon"] = cur["favicon"]
                if not (merged.get("homepage") or "").strip() and (cur.get("homepage") or "").strip():
                    merged["homepage"] = cur["homepage"]
                if cur.get("url_resolved") and cur["url_resolved"] != merged.get("url_resolved"):
                    merged["_alt"] = cur["url_resolved"]
                group["best"] = merged
            else:
                if not (cur.get("favicon") or "").strip() and (r.get("favicon") or "").strip():
                    cur["favicon"] = r["favicon"]
                if not (cur.get("homepage") or "").strip() and (r.get("homepage") or "").strip():
                    cur["homepage"] = r["homepage"]
                if not cur.get("_alt") and url and url != cur.get("url_resolved"):
                    cur["_alt"] = url
        if url_key:
            seen_url[url_key] = group
    return [g["best"] for g in groups]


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
    alt = (r.get("_alt") or r.get("url") or "").strip()
    if alt and alt != out["u"]:
        out["a"] = alt
    if tags:
        out["t"] = tags
    if r.get("bitrate"):
        out["b"] = r["bitrate"]
    if r.get("hls") in (1, "1", True):
        out["h"] = 1
    if (r.get("codec") or "").strip():
        out["x"] = r["codec"].strip()
    if (r.get("favicon") or "").strip():
        out["f"] = r["favicon"].strip()
    if (r.get("homepage") or "").strip():
        out["p"] = r["homepage"].strip()
    if (r.get("language") or "").strip():
        out["l"] = r["language"].strip()
    if (r.get("country") or "").strip():
        out["y"] = r["country"].strip()
    return out


def main():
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
    # Sanity: the ORF variants that started this must be single entries.
    for probe in ("Hitradio Ö3", "FM4"):
        hits = [s["n"] for s in stations if s["c"] == "AT" and probe.lower() in s["n"].lower()]
        print(f"AT {probe!r}: {hits}")


if __name__ == "__main__":
    sys.exit(main())

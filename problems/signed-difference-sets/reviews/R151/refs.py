"""README References vs refs.bib (c4440e23): year, volume, pages, doi per entry; author-years in credits resolve."""
import re, sys
from pathlib import Path
H = Path(__file__).parent
readme = Path(sys.argv[1]).read_text(encoding="utf-8")
bib = (H / "p2/refs.bib").read_text(encoding="utf-8")
entries = []
for m in re.finditer(r"@\w+\{([^,]+),(.*?)\n\}", bib, re.S):
    f = {k.lower(): v.strip() for k, v in re.findall(r"(\w+)\s*=\s*[{\"]((?:[^{}]|\{[^{}]*\})*)[}\"]", m.group(2))}
    f["key"] = m.group(1)
    entries.append(f)
refs = readme.split("## References")[1].split("The Lean library builds")[0]
items = re.findall(r"^- (.+?)(?=^- |\Z)", refs, re.S | re.M)
for it in items:
    it = " ".join(it.split())
    m = re.match(r"(.+?) \((\d{4}[ab]?|in preparation)\)\.", it)
    names, year = m.group(1), m.group(2)
    first = re.split(r",", names)[0].strip()
    y = year[:4]
    cands = [e for e in entries if first.split()[-1].lower() in e.get("author", e.get("key", "")).lower().split(",")[0].lower() + " " + e.get("author","").lower() and e.get("year", "") == y]
    vol = re.search(r"\b(\d+), (\d+)[–-](\d+)\.", it)
    doi = re.search(r"doi:(\S+?)\.?(?:\s|$)", it)
    out = []
    for e in cands:
        ok = []
        if vol:
            ok.append(("vol", e.get("volume") == vol.group(1)))
            pg = e.get("pages", "").replace("--", "-")
            ok.append(("pages", pg == f"{vol.group(2)}-{vol.group(3)}"))
        if doi:
            ok.append(("doi", e.get("doi", "").lower() == doi.group(1).lower()))
        out.append((e["key"], [k for k, v in ok if not v]))
    print(f"{names[:40]:40s} {year:14s} -> {out if out else 'NO BIB MATCH'}")

"""Derives the committed per-case tables of data/census/ from the raw downloads (not committed; SOURCES.md says where
they are). Run by hand when a source changes; census.py reads only the derived tables.

    python -I derive.py [--gordon <dir of Gordon's sds.json clone>] [--johnson <Johnson's sds-2026-11-v1.1 dir>]

gordon-v2.tsv: every case of Gordon's table at 0363d5b (v2.0): key in our invariant-factor form, status, method (the
  comment up to its first comma), whether a set is stored. johnson-v1.1.tsv: every case of Johnson's v1.1: key, verdict
  (our words), evidence class, tier, the earliest date in its record names and the version that date suggests."""
import argparse
import csv
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
GORDON_DIR = Path("F:/WIN_DATA/Documents/Coding/solverz/problems/signed-difference-sets/scratch/crosstables/data/"
                  "signed-difference-sets")
JOHNSON_DIR = HERE.parents[3] / "scratch" / "johnson" / "raw" / "data" / "sds-2026-11-v1.1"
GORDON_TSV, JOHNSON_TSV = HERE / "gordon-v2.tsv", HERE / "johnson-v1.1.tsv"
KEY = re.compile(r"SDS\((\d+),(-?\d+),(-?\d+),\[([\d,]+)\]\)")
DATE = re.compile(r"20\d\d-\d\d-\d\d")
JOHNSON_V11_FROM = "2026-11-26"  # a record dated on or after this, or undated, suggests v1.1 (v1.0: 2026-11-25); R119, R121


class Evidence:
    """Evidence classes of a source's verdict on one case (census.py prints them)."""
    LEAN = "lean"  # a Lean theorem (ours, or theirs: not built here)
    SET_VERIFIED = "set-verified"  # a set given and checked by an independent program (R119, R121)
    SET = "set"  # a set given, not checked here
    REPLAY = "replay"  # a replay script from the case's key (not run here)
    PAPER = "paper"  # a proof on paper (published or posted)
    COMPUTED = "computed"  # a computer search or solver proof (not checked here)
    SKETCH = "sketch"  # a sketched criterion only
    CLAIM = "claim"  # no public evidence


JOHNSON_VERDICT = {"set": "exists", "no set": "none", "open": "open"}
JOHNSON_REPLAY = {"closed form", "bounded programme from the key", "search from the key", "certificate in the bundle"}
JOHNSON_SKETCH, JOHNSON_REPOSITORY = "sketched criterion only", "needs the repository"
JOHNSON_LEAN_TIER = "lean"


def prime_powers(m: int) -> list[tuple[int, int]]:
    out, d = [], 2
    while d * d <= m:
        e = 0
        while m % d == 0:
            m, e = m // d, e + 1
        if e:
            out.append((d, e))
        d += 1
    return out + ([(m, 1)] if m > 1 else [])


def normal_key(key: str) -> str:
    """The key with its group in invariant factors (Gordon's v2.0 writes C5 x C95 as [5,5,19])."""
    v, k, lam, ms = KEY.fullmatch(key).groups()
    by_p: dict[int, list[int]] = {}
    for m in map(int, ms.split(",")):
        for p, e in prime_powers(m):
            by_p.setdefault(p, []).append(e)
    rank = max(map(len, by_p.values()), default=0)
    inv = [1] * rank
    for p, es in by_p.items():
        for i, e in enumerate(sorted(es, reverse=True)):
            inv[rank - 1 - i] *= p ** e
    return f"SDS({v},{k},{lam},[{','.join(map(str, inv or [1]))}])"


def write(path: Path, cols: list[str], rows: list[list[str]]) -> None:
    rows.sort(key=lambda r: tuple(int(x) for x in KEY.fullmatch(r[0]).group(1, 2, 3)) + (r[0],))
    with path.open("w", encoding="utf-8", newline="\n") as f:
        f.write("\t".join(cols) + "\n")
        f.writelines("\t".join(r) + "\n" for r in rows)


def gordon(src: Path) -> None:
    data = json.loads((src / "sds.json").read_text(encoding="utf-8"))
    rows, seen = [], set()
    for key, e in data.items():
        nk = normal_key(key)
        assert nk not in seen, nk
        seen.add(nk)
        method = e.get("comment", "").split(",")[0].strip()
        rows.append([nk, e["status"], method, "yes" if e.get("sets") else "no"])
    write(GORDON_TSV, ["key", "status", "method", "set_stored"], rows)


def johnson(src: Path) -> None:
    replay = {r["key"]: r["status"] for r in csv.DictReader((src / "exclusion-checks.csv").open(encoding="utf-8"))}
    rows = []
    for r in csv.DictReader((src / "classification.csv").open(encoding="utf-8")):
        verdict = JOHNSON_VERDICT[r["verdict"]]
        if verdict == "exists":
            ev = Evidence.SET_VERIFIED  # all 701 pass R119's independent checker (reviews/R119/sets-check.tsv)
        elif verdict == "open":
            ev = ""
        elif r["tier"] == JOHNSON_LEAN_TIER:
            ev = Evidence.LEAN
        elif replay[r["key"]] in JOHNSON_REPLAY:
            ev = Evidence.REPLAY
        elif replay[r["key"]] == JOHNSON_SKETCH:
            ev = Evidence.SKETCH
        else:
            assert replay[r["key"]] == JOHNSON_REPOSITORY, r["key"]
            ev = Evidence.CLAIM
        dates = DATE.findall(r["record"])
        first = min(dates) if dates else ""
        version = "" if verdict == "open" else "v1.1" if not first or first >= JOHNSON_V11_FROM else "v1.0"
        rows.append([r["key"], verdict, ev, r["tier"], first, version,
                     "yes" if "4ndrxxs" in r["novelty"] else "no"])
    write(JOHNSON_TSV, ["key", "verdict", "evidence", "tier", "record_date", "version_proxy", "census_4ndrxxs"], rows)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--gordon", type=Path, default=GORDON_DIR)
    ap.add_argument("--johnson", type=Path, default=JOHNSON_DIR)
    a = ap.parse_args()
    gordon(a.gordon)
    johnson(a.johnson)


if __name__ == "__main__":
    main()

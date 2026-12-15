"""Derives the committed per-case tables of data/census/ from the raw downloads (not committed; SOURCES.md says where
they are). Run by hand when a source changes; census.py reads only the derived tables.

    python -I derive.py [--gordon <dir of Gordon's sds.json clone>] [--johnson <Johnson's sds-2026-11-v1.2 dir>]
                        [--johnson-v11 <Johnson's sds-2026-11-v1.1 dir>] [--johnson-v10 <Johnson's v1.0 sds-2026-11 dir>]

gordon-v2.tsv: every case of Gordon's table at 0363d5b (v2.0): key in our invariant-factor form, status, method (the
  comment up to its first comma), whether a set is stored. johnson-v1.2.tsv: every case of Johnson's v1.2: key, verdict
  (our words), evidence class, tier, the earliest date in its record names and the first version that decides it (v1.0
  if v1.0's classification.csv has the case with the same verdict, else v1.1 if v1.1 decides it, else v1.2)."""
import argparse
import csv
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
GORDON_DIR = Path("F:/WIN_DATA/Documents/Coding/solverz/problems/signed-difference-sets/scratch/crosstables/data/"
                  "signed-difference-sets")
JOHNSON_DIR = HERE.parents[3] / "scratch" / "johnson-v12" / "raw" / "sds-2026-11-v1.2"
JOHNSON_V11_DIR = HERE.parents[3] / "scratch" / "johnson" / "raw" / "data" / "sds-2026-11-v1.1"
JOHNSON_V10_DIR = HERE.parents[3] / "scratch" / "johnson-v10" / "raw" / "sds-2026-11"
GORDON_TSV, JOHNSON_TSV = HERE / "gordon-v2.tsv", HERE / "johnson-v1.2.tsv"
KEY = re.compile(r"SDS\((\d+),(-?\d+),(-?\d+),\[([\d,]+)\]\)")
DATE = re.compile(r"20\d\d-\d\d-\d\d")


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
JOHNSON_V10_VERDICT = {"set": "exists", "none": "none"}  # v1.0 lists decided cases only


class JohnsonVersion:
    """The first Johnson version that decides a case (johnson-v1.2.tsv `first_version`)."""
    V10 = "v1.0"  # Zenodo 10.5281/zenodo.24543368, 2026-11-25
    V11 = "v1.1"  # Zenodo 10.5281/zenodo.24643024, 2026-11-29
    V12 = "v1.2"  # Zenodo 10.5281/zenodo.24842630, 2026-12-04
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


def johnson_v10(src: Path) -> dict[str, str]:
    """v1.0's verdict per case, key in invariant factors."""
    out = {}
    for r in csv.DictReader((src / "classification.csv").open(encoding="utf-8")):
        nk = normal_key(r["key"])
        assert nk not in out, nk
        out[nk] = JOHNSON_V10_VERDICT[r["verdict"]]
    return out


def johnson_v11(src: Path) -> dict[str, str]:
    """v1.1's verdict per case."""
    return {r["key"]: JOHNSON_VERDICT[r["verdict"]]
            for r in csv.DictReader((src / "classification.csv").open(encoding="utf-8"))}


def johnson(src: Path, v11: dict[str, str], v10: dict[str, str]) -> None:
    replay = {r["key"]: r["status"] for r in csv.DictReader((src / "exclusion-checks.csv").open(encoding="utf-8"))}
    rows, seen = [], set()
    for r in csv.DictReader((src / "classification.csv").open(encoding="utf-8")):
        verdict = JOHNSON_VERDICT[r["verdict"]]
        nk = normal_key(r["key"])
        assert nk == r["key"] and nk not in seen, r["key"]
        seen.add(nk)
        assert v10.get(nk, verdict) == verdict, f"{nk}: v1.0 and v1.2 disagree"
        assert v11[nk] in (verdict, "open"), f"{nk}: v1.1 and v1.2 disagree"
        assert verdict != "exists" or v11[nk] == "exists", f"{nk}: a set new in v1.2 is not checked by R119"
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
        version = ("" if verdict == "open" else JohnsonVersion.V10 if nk in v10
                   else JohnsonVersion.V11 if v11[nk] == verdict else JohnsonVersion.V12)
        rows.append([r["key"], verdict, ev, r["tier"], first, version,
                     "yes" if "4ndrxxs" in r["novelty"] else "no"])
    write(JOHNSON_TSV, ["key", "verdict", "evidence", "tier", "record_date", "first_version", "census_4ndrxxs"], rows)
    assert set(v10) <= seen and set(v11) == seen, "v1.0, v1.1 and v1.2 do not cover the same cases"


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--gordon", type=Path, default=GORDON_DIR)
    ap.add_argument("--johnson", type=Path, default=JOHNSON_DIR)
    ap.add_argument("--johnson-v11", type=Path, default=JOHNSON_V11_DIR)
    ap.add_argument("--johnson-v10", type=Path, default=JOHNSON_V10_DIR)
    a = ap.parse_args()
    gordon(a.gordon)
    johnson(a.johnson, johnson_v11(a.johnson_v11), johnson_v10(a.johnson_v10))


if __name__ == "__main__":
    main()

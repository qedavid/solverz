"""Checks sds-update-schneider.json against Gordon's sds.json, data/cases.tsv and the Lean library, independently of
export.py (its own key normalization and group arithmetic).

    python -I check.py <Gordon's sds.json> [--update <file>]

1. Every key is in Gordon's file with status Open; no field beyond status, comment and sets.
2. The counts: 457 Yes and 18,555 No settled here, 21 decided by published results; each status agrees with cases.tsv.
3. Every set, read in Gordon's coordinates for the factors of his key, has coefficients in {0, +1, -1}, |D| = k, and
   D D^(-1) = n + lambda G (n = k - lambda), computed directly in that group.
4. Every comment names a Lean declaration that a committed file of lean/SignedDifferenceSets/ declares."""
import argparse
import csv
import json
import math
import re
import subprocess
import sys
from collections import Counter
from itertools import product
from pathlib import Path


HERE = Path(__file__).resolve().parent
PROBLEM = HERE.parents[3]
CASES_TSV = HERE.parents[1] / "data" / "cases.tsv"
LEAN_DIR = PROBLEM / "lean"
LEAN_LIB = "SignedDifferenceSets"
UPDATE = HERE / "sds-update-schneider.json"

KEY = re.compile(r"SDS\((\d+),(-?\d+),(-?\d+),\[(\d+(?:,\d+)*)\]\)")
LEAN_NAME = re.compile(r"Lean: ([A-Za-z0-9_.']+)\)?$")
FIELDS = {"status", "comment", "sets"}
OPEN, YES, NO = "Open", "Yes", "No"
OUR_STATUS = {"exists": YES, "none": NO}
OURS, PUBLISHED = "ours", "published"
EXPECTED = {(OURS, YES): 457, (OURS, NO): 18555, PUBLISHED: 21}
AUTHOR_PREFIX = "Schneider 2026, "

# Lean declarations: namespaces, sections and declaration keywords, one per line
NAMESPACE = re.compile(r"^\s*namespace\s+(\S+)")
SECTION = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(?:noncomputable\s+|public\s+)*section\b\s*(\S*)")
END = re.compile(r"^\s*end\b\s*(\S*)")
DECL = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|public|noncomputable|nonrec|partial|unsafe)\s+)*"
                  r"(?:theorem|lemma|def|abbrev|instance|opaque|structure|inductive|class)\s+([^\s:({\[]+)")


def parse(key: str) -> tuple[int, int, int, list[int]]:
    v, k, lam, g = KEY.fullmatch(key).groups()
    return int(v), int(k), int(lam), [int(m) for m in g.split(",")]


def canonical(g: list[int]) -> tuple:
    """The group up to isomorphism: the sorted list of its prime-power cyclic parts."""
    parts = []
    for m in g:
        p = 2
        while m > 1:
            q = 1
            while m % p == 0:
                m, q = m // p, q * p
            if q > 1:
                parts.append(q)
            p += 1
    return tuple(sorted(parts))


def same_case(a: str, b: str) -> bool:
    (va, ka, la, ga), (vb, kb, lb, gb) = parse(a), parse(b)
    return (va, ka, la) == (vb, kb, lb) and canonical(ga) == canonical(gb)


def check_set(key: str, plus: list, minus: list) -> None:
    """D D^(-1) = n + lambda G in the group of `key`, elements as Gordon writes them for its factors."""
    v, k, lam, g = parse(key)
    assert math.prod(g) == v, key
    as_tuple = (lambda x: (x,)) if len(g) == 1 else tuple
    coef: dict[tuple, int] = {}
    for part, sign in ((plus, 1), (minus, -1)):
        for x in part:
            t = as_tuple(x)
            assert len(t) == len(g) and all(type(c) is int and 0 <= c < m for c, m in zip(t, g)), (key, x)
            assert t not in coef, f"{key}: {x} twice"  # coefficients stay in {0, +1, -1}
            coef[t] = sign
    assert len(coef) == k, f"{key}: |D| = {len(coef)}"
    # c(h) = sum over x - y = h of D(x) D(y), coordinate-wise modulo the factors
    c: Counter = Counter()
    items = list(coef.items())
    for x, sx in items:
        for y, sy in items:
            c[tuple((a - b) % m for a, b, m in zip(x, y, g))] += sx * sy
    zero = (0,) * len(g)
    assert c[zero] == k, key
    assert all(c[h] == lam for h in product(*map(range, g)) if h != zero), f"{key}: D D^(-1) != n + lambda G"


def declared(names: set[str]) -> set[str]:
    """Those of `names` that a committed .lean file under lean/SignedDifferenceSets/ declares."""
    files = subprocess.run(["git", "ls-files", "--", f"{LEAN_LIB}/"], cwd=LEAN_DIR, capture_output=True, text=True,
                           check=True).stdout.splitlines()
    lasts = {n.rsplit(".", 1)[-1] for n in names}
    found = set()
    for rel in files:
        if not rel.endswith(".lean"):
            continue
        text = (LEAN_DIR / rel).read_text(encoding="utf-8", errors="replace")
        if not any(l in text for l in lasts):
            continue
        stack: list[tuple[str, list[str]]] = []  # ("ns" | "sec", components)
        for line in text.splitlines():
            if m := NAMESPACE.match(line):
                stack.append(("ns", m.group(1).split(".")))
            elif m := SECTION.match(line):
                stack.append(("sec", [m.group(1)] if m.group(1) else []))
            elif (m := END.match(line)) and stack:
                stack.pop()
            elif m := DECL.match(line):
                n = m.group(1)
                full = n[len("_root_."):] if n.startswith("_root_.") else ".".join(
                    [c for kind, cs in stack if kind == "ns" for c in cs] + [n])
                if full in names:
                    found.add(full)
    return found


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("sds_json", type=Path)
    ap.add_argument("--update", type=Path, default=UPDATE)
    a = ap.parse_args()
    gordon = json.loads(a.sds_json.read_text(encoding="utf-8"))
    update = json.loads(a.update.read_text(encoding="utf-8"))
    with CASES_TSV.open(encoding="utf-8", newline="") as f:
        cases = [r for r in csv.DictReader(f, delimiter="\t")]
    by_triple: dict[tuple, list[dict]] = {}
    for r in cases:
        by_triple.setdefault(parse(r["key"])[:3], []).append(r)

    # 1. keys and fields; order as in Gordon's file
    for key, e in update.items():
        assert gordon.get(key, {}).get("status") == OPEN, f"{key}: not Open in Gordon's file"
        assert set(e) <= FIELDS and e["status"] in (YES, NO) and isinstance(e["comment"], str), key
        assert ("sets" in e) == (e["status"] == YES), key
    assert list(update) == [k for k in gordon if k in update], "keys not in Gordon's order"

    # 2. counts and agreement with cases.tsv
    count: Counter = Counter()
    for key, e in update.items():
        (r,) = [r for r in by_triple[parse(key)[:3]] if same_case(r["key"], key)]
        assert r["census"] in (OURS, PUBLISHED) and OUR_STATUS[r["status"]] == e["status"], key
        assert e["comment"].startswith(AUTHOR_PREFIX) == (r["census"] == OURS), key
        assert LEAN_NAME.search(e["comment"]).group(1) == r["lean"], key
        count[(OURS, e["status"]) if r["census"] == OURS else PUBLISHED] += 1
    exported = {r["id"] for r in cases if r["census"] in (OURS, PUBLISHED)}
    assert len(update) == len(exported), "a case settled here or by published results is missing"
    assert dict(count) == EXPECTED, dict(count)
    print("keys: all Open in Gordon's file, in his order; counts", dict(count))

    # 3. the sets
    sets = 0
    for key, e in update.items():
        for plus, minus in e.get("sets", []):
            check_set(key, plus, minus)
            sets += 1
    print(f"sets: {sets} satisfy D D^(-1) = n + lambda G with |D| = k in the group of Gordon's key")

    # 4. Lean names
    names = {LEAN_NAME.search(e["comment"]).group(1) for e in update.values()}
    missing = names - declared(names)
    assert not missing, sorted(missing)[:10]
    print(f"lean: all {len(names)} names declared in committed files of lean/{LEAN_LIB}/")
    print("OK")


if __name__ == "__main__":
    sys.exit(main())

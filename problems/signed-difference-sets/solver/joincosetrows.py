"""Lean row theorems for the join's C10-only rows (H138): the contraction on V (the row's group
without the Sylow parts of the primes of gcd(v, n)), constant on the cycles of a generator t of
M = ∩_{p | n} ⟨p mod exp V⟩, is empty: A7's certificate (`CosetSearch`, C10 through
`not_hasSDS_of_cosetRow(')`), the theorems written by `a7rows.theorem`.

`joincosetrows.py targets <rows.tsv> <out>`: lines `<id> <d1,d2,…> <t>` (V's factors, t from
`orbitrows.generator`) for the rows of a hand-over row file.
`joincosetrows.py write <tasks> <search.out> <split.out> <first part> [node cap] [chunk]`: parts
lean/SignedDifferenceSets/JoinCosetRows/Part<NN>.lean (never overwrites) from `x_a7_coset search`
(nodes, iters, leaves; every row NONE) and `x_a7_coset split` (depth and cuts) outputs, so no
search runs here; Lean rechecks everything. Standard library only.
"""
import csv
import math
import re
import sys
from pathlib import Path

import a7rows
from a7rows import PART_CAP, cost, prime_divisors, squarefree, theorem, wrap
from orbitrows import generator

ROOT = Path(__file__).resolve().parent.parent
FOLDER = "JoinCosetRows"
# node equivalents per declaration: ~0.12 MB each on top of ~2.5 GB, so a slice peaks near 4.3 GB
NODE_CAP = 15_000
a7rows.NODE_CAP = NODE_CAP
# slices per module when a row is split over several modules (0: one module per part)
CHUNK = 0
KEY = re.compile(r"SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)")


def strip(a, primes):
    for p in primes:
        while a % p == 0:
            a //= p
    return a


def targets(rows_path, out_path):
    lines = []
    for line in open(rows_path, encoding="utf-8").read().splitlines()[1:]:
        nid, key = line.split("\t")[:2]
        m = KEY.fullmatch(key)
        v, k, lam, ms = int(m[1]), int(m[2]), int(m[3]), [int(x) for x in m[4].split(",")]
        n = k - lam
        ds = [strip(a, [p for p in prime_divisors(v) if n % p == 0]) for a in ms]
        lines.append(f"{nid} {','.join(map(str, ds))} {generator(ds, n)}")
    Path(out_path).write_text("\n".join(lines) + "\n", encoding="utf-8")


def write(tasks_path, search_path, split_path, first):
    table = {r["id"]: r for r in csv.DictReader(open(ROOT / "instances.csv", encoding="utf-8"))}
    stats, splits = {}, {}
    for line in open(search_path, encoding="utf-8"):
        m = re.match(r"(N\d+) \S+ \d+ r=(\d+) nodes=(\d+) iters=(\d+) leaves=(\d+) \S+ (\w+)", line)
        if m:
            if m[6] != "NONE":
                raise ValueError(f"{m[1]}: search {m[6]}")
            stats[m[1]] = (int(m[2]), int(m[3]), int(m[4]), int(m[5]))
    for line in open(split_path, encoding="utf-8"):
        m = re.match(r"(N\d+) \S+ \d+ d=(\d+) cuts=\[([\d,]+)\]", line)
        if m:
            splits[m[1]] = (int(m[2]), [int(x) for x in m[3].split(",")])
    good = []
    for line in open(tasks_path, encoding="utf-8"):
        f = line.split()
        if not f:
            continue
        nid, ds, t = f[0], [int(x) for x in f[1].split(",")], int(f[2])
        r = table[nid]
        if r["status"] != "open":
            raise ValueError(f"{nid}: not open")
        m = KEY.fullmatch(r["key"])
        v, k, lam, ms = int(m[1]), int(m[2]), int(m[3]), [int(x) for x in m[4].split(",")]
        n, o = k - lam, math.prod(ds)
        s = math.isqrt(k + lam * (v - 1))
        if (n <= 0 or len(ds) != len(ms) or any(a % d for a, d in zip(ms, ds)) or math.gcd(o, n) != 1
                or s * s != k + lam * (v - 1) or t != generator(ds, n)):
            raise ValueError(f"{nid}: bad row data")
        rr, nodes, iters, leaves = stats[nid]
        g = dict(nid=nid, v=v, k=k, lam=lam, ms=ms, ds=ds, c=v // o, t=t, s=s, n=n,
                 sqfree=squarefree(n), r=rr, nodes=nodes, iters=iters, leaves=leaves)
        if nid in splits:
            g["split_pre"] = splits[nid]
        good.append(g)
    good.sort(key=lambda g: (cost([g["nodes"], g["iters"], g["leaves"]], g["r"]), int(g["nid"][1:])))
    parts, cur, acc = [], [], 0.0
    for g in good:
        cst = cost([g["nodes"], g["iters"], g["leaves"]], g["r"])
        if cur and acc + cst > PART_CAP:
            parts.append(cur)
            cur, acc = [], 0.0
        cur.append(g)
        acc += cst
    if cur:
        parts.append(cur)
    out_dir = ROOT / "lean" / "SignedDifferenceSets" / FOLDER
    for j in range(len(parts)):
        if (out_dir / f"Part{first + j:02d}.lean").exists():
            raise FileExistsError(f"{FOLDER}/Part{first + j:02d}.lean exists")
    out_dir.mkdir(exist_ok=True)
    for j, part in enumerate(parts):
        num = first + j
        mods = sorted({"CosetSearch" if g["sqfree"] else "CosetSearchWitt" for g in part})
        imports = "\n".join(f"public import SignedDifferenceSets.{m}" for m in mods)
        texts = [t for g in part for t in theorem(g, not g["sqfree"])]
        if CHUNK and len(texts) - 1 > CHUNK:
            # slices in modules Part<NN>S<jj> of CHUNK slices each (a module stays short, so a
            # watchdog kill loses little); the part imports them and holds the row theorem
            subs = [texts[i:min(i + CHUNK, len(texts) - 1)] for i in range(0, len(texts) - 1, CHUNK)]
            for jj, chunk in enumerate(subs):
                sub = f"""module

{imports}

/-! # Slices of part {num:02d} ({jj + 1} of {len(subs)}; generated by `solver/joincosetrows.py`) -/

@[expose] public section

namespace SignedDifferenceSets.{FOLDER}

set_option maxRecDepth 100000
set_option Elab.async false

{chr(10).join(chunk)}
end SignedDifferenceSets.{FOLDER}
"""
                (out_dir / f"Part{num:02d}S{jj:02d}.lean").write_text(sub, encoding="utf-8",
                                                                      newline="\n")
            imports = "\n".join([imports] + [f"public import SignedDifferenceSets.{FOLDER}."
                                             f"Part{num:02d}S{jj:02d}" for jj in range(len(subs))])
            texts = texts[-1:]
        body = "\n".join(texts)
        text = f"""module

{imports}

/-!
# The join's rows with no contraction (C10 on V), part {num:02d}

{wrap(f"{len(part)} open rows ({', '.join(g['nid'] for g in part)}), each closed by C10 "
       f"(`not_hasSDS_of_cosetRow` for squarefree n, `not_hasSDS_of_cosetRow'` otherwise) and the "
       f"coset search on V, the row's group without the Sylow parts of the primes of gcd(v, n), "
       f"with a generator t of the multipliers M (generated by `solver/joincosetrows.py`).", "", "")}
-/

@[expose] public section

namespace SignedDifferenceSets.{FOLDER}

set_option maxRecDepth 100000
-- one kernel check at a time: a slice holds up to ~5 GB while it is checked
set_option Elab.async false

{body}
end SignedDifferenceSets.{FOLDER}
"""
        (out_dir / f"Part{num:02d}.lean").write_text(text, encoding="utf-8", newline="\n")
        print(f"Part{num:02d}: {len(part)} rows, {' '.join(g['nid'] for g in part)}, cost "
              f"{sum(cost([g['nodes'], g['iters'], g['leaves']], g['r']) for g in part):.0f}")
    print(f"{len(good)} rows in {len(parts)} parts")


if __name__ == "__main__":
    if sys.argv[1] == "targets":
        targets(sys.argv[2], sys.argv[3])
    elif sys.argv[1] == "write":
        if len(sys.argv) > 6:
            NODE_CAP = a7rows.NODE_CAP = int(sys.argv[6])
        if len(sys.argv) > 7:
            CHUNK = int(sys.argv[7])
        write(sys.argv[2], sys.argv[3], sys.argv[4], int(sys.argv[5]))

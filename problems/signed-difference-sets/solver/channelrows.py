"""Lean row theorems for the join's single-channel rows of order 2 (H139, "no channel of order 2"):
the order-2 channel along V (the row's group without the Sylow parts of the primes of gcd(v, n))
is a vector the coset search with (k, λ) = (n, 0) and sum √n must list (`Channel.lean`,
`not_hasSDS_of_twistRow`); the search is empty. ε is the parity of the first even coordinate,
nontrivial at d·e_i in the kernel (d = V's factor there, odd).

`channelrows.py tasks <rows.tsv> <ids> <instances.csv> <tasks>`: for the listed rows, an
instances file with keys SDS(v, n, 0, shape) and task lines `<id> <V's factors> <t>` for
`x_a7_coset search|split` (t from `orbitrows.generator`).
`channelrows.py write <tasks> <search.out> <split.out> <first part>`: parts
lean/SignedDifferenceSets/ChannelRows/Part<NN>.lean (never overwrites); every row must be NONE.
Standard library only; Lean rechecks everything.
"""
import csv
import math
import re
import sys
from pathlib import Path

from a7rows import PART_CAP, cost, lean_int, lean_list, prime_divisors, wrap
from orbitrows import generator

ROOT = Path(__file__).resolve().parent.parent
FOLDER = "ChannelRows"
# node equivalents per declaration: ~0.12 MB each on top of ~2.5 GB, so a slice peaks near 4.3 GB
NODE_CAP = 15_000
KEY = re.compile(r"SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)")


def parse(key):
    m = KEY.fullmatch(key)
    return int(m[1]), int(m[2]), int(m[3]), [int(x) for x in m[4].split(",")]


def quotient(v, n, ms):
    primes = [p for p in prime_divisors(v) if n % p == 0]
    out = []
    for a in ms:
        for p in primes:
            while a % p == 0:
                a //= p
        out.append(a)
    return out


def tasks(rows_path, ids_path, inst_path, tasks_path):
    want = set(open(ids_path, encoding="utf-8").read().split())
    fake, lines = [], []
    for line in open(rows_path, encoding="utf-8").read().splitlines()[1:]:
        nid, key = line.split("\t")[:2]
        if nid not in want:
            continue
        v, k, lam, ms = parse(key)
        n = k - lam
        ds = quotient(v, n, ms)
        fake.append(dict(id=nid, key=f"SDS({v},{n},0,[{','.join(map(str, ms))}])", source="",
                         status="open", evidence="", lean="", solution=""))
        lines.append(f"{nid} {','.join(map(str, ds))} {generator(ds, n)}")
    with open(inst_path, "w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=list(fake[0]))
        w.writeheader()
        w.writerows(fake)
    Path(tasks_path).write_text("\n".join(lines) + "\n", encoding="utf-8")


def theorem(g):
    nid, name = g["nid"], g["nid"].lower()
    grp = " × ".join(f"ZMod {m}" for m in g["ms"])
    hgrp = " × ".join(f"ZMod {d}" for d in g["ds"])
    data = f"{lean_list(g['ds'])} {g['c']} {g['n']} 0 {g['t']} {g['s']}"
    args = (f"(ms := {lean_list(g['ms'])}) (ds := {lean_list(g['ds'])})\n"
            f"    (as := {lean_list(g['as'])}) (us := {lean_list(g['us'])})\n"
            f"    (c := {g['c']}) (n := {g['n']}) (t := {g['t']}) (s := {g['s']})")
    hyps = ("(by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)\n"
            "    (by decide) (by decide +kernel)")
    doc = (f"{nid}: channel of order 2 on H = {hgrp} (c = {g['c']}, n = {g['n']}), x ↦ {g['t']}x, "
           f"{g['r']} classes, {g['nodes']} nodes")
    head = f"theorem {name}_not_hasSDS : ¬ HasSDS ({grp}) {g['k']} {lean_int(g['lam'])} :="
    if cost([g["nodes"], g["iters"], g["leaves"]], g["r"]) <= NODE_CAP:
        return [f"""{wrap(f"/-- {doc}. -/", "", "")}
{head}
  not_hasSDS_of_twistRow {args}
    {hyps} (by decide +kernel) _
"""]
    d, cuts = g["split"]
    out = [f"""theorem {name}_slice{i} : cosetSlice {data} {d} {a} {b} = true := by
  decide +kernel
""" for i, (a, b) in enumerate(zip(cuts, cuts[1:]))]
    chain = "".join(f"      .cons {name}_slice{i} <|\n" for i in range(len(cuts) - 1))
    out.append(f"""{wrap(f"/-- {doc}; split at depth {d} into {len(cuts) - 1} slices. -/", "", "")}
{head}
  not_hasSDS_of_twistRow {args}
    {hyps}
    (cosetSearch_of_slices (ds := {lean_list(g['ds'])}) (c := {g['c']}) (k := {g['n']}) (lam := 0)
      (t := {g['t']}) (s := {g['s']}) (d := {d})
{wrap(lean_list(cuts[1:]), "      ", "        ")}
      (by decide +kernel) <|
{chain}      .single) _
""")
    return out


def write(tasks_path, search_path, split_path, first):
    table = {r["id"]: r for r in csv.DictReader(open(ROOT / "instances.csv", encoding="utf-8"))}
    stats, splits = {}, {}
    for line in open(search_path, encoding="utf-8"):
        m = re.match(r"(N\d+) \S+ \d+ r=(\d+) nodes=(\d+) iters=(\d+) leaves=(\d+) \S+ (\w+)", line)
        if m:
            if m[6] != "NONE":
                raise ValueError(f"{m[1]}: search {m[6]}")
            stats[m[1]] = tuple(int(m[j]) for j in range(2, 6))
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
        if table[nid]["status"] != "open":
            raise ValueError(f"{nid}: not open")
        v, k, lam, ms = parse(table[nid]["key"])
        n, o = k - lam, math.prod(ds)
        s = math.isqrt(n)
        i = next(j for j, m in enumerate(ms) if m % 2 == 0)
        if (lam < 0 or n <= 0 or s * s != n or ds != quotient(v, n, ms) or math.gcd(o, n) != 1
                or t != generator(ds, n) or ds[i] % 2 == 0):
            raise ValueError(f"{nid}: bad row data")
        rr, nodes, iters, leaves = stats[nid]
        g = dict(nid=nid, k=k, lam=lam, ms=ms, ds=ds, c=v // o, n=n, t=t, s=s, r=rr, nodes=nodes,
                 iters=iters, leaves=leaves,
                 split=splits.get(nid))
        g["as"] = [1 if j == i else 0 for j in range(len(ms))]
        g["us"] = [ds[i] if j == i else 0 for j in range(len(ms))]
        good.append(g)
    good.sort(key=lambda g: (cost([g["nodes"], g["iters"], g["leaves"]], g["r"]), int(g["nid"][1:])))
    parts, cur, acc = [], [], 0.0
    for g in good:
        cst = cost([g["nodes"], g["iters"], g["leaves"]], g["r"])
        if cur and (acc + cst > PART_CAP or len(cur) == 15):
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
        body = "\n".join(t for g in part for t in theorem(g))
        text = f"""module

public import SignedDifferenceSets.Channel

/-!
# Rows with no channel of order 2, part {num:02d}

{wrap(f"{len(part)} open rows ({', '.join(g['nid'] for g in part)}), each closed by "
       f"`not_hasSDS_of_twistRow`: the channel of order 2 along V (the row's group without the "
       f"Sylow parts of the primes of gcd(v, n)) has a translate fixed by a generator t of the "
       f"multipliers (Tan 2018, Thm 3.4 for u = 2), and the coset search with (k, λ) = (n, 0) "
       f"finds none (generated by `solver/channelrows.py`).", "", "")}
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
    if sys.argv[1] == "tasks":
        tasks(*sys.argv[2:6])
    elif sys.argv[1] == "write":
        write(sys.argv[2], sys.argv[3], sys.argv[4], int(sys.argv[5]))

"""Objects and Lean set checks for the sets the 2026-11-15/17 rounds found (hand-over item H161; standard library only).

`setrows.py <sets.tsv> <first object id> <budget> [split_v]`: reads the merge's verified sets (`sets_all.tsv`: id, key, …,
`set` as +, -, 0 over ∏ ℤ_a in lexicographic order, last factor fastest), checks each set exactly (length v, support k,
DD^(−1) = n + λ at 0 and λ elsewhere), writes `objects/O<n>.txt` and its index row in `objects/_objects.md`, and Lean modules
under `lean/SignedDifferenceSets/SetRows/`: sets with v < split_v grouped into `PartNN.lean` with Σ v² ≤ budget (one namespace
`SetRows.N<id>` per set, `isSDS_of_checkSet` by `decide +kernel`); larger sets one module `Big/N<id>.lean` each, their shifts in
ranges (`isSDS_of_checkSplit`). Settle lines go to `scratch/w19/settle-sets.tsv`; rows already `exists` (N7891) get the check
but no settle line (a correction for the user). Nothing is written on import.
"""
import csv
import math
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OBJ = ROOT / "objects"
OUT = ROOT / "lean" / "SignedDifferenceSets" / "SetRows"
NS = "SignedDifferenceSets.SetRows"
KEY = re.compile(r"SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)")
SUB = str.maketrans("0123456789", "₀₁₂₃₄₅₆₇₈₉")
SHIFT_OPS = 40_000  # v × (shifts per range) per kernel check of a split set (v = 301: 3.7 GB)
BIG_PER = 3  # split sets per module (each module loads its imports once, ~30 s)


def coords(i, shape):
    out = []
    for m in reversed(shape):
        out.append(i % m)
        i //= m
    return out[::-1]


def index(c, shape):
    i = 0
    for x, m in zip(c, shape):
        i = i * m + x
    return i


def check(word, shape, k, lam):
    v = math.prod(shape)
    assert len(word) == v and set(word) <= set("+-0")
    d = [1 if ch == "+" else -1 if ch == "-" else 0 for ch in word]
    assert sum(1 for x in d if x) == k
    cs = [coords(i, shape) for i in range(v)]
    for g in range(1, v):
        cg = cs[g]
        t = sum(d[x] * d[index([(a + b) % m for a, b, m in zip(cs[x], cg, shape)], shape)] for x in range(v) if d[x])
        assert t == lam, (g, t)
    return d


def masks(d):
    plus = minus = 0
    for i, x in enumerate(d):
        if x > 0:
            plus |= 1 << i
        elif x < 0:
            minus |= 1 << i
    return plus, minus


def header(title, doc, imports):
    imps = "".join(f"public import {m}\n" for m in imports)
    return f"module\n\n{imps}\n/-!\n# {title}\n\n{doc}\n-/\n\n@[expose] public section\n"


def set_block(rid, obj, shape, v, k, lam, plus, minus, ranges=None):
    group = " × ".join(f"ZMod {m}" for m in shape)
    pretty = " × ".join(f"C{str(m).translate(SUB)}" for m in shape)
    lam_l = f"({lam})" if lam < 0 else str(lam)
    body = f"""
namespace {NS}.{rid}

-- A literal cannot span lines.
set_option linter.style.longLine false in
/-- Object {obj}'s plus elements, as bits over the element numbers of `Indexed`. -/
def plus : ℕ := {plus:#x}

set_option linter.style.longLine false in
/-- Object {obj}'s minus elements, as bits over the element numbers of `Indexed`. -/
def minus : ℕ := {minus:#x}

/-- Object {obj}: the sign of each element. -/
def sds :
    {group} → SignType :=
  fun x => ofMasks plus minus (Indexed.equiv x)
"""
    if ranges is None:
        body += f"""
set_option maxRecDepth 100000 in
-- `decide +kernel` evaluates `checkSet`: the count and every shift's signed count.
theorem isSDS : IsSDS {k} {lam_l} sds :=
  isSDS_of_checkSet
    (G := {group})
    (P := plus) (N := minus) (by decide +kernel)
"""
    else:
        body += f"""
set_option maxRecDepth 100000 in
theorem count :
    countOk
      ({group})
      {k} plus minus = true := by
  decide +kernel
"""
        for i, (lo, hi) in enumerate(ranges):
            body += f"""
set_option maxRecDepth 100000 in
/-- Shifts {lo} to {hi - 1}. -/
theorem shifts{i + 1} :
    allFrom
      (shiftOk
        ({group})
        {lam_l} plus minus)
      {lo} {hi - lo} = true := by
  decide +kernel
"""
        joined = "".join(f"  have h := allFrom_append h shifts{i}\n" for i in range(2, len(ranges) + 1))
        body += f"""
theorem isSDS : IsSDS {k} {lam_l} sds := by
  have h := shifts1
{joined}  exact isSDS_of_checkSplit count h
"""
    body += f"""
/-- {rid}: {pretty} has a signed difference set
with parameters ({v}, {k}, {lam}). -/
theorem hasSDS :
    HasSDS ({group}) {k} {lam_l} :=
  ⟨sds, isSDS⟩

end {NS}.{rid}
"""
    return body


def main(src, first, budget, split_v=10**9):
    status = {r["id"]: r["status"] for r in csv.DictReader(open(ROOT / "instances.csv", encoding="utf-8"))}
    rows = sorted(csv.DictReader(open(src, encoding="utf-8"), delimiter="\t"), key=lambda r: int(r["id"][1:]))
    setcol = [c for c in rows[0] if c.startswith("set (")][0]
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / "Big").mkdir(exist_ok=True)
    index_rows, settle, small, big = [], [], [], []
    for j, r in enumerate(rows):
        rid, key = r["id"], r["key"]
        v, k, lam, ms = KEY.match(key).groups()
        v, k, lam, shape = int(v), int(k), int(lam), [int(x) for x in ms.split(",")]
        d = check(r[setcol], shape, k, lam)
        obj = f"O{first + j}"
        lines = [f"{'x'.join(f'C{m}' for m in shape)} ({v},{k},{lam})"]
        lines += [" ".join(map(str, coords(i, shape))) + (" +" if x > 0 else " -") for i, x in enumerate(d) if x]
        (OBJ / f"{obj}.txt").write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")
        src_round = r["set taken from"] or "the rounds"
        pretty = " × ".join(f"C{str(m).translate(SUB)}" for m in shape)
        index_rows.append(f"| {obj} | [{obj}.txt]({obj}.txt) | ({v}, {k}, {lam}) SDS in {pretty} | {rid} | round {src_round} "
                          f"(exploration 2026-11-15/17, merged set list; claimed by {r['set claimed by'] or '—'}) | 0 | "
                          f"`SetRows.{rid}.hasSDS` |")
        plus, minus = masks(d)
        item = (rid, obj, shape, v, k, lam, plus, minus)
        (big if v >= split_v else small).append(item)
        if status.get(rid) == "open":
            settle.append(f"{rid}\texists\t{obj} (set found in the 2026-11-15/17 rounds: {src_round}); checked in Lean, SetRows"
                          f"\t{NS}.{rid}.hasSDS")
    parts, cur, cost = [], [], 0
    for it in sorted(small, key=lambda t: t[3]):
        c = it[3] * it[3]
        if cur and cost + c > budget:
            parts.append(cur)
            cur, cost = [], 0
        cur.append(it)
        cost += c
    if cur:
        parts.append(cur)
    for n, part in enumerate(parts):
        words, lines_, line = [it[0] for it in part], [], "Sets"
        for w in words:
            if len(line) + len(w) + 2 > 98:
                lines_.append(line + ",")
                line = w
            else:
                line = f"{line} {w}" if line == "Sets" else f"{line}, {w}"
        lines_.append(line)
        text = header(f"Sets of the 2026-11-15/17 rounds, part {n}",
                      "\n".join(lines_) + "\n(objects `objects/O<n>.txt`), each checked by `checkSet`; generated by "
                      "`solver/setrows.py`.", ["SignedDifferenceSets.SetCheck"])
        text += "\n-- one kernel check at a time\nset_option Elab.async false\n"
        text += "".join(set_block(*it) for it in part)
        (OUT / f"Part{n:02d}.lean").write_text(text, encoding="utf-8", newline="\n")
    big = sorted(big, key=lambda t: t[3])
    for n in range(0, len(big), BIG_PER):
        group = big[n:n + BIG_PER]
        text = header(f"Large sets of the 2026-11-15/17 rounds, part {n // BIG_PER}",
                      f"Sets {', '.join(it[0] for it in group)}, each with its shifts checked in ranges\n"
                      f"of about {SHIFT_OPS} signed products; generated by `solver/setrows.py`.",
                      ["SignedDifferenceSets.SetCheckSplit"])
        text += "\n-- one kernel check at a time\nset_option Elab.async false\n"
        for it in group:
            v = it[3]
            per = max(1, SHIFT_OPS // v)
            text += set_block(*it, ranges=[(lo, min(v, lo + per)) for lo in range(0, v, per)])
        (OUT / "Big" / f"Part{n // BIG_PER:02d}.lean").write_text(text, encoding="utf-8", newline="\n")
    for f in list(OUT.glob("*.lean")) + list((OUT / "Big").glob("*.lean")):
        for i, line in enumerate(f.read_text(encoding="utf-8").splitlines()):
            assert len(line) <= 100 or line.startswith("def plus") or line.startswith("def minus"), (f, i, len(line))
    idx = OBJ / "_objects.md"
    idx.write_text(idx.read_text(encoding="utf-8").rstrip("\n") + "\n" + "\n".join(index_rows) + "\n", encoding="utf-8",
                   newline="\n")
    (ROOT / "scratch" / "w19").mkdir(parents=True, exist_ok=True)
    (ROOT / "scratch" / "w19" / "settle-sets.tsv").write_text("".join(s + "\n" for s in settle), encoding="utf-8", newline="\n")
    print(len(rows), "sets checked;", len(parts), "parts,", len(big), "big;", len(settle), "settle lines")


if __name__ == "__main__":
    main(sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]) if len(sys.argv) > 4 else 10**9)

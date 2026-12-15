"""Lean row theorems for the spectral decision on a cyclic group (A3, H118): `CyclicSearch.lean`.

`cycrows.py check <id> ...`: runs the search on the rows (the same levels, twists, cycles and tests as
`CyclicSearch.go`) and prints the verdict and its cost (kernel steps: propagation steps and leaf
test terms).
`cycrows.py write <targets> <folder> <part> [cap]`: rows from `targets` (lines `<id>`, or
`<id> <d0> <steps>` from an earlier check) whose search kills them within `cap` steps into lean/SignedDifferenceSets/<folder>/Part<NN>.lean (never
overwrites), one theorem per row through `not_hasSDS_of_cycSearch`.

Levels: every divisor d > 1 of v, increasing; t is an element of largest order in the decomposition
group mod d (t mod the q-free part of d a power of q, for every prime q | n), or 1 when that group is
trivial. Standard library only; Lean rechecks everything.
"""
import csv
import math
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
MAX_DECIDE = 24
KEY = re.compile(r"SDS\((\d+),(\d+),(-?\d+),\[(\d+)\]\)")


class Cap(Exception):
    pass


def prime_divisors(n):
    out, p = [], 2
    while p * p <= n:
        if n % p == 0:
            out.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        out.append(n)
    return out


def proper_divs(d):
    return [e for e in range(1, d) if d % e == 0]


def mult_order(t, d):
    if d == 1:
        return 1
    r, x = 1, t % d
    while x != 1 % d:
        x, r = x * t % d, r + 1
    return r


def decomp_ok(t, d, n):
    """`DecompTD n d t` with the full q-part of d: t mod (q-free part) a power of q."""
    for q in prime_divisors(n):
        qa = 1
        while d % (qa * q) == 0:
            qa *= q
        m = d // qa
        if m > 1 and not any(t % m == pow(q, e, m) for e in range(m)):
            return False
    return True


def level_t(d, n):
    best, bo = 1, 1
    for t in range(2, d):
        if math.gcd(t, d) == 1 and decomp_ok(t, d, n):
            o = mult_order(t, d)
            if o > bo:
                best, bo = t, o
    return best


def max_marked(c, x):
    return c if (c - x) % 2 == 0 else c - 1


def pimap(d, t, j, y):
    return t * ((y + d - j) % d) % d


def twists(d, t, d0):
    if t % d == 1:
        return [(1, 0)]
    if d == d0:
        return [(1, 0), (-1, 0)]
    return [(1, j) for j in range(d)] + [(-1, j) for j in range(d)]


def norm_levels(levels):
    """Levels where a translate can be normalised: t ≢ 1 and t − 1 a unit mod d."""
    return [d for d, t in levels if t % d != 1 and math.gcd(t + d - 1, d) == 1]


class Search:
    def __init__(self, v, k, lam, levels, cap, d0=0, cut=None):
        self.v, self.k, self.lam, self.levels, self.cap, self.d0 = v, k, lam, levels, cap, d0
        self.n = k - lam
        self.steps = 0
        self.cut, self.table = cut, []

    def tick(self, m=1):
        self.steps += m
        if self.steps > self.cap:
            raise Cap

    def leaf_ok(self, L, d, a):
        v, k, lam, n = self.v, self.k, self.lam, self.n
        self.tick(2 * d)
        mu = lam * (v // d)
        for dp in proper_divs(d):
            for e in range(dp):
                if sum(a[e + dp * w] for w in range(d // dp)) != L[dp][1][e]:
                    return False
        sa = sum(abs(x) for x in a)
        if not (sa <= k and (k - sa) % 2 == 0 and k <= sum(max_marked(v // d, x) for x in a)):
            return False
        self.tick(d * d)
        for g in range(d):
            if sum(a[e] * a[(e + g) % d] for e in range(d)) != (n if g == 0 else 0) + mu:
                return False
        return True

    def propagate(self, d, t, j, eps, B, C, y, ay, A):
        for _ in range(d):
            self.tick()
            z = pimap(d, t, j, y)
            num = eps * (d * ay - B[y]) + B[z]
            if num % d:
                return None
            az = num // d
            if A[z] is not None:
                return A if A[z] == az else None
            if abs(az) > C:
                return None
            A = A[:]
            A[z] = az
            y, ay = z, az
        return A

    def forced(self, L, d, y, A):
        for dp in proper_divs(d):
            self.tick()
            e = y % dp
            others = [e + dp * w for w in range(d // dp) if e + dp * w != y]
            if all(A[z] is not None for z in others):
                return L[dp][1][e] - sum(A[z] for z in others)
        return None

    def scan(self, d, t, j, eps, B, C, cont, y, A, L=None):
        while y < d and A[y] is not None:
            y += 1
        if y == d:
            return cont(A)
        f = self.forced(L, d, y, A)
        if f is not None:
            if abs(f) > C:
                return True
            A1 = A[:]
            A1[y] = f
            A2 = self.propagate(d, t, j, eps, B, C, y, f, A1)
            return A2 is None or self.scan(d, t, j, eps, B, C, cont, y + 1, A2, L)
        for c in range(-C, C + 1):
            A1 = A[:]
            A1[y] = c
            A2 = self.propagate(d, t, j, eps, B, C, y, c, A1)
            if A2 is not None and not self.scan(d, t, j, eps, B, C, cont, y + 1, A2, L):
                return False
        return True

    def go(self, i, L, Ll=None):
        if self.cut is not None and i == self.cut:
            self.table.append((dict(L), list(Ll)))
            return True
        if i == len(self.levels):
            return False
        d, t = self.levels[i]
        B = [sum(L[dp][0][e % dp] for dp in proper_divs(d)) for e in range(d)]
        self.tick(d * len(proper_divs(d)))
        C = min(self.v // d, math.isqrt(max(self.n + self.lam * (self.v // d), 0)))

        def cont(A):
            if not self.leaf_ok(L, d, A):
                return True
            L2 = dict(L)
            L2[d] = ([d * A[e] - B[e] for e in range(d)], A)
            return self.go(i + 1, L2, [(d, L2[d][0], list(A))] + (Ll or []))

        for eps, j in twists(d, t, self.d0):
            self.tick(d)
            if any((B[pimap(d, t, j, y)] - eps * B[y]) % d for y in range(d)):
                continue
            if not self.scan(d, t, j, eps, B, C, cont, 0, [None] * d, L):
                return False
        return True

    def run(self, s):
        return (self.go(0, {1: ([s], [s])}, [(1, [s], [s])]) and
                self.go(0, {1: ([-s], [-s])}, [(1, [-s], [-s])]))


def plan_entry(g, depth, Ld, Ll, budget):
    """How to prove the search from one configuration at `depth`: ('leaf', steps) when it fits
    `budget`, else ('cut', i, chunks) with the table after i more levels, else None."""
    S = Search(g["v"], g["k"], g["lam"], g["levels"], budget, g["d0"])
    try:
        if not S.go(depth, Ld, Ll):
            raise ValueError(f"{g['nid']}: a configuration survives")
        return ("leaf", S.steps)
    except Cap:
        pass
    for i in range(1, len(g["levels"]) - depth):
        S = Search(g["v"], g["k"], g["lam"], g["levels"], budget, g["d0"], depth + i)
        try:
            if not S.go(depth, Ld, Ll):
                raise ValueError(f"{g['nid']}: a configuration survives")
        except Cap:
            continue
        chunks = plan_table(g, depth + i, S.table, budget)
        if chunks is not None:
            return ("cut", i, chunks)
    return None


def plan_table(g, depth, table, budget):
    """Chunks of a table at `depth`: ('leaves', [Ll…]) within `budget`, or ('cut', Ll, i, chunks)."""
    chunks, cur, acc = [], [], 0
    for Ld, Ll in table:
        p = plan_entry(g, depth, Ld, Ll, budget)
        if p is None:
            return None
        if p[0] == "leaf":
            if cur and acc + p[1] > budget:
                chunks.append(("leaves", cur))
                cur, acc = [], 0
            cur.append(Ll)
            acc += p[1]
        else:
            if cur:
                chunks.append(("leaves", cur))
                cur, acc = [], 0
            chunks.append(("cut", Ll, p[1], p[2]))
    if cur:
        chunks.append(("leaves", cur))
    return chunks


def plan(g, budget, cap=None):
    """Split the search: the root cut depth whose top part fits `budget`, its table planned."""
    for i in range(1, len(g["levels"])):
        table, fits = [], True
        for s0 in (g["s"], -g["s"]):
            # each sign's top part is its own declaration
            S = Search(g["v"], g["k"], g["lam"], g["levels"], budget, g["d0"], i)
            try:
                if not S.go(0, {1: ([s0], [s0])}, [(1, [s0], [s0])]):
                    raise ValueError(f"{g['nid']}: survives")
            except Cap:
                fits = False
                break
            table += S.table
        if not fits:
            continue
        chunks = plan_table(g, i, table, budget)
        if chunks is not None:
            return dict(cut=i, chunks=chunks)
    return None


def row(table, nid):
    r = table[nid]
    m = KEY.fullmatch(r["key"])
    if not m or r["status"] != "open":
        return None
    v, k, lam = int(m[1]), int(m[2]), int(m[3])
    n = k - lam
    s2 = k + lam * (v - 1)
    s = math.isqrt(max(s2, 0))
    if n <= 0 or s * s != s2:
        return None
    levels = [(d, level_t(d, n)) for d in range(2, v + 1) if v % d == 0]
    return dict(nid=nid, v=v, k=k, lam=lam, n=n, s=s, levels=levels)


def check(g, cap):
    """The cheapest normalised level (or none): verdict and steps; sets g['d0']."""
    best = None
    for d0 in norm_levels(g["levels"])[::-1] + [0]:
        S = Search(g["v"], g["k"], g["lam"], g["levels"], cap if best is None else best[1], d0)
        try:
            res = "KILL" if S.run(g["s"]) else "survives"
        except Cap:
            continue
        if best is None or S.steps < best[1] or res != "KILL":
            best = (res, S.steps, d0)
        if res != "KILL":
            break
    if best is None:
        return "cap", cap
    g["d0"] = best[2]
    return best[0], best[1]


def lean_ints(xs):
    return "[" + ", ".join(str(x) for x in xs) + "]"


def lean_lower(Ll):
    return "[" + ", ".join(f"({d}, {lean_ints(P)}, {lean_ints(a)})" for d, P, a in Ll) + "]"


def theorem(g):
    name = g["nid"].lower()
    lv = ", ".join(f"({d}, {t})" for d, t in g["levels"])
    lam = f"({g['lam']})" if g["lam"] < 0 else str(g["lam"])
    head = (f"  not_hasSDS_of_cycSearch (v := {g['v']}) (k := {g['k']}) (lam := {lam}) "
            f"(s := {g['s']})" + chr(10) + f"    (d0 := {g['d0']})" + chr(10) +
            wrap(f"(levels := [{lv}])", "    ", "      "))
    pl = g.get("plan")
    if pl is None:
        doc = (f"/-- {g['nid']}: (v, k, λ) = ({g['v']}, {g['k']}, {g['lam']}), n = {g['n']}; levels "
               f"(d, t) = [{lv}]; {g['steps']} search steps. -/")
        return [f"""{wrap(doc)}
theorem {name}_not_hasSDS : ¬ HasSDS (ZMod {g['v']}) {g['k']} {lam} :=
{head}
    (by decide +kernel) (by decide +kernel) _
"""]
    out = []
    n_expr = f"((({g['k']} : ℕ) : ℤ) - {lam}).toNat"
    go_head = f"CyclicSearch.go {g['v']} {g['k']} {lam} {n_expr} {g['d0']}"

    def emit(prefix, lv_expr, chunks):
        tns, sns = [], []
        for c, ch in enumerate(chunks):
            tn, sn = f"{prefix}_T{c}", f"{prefix}_s{c}"
            stmt = wrap(f"{go_head} {lv_expr} L = true :=", "    ", "      ")
            if ch[0] == "leaves":
                body = "[" + ", ".join(lean_lower(Ll) for Ll in ch[1]) + "]"
                out.append(f"""def {tn} : List Lower :=
{wrap(body, "  ", "    ")}

theorem {sn} : ∀ L ∈ {tn},
{stmt}
  by decide +kernel
""")
            else:
                _, Ll, i, sub = ch
                out.append(f"""def {tn} : List Lower :=
{wrap("[" + lean_lower(Ll) + "]", "  ", "    ")}
""")
                sts, sss = emit(f"{prefix}_{c}", f"(List.drop {i} {lv_expr})", sub)
                ts = "[" + ", ".join(sts) + "]"
                ss = sss[0] if len(sss) == 1 else "⟨" + ", ".join(sss) + "⟩"
                out.append(f"""theorem {sn} : ∀ L ∈ {tn},
{stmt}
{wrap(f"forall_go_of_cut {i} {ts} (by decide +kernel) {ss}", "  ", "    ")}
""")
            tns.append(tn)
            sns.append(sn)
        return tns, sns

    tns, sns = emit(name, f"(List.drop {pl['cut']} [{lv}])", pl["chunks"])
    ts = "[" + ", ".join(tns) + "]"
    ss = sns[0] if len(sns) == 1 else "⟨" + ", ".join(sns) + "⟩"
    doc = (f"/-- {g['nid']}: (v, k, λ) = ({g['v']}, {g['k']}, {g['lam']}), n = {g['n']}; levels "
           f"(d, t) = [{lv}]; {g['steps']} search steps, cut after {pl['cut']} levels into "
           f"{len(out)} declarations. -/")
    out.append(f"""{wrap(doc)}
theorem {name}_not_hasSDS : ¬ HasSDS (ZMod {g['v']}) {g['k']} {lam} :=
{head}
    (by decide +kernel)
{wrap(f"(cycSearch_of_cut {pl['cut']} {ts} (by decide +kernel) (by decide +kernel) {ss}) _", "    ", "      ")}
""")
    return out


def wrap(text, first="", rest="", width=100):
    """Greedy wrap at spaces; `(by decide +kernel)` is never split."""
    text = text.replace("decide +kernel", "decide +kernel")
    lines, cur = [], first
    for w in text.split(" "):
        if not w:
            continue
        if len(cur) + len(w) + (cur.strip() != "") > width and cur.strip():
            lines.append(cur)
            cur = rest + w
        else:
            cur = cur + (" " if cur.strip() else "") + w
    lines.append(cur)
    return chr(10).join(lines).replace(" ", " ")


def load():
    return {r["id"]: r for r in csv.DictReader(open(ROOT / "instances.csv", encoding="utf-8"))}


def main():
    table = load()
    if sys.argv[1] == "check":
        cap = 10 ** 7
        for nid in sys.argv[2:]:
            g = row(table, nid)
            if g is None:
                print(nid, "not a cyclic open row")
                continue
            res, steps = check(g, cap)
            print(nid, g["v"], g["k"], g["lam"], g["levels"], g.get("d0"), res, steps, flush=True)
    elif sys.argv[1] == "write":
        path, folder, part = sys.argv[2], sys.argv[3], int(sys.argv[4])
        cap = int(sys.argv[5]) if len(sys.argv) > 5 else 2 * 10 ** 6
        budget = int(sys.argv[6]) if len(sys.argv) > 6 else 80000
        rows = []
        for line in open(path, encoding="utf-8"):
            f = line.split()
            if not f:
                continue
            g = row(table, f[0])
            if g is None:
                raise ValueError(f"{f[0]}: not a cyclic open row")
            if len(f) >= 3:
                # `<id> <d0> <steps>` from an earlier check (the kernel rechecks the kill)
                g["d0"], steps = int(f[1]), int(f[2])
            else:
                res, steps = check(g, cap)
                if res != "KILL":
                    raise ValueError(f"{f[0]}: {res} after {steps} steps")
            g["steps"] = steps
            if steps > budget:
                g["plan"] = plan(g, budget, 10 ** 8)
                if g["plan"] is None:
                    print(f"{g['nid']}: no split within {budget} steps, left out", flush=True)
                    continue
            rows.append(g)
            print(f"{g['nid']}: {steps} steps", flush=True)
        out = ROOT / "lean" / "SignedDifferenceSets" / folder / f"Part{part:02d}.lean"
        if out.exists():
            raise FileExistsError(out)
        out.parent.mkdir(exist_ok=True)
        items = [t for g in rows for t in theorem(g)]
        # the kernel's memory grows over a module's declarations: at most MAX_DECIDE kernel
        # searches per module, earlier slices in chained modules Part<NN>a, b, … (each imports the
        # one before), the row theorems in Part<NN>
        groups, cur = [], []
        for t in items[:-1]:
            if cur and sum(x.count("decide +kernel") for x in cur) + t.count("decide +kernel") > MAX_DECIDE:
                groups.append(cur)
                cur = []
            cur.append(t)
        if cur and sum(x.count("decide +kernel") for x in cur) + items[-1].count("decide +kernel") > MAX_DECIDE:
            groups.append(cur)
            cur = []
        groups.append(cur + [items[-1]])
        names = [f"Part{part:02d}{chr(97 + i)}" for i in range(len(groups) - 1)] + [f"Part{part:02d}"]
        for i, (gr, nm) in enumerate(zip(groups, names)):
            imp = (f"SignedDifferenceSets.{folder}.{names[i - 1]}" if i > 0
                   else "SignedDifferenceSets.CyclicSearch")
            what = ("the row theorems" if i == len(groups) - 1 else f"slices {i + 1} of {len(groups) - 1}")
            text = f"""module

public import {imp}

/-!
# Rows killed by the spectral decision on a cyclic group (A3, H118), part {part:02d}: {what}

{wrap(f"{len(rows)} open rows ({rows[0]['nid']} to {rows[-1]['nid']}), each closed by "
       f"`not_hasSDS_of_cycSearch`: the coset sums level by level over the divisors of v, Kronecker "
       f"descent on each level's primitive part (generated by `solver/cycrows.py`).")}
-/

@[expose] public section

namespace SignedDifferenceSets.{folder}

open CyclicSearch

set_option maxRecDepth 100000
set_option Elab.async false

{chr(10).join(re.sub(r'(?m)^(/--|theorem )', lambda m: 'set_option maxHeartbeats 0 in' + chr(10) +
    '-- the kernel checks a search of up to ~100k steps here' + chr(10) + m.group(1), t, count=1) if re.search(r'(?m)^theorem ', t) else t for t in gr)}
end SignedDifferenceSets.{folder}
"""
            (out.parent / f"{nm}.lean").write_text(text, encoding="utf-8", newline=chr(10))
        print(f"{out.name}: {len(rows)} rows, {sum(g['steps'] for g in rows)} steps")


if __name__ == "__main__":
    main()

"""RL rows (hand-over H127/H147): a rigid image on a quotient Grp ds and its lift to Grp hs, checked by
`RigidLift.not_hasSDS_of_rigidRow` (`LiftFibre.fibSearch`, one job per sign and fixed point).

`rigidrows.py plan <rows.tsv> [cap]`: for each open row, every aligned pair (hs, ds) with Grp ds = Grp hs over a
prime index, |Grp hs| prime to n = q², the primes of q self-conjugate on Grp ds and |Grp ds| > 1; runs the mirror of the
Lean search (`FibSearch`: CosetSearch's classes, values and cuts, plus the fibre cut) on every job and prints the
cheapest pair that kills the row. `rigidrows.py write <plan.tsv> <first part> <long.tsv>` writes
lean/SignedDifferenceSets/RigidRows/Part<NN>.lean for rows whose jobs all fit one declaration. Standard library only;
Lean rechecks everything.
"""
import csv
import itertools
import math
import re
import sys
from pathlib import Path

import slicemods
from a7rows import (Search, cycles, digits, insertion_sort, keep_n, lean_int, lean_list, mm_n,
                    ndist, number, span_n, wrap)
from orbitrows import generator

ROOT = Path(__file__).resolve().parent.parent
OUT_DIR = ROOT / "lean" / "SignedDifferenceSets" / "RigidRows"
KEY = re.compile(r"SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)")
DECL_CAP = 2_000   # nodes per declaration (~0.4 MB and ~10 ms per node over the 3.6 GB import)
PART_CAP = 60_000  # nodes per part file (~10 min of kernel)
LONG_CAP = 3_000_000  # rows above this go to the long list


def primes(n):
    return [p for p in range(2, n + 1) if n % p == 0 and all(p % r for r in range(2, int(p ** 0.5) + 1))]


def selfconj_on(p, ds):
    N = math.prod(ds)
    return any(all((p ** i + 1) % d == 0 for d in ds) for i in range(1, N + 1))


class FibSearch(Search):
    """`LiftFibre.fibSearch` node for node on Grp hs with fibres over Grp ds and targets `tgt`."""

    def __init__(self, hs, ds, ct, k, lam, t, s, tgt, js):
        super().__init__(hs, ct, k, lam, t, s)
        v = math.prod(hs)
        lab, _, _ = cycles(hs, t)
        q = [number([a % d for a, d in zip(digits(y, hs), ds)], ds) for y in range(v)]
        self.incs = [[sum(1 for y in range(v) if lab[y] == r and q[y] == j) for j in js] for r, _ in self.cls]
        self.tgt = list(tgt)

    def root(self):
        cnt0 = [sum(row[j] for row in self.incs) for j in range(len(self.tgt))]
        return (0, sum(z for _, z in self.cls), [], 0, 0, 0, 0, list(self.tgt), cnt0)

    def children(self, node):
        """The uncut children in `fibFrontier`'s order (values low to high)."""
        i, rem, pre, su, sq, ab, mm, res, cnt = node
        C, z, a = self.c, self.cls[i][1], self.incs[i]
        lo, m = span_n(C, self.ST, z, rem, su)
        for u in range(lo, lo + m):
            if not keep_n(C, self.QN, self.ST, z, rem, su, sq, u):
                continue
            x = u - C
            res2 = [r - c * x for r, c in zip(res, a)]
            cnt2 = [r - c for r, c in zip(cnt, a)]
            if any(abs(r) > C * c for r, c in zip(res2, cnt2)):
                continue
            d = ndist(C, u)
            yield (i + 1, max(rem - z, 0), pre + [u], su + z * u, sq + z * d * d, ab + z * d,
                   mm + z * mm_n(C, u), res2, cnt2)

    def frontier(self, node, d):
        if d == 0 or node[0] == self.r:
            return [node]
        return [n for ch in self.children(node) for n in self.frontier(ch, d - 1)]

    def run_node(self, node, cap):
        st = [0]

        def go(nd):
            st[0] += 1
            if st[0] > cap:
                raise OverflowError
            if nd[0] == self.r:
                _, _, pre, su, sq, ab, mm, _, _ = nd
                k = self.k
                if not (su == self.ST and sq == self.QN and ab <= k and k <= mm and (k - ab) % 2 == 0):
                    return True
                xs = [u - self.c for u in pre]
                return any(self.corr(W, xs) != self.T for W in self.Ws)
            return all(go(ch) for ch in self.children(nd))
        return go(node), st[0]

    def run_fib(self, cap):
        st = [0]
        C = self.c

        def go(i, rem, pre, su, sq, ab, mm, res, cnt):
            st[0] += 1
            if st[0] > cap:
                raise OverflowError
            if i == self.r:
                k = self.k
                if not (su == self.ST and sq == self.QN and ab <= k and k <= mm and (k - ab) % 2 == 0):
                    return True
                xs = [u - C for u in pre]
                return any(self.corr(W, xs) != self.T for W in self.Ws)
            z, a = self.cls[i][1], self.incs[i]
            lo, m = span_n(C, self.ST, z, rem, su)
            for u in range(lo, lo + m):
                if not keep_n(C, self.QN, self.ST, z, rem, su, sq, u):
                    continue
                x = u - C
                res2 = [r - c * x for r, c in zip(res, a)]
                cnt2 = [r - c for r, c in zip(cnt, a)]
                if any(abs(r) > C * c for r, c in zip(res2, cnt2)):
                    continue
                d = ndist(C, u)
                if not go(i + 1, max(rem - z, 0), pre + [u], su + z * u, sq + z * d * d, ab + z * d,
                          mm + z * mm_n(C, u), res2, cnt2):
                    return False
            return True
        cnt0 = [sum(row[j] for row in self.incs) for j in range(len(self.tgt))]
        ok = go(0, sum(z for _, z in self.cls), [], 0, 0, 0, 0, list(self.tgt), cnt0)
        return ok, st[0]


def orbit_reps(ds, t):
    """One fibre per cycle of x ↦ t x on Grp ds (its smallest number), increasing: the tracked fibres."""
    N = math.prod(ds)
    seen, reps = [False] * N, []
    for x in range(N):
        if seen[x]:
            continue
        reps.append(x)
        y = x
        while not seen[y]:
            seen[y] = True
            y = number([a * t % d for a, d in zip(digits(y, ds), ds)], ds)
    return reps


def jobs(row, hs, ds):
    """The certificate's jobs (sign, b, fixed point, targets on the tracked fibres), as `rigidCover` needs."""
    v, k, lam, ms = row
    n, q = k - lam, math.isqrt(k - lam)
    N = math.prod(ds)
    s = math.isqrt(k + lam * (v - 1))
    t = generator(hs, n)
    out = []
    for eps in (1, -1):
        if (s - eps * q) % N:
            continue
        b = (s - eps * q) // N
        for h0 in range(N):
            if number([a * t % d for a, d in zip(digits(h0, ds), ds)], ds) != h0:
                continue
            out.append((eps, b, h0, [b + eps * q if j == h0 else b for j in orbit_reps(ds, t)]))
    return t, s, out


def pairs(ms, n, q):
    """Aligned pairs (hs, ds): hs ∣ ms factorwise, ds = hs with one factor divided by a prime."""
    divs = [[d for d in range(1, m + 1) if m % d == 0] for m in ms]
    for hs in itertools.product(*divs):
        hs = list(hs)
        if math.gcd(math.prod(hs), n) != 1:
            continue
        for i, h in enumerate(hs):
            for r in primes(h):
                ds = hs[:i] + [h // r] + hs[i + 1:]
                if math.prod(ds) > 1 and all(selfconj_on(p, ds) for p in primes(q)):
                    yield hs, ds


def plan(rows_path, cap):
    table = {r["id"]: r for r in csv.DictReader(open(ROOT / "instances.csv", encoding="utf-8"))}
    ids = [r["id"] for r in csv.DictReader(open(rows_path, encoding="utf-8"), delimiter="\t")]
    for rid in ids:
        if table[rid]["status"] != "open":
            continue
        v, k, lam, ms = KEY.fullmatch(table[rid]["key"]).groups()
        v, k, lam, ms = int(v), int(k), int(lam), [int(x) for x in ms.split(",")]
        n, q = k - lam, math.isqrt(k - lam)
        if q * q != n or q == 0:
            print(rid, "n not a square", flush=True)
            continue
        best = None
        for hs, ds in pairs(ms, n, q):
            if math.prod(hs) > 200:
                continue
            ct = v // math.prod(hs)
            t, s, js = jobs((v, k, lam, ms), hs, ds)
            total, ok = 0, True
            for eps, b, h0, tgt in js:
                try:
                    good, nodes = FibSearch(hs, ds, ct, k, lam, t, s, tgt, orbit_reps(ds, t)).run_fib(cap)
                except OverflowError:
                    good, nodes = False, cap
                total += nodes
                if not good:
                    ok = False
                    break
            if ok and (best is None or total < best[0]):
                best = (total, hs, ds, ct, t, s, len(js))
        if best is None:
            print(rid, "no pair kills within the cap", flush=True)
        else:
            total, hs, ds, ct, t, s, nj = best
            c = v // math.prod(ds)
            print(f"{rid}\t{lean_list(ms)}\t{lean_list(hs)}\t{lean_list(ds)}\t{c}\t{ct}\t{k}\t{lam}\t{q}\t{t}\t{s}\t{nj}\t{total}",
                  flush=True)


def split(S):
    """Depth and cuts so that every slice of the frontier costs at most DECL_CAP nodes."""
    for d in range(1, S.r + 1):
        nodes = S.frontier(S.root(), d)
        costs = [S.run_node(nd, 10 ** 9)[1] for nd in nodes]
        if max(costs, default=0) > DECL_CAP:
            continue
        cuts, acc = [0], 0
        for i, c in enumerate(costs):
            if acc + c > DECL_CAP and i > cuts[-1]:
                cuts.append(i)
                acc = 0
            acc += c
        cuts.append(len(nodes))
        return d, cuts
    raise ValueError("no depth splits the job")


def write(plan_path, first, long_path):
    table = {r["id"]: r for r in csv.DictReader(open(ROOT / "instances.csv", encoding="utf-8"))}
    rows, long = [], []
    for line in open(plan_path, encoding="utf-8"):
        f = line.rstrip("\n").split("\t")
        if len(f) < 13 or table[f[0]]["status"] != "open":
            continue
        rid = f[0]
        ms, hs, ds = ([int(x) for x in y.strip("[]").split(",")] for y in f[1:4])
        c, ct, k, lam, q, t, s = (int(x) for x in f[4:11])
        total = int(f[12])
        (long if total > LONG_CAP else rows).append((total, rid, ms, hs, ds, c, ct, k, lam, q, t, s))
    rows.sort()
    parts, cur, acc = [], [], 0
    for r in rows:
        if cur and acc + r[0] > PART_CAP:
            parts.append(cur)
            cur, acc = [], 0
        cur.append(r)
        acc += r[0]
    if cur:
        parts.append(cur)
    OUT_DIR.mkdir(exist_ok=True)
    settle = []
    for jp, part in enumerate(parts):
        num = first + jp
        path = OUT_DIR / f"Part{num:02d}.lean"
        if path.exists():
            raise FileExistsError(path)
        body = []
        for total, rid, ms, hs, ds, c, ct, k, lam, q, t, s in part:
            name = rid.lower()
            v = math.prod(ms)
            _, _, js = jobs((v, k, lam, ms), hs, ds)
            js_l = lean_list(orbit_reps(ds, t))
            data = f"{lean_list(hs)} {lean_list(ds)} {js_l} {ct} {k} {lean_int(lam)} {t} {s}"
            jl, proofs = [], []
            for j, (eps, b, h0, tgt) in enumerate(js):
                tg = f"({js_l}.map (rigidG {lean_int(b)} {lean_int(eps * q)} {h0}))"
                jl.append(f"({h0}, {lean_int(b)}, {lean_int(eps * q)})")
                S = FibSearch(hs, ds, ct, k, lam, t, s, tgt, orbit_reps(ds, t))
                ok, nodes = S.run_node(S.root(), 10 ** 9)
                assert ok, (rid, j)
                if nodes <= DECL_CAP:
                    body.append(f"theorem {name}_job{j} : fibRow {data}\n    {tg} = true := by\n"
                                f"  decide +kernel\n")
                else:
                    d, cuts = split(S)
                    for i, (a0, b0) in enumerate(zip(cuts, cuts[1:])):
                        body.append(f"theorem {name}_job{j}_slice{i} : fibSlice {data}\n    {tg} {d} {a0} {b0} = true := by\n"
                                    f"  decide +kernel\n")
                    chain = "".join(f"      .cons {name}_job{j}_slice{i} <|\n" for i in range(len(cuts) - 1))
                    body.append(f"theorem {name}_job{j} : fibRow {data}\n    {tg} = true :=\n"
                                f"  fibRow_of_slices (d := {d})\n{wrap(lean_list(cuts[1:]), '    ', '      ')}\n"
                                f"    (by decide +kernel) <|\n{chain}      .single\n")
                proofs.append(f"{name}_job{j}")
            grp = " × ".join(f"ZMod {m}" for m in ms)
            jobs_txt = "[" + ", ".join(jl) + "]"
            chain = "".join(f".cons {pr} <| " for pr in proofs) + ".nil"
            hd = " × ".join(f"ZMod {d}" for d in ds if d > 1)
            ht = " × ".join(f"ZMod {h}" for h in hs if h > 1)
            doc = f"{rid}: rigid image on {hd} (q = {q}), lift to {ht} (x ↦ {t}x); {len(js)} job{'s' if len(js) != 1 else ''}, {total} nodes"
            body.append(f"{wrap(f'/-- {doc}. -/', '', '')}\n"
                        f"theorem {name}_not_hasSDS : ¬ HasSDS ({grp}) {k} {lean_int(lam)} :=\n"
                        f"  not_hasSDS_of_rigidRow (ms := {lean_list(ms)}) (hs := {lean_list(hs)}) (ds := {lean_list(ds)})\n"
                        f"    (c := {c}) (ct := {ct}) (q := {q}) (t := {t}) (s := {s}) (js := {js_l})\n"
                        f"{wrap(f'(jobs := {jobs_txt})', '    ', '      ')}\n"
                        f"    (by decide +kernel) (by decide +kernel)\n"
                        f"{wrap(f'({chain})', '    ', '      ')} _\n")
            settle.append(f"{rid}\tnone\tRL (O2's rigidity lemma and lift; Review R60); checked in Lean, RigidRows "
                          f"Part{num:02d}\tSignedDifferenceSets.RigidRows.{name}_not_hasSDS")
        intro = wrap(f"{len(part)} open rows ({', '.join(r[1] for r in part)}), each closed by "
                     f"`not_hasSDS_of_rigidRow` (generated by `solver/rigidrows.py`).", "", "")
        text = ("module\n\npublic import SignedDifferenceSets.RigidLift\n\n/-!\n"
                f"# Rows killed by a rigid image and its lift (RL), part {num:02d}\n\n{intro}\n-/\n\n"
                "@[expose] public section\n\nnamespace SignedDifferenceSets.RigidRows\n\n"
                "open LiftFibre\n\nset_option maxRecDepth 100000\n\n-- one kernel check at a time\n"
                "set_option Elab.async false\n\n" + "\n".join(body) + "\nend SignedDifferenceSets.RigidRows\n")
        path.write_text(text, encoding="utf-8", newline="\n")
        slicemods.split(path)
        print(f"Part{num:02d}: {len(part)} rows")
    (ROOT / "scratch" / "mf" / "settle-rl.tsv").write_text("".join(x + "\n" for x in settle), encoding="utf-8",
                                                          newline="\n")
    Path(long_path).write_text("".join(f"{r[1]}\t{r[0]}\n" for r in long), encoding="utf-8", newline="\n")
    for f in OUT_DIR.glob("*.lean"):
        for i, line in enumerate(f.read_text(encoding="utf-8").splitlines()):
            assert len(line) <= 100, (f, i, len(line))


if __name__ == "__main__":
    sys.setrecursionlimit(100000)
    if sys.argv[1] == "plan":
        plan(sys.argv[2], int(sys.argv[3]) if len(sys.argv) > 3 else 2_000_000)
    elif sys.argv[1] == "write":
        write(sys.argv[2], int(sys.argv[3]), sys.argv[4])

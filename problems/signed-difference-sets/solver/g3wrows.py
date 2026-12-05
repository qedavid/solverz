"""Rows of family G3 settled by rule W (`not_hasSDS_of_wRow`, SliceWeights.lean, R77).

Reads the ideator's per-row table (`scratch/ideator/g3/allopen.tsv`), keeps the rows marked T1 or
T1+T2+T5 that rule P does not take, picks a prime p (p ∥ n, p ∥ v, p < v/p + 2) and C51's multiplier t on
ZMod p (odd order, a power of every prime q ∣ n other than p; t = 1 when none), replays the W
search (`wCheck`) in Python and writes the rows it closes within NODE_CAP nodes to
`lean/SignedDifferenceSets/G3WRows/PartNN.lean`, with settle lines (G3/G7 →
`scratch/w19/settle-g3w.tsv`, undecided → `scratch/w19/settle-g3w-new.tsv`) and the rest to
`scratch/w19/g3w/long.tsv`. The replay is untrusted; the kernel checks every row.
Usage: python solver/g3wrows.py
"""
import math
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / 'scratch/ideator/g3/allopen.tsv'
OUT = ROOT / 'lean/SignedDifferenceSets/G3WRows'
PER_PART = 12
NODE_CAP = 1_000_000


def primes(n):
    r, d = [], 2
    while d * d <= n:
        if n % d == 0:
            r.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        r.append(n)
    return r


def order(a, m):
    x, o = a % m, 1
    while x != 1:
        x = x * a % m
        o += 1
    return o


def c51_t(p, n):
    """The t ≠ 1 of largest odd order in (ZMod p)ˣ lying in ⟨q⟩ for every prime q ∣ n, q ≠ p."""
    best = None
    for t in range(2, p):
        r = order(t, p)
        if r % 2 == 0:
            continue
        if all(q == p or any(pow(q, e, p) == t for e in range(p)) for q in primes(n)):
            if best is None or r > best[1]:
                best = (t, r)
    return best


def classes(p, t):
    """Cycles of x ↦ t x on 0..p−1 as (root, size, members), largest first (stable)."""
    seen, cls = set(), []
    for y in range(p):
        if y in seen:
            continue
        orb, x = [], y
        while x not in orb:
            orb.append(x)
            x = x * t % p
        seen |= set(orb)
        cls.append((y, len(orb), orb))
    cls.sort(key=lambda c: -c[1])
    return cls


def ok_b(p, m, nv, d, kk):
    """`okB`: admissible weight (`okK`) within B1's defect budget."""
    return (d <= kk <= m and (kk + d) % 2 == 0 and (m * kk - d * d) % p == 0
            and max(m * kk - d * d, 0) // p <= (m - 1) * min(nv, 2 * kk // p))


def k_bounds(x, m, p, nv):
    ks = [kk for kk in range(m + 1) if ok_b(p, m, nv, abs(x), kk)]
    return (ks[0], ks[-1]) if ks else None


def w_search(p, m, k, lam, s, t, cap):
    """Replay of `wCheck`: (dead, nodes); raises RuntimeError past `cap` nodes."""
    C, QN, T = m, k + lam * (m - 1), lam * m
    nv = (k - lam) // p
    cls = classes(p, t)
    lab = {y: r for (r, z, orb) in cls for y in orb}
    nodes, vals = [0], {}

    def leaf():
        f = [vals[lab[y]] for y in range(p)]
        if any(sum(f[y] * f[(y + g) % p] for y in range(p)) != T for g in range(1, p)):
            return True
        lo = hi = 0
        for x in f:
            b = k_bounds(x, m, p, nv)
            if b is None:
                return True
            lo, hi = lo + b[0], hi + b[1]
        return not (lo <= k <= hi and (k - lo) % (2 * p) == 0)

    def rec(i, rem, su, sq, ab, mm):
        nodes[0] += 1
        if nodes[0] > cap:
            raise RuntimeError('cap')
        if i == len(cls):
            if su == s and sq == QN and ab <= k and k <= mm and (k - ab) % 2 == 0:
                return leaf()
            return True
        r, z, _ = cls[i]
        R, ok = rem - z, True
        for x in range(-C, C + 1):
            su2, sq2 = su + z * x, sq + z * x * x
            if sq2 > QN or abs(s - su2) > C * R or (s - su2) ** 2 > R * (QN - sq2):
                continue
            vals[r] = x
            mmx = C if (C - x) % 2 == 0 else C - 1
            if not rec(i + 1, R, su2, sq2, ab + z * abs(x), mm + z * mmx):
                ok = False
        return ok

    return rec(0, p, 0, 0, 0, 0), nodes[0], len(cls)


def rows():
    out, long = [], []
    for line in SRC.read_text(encoding='utf-8').splitlines():
        f = line.split('\t')
        if f[4] not in ('T1', 'T1+T2+T5'):
            continue
        mt = re.match(r'SDS\((\d+),(\d+),(-?\d+),\[([\d, ]+)\]\)', f[1])
        v, k, lam = int(mt.group(1)), int(mt.group(2)), int(mt.group(3))
        inv = [int(x) for x in mt.group(4).split(',')]
        n = k - lam
        cand = [p for p in primes(v) if p != 2 and n % p == 0 and n % (p * p) != 0
                and v % (p * p) != 0]
        if any(p >= v // p + 2 and v // p >= 3 for p in cand):
            continue  # rule P (G3Rows)
        s = math.isqrt(k + lam * (v - 1))
        assert s * s == k + lam * (v - 1)
        best = None
        for p in cand:
            m = v // p
            tr = c51_t(p, n) or (1, 1)
            try:
                dead, nodes, ncls = w_search(p, m, k, lam, s, tr[0], NODE_CAP)
            except RuntimeError:
                continue
            if dead and (best is None or nodes < best[3]):
                best = (p, m, tr, nodes, ncls)
        if best is None:
            long.append((f[0], f[3], v, k, lam, inv))
        else:
            out.append((f[0], f[3], v, k, lam, inv, s) + best)
    return out, long


def gtype(inv):
    return ' × '.join(f'ZMod {x}' for x in inv)


def lit(z):
    return f'({z})' if z < 0 else str(z)


def part(num, chunk):
    ids = ', '.join(r[0] for r in chunk)
    s = [
        'module', '', 'public import SignedDifferenceSets.SliceWeights', '', '/-!',
        f'# Rows killed by rule W of family G3 (R77), part {num:02d}', '',
        ids + '.', '',
        'A prime `p ∥ n` with `|G| = p m`, `p ∤ m`: the contraction to `ZMod p`, fixed by C51\'s `t`',
        '(or `t = 1`), admits no slice weights within the B1 defect budget',
        '(`not_hasSDS_of_wRow`). Generated by `solver/g3wrows.py`.', '-/', '',
        '@[expose] public section', '', 'namespace SignedDifferenceSets.G3WRows', '',
        'set_option maxRecDepth 100000', '']
    for rid, fam, v, k, lam, inv, sv, p, m, (t, r), nodes, ncls in chunk:
        name = rid.lower()
        s += [
            f'/-- {rid}: no SDS ({v}, {k}, {lam}) in `{gtype(inv)}` (rule W, p = {p}, m = {m},',
            f'x ↦ {t}x, {ncls} classes, {nodes} nodes). -/',
            f'theorem {name}_not_hasSDS : ¬ HasSDS ({gtype(inv)}) {k} {lit(lam)} :=',
            f'  not_hasSDS_of_wRow (p := {p}) (m := {m}) (t := {t}) (r := {r}) (s := {sv})'
            ' (by simp)',
            '    (by decide +kernel) (by decide +kernel)', '']
    s += ['end SignedDifferenceSets.G3WRows', '']
    return '\n'.join(s)


def main():
    rs, long = rows()
    OUT.mkdir(parents=True, exist_ok=True)
    settle, settle_new = [], []
    for i in range(0, len(rs), PER_PART):
        num = 1 + i // PER_PART
        chunk = rs[i:i + PER_PART]
        (OUT / f'Part{num:02d}.lean').write_text(part(num, chunk), encoding='utf-8')
        for r in chunk:
            rid, fam, p = r[0], r[1], r[7]
            line = (f'{rid}\tnone\tG3 rule W (S slice weights vs the contraction to ZMod {p}, '
                    f'p ∥ n; R77); G3WRows Part{num:02d}\t'
                    f'SignedDifferenceSets.G3WRows.{rid.lower()}_not_hasSDS')
            (settle if fam in ('G3', 'G7') else settle_new).append(line)
    (ROOT / 'scratch/w19/settle-g3w.tsv').write_text('\n'.join(settle) + '\n', encoding='utf-8')
    (ROOT / 'scratch/w19/settle-g3w-new.tsv').write_text('\n'.join(settle_new) + '\n',
                                                         encoding='utf-8')
    (ROOT / 'scratch/w19/g3w/long.tsv').write_text(
        ''.join(f'{r[0]}\t{r[1]}\tSDS({r[2]},{r[3]},{r[4]},{r[5]})\n' for r in long),
        encoding='utf-8')
    print(len(rs), 'rows;', len(settle), 'G3/G7;', len(settle_new), 'undecided;', len(long),
          'long')


if __name__ == '__main__':
    main()

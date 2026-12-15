"""Rows of family G3 settled by rule T6 (`not_hasSDS_of_rRow`, SliceOrbits.lean, R77).

Reads the ideator's per-row table (`scratch/ideator/g3/allopen.tsv`), keeps the rows marked T6 and
N62969, and per row picks a prime p (p ∥ n, p ∥ v), C51's multiplier t on ZMod p (as
`solver/g3wrows.py`) and R's multiplier u (u ≡ 1 mod p, u ≡ p^f modulo gcd(m, lcm of the
factors), u ≡ q^e modulo every factor for each other prime q ∣ n, u of largest order on V). It
replays the W search with T6's admissible weights (`okT`: okB and the reach mask of the u-cycles on
V) in Python and writes the rows it closes within NODE_CAP nodes to
`lean/SignedDifferenceSets/G3RRows/PartNN.lean` (rows above SOLO_NODES alone in their part), with
settle lines (G3/G7 → `scratch/w19/settle-g3t6.tsv`, undecided → `scratch/w19/settle-g3t6-new.tsv`);
the rest go to `scratch/w19/g3r/long.tsv`. The replay is untrusted; the kernel checks every row.
Usage: python solver/g3rrows.py
"""
import itertools
import math
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / 'solver'))
import g3wrows as W  # noqa: E402

SRC = ROOT / 'scratch/ideator/g3/allopen.tsv'
OUT = ROOT / 'lean/SignedDifferenceSets/G3RRows'
PER_PART = 8
SOLO_NODES = 50_000
SPLIT_NODES = 150_000  # rows above: one slab file per ~SLAB_NODES nodes (`SliceOrbitsSplit.lean`)
SLAB_NODES = 48_000
NODE_CAP = 1_000_000
EXTRA = ('N62969',)


def lcm_all(ms):
    e = 1
    for d in ms:
        e = e * d // math.gcd(e, d)
    return e


def find_u(p, m, ms, n):
    """R's u of largest order on V, with its order and f; None if a prime q ∣ n/p divides p m."""
    e_v = math.gcd(m, lcm_all(ms))
    qs = [q for q in W.primes(n) if q != p]
    if any((p * m) % q == 0 for q in qs):
        return None
    pf = {}
    for f in range(e_v + 1):
        pf.setdefault(pow(p, f, e_v), f)
    best = None
    for u in range(1, p * m):
        if u % p != 1 or math.gcd(u, p * m) != 1 or u % e_v not in pf:
            continue
        if not all(any(all(u % d == pow(q, e, d) for d in ms) for e in range(p * m)) for q in qs):
            continue
        o = W.order(u, e_v) if e_v > 1 else 1
        if best is None or o > best[1]:
            best = (u, o, pf[u % e_v])
    return best


def v_cycles(ms, m, u):
    """Sizes of the cycles of y ↦ u y on V = {x : m x = 0} in ZMod ms[0] × …."""
    pts = [x for x in itertools.product(*[range(d) for d in ms])
           if all(m * c % d == 0 for c, d in zip(x, ms))]
    seen, sizes = set(), []
    for x in pts:
        if x in seen:
            continue
        orb, y = [], x
        while y not in orb:
            orb.append(y)
            y = tuple(u * c % d for c, d in zip(y, ms))
        seen |= set(orb)
        sizes.append(len(orb))
    return sizes


def reach(sizes):
    r = {(0, 0)}
    for z in sizes:
        r = r | {(a + z, b) for a, b in r} | {(a, b + z) for a, b in r}
    return r


def t6_search(p, m, k, lam, s, t, sizes, cap):
    """Replay of `wCheckG` with `okT`: (dead, nodes, classes)."""
    rch, nv = reach(sizes), (k - lam) // p

    def ok_t(d, kk):
        return W.ok_b(p, m, nv, d, kk) and (((kk + d) // 2, (kk - d) // 2) in rch
                                             or ((kk - d) // 2, (kk + d) // 2) in rch)

    def bounds(x, m_, p_, nv_):
        ks = [kk for kk in range(m + 1) if ok_t(abs(x), kk)]
        return (ks[0], ks[-1]) if ks else None

    saved, W.k_bounds = W.k_bounds, bounds
    try:
        return W.w_search(p, m, k, lam, s, t, cap)
    finally:
        W.k_bounds = saved


def top_profile(p, m, k, lam, s, t, sizes):
    """Nodes below each value u = x + m of the largest class (the order of `wCheckG`)."""
    rch, nv = reach(sizes), (k - lam) // p
    C, QN, T = m, k + lam * (m - 1), lam * m
    cls = W.classes(p, t)
    lab = {y: r for (r, z, orb) in cls for y in orb}
    vals, nodes = {}, [0]

    def ok_t(d, kk):
        return W.ok_b(p, m, nv, d, kk) and (((kk + d) // 2, (kk - d) // 2) in rch
                                             or ((kk - d) // 2, (kk + d) // 2) in rch)

    def rec(i, rem, su, sq):
        nodes[0] += 1
        if i == len(cls):
            return
        r, z, _ = cls[i]
        R_ = rem - z
        for x in range(-C, C + 1):
            su2, sq2 = su + z * x, sq + z * x * x
            if sq2 > QN or abs(s - su2) > C * R_ or (s - su2) ** 2 > R_ * (QN - sq2):
                continue
            vals[r] = x
            rec(i + 1, R_, su2, sq2)

    prof = []
    r, z, _ = cls[0]
    for x in range(-C, C + 1):
        nodes[0] = 0
        su2, sq2 = z * x, z * x * x
        R_ = p - z
        if not (sq2 > QN or abs(s - su2) > C * R_ or (s - su2) ** 2 > R_ * (QN - sq2)):
            vals[r] = x
            rec(1, R_, su2, sq2)
        prof.append(nodes[0])
    return prof


def cuts_of(prof):
    """Slabs [a, a + len) of u covering 0..len(prof)-1 with about SLAB_NODES nodes each."""
    out, a, acc = [], 0, 0
    for u, nn in enumerate(prof):
        if acc and acc + nn > SLAB_NODES:
            out.append((a, u - a))
            a, acc = u, 0
        acc += nn
    out.append((a, len(prof) - a))
    return out


def rows():
    out, long = [], []
    for line in SRC.read_text(encoding='utf-8').splitlines():
        f = line.split('\t')
        if f[4] != 'T6' and f[0] not in EXTRA:
            continue
        mt = re.match(r'SDS\((\d+),(\d+),(-?\d+),\[([\d, ]+)\]\)', f[1])
        v, k, lam = int(mt.group(1)), int(mt.group(2)), int(mt.group(3))
        ms = [int(x) for x in mt.group(4).split(',')]
        n = k - lam
        s = math.isqrt(k + lam * (v - 1))
        assert s * s == k + lam * (v - 1)
        best = None
        for p in W.primes(v):
            if p == 2 or n % p or n % (p * p) == 0 or v % (p * p) == 0:
                continue
            m = v // p
            fu = find_u(p, m, ms, n) if math.gcd(s, m) == 1 else None
            if fu is None:
                continue
            sizes = v_cycles(ms, m, fu[0])
            tr = W.c51_t(p, n) or (1, 1)
            try:
                dead, nodes, ncls = t6_search(p, m, k, lam, s, tr[0], sizes, NODE_CAP)
            except RuntimeError:
                continue
            if dead and (best is None or nodes < best[5]):
                best = (p, m, tr, fu, len(sizes), nodes, ncls)
        if best is None:
            long.append((f[0], f[3], v, k, lam, ms))
        else:
            out.append((f[0], f[3], v, k, lam, ms, s) + best)
    return out, long


def gtype(ms):
    return ' × '.join(f'ZMod {x}' for x in ms)


def lit(z):
    return f'({z})' if z < 0 else str(z)


def part(num, chunk):
    ids = ', '.join(r[0] for r in chunk)
    s = [
        'module', '', 'public import SignedDifferenceSets.SliceOrbits', '', '/-!',
        f'# Rows killed by rule T6 of family G3 (R77), part {num:02d}', '',
        ids + '.', '',
        'A prime `p ∥ n` with `|G| = p m`, `p ∤ m`: by R and R-fix the slices are unions of',
        "cycles of `y ↦ u y` on `V`, so the contraction to `ZMod p` (fixed by C51's `t`, or",
        "`t = 1`) admits no slice weights within the B1 budget and the cycles' reach",
        '(`not_hasSDS_of_rRow`). Generated by `solver/g3rrows.py`.', '-/', '',
        '@[expose] public section', '', 'namespace SignedDifferenceSets.G3RRows', '',
        'set_option maxRecDepth 100000', '']
    for rid, fam, v, k, lam, ms, sv, p, m, (t, r), (u, o, fe), ncyc, nodes, ncls in chunk:
        name = rid.lower()
        mss = '[' + ', '.join(map(str, ms)) + ']'
        s += [
            f'/-- {rid}: no SDS ({v}, {k}, {lam}) in `{gtype(ms)}` (rule T6, p = {p}, m = {m},',
            f'x ↦ {t}x on ZMod p, {ncls} classes, {nodes} nodes; u = {u} of order {o} on V,',
            f'{ncyc} cycles). -/',
            f'theorem {name}_not_hasSDS : ¬ HasSDS ({gtype(ms)}) {k} {lit(lam)} :=',
            f'  not_hasSDS_of_rRow (ms := {mss}) (p := {p}) (m := {m}) (t := {t}) (r := {r})',
            f'    (s := {sv}) (u := {u}) (f := {fe}) (by decide +kernel) (by decide +kernel) _', '']
    s += ['end SignedDifferenceSets.G3RRows', '']
    return '\n'.join(s)


def slab_lhs(r, a, ln):
    rid, fam, v, k, lam, ms, sv, p, m, (t, rr), (u, o, fe), ncyc, nodes, ncls = r
    mss = '[' + ', '.join(map(str, ms)) + ']'
    return [f'theorem {rid.lower()}_slab_{a} : onGrp [{p}] (fun v add => SliceT.wSlab',
            f'    (SliceT.okT (rMask {mss} {u} {m}) ({m} + 1) {p} {m}',
            f'      (((({k} : ℕ) : ℤ) - {lit(lam)}).toNat / {p}))',
            f'    {p} v add {m} {k} {lit(lam)} {t} {lit(sv)} {a} {ln}) = true := by']


def slab_part(num, i, r, a, ln, nn):
    rid = r[0]
    s = ['module', '', 'public import SignedDifferenceSets.SliceOrbitsSplit', '', '/-!',
         f'# Rule T6 of family G3 (R77), part {num:02d}{chr(97 + i)}: {rid}, slab {a}..{a + ln - 1}',
         '', f'The values `{a} ≤ u < {a + ln}` of the largest class ({nn} nodes). Generated by',
         '`solver/g3rrows.py`.', '-/', '', '@[expose] public section', '',
         'namespace SignedDifferenceSets.G3RRows', '', 'set_option maxRecDepth 100000', '',
         f'/-- {rid}: T6 search for `{a} ≤ u < {a + ln}`. -/']
    s += slab_lhs(r, a, ln) + ['  decide +kernel', '', 'end SignedDifferenceSets.G3RRows', '']
    return '\n'.join(s)


def split_part(num, r, cuts):
    rid, fam, v, k, lam, ms, sv, p, m, (t, rr), (u, o, fe), ncyc, nodes, ncls = r
    mss = '[' + ', '.join(map(str, ms)) + ']'
    s = ['module', '']
    s += [f'public import SignedDifferenceSets.G3RRows.Part{num:02d}{chr(97 + i)}'
          for i in range(len(cuts))]
    s += ['', '/-!', f'# Rule T6 of family G3 (R77), part {num:02d}: {rid}', '',
          f"The T6 search split into {len(cuts)} slabs of the largest class's value",
          '(`rSearch_of_slab`, `onGrp_wSlab_append`). Generated by `solver/g3rrows.py`.', '-/', '',
          '@[expose] public section', '', 'namespace SignedDifferenceSets.G3RRows', '',
          'set_option maxRecDepth 100000', '',
          f'/-- {rid}: no SDS ({v}, {k}, {lam}) in `{gtype(ms)}` (rule T6, p = {p}, m = {m},',
          f'x ↦ {t}x on ZMod p, {ncls} classes, {nodes} nodes in {len(cuts)} slabs; u = {u} of',
          f'order {o} on V, {ncyc} cycles). -/',
          f'theorem {rid.lower()}_not_hasSDS : ¬ HasSDS ({gtype(ms)}) {k} {lit(lam)} := by']
    h = f'{rid.lower()}_slab_{cuts[0][0]}'
    for i, (a, ln) in enumerate(cuts[1:]):
        s.append(f'  have h{i} := SliceT.onGrp_wSlab_append {h} {rid.lower()}_slab_{a}')
        h = f'h{i}'
    s += [f'  have h := {h}',
          f'  exact not_hasSDS_of_rRow (ms := {mss}) (p := {p}) (m := {m}) (t := {t}) (r := {rr})',
          f'    (s := {sv}) (u := {u}) (f := {fe}) (by decide +kernel)',
          '    (rSearch_of_slab (by decide +kernel) (by decide +kernel) h) _', '',
          'end SignedDifferenceSets.G3RRows', '']
    return '\n'.join(s)


def main():
    rs, long = rows()
    OUT.mkdir(parents=True, exist_ok=True)
    small = [r for r in rs if r[12] <= SOLO_NODES]
    chunks = [small[i:i + PER_PART] for i in range(0, len(small), PER_PART)]
    chunks += [[r] for r in rs if r[12] > SOLO_NODES]
    settle, settle_new = [], []
    for i, chunk in enumerate(chunks):
        num = i + 1
        r = chunk[0]
        if r[12] <= SPLIT_NODES:
            (OUT / f'Part{num:02d}.lean').write_text(part(num, chunk), encoding='utf-8')
        else:
            rid, fam, v, k, lam, ms, sv, p, m, (t, rr), (u, o, fe), ncyc, nodes, ncls = r
            prof = top_profile(p, m, k, lam, sv, t, v_cycles(ms, m, u))
            cuts = cuts_of(prof)
            for j, (a0, ln) in enumerate(cuts):
                (OUT / f'Part{num:02d}{chr(97 + j)}.lean').write_text(
                    slab_part(num, j, r, a0, ln, sum(prof[a0:a0 + ln])), encoding='utf-8')
            (OUT / f'Part{num:02d}.lean').write_text(split_part(num, r, cuts), encoding='utf-8')
        write_settle(chunk, num, settle, settle_new)
    write_files(settle, settle_new, long)
    print(len(rs), 'rows;', len(chunks), 'parts;', len(settle), 'G3/G7;', len(settle_new),
          'undecided;', len(long), 'long')


def write_settle(chunk, num, settle, settle_new):
    for r in chunk:
        rid, fam, p = r[0], r[1], r[7]
        line = (f'{rid}\tnone\tG3 rule T6 (R ramified multiplier + R-fix: slices are unions '
                f'of u-cycles on V, vs the contraction to ZMod {p}, p ∥ n; R77); '
                f'G3RRows Part{num:02d}\tSignedDifferenceSets.G3RRows.{rid.lower()}_not_hasSDS')
        (settle if fam in ('G3', 'G7') else settle_new).append(line)


def write_files(settle, settle_new, long):
    (ROOT / 'scratch/w19/settle-g3t6.tsv').write_text('\n'.join(settle) + '\n', encoding='utf-8')
    (ROOT / 'scratch/w19/settle-g3t6-new.tsv').write_text('\n'.join(settle_new) + '\n',
                                                         encoding='utf-8')
    (ROOT / 'scratch/w19/g3r/long.tsv').write_text(
        ''.join(f'{r[0]}\t{r[1]}\tSDS({r[2]},{r[3]},{r[4]},{r[5]})\n' for r in long),
        encoding='utf-8')


if __name__ == '__main__':
    main()

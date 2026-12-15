"""C15x: Lean rows for `ModQSplit` (I17's mod-q split with exact relations) from `x_modq cert`.

Usage: python modqrows.py <cert> <id> <out dir> [slice depth] [slices per part]
Reads the ROW/LABS/EXPS/REPS/PAIR/LEAF lines `x_modq <rows> cert 1` prints, mirrors every check the
kernel runs (`RowOK`, `treeOK`) in Python first, and writes `<id>/Data.lean` (data, `row_ok`),
`<id>/PartNN.lean` (one `treeOK` slice per prefix of `depth` pairs) and `<id>.lean` (join, row).
"""
import sys

B = 1 << 20          # packing base of the leaf checks (no carries: acc.len q^2 < B, R P^2 < B)
YBASE = 256          # digits of Y


# ---- mirror of ModQSplit.lean ------------------------------------------------------------------

def pk(base, ds):
    n = 0
    for d in reversed(ds):
        n = d + base * n
    return n


def unpk(base, n, N):
    out = []
    for _ in range(n):
        out.append(N % base)
        N //= base
    return out


def center(q, a):
    m = a % q
    return m - q if 2 * m > q else m


def chunks(m, n, l):
    return [l[i * m:(i + 1) * m] for i in range(n)]


def leaf_ok(q, r, P, acc, Ys, Xs):
    accP = [pk(B, row) for row in acc]
    Cs = []
    for y in Ys:
        S = sum(a * b for a, b in zip(y, accP))
        Cs.append([center(q, s) for s in unpk(B, r, S)])
    Ms = [pk(B, [z % P for z in c]) for c in Cs]
    ok = (len(acc) * q * q < B and all(len(row) <= r and all(e < q for e in row) for row in acc)
          and all(all(e < q for e in y) for y in Ys) and all(sum(abs(z) for z in c) < q for c in Cs)
          and P >= 3 and len(Ys) * P * P < B and len(Xs) == r - 1 and all(all(e < P for e in x) for x in Xs))
    if not ok:
        return False
    for j, x in enumerate(Xs):
        W = unpk(B, r, sum(a * b for a, b in zip(x, Ms)))
        tc = [(P - 1 if i == j else 1 if i == r - 1 else 0) for i in range(r)]
        if any((w + t) % P for w, t in zip(W, tc)):
            return False
    return True


def mul_x(q, fl, p):
    top = p[-1] % q
    sh = [0] + p[:-1]
    return [(a + (q - top) * c) % q for a, c in zip(sh, fl)]


def pair_ok(q, r, labs, fl, rho):
    d = len(fl)
    if d == 0:
        return False
    T = [1] + [0] * (d - 1)
    acc = [[] for _ in range(r)]
    for c in labs:
        a = acc[c]
        acc[c] = [((a[i] if i < len(a) else 0) + (T[i] if i < len(T) else 0)) % q
                  for i in range(max(len(a), len(T)))]
        T = mul_x(q, fl, T)
    return (T == [1] + [0] * (d - 1) and all(all(x == 0 for x in P[1:]) for P in acc)
            and [P[0] if P else 0 for P in acc] == rho and sum(rho) % q == 0)


def neg_row(r, rho, nidx):
    return [sum(rho[c] for c in range(r) if nidx[c] == c2) for c2 in range(r)]


def primes_of(n):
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


def row_ok(v, k, lam, t, q, labs, exps, reps, fls, rhos):
    from math import gcd
    n = k - lam
    r = len(reps)
    ok = 0 < k < v and n > 0 and gcd(v, n) == 1 and n % q == 0 and gcd(t, v) == 1
    ok = ok and all(any(t % v == pow(p, f, v) for f in range(v)) for p in primes_of(n))
    ok = ok and len(labs) == v and all(rep < v for rep in reps)
    ok = ok and all(c < r and pow(t, e) * reps[c] % v == y for y, (c, e) in enumerate(zip(labs, exps)))
    ok = ok and len(fls) == len(rhos) and all(pair_ok(q, r, labs, fl, rho) for fl, rho in zip(fls, rhos))
    return ok


# ---- reading and writing -----------------------------------------------------------------------

def read_cert(path):
    rows = {}
    pairs, leaves = [], {}
    for line in open(path):
        tag, _, rest = line.strip().partition(' ')
        if tag == 'ROW':
            v, k, lam, t, q, r, d = map(int, rest.split())
            rows.update(v=v, k=k, lam=lam, t=t, q=q, r=r, d=d)
        elif tag in ('LABS', 'EXPS', 'REPS'):
            rows[tag.lower()] = list(map(int, rest.split()))
        elif tag == 'PAIR':
            fl, rho = rest.split('|')
            pairs.append((list(map(int, fl.split())), list(map(int, rho.split()))))
        elif tag == 'LEAF':
            head, ys, xs = rest.split('|')
            bits, P = head.split()
            Y = [list(map(int, row.split())) for row in ys.split(';')]
            X = [list(map(int, row.split())) for row in xs.split(';')]
            leaves[bits] = (int(P), Y, X)
        elif tag:
            raise ValueError(line)
    return rows, pairs, leaves


def limbs(n):
    """`ofLimbs80 [...]`: base-10^80 limbs, most significant first."""
    ds = str(n)
    head = len(ds) % 80 or 80
    parts = [ds[:head]] + [ds[i:i + 80].lstrip('0') or '0' for i in range(head, len(ds), 80)]
    return 'ofLimbs80 [' + ', '.join(parts) + ']'


def L(xs):
    return '[' + ', '.join(map(str, xs)) + ']'


def wrap(s, width=96, indent='    '):
    """Breaks a long list literal after commas."""
    out, cur = [], ''
    for tok in s.split(' '):
        if len(cur) + len(tok) + 1 > width:
            out.append(cur.rstrip())
            cur = indent
        cur += tok + ' '
    out.append(cur.rstrip())
    return '\n'.join(out)


def main():
    cert, ident, outp = sys.argv[1], sys.argv[2], sys.argv[3]
    depth = int(sys.argv[4]) if len(sys.argv) > 4 else 4
    per_part = int(sys.argv[5]) if len(sys.argv) > 5 else 4
    R, pairs, leaves = read_cert(cert)
    v, k, lam, t, q, r, d = (R[x] for x in ('v', 'k', 'lam', 't', 'q', 'r', 'd'))
    labs, exps, reps = R['labs'], R['exps'], R['reps']
    fls = [p[0] for p in pairs]
    rhos = [p[1] for p in pairs]
    np_ = len(pairs)
    assert row_ok(v, k, lam, t, q, labs, exps, reps, fls, rhos), 'RowOK fails'
    nidx = [labs[(v - rep) % v] for rep in reps]
    rows = [(rho, neg_row(r, rho, nidx)) for rho in rhos]
    assert len(leaves) == 1 << np_
    for bits, (P, Y, X) in leaves.items():
        acc = [rows[p][int(bits[p])] for p in reversed(range(np_))]
        assert len(Y) == r - 1 and all(len(y) == np_ for y in Y) and len(X) == r - 1
        assert all(e < YBASE for y in Y for e in y)
        Yl = chunks(np_, r - 1, unpk(YBASE, (r - 1) * np_, pk(YBASE, [e for y in Y for e in y])))
        Xl = chunks(r - 1, r - 1, unpk(P, (r - 1) * (r - 1), pk(P, [e for x in X for e in x])))
        assert leaf_ok(q, r, P, acc, Yl, Xl), f'leaf {bits} fails'
    name = ident.lower()
    ns = f'SignedDifferenceSets.ModQSplitRows.{ident}'
    hdr = ('@[expose] public section\n\nnamespace ' + ns + '\n\nopen ModQSplit\n\n'
           'set_option maxRecDepth 100000\n-- one kernel check at a time\nset_option Elab.async false\n')
    prefixes = sorted(format(i, f'0{depth}b')[::-1] for i in range(1 << depth))
    parts = [prefixes[i:i + per_part] for i in range(0, len(prefixes), per_part)]

    def acc_of(prefix):
        return '[' + ', '.join(f'r{p}{"ab"[int(prefix[p])]}' for p in reversed(range(len(prefix)))) + ']'

    def tree(prefix):
        if len(prefix) == np_:
            return f'.leaf l{prefix}'
        return f'.node ({tree(prefix + "0")}) ({tree(prefix + "1")})'

    # Data
    o = ['module\n\npublic import SignedDifferenceSets.ModQSplit\n',
         f'''/-!
# {ident}: the row's data (C15x)

No SDS ({v}, {k}, {lam}) in `ZMod {v}` by I17's mod-{q} split: `t = {t}` generates C9's `M` ({r}
orbits), `q = {q}` divides `n = {k - lam}`; {np_} pairs of classes of characters, each with `f` of
degree {d} and its periods `ρ`. `row_ok` checks it all. Generated by `solver/modqrows.py`.
-/
''', hdr,
         f'/-- `{q}` is prime. -/\ntheorem prime_q : Fact (Nat.Prime {q}) := ⟨by norm_num⟩\n',
         '/-- The orbit of each `y < v`. -/\ndef labs : List ℕ :=\n  ' + wrap(L(labs), indent='  ') + '\n',
         '/-- `y = t^e · rep` with these `e`. -/\ndef exps : List ℕ :=\n  ' + wrap(L(exps), indent='  ') + '\n',
         '/-- The orbit representatives. -/\ndef reps : List ℕ :=\n  ' + wrap(L(reps), indent='  ') + '\n',
         ]
    for p, f in enumerate(fls):
        o.append(f'/-- Pair {p}: `f` below its leading `1`. -/\ndef f{p} : List ℕ :=\n  '
                 + wrap(L(f), indent='  ') + '\n')
    for p, (a, b) in enumerate(rows):
        o.append(f'/-- Pair {p}: `ρ`. -/\ndef r{p}a : List ℕ :=\n  ' + wrap(L(a), indent='  ') + '\n')
        o.append(f'/-- Pair {p}: the row of `E(−x)`. -/\ndef r{p}b : List ℕ :=\n  '
                 + wrap(L(b), indent='  ') + '\n')
    o.append(f'/-- No pair left. -/\ndef ps{np_} : List (List ℕ × List ℕ) := []\n')
    for p in reversed(range(np_)):
        o.append(f'/-- The pairs from {p} on. -/\n'
                 f'def ps{p} : List (List ℕ × List ℕ) := (r{p}a, r{p}b) :: ps{p + 1}\n')
    o.append('/-- Per pair, `f`. -/\ndef fls : List (List ℕ) :=\n  '
             + wrap('[' + ', '.join(f'f{p}' for p in range(np_)) + ']', indent='  ') + '\n')
    o.append('/-- Per pair, the periods. -/\ndef rhos : List (List ℕ) :=\n  '
             + wrap('[' + ', '.join(f'r{p}a' for p in range(np_)) + ']', indent='  ') + '\n')
    o.append(f'theorem labels_ok : labelOK {v} {t} reps 0 labs exps = true := by decide +kernel\n')
    for p in range(np_):
        o.append(f'theorem pair{p}_ok : pairOK {q} reps.length labs f{p} r{p}a = true := by\n'
                 '  decide +kernel\n')
    o.append(f'theorem pairs_eq : pairsOf {v} labs reps rhos = ps0 := by decide +kernel\n')
    o.append(f'theorem row_ok : RowOK {v} {k} {lam} {t} {q} labs exps reps fls rhos ps0 := by\n'
             '  refine ⟨by decide, by decide, by decide, by decide +kernel, by decide +kernel,\n'
             '    by decide +kernel, by decide +kernel, by decide +kernel, labels_ok, by decide +kernel,\n'
             '    by decide +kernel, ?_, pairs_eq⟩\n'
             '  simp only [fls, rhos, List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil,\n'
             '    ' + wrap(', '.join(f'pair{p}_ok' for p in range(np_)) + ', Bool.and_true]',
                         indent='    ') + '\n')
    o.append(f'end {ns}\n')
    import os
    os.makedirs(os.path.join(outp, ident), exist_ok=True)
    open(os.path.join(outp, ident, 'Data.lean'), 'w', encoding='utf-8').write('\n'.join(o))
    # Parts
    for pi, part in enumerate(parts):
        o = [f'module\n\npublic import {ns}.Data\n',
             f'''/-!
# {ident}, part {pi:02d}: branches {part[0]} to {part[-1]} (C15x)

Each slice: the leaves below a prefix of {depth} pair choices, every leaf {r - 1} exact relations
(`leafOK`), checked by `decide +kernel` in `treeOK`. Generated by `solver/modqrows.py`.
-/
''', hdr]
        for pre in part:
            for bits in sorted(b for b in leaves if b.startswith(pre)):
                P, Y, X = leaves[bits]
                ys = pk(YBASE, [e for y in Y for e in y])
                xs = pk(P, [e for x in X for e in x])
                o.append(f'/-- Branch {bits}. -/\ndef l{bits} : Leaf :=\n  ⟨'
                         + wrap(limbs(ys) + ',', indent='   ') + '\n   '
                         + wrap(limbs(xs) + f', {P}', indent='   ') + '⟩\n')
            o.append(f'/-- The branches below {pre}. -/\ndef t{pre} : Tree :=\n  '
                     + wrap(tree(pre), indent='    ') + '\n')
            o.append(f'theorem c{pre} : Concl {q} {r} ps{depth} {acc_of(pre)} :=\n'
                     f'  concl_of_treeOK (B := {B}) _ _ t{pre} (by decide +kernel)\n')
        o.append(f'end {ns}\n')
        open(os.path.join(outp, ident, f'Part{pi:02d}.lean'), 'w', encoding='utf-8').write('\n'.join(o))
    # Join
    o = ['module\n\n' + ''.join(f'public import {ns}.Part{pi:02d}\n' for pi in range(len(parts))),
         f'''/-!
# {ident}: no SDS ({v}, {k}, {lam}) in `ZMod {v}` (I17's mod-{q} split, C15x)

`row_ok` (`Data`) and the {len(prefixes)} slices (`Part00`–`Part{len(parts) - 1:02d}`) close all
{1 << np_} branches; the `j…` join them, `not_hasSDS_of_modQ` gives the row. Generated by
`solver/modqrows.py`.
-/
''', hdr]

    def nm(x):
        return f'c{x}' if len(x) == depth else f'j{x}'

    for ln in range(depth - 1, -1, -1):
        for pre in sorted(set(x[:ln] for x in prefixes)):
            o.append(f'theorem j{pre} : Concl {q} {r} ps{ln} {acc_of(pre)} :=\n'
                     f'  concl_cons {nm(pre + "0")} {nm(pre + "1")}\n')
    o.append(f'/-- {ident}: no SDS ({v}, {k}, {lam}) in the cyclic group (C15x). -/\n'
             f'theorem {name}_not_hasSDS : ¬ HasSDS (ZMod {v}) {k} {lam} :=\n'
             f'  not_hasSDS_of_modQ (hq := prime_q) row_ok j\n')
    o.append(f'end {ns}\n')
    open(os.path.join(outp, f'{ident}.lean'), 'w', encoding='utf-8').write('\n'.join(o))
    files = [os.path.join(outp, f'{ident}.lean')]
    files += [os.path.join(outp, ident, f) for f in os.listdir(os.path.join(outp, ident))]
    for fn in files:
        for li, ln_ in enumerate(open(fn, encoding='utf-8'), 1):
            assert len(ln_.rstrip('\n')) <= 100, (fn, li, len(ln_))
    print('ok', ident, len(leaves), 'leaves', len(prefixes), 'slices', len(parts), 'parts')


if __name__ == '__main__':
    main()

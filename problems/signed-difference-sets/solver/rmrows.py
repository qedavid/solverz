"""Rows of RM, the ramified multiplier theorem (R89), for `MultiplierRam.lean`.

Untrusted: the kernel re-checks every condition. Per row: the ramified prime q of Q (q ∥ v,
n₁ = n_Q / q), an optional unramified prime q₂ of Q, the generator u of T = Hall(M*)⟨t⟩
(cyclic on every R89 row, from reviews/R89/rm_groups.py's choice), and the integer
U ≡ u (mod e), U ≡ q^f (mod v') by CRT, so U acts as u and meets `t % v' = q^f % v'`.

Usage: python rmrows.py <part> <id> ... (stdout)
"""
import math
import sys
from pathlib import Path

import fixedsub_rows as fs

# The refuter's own M*/T code (reviews/R89/rm_groups.py), loaded with this problem's root.
_SRC = Path(__file__).resolve().parents[1] / 'reviews' / 'R89' / 'rm_groups.py'
R = type(sys)('rm_groups')
R.__dict__['__file__'] = str(_SRC)
exec(compile(_SRC.read_text(encoding='utf-8').replace(
    'WT = Path(__file__).resolve().parents[3]', 'WT = Path(__file__).resolve().parents[2]'),
    str(_SRC), 'exec'), R.__dict__)

NL = '\n'


def dlog(base, x, mod):
    """Least f with base^f ≡ x (mod mod)."""
    y = 1 % mod
    for f in range(mod + 1):
        if y == x % mod:
            return f
        y = y * base % mod
    raise ValueError((base, x, mod))


def search_model(ms, k, lam, t, s, ordl):
    """The kernel search (`CplSearch.go`) in Python: classes in the order `ordl`, values 2, 1, 0,
    cut by the reach test and the caps; returns a node counter for `goAt` along a path."""
    v = math.prod(ms)

    def dec(x):
        out = []
        for m in reversed(ms):
            out.append(x % m)
            x //= m
        return list(reversed(out))

    def enc(tu):
        x = 0
        for a, m in zip(tu, ms):
            x = x * m + a % m
        return x
    add = lambda a, b: enc([x + y for x, y in zip(dec(a), dec(b))])
    mul = lambda a: enc([x * t for x in dec(a)])
    lab = [-1] * v
    for x in range(v):
        if lab[x] >= 0:
            continue
        y = x
        while lab[y] < 0:
            lab[y] = x
            y = mul(y)
    r = len(ordl)
    pos = {c: i for i, c in enumerate(ordl)}
    n, mu = k - lam, v - 2 * s + lam
    Z, M = v - k, (k - s) // 2
    sizes = [lab.count(c) for c in ordl]
    W = []
    for g in ordl:
        Wg = [[0] * r for _ in range(r)]
        for y in range(v):
            Wg[pos[lab[y]]][pos[lab[add(y, g)]]] += 1
        W.append(Wg)
    caps = [(n if g == 0 else 0) + mu for g in ordl]
    reach = [None] * (r + 1)
    reach[r] = {(0, 0)}
    for i in range(r - 1, -1, -1):
        R = set(reach[i + 1])
        for (a, b) in reach[i + 1]:
            R.add((a + sizes[i], b))
            R.add((a, b + sizes[i]))
        reach[i] = R

    def child(i, x, A, w):
        if x == 0:
            return A, True
        B = []
        ok = True
        for q in range(r):
            Wq = W[q]
            d = x * (x * Wq[i][i] + sum((Wq[i][j] + Wq[j][i]) * w[j] for j in range(i)))
            B.append(A[q] + d)
            if B[-1] > caps[q]:
                ok = False
        return B, ok

    def count(i, A, z, m, w):
        nodes = 1
        if i == r:
            return nodes
        if not (z <= Z and m <= M and (Z - z, M - m) in reach[i]):
            return nodes
        for x in (2, 1, 0):
            B, ok = child(i, x, A, w)
            if ok:
                nodes += count(i + 1, B, z + (sizes[i] if x == 1 else 0),
                               m + (sizes[i] if x == 2 else 0), w + [x])
        return nodes

    def path_nodes(p):
        i, A, z, m, w = 0, [0] * r, 0, 0, []
        steps = 0
        for x in p:
            steps += 1
            if i == r:
                return steps
            if not (z <= Z and m <= M and (Z - z, M - m) in reach[i]):
                return steps
            B, ok = child(i, x, A, w)
            if not ok:
                return steps
            z, m = z + (sizes[i] if x == 1 else 0), m + (sizes[i] if x == 2 else 0)
            A, w, i = B, w + [x], i + 1
        return steps + count(i, A, z, m, w)
    return path_nodes, r


def paths(d):
    if d == 0:
        return [[]]
    return [[x] + p for x in (2, 1, 0) for p in paths(d - 1)]


def class_order(ms, t):
    """The roots of x ↦ t x (least index per cycle, `Indexed`'s mixed radix, first factor most
    significant) ordered by class size, largest first, then by root."""
    v = math.prod(ms)

    def mul(x):
        out, place = 0, 1
        for m in reversed(ms):
            out += (x % m) * t % m * place
            x //= m
            place *= m
        return out
    lab, size = [-1] * v, {}
    for x in range(v):
        if lab[x] >= 0:
            continue
        y, n = x, 0
        while lab[y] < 0:
            lab[y] = x
            y = mul(y)
            n += 1
        size[x] = n
    return sorted(size, key=lambda c: (-size[c], c))


def row_data(rid):
    a = R.analyse(rid)
    v, k, lam, s, n, e, ms = a['v'], a['k'], a['lam'], a['s'], a['n'], a['e'], a['ms']
    (Q, n1), = [(Q, n1) for Q, n1 in a['used']]
    ram = [q for q in Q if v % q == 0]
    unr = [q for q in Q if v % q != 0]
    assert len(ram) == 1 and len(unr) <= 1, (rid, Q)
    q = ram[0]
    assert v % (q * q) != 0
    E = 0
    while n % q ** (E + 1) == 0:
        E += 1
    np_ = n // q ** E
    vp = v // q
    S = a['S']
    u = next(x for x in S if len(R.gen_closure([x], e)) == len(S))
    ep = R.strip(e, q)
    f = dlog(q, u, ep)
    U = next(x for x in range(q * vp) if x % e == u % e and x % vp == pow(q, f, vp))
    if unr:
        q2 = unr[0]
        E2 = 0
        while n % q2 ** (E2 + 1) == 0:
            E2 += 1
        f2 = dlog(q2, U, e)
    else:
        q2, E2, f2 = 2, 0, 0
    nn1 = q ** (E - 1) * q2 ** E2
    assert nn1 == n1 and n % nn1 == 0 and v - 2 * s + lam < nn1 and math.gcd(U, v) == 1
    ordl = class_order(ms, U)
    return dict(ord=ordl, ms=ms, k=k, lam=lam, s=s, q=q, E=E, np=np_, vp=vp, f=f, q2=q2, E2=E2, f2=f2,
                m=n // nn1, U=U, n1=n1, mu=v - 2 * s + lam, T=len(S), orbits=a['orbits'], v=v)


def emit(rid, d):
    g = fs.grp_type(d['ms'])
    ms = '[' + ', '.join(map(str, d['ms'])) + ']'
    return (f'/-- {rid}: no SDS ({d["v"]}, {d["k"]}, {d["lam"]}) in `{g}` (q = {d["q"]}, '
            f'n₁ = {d["n1"]} > μ\' = {d["mu"]},' + NL +
            f'|T| = {d["T"]}, {d["orbits"]} orbits; complement exhaust under t = {d["U"]}). -/' + NL +
            f'theorem {rid.lower()}_not_hasSDS : ¬ HasSDS ({g}) {d["k"]} {fs.lean_int(d["lam"])} :='
            + NL + f'  RM.not_hasSDS_of_rmRow (ms := {ms}) (q := {d["q"]}) (E := {d["E"]}) '
            f"(n' := {d['np']}) (v' := {d['vp']})" + NL +
            f'    (f := {d["f"]}) (q₂ := {d["q2"]}) (E₂ := {d["E2"]}) (f₂ := {d["f2"]}) '
            f'(m := {d["m"]}) (t := {d["U"]}) (s := {d["s"]})' + NL +
            '    (ord :=' + NL + '      ' + lean_list(d['ord'], 6, 97) + ')' + NL +
            '    (by decide +kernel) _' + NL)


def lean_list(xs, indent=6, width=98):
    """A Lean list literal wrapped at `width`."""
    out, line = [], '['
    for i, x in enumerate(xs):
        tok = str(x) + (', ' if i + 1 < len(xs) else ']')
        if len(line) + len(tok) > width - indent:
            out.append(line.rstrip())
            line = ' ' * indent
        line += tok
    out.append(line)
    return NL.join(out)


HEAD = '''module

public import SignedDifferenceSets.MultiplierRam

/-!
# Rows killed by RM, the ramified multiplier theorem (R89), part {part}

{ids}.

RM makes `t` a multiplier (`MultiplierRam.lean`); a translate is fixed by `t` and the
complement exhaust (`ComplementSearch.lean`) under it finds none. Generated by `solver/rmrows.py`.
-/

@[expose] public section

namespace SignedDifferenceSets.RMRows

set_option maxRecDepth 100000

'''


def emit_split(rid, d, depth, budget):
    """One row split over the paths of length `depth`, slices of about `budget` nodes."""
    pn, r = search_model(d['ms'], d['k'], d['lam'], d['U'], d['s'], d['ord'])
    ps = paths(depth)
    costs = [pn(p) for p in ps]
    cuts, cur, n = [], 0, 0
    for c in costs:
        if n and cur + c > budget:
            cuts.append((n, cur))
            cur, n = 0, 0
        cur += c
        n += 1
    last = (n, cur)
    g = fs.grp_type(d['ms'])
    ms = '[' + ', '.join(map(str, d['ms'])) + ']'
    name = rid.lower()
    data = (f'CplSearch.cplDataG {ms} {d["k"]} {fs.lean_int(d["lam"])} {d["U"]} {d["s"]}' + NL +
            '    ' + lean_list(d['ord'], 4, 98))
    out = [f'/-- {rid}: the data of its complement exhaust. -/' + NL +
           f'def {name}D : Bool × ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × List ℕ) × '
           f'List (ℕ × ℕ) :=' + NL + '  ' + data + NL,
           f'theorem {name}_pre : RM.RMHyps {ms} {d["k"]} {fs.lean_int(d["lam"])} {d["q"]} '
           f'{d["E"]} {d["np"]} {d["vp"]} {d["f"]} {d["q2"]} {d["E2"]} {d["f2"]} {d["m"]} '
           f'{d["U"]} {d["s"]} ∧' + NL + f'    {name}D.1 = true := by' + NL +
           '  decide +kernel' + NL]
    prefix = f'(CplSearch.paths {depth})'
    names = []
    for j, (cnt, nodes) in enumerate(cuts + [last]):
        term = prefix if j == len(cuts) else f'({prefix}.take {cnt})'
        nm = f'{name}_s{j}'
        names.append(nm)
        out.append(f'-- {nodes} nodes' + NL + f'theorem {nm} : {term}.all' + NL +
                   f'    (CplSearch.goRoot {name}D) = true := by' + NL + '  decide +kernel' + NL)
        prefix = f'({prefix}.drop {cnt})'
    ns = '[' + ', '.join(str(c) for c, _ in cuts) + ']'
    out.append(f'/-- {rid}: no SDS ({d["v"]}, {d["k"]}, {d["lam"]}) in `{g}` (q = {d["q"]}, '
               f'n₁ = {d["n1"]} > mu = {d["mu"]},' + NL +
               f'|T| = {d["T"]}, {d["orbits"]} orbits; complement exhaust under t = {d["U"]}, '
               f'{sum(costs)} nodes in {len(names)} slices). -/' + NL +
               f'theorem {name}_not_hasSDS : ¬ HasSDS ({g}) {d["k"]} {fs.lean_int(d["lam"])} :='
               + NL + f'  RM.not_hasSDS_of_rmHyps {name}_pre.1' + NL +
               f'    (CplSearch.cplExhaust_of_split {depth} {ns} {name}_pre.2' + NL +
               '      ⟨' + ', '.join(names) + '⟩) _' + NL)
    return NL.join(out), sum(costs), len(names)


def wrap_tokens(toks, indent, width=98):
    out, line = [], ' ' * indent
    for tok in toks:
        if len(line) + len(tok) + 1 > width and line.strip():
            out.append(line.rstrip())
            line = ' ' * indent
        line += tok + ('' if tok.endswith('(') or tok == '' else ' ')
    out.append(line.rstrip())
    return NL.join(out)


def emit_tree(rid, d, budget, slice_budget, fast=False):
    """One row with a split tree: nodes whose subtree exceeds `budget` nodes are expanded;
    leaves are grouped into slices of about `slice_budget` nodes."""
    pn, r = search_model(d['ms'], d['k'], d['lam'], d['U'], d['s'], d['ord'])
    leaves = []

    def build(p):
        c = pn(p)
        if c > budget and len(p) < r and pn(p + [2]) + pn(p + [1]) + pn(p + [0]) > 3:
            return ['(.node'] + build(p + [2]) + build(p + [1]) + build(p + [0]) + [')']
        leaves.append(c)
        return ['.leaf']
    toks = build([])
    toks = [t if t != ')' else ')' for t in toks]
    text = ' '.join(toks).replace('( ', '(').replace(' )', ')')
    cuts, cur, n = [], 0, 0
    for c in leaves:
        if n and cur + c > slice_budget:
            cuts.append((n, cur))
            cur, n = 0, 0
        cur += c
        n += 1
    last = (n, cur)
    g = fs.grp_type(d['ms'])
    ms = '[' + ', '.join(map(str, d['ms'])) + ']'
    name = rid.lower()
    data = (f'CplSearch.cplDataG{"2" if fast else ""} {ms} {d["k"]} {fs.lean_int(d["lam"])} {d["U"]} {d["s"]}' + NL +
            '    ' + lean_list(d['ord'], 4, 98))
    out = [f'/-- {rid}: the data of its complement exhaust. -/' + NL +
           f'def {name}D : Bool × ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × List ℕ) × '
           f'List (ℕ × ℕ) :=' + NL + '  ' + data + NL,
           f'/-- {rid}: the split tree ({len(leaves)} leaves). -/' + NL +
           f'def {name}T : CplSearch.STree :=' + NL + wrap_tokens(text.split(' '), 2) + NL,
           f'theorem {name}_pre : RM.RMHyps {ms} {d["k"]} {fs.lean_int(d["lam"])} {d["q"]} '
           f'{d["E"]} {d["np"]} {d["vp"]} {d["f"]} {d["q2"]} {d["E2"]} {d["f2"]} {d["m"]} '
           f'{d["U"]} {d["s"]} ∧' + NL + f'    {name}D.1 = true := by' + NL +
           '  decide +kernel' + NL]
    names, off = [], 0
    for j, (cnt, nodes) in enumerate(cuts + [last]):
        base = f'({name}T.leaves.drop {off})'
        term = base if j == len(cuts) else f'({base}.take {cnt})'
        nm = f'{name}_s{j}'
        names.append(nm)
        out.append(f'-- {nodes} nodes' + NL + f'theorem {nm} : {term}.all' + NL +
                   f'    (CplSearch.goRoot {name}D) = true := by' + NL + '  decide +kernel' + NL)
        off += cnt
    ns = '[' + ', '.join(str(c) for c, _ in cuts) + ']'
    out.append(f'/-- {rid}: no SDS ({d["v"]}, {d["k"]}, {d["lam"]}) in `{g}` (q = {d["q"]}, '
               f'n₁ = {d["n1"]} > mu = {d["mu"]},' + NL +
               f'|T| = {d["T"]}, {d["orbits"]} orbits; complement exhaust under t = {d["U"]}, '
               f'{sum(leaves)} nodes in {len(names)} slices). -/' + NL +
               f'theorem {name}_not_hasSDS : ¬ HasSDS ({g}) {d["k"]} {fs.lean_int(d["lam"])} :='
               + NL + f'  RM.not_hasSDS_of_rmHyps {name}_pre.1' + NL +
               f'    (CplSearch.cplExhaust_of_tree{"2" if fast else ""} {name}T' + NL +
               (wrap_tokens(ns.split(' ') + [f'{name}_pre.2'], 6) + NL +
                wrap_tokens(['⟨' + names[0] + ','] + [x + ',' for x in names[1:-1]] +
                            [names[-1] + '⟩)', '_'], 6) if fast and len(names) > 1 else
                f'      {ns} {name}_pre.2' + NL + wrap_tokens(['⟨' + ', '.join(names) + '⟩)', '_'], 6)
                if fast else wrap_tokens(['⟨' + ', '.join(names) + '⟩)', '_'], 6)) + NL)
    return NL.join(out), sum(leaves), len(names)


def emit_tree_modules(rid, part, d, budget, slice_budget, module_budget, root, fast=False):
    """Like `emit_tree`, but `D`, `T` and the prechecks go to `RMRows/<Id>/Data.lean`, the slices
    to `RMRows/<Id>/Sxx.lean` (about `module_budget` nodes each) and the row to `PartNN.lean`."""
    text, total, nsl = emit_tree(rid, d, budget, slice_budget, fast)
    blocks = text.split(NL + NL)
    name = rid.lower()
    data_blocks = [b for b in blocks if b.startswith(f'/-- {rid}: the data') or
                   b.startswith(f'/-- {rid}: the split tree') or b.startswith(f'theorem {name}_pre')]
    slice_blocks = [b for b in blocks if b.startswith('-- ') and f'theorem {name}_s' in b]
    final = [b for b in blocks if b.startswith(f'/-- {rid}: no SDS')][0]
    head = ('module' + NL + NL + '{imports}' + NL + NL + '/-!' + NL + '{doc}' + NL + '-/' + NL + NL +
            '@[expose] public section' + NL + NL + 'namespace SignedDifferenceSets.RMRows' + NL + NL +
            'set_option maxRecDepth 100000' + NL + NL)
    tail = NL + 'end SignedDifferenceSets.RMRows' + NL
    base = root / 'lean' / 'SignedDifferenceSets' / 'RMRows'
    (base / rid).mkdir(parents=True, exist_ok=True)
    files = {}
    files[base / rid / 'Data.lean'] = head.format(
        imports='public import SignedDifferenceSets.MultiplierRam' +
        (NL + 'public import SignedDifferenceSets.ComplementLevels' if fast else ''),
        doc=f'# {rid}: RM data, split tree and prechecks (R89)' + NL + NL +
        'Generated by `solver/rmrows.py`.') + (NL + NL).join(data_blocks) + NL + tail
    groups, cur, curn = [], [], 0
    for b in slice_blocks:
        n = int(b.split(' nodes')[0][3:])
        if cur and curn + n > module_budget:
            groups.append(cur)
            cur, curn = [], 0
        cur.append(b)
        curn += n
    groups.append(cur)
    mods = []
    for j, g in enumerate(groups):
        mod = f'S{j:02d}'
        mods.append(f'SignedDifferenceSets.RMRows.{rid}.{mod}')
        files[base / rid / f'{mod}.lean'] = head.format(
            imports=f'public import SignedDifferenceSets.RMRows.{rid}.Data',
            doc=f'# {rid}: slices of the RM complement exhaust, module {j:02d} (R89)' + NL + NL +
            'Generated by `solver/rmrows.py`.') + (NL + NL).join(g) + NL + tail
    files[base / f'Part{part}.lean'] = head.format(
        imports=NL.join('public import ' + m for m in mods),
        doc=f'# Rows killed by RM, the ramified multiplier theorem (R89), part {part}' + NL + NL +
        f'{rid}: its slices are in `RMRows/{rid}/`. Generated by `solver/rmrows.py`.') + final + NL + tail
    for f, t in files.items():
        f.write_text(NL.join(l.rstrip() for l in t.split(NL)), encoding='utf-8')
    return total, nsl, [f'SignedDifferenceSets.RMRows.{rid}.Data'] + mods +         [f'SignedDifferenceSets.RMRows.Part{part}']


def main():
    part, ids = sys.argv[1], sys.argv[2:]
    if part.startswith('mods:') or part.startswith('mods2:'):
        fast = part.startswith('mods2:')
        _, part, budget, sbudget, mbudget = part.split(':')
        root = Path(__file__).resolve().parents[1]
        for rid in ids:
            total, nsl, mods = emit_tree_modules(rid, part, row_data(rid), int(budget),
                                                 int(sbudget), int(mbudget), root, fast)
            sys.stderr.write(f'{rid}: {total} nodes, {nsl} slices' + NL)
            print(' '.join(mods))
        return
    if part.startswith('tree:'):
        _, part, budget, sbudget = part.split(':')
        bodies = []
        for rid in ids:
            text, total, nsl = emit_tree(rid, row_data(rid), int(budget), int(sbudget))
            sys.stderr.write(f'{rid}: {total} nodes, {nsl} slices' + NL)
            bodies.append(text)
    elif part.startswith('split:'):
        _, part, depth, budget = part.split(':')
        bodies = []
        for rid in ids:
            text, total, nsl = emit_split(rid, row_data(rid), int(depth), int(budget))
            sys.stderr.write(f'{rid}: {total} nodes, {nsl} slices' + NL)
            bodies.append(text)
    else:
        bodies = [emit(rid, row_data(rid)) for rid in ids]
    text = (HEAD.format(part=part, ids=fs.wrap_ids(ids)) + NL.join(bodies) + NL +
            'end SignedDifferenceSets.RMRows' + NL)
    sys.stdout.write(NL.join(l.rstrip() for l in text.split(NL) if l == '' or l.strip()))


if __name__ == '__main__':
    main()

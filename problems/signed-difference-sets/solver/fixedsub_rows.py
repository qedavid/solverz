"""Rows of the fixed-subgroup congruence check (R75, L1 rules R1/R2) for `FixedSubgroup.lean`.

Untrusted: the kernel re-checks every certificate. Per row: the multiplier `t` (a killing one from
the refuter's enumeration, fewest M-classes on F), generators `us` of C9's M (t first), the
modulus `m`, the M-classes of F = Fix(t) (each element `u · earlier`), the pairs per tested shift.

Usage: python fixedsub_rows.py cost <ids...>           mirror search cost per row
       python fixedsub_rows.py emit <part> <ids...>     a Lean part file on stdout
"""
import csv
import math
import re
import sys

ROOT = __file__.rsplit('solver', 1)[0]
ENUMS = ['scratch/refuter/l1a1/kills.enum', 'scratch/refuter/l1a1/opensq.enum',
         'scratch/refuter/l1a1/rest.enum']


def primes_of(n):
    out, d = [], 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        out.append(n)
    return out


def lcm_list(xs):
    r = 1
    for x in xs:
        r = r * x // math.gcd(r, x)
    return r


def powers(p, e):
    s, y = set(), 1 % e
    while y not in s:
        s.add(y)
        y = y * p % e
    return s


def load_rows():
    rows = {}
    with open(ROOT + 'instances.csv', encoding='utf-8') as fh:
        for r in csv.DictReader(fh):
            mm = re.match(r'SDS\((\d+),(\d+),(-?\d+),\[([\d, ]*)\]\)', r['key'])
            v, k, lam = int(mm.group(1)), int(mm.group(2)), int(mm.group(3))
            grp = [int(x) for x in mm.group(4).split(',')]
            s2 = k + lam * (v - 1)
            s = math.isqrt(s2) if s2 >= 0 else -1
            rows[r['id']] = dict(id=r['id'], v=v, k=k, lam=lam, n=k - lam, grp=grp, s=s,
                                 s_ok=s >= 0 and s * s == s2, status=r['status'], key=r['key'])
    return rows


def killing_choices():
    """id -> list of (R, m, t) with count 0 in the refuter's enumeration."""
    out = {}
    for path in ENUMS:
        with open(ROOT + path, encoding='utf-8') as fh:
            for line in fh:
                f = dict(x.split('=') for x in line.split()[1:])
                if f.get('count') == '0':
                    out.setdefault(line.split()[0], set()).add(
                        (int(f['R']), int(f['m']), int(f['t'])))
    return {k: sorted(v, key=lambda c: (c[0], -c[1], c[2])) for k, v in out.items()}


class Row:
    def __init__(self, row, t, m_expect=None):
        self.row, self.t = row, t
        ms = row['grp']
        self.ms, self.v = ms, row['v']
        self.e = lcm_list(ms)
        e, n = self.e, row['n']
        pw = [powers(p, e) for p in primes_of(n)]
        self.M = [u for u in range(1, e) if math.gcd(u, e) == 1 and all(u in P for P in pw)] \
            if e > 1 else [0]
        assert t in self.M, (row['id'], t)
        # generators: t first, then greedily
        gens, span = [t], self.closure([t])
        for u in self.M:
            if u not in span:
                gens.append(u)
                span = self.closure(gens)
        assert span == set(self.M)
        self.us = gens
        self.rad = [math.prod(ms[i + 1:]) for i in range(len(ms))]
        self.fl = [y for y in range(self.v) if self.mul(t, y) == y]
        self.m = self.compl_mod()
        if m_expect is not None:
            assert self.m == m_expect, (row['id'], self.m, m_expect)
        self.cls = self.classes()
        self.rep = {x: cl[0] for cl in self.cls for x in cl}
        self.cz = [(cl[0], len(cl)) for cl in self.cls]
        seen, gs = set(), []
        for g in self.fl:
            if g != 0 and g not in seen:
                gs.append(g)
                seen |= {self.mul(u, g) for u in self.M}
        self.pgs = [(g, [(self.rep[x], self.rep[self.add(x, g)]) for x in self.fl]) for g in gs]

    def closure(self, gens):
        s, frontier = {1 % self.e}, [1 % self.e]
        while frontier:
            y = frontier.pop()
            for g in gens:
                z = y * g % self.e
                if z not in s:
                    s.add(z)
                    frontier.append(z)
        return s

    def coords(self, y):
        return [(y // r) % m for r, m in zip(self.rad, self.ms)]

    def idx(self, c):
        return sum(a * r for a, r in zip(c, self.rad))

    def mul(self, u, y):
        return self.idx([u * a % m for a, m in zip(self.coords(y), self.ms)])

    def add(self, x, y):
        return self.idx([(a + b) % m for a, b, m in zip(self.coords(x), self.coords(y), self.ms)])

    def compl_mod(self):
        m, seen = 0, set(self.fl)
        for y in range(self.v):
            if y in seen:
                continue
            orb, z = [y], self.mul(self.t, y)
            while z != y:
                orb.append(z)
                z = self.mul(self.t, z)
            seen |= set(orb)
            m = math.gcd(m, len(orb))
        return m

    def classes(self):
        left, out = list(self.fl), []
        while left:
            h = left[0]
            cl, i = [h], 0
            while i < len(cl):
                for u in self.us:
                    z = self.mul(u, cl[i])
                    if z not in cl:
                        cl.append(z)
                i += 1
            out.append(cl)
            left = [x for x in left if x not in cl]
        return out

    def search(self):
        """Mirror of the Lean search: (killed, support nodes, sign nodes, leaf corr evals)."""
        k, lam, s, m = self.row['k'], self.row['lam'], self.row['s'], self.m
        stats = [0, 0, 0]
        pgs = [pl for _, pl in self.pgs]

        def killed(val):
            stats[2] += 1
            return any((sum(val.get(a, 0) * val.get(b, 0) for a, b in pl) - lam) % m != 0
                       for pl in pgs)

        def sign(S, val, sig):
            stats[1] += 1
            if not S:
                return (sig - s) % m != 0 or killed(val)
            (c, z), rest = S[0], S[1:]
            val[c] = 1
            r1 = sign(rest, val, sig + z)
            val[c] = -1
            r2 = r1 and sign(rest, val, sig - z)
            del val[c]
            return r2

        def supp(cs, S, w):
            stats[0] += 1
            if not cs:
                return (w - k) % m != 0 or sign(S, {}, 0)
            (c, z), rest = cs[0], cs[1:]
            return supp(rest, [(c, z)] + S, w + z) and supp(rest, S, w)

        return supp(self.cz, [], 0), stats


def lean_list(items, indent, width=98):
    """Lean list literal of the item strings, wrapped at `width`."""
    lines, cur = [], ' ' * indent + '['
    for i, it in enumerate(items):
        tok = it + (', ' if i + 1 < len(items) else ']')
        if len(cur) + len(tok.rstrip()) > width:
            lines.append(cur.rstrip())
            cur = ' ' * (indent + 1)
        cur += tok
    if not items:
        cur += ']'
    lines.append(cur.rstrip())
    return NL.join(lines)


NL = '\n'


class Search:
    """Mirror of `FixedSub.suppGo`/`signGo`/`suppFrom` with node counts (one per call)."""

    def __init__(self, r):
        rw, m = r.row, r.m
        self.m, self.kr, self.sr, self.lr = m, rw['k'] % m, rw['s'] % m, rw['lam'] % m
        self.cz = [(c, z % m, (m - z % m) % m) for c, z in r.cz]
        self.pgs = [pl for _, pl in r.pgs]
        self.nodes = 0

    def val(self, P, N, c):
        return 1 if P >> c & 1 else (self.m - 1 if N >> c & 1 else 0)

    def killed(self, P, N):
        m = self.m
        return any(sum(self.val(P, N, a) * self.val(P, N, b) for a, b in pl) % m != self.lr
                   for pl in self.pgs)

    def leaf(self, P, N, sg):
        return sg % self.m != self.sr or self.killed(P, N)

    def sign(self, S, P, N, sg):
        self.nodes += 1
        if not S:
            return self.leaf(P, N, sg)
        c, a, b = S[0]
        if len(S) == 1:
            return self.leaf(P | 1 << c, N, sg + a) and self.leaf(P, N | 1 << c, sg + b)
        return (self.sign(S[1:], P | 1 << c, N, (sg + a) % self.m) and
                self.sign(S[1:], P, N | 1 << c, (sg + b) % self.m))

    def supp(self, cs, S, w):
        self.nodes += 1
        if not cs:
            return w % self.m != self.kr or self.sign(S, 0, 0, 0)
        p = cs[0]
        return self.supp(cs[1:], [p] + S, w + p[1]) and self.supp(cs[1:], S, w)

    def supp_from(self, j, cs, S, w, code):
        if j == 0 or not cs:
            return self.supp(cs, S, w)
        if code % 2 == 1:
            return self.supp_from(j - 1, cs[1:], [cs[0]] + S, w + cs[0][1], code // 2)
        return self.supp_from(j - 1, cs[1:], S, w, code // 2)

    def code_nodes(self, j, code):
        self.nodes = 0
        ok = self.supp_from(j, self.cz, [], 0, code)
        return ok, self.nodes

    def chunks(self, budget):
        """(j, [(lo, n, nodes)]): codes grouped so a chunk's nodes stay under the budget."""
        R = len(self.cz)
        for j in range(0, R + 1):
            res = [self.code_nodes(j, code) for code in range(2 ** j)]
            if j == R or max(n for _, n in res) <= budget:
                break
        assert all(ok for ok, _ in res), 'search fails'
        out, lo, acc = [], 0, 0
        for code, (_, n) in enumerate(res):
            if acc and acc + n > budget:
                out.append((lo, code - lo, acc))
                lo, acc = code, 0
            acc += n
        out.append((lo, 2 ** j - lo, acc))
        return j, out


def pair(p):
    return f'({p[0]}, {p[1]})'


def grp_type(ms):
    return ' × '.join(f'ZMod {m}' for m in ms)


def lean_int(z):
    return f'({z})' if z < 0 else str(z)


def cert_def(name, r, sr, j):
    ind = 4
    cls = lean_list(['[' + ', '.join(map(str, cl)) + ']' for cl in r.cls], ind)
    cz = lean_list([f'({c}, {a}, {b})' for c, a, b in sr.cz], ind)
    pgs = []
    for i, (g, pl) in enumerate(r.pgs):
        opener = ' ' * ind + ('[' if i == 0 else ' ') + f'({g},'
        body = lean_list([pair(p) for p in pl], ind + 2)
        closer = ')' + (',' if i + 1 < len(r.pgs) else ']')
        pgs.append(opener + NL + body + closer)
    return (f'/-- The certificate of {name.upper()}. -/' + NL +
            f'def {name}Cert : FixedSub.Cert where' + NL +
            f'  m := {sr.m}' + NL + f'  kr := {sr.kr}' + NL + f'  sr := {sr.sr}' + NL +
            f'  lr := {sr.lr}' + NL + f'  j := {j}' + NL +
            '  cls :=' + NL + cls + NL + '  cz :=' + NL + cz + NL +
            '  pgs :=' + NL + NL.join(pgs) + NL)


def row_lean(rid, r, budget):
    sr = Search(r)
    j, chunks = sr.chunks(budget)
    rw, name = r.row, rid.lower()
    out = [cert_def(name, r, sr, j)]
    us = '[' + ', '.join(map(str, r.us)) + ']'
    ms = '[' + ', '.join(map(str, r.ms)) + ']'
    out.append(f'theorem {name}_pre :' + NL +
               f'    FixedSub.FixedSubRow {ms} {rw["k"]} {lean_int(rw["lam"])} {r.t} {us} '
               f'{rw["s"]} {name}Cert := by' + NL + '  decide +kernel' + NL)
    names = []
    for i, (lo, n, nodes) in enumerate(chunks):
        nm = f'{name}_c{i}'
        names.append(nm)
        out.append(f'-- {nodes} search nodes' + NL +
                   f'theorem {nm} : FixedSub.chunkOk {name}Cert {lo} {n} = true := by' + NL +
                   '  decide +kernel' + NL)
    # right-nested joins, every bound a literal
    term = names[-1]
    for i in range(len(chunks) - 2, -1, -1):
        lo, n, _ = chunks[i]
        hi = 2 ** j
        term = (f'(FixedSub.chunkOk_append (n := {hi - lo}) {names[i]}' + NL + '      ' +
                term + ' rfl rfl)' + (NL + '     ' if (len(chunks) - 1 - i) % 6 == 0 else ''))
    total = sum(c[2] for c in chunks)
    g = grp_type(r.ms)
    out.append(f'/-- {rid}: no SDS ({rw["v"]}, {rw["k"]}, {rw["lam"]}) in `{g}` (t = {r.t}, '
               f'|F| = {len(r.fl)},' + NL + f'm = {r.m}, {len(r.cls)} classes, '
               f'{total} search nodes). -/' + NL +
               f'theorem {name}_not_hasSDS : ¬ HasSDS ({g}) {rw["k"]} {lean_int(rw["lam"])} :=' + NL +
               f'  FixedSub.not_hasSDS_of_fixedSubRow {name}_pre' + NL + f'    {term}' + NL +
               '    (by decide) _' + NL)
    return NL.join(out), total, len(chunks)


HEAD = '''module

public import SignedDifferenceSets.FixedSubgroup

/-!
# Rows killed by the fixed-subgroup congruences (R75, L1), part {part}

{ids}.

C9's translate is fixed by the multipliers `us`; on `F = Fix(t)` its restriction meets the weight,
sum and correlation congruences mod `m` (`FixedSubgroup.lean`), and the search over the classes
of `F` finds none. Generated by `solver/fixedsub_rows.py`.
-/

@[expose] public section

namespace SignedDifferenceSets.FixedSubgroupRows

set_option maxRecDepth 100000

'''


def wrap_ids(ids, width=98):
    out, cur = [], ''
    for i, x in enumerate(ids):
        tok = x + (', ' if i + 1 < len(ids) else '')
        if len(cur) + len(tok.rstrip()) > width:
            out.append(cur.rstrip())
            cur = ''
        cur += tok
    out.append(cur.rstrip())
    return NL.join(out)


def part_lean(part, bodies, ids):
    text = (HEAD.format(part=part, ids=wrap_ids(ids)) + NL.join(bodies) + NL +
            'end SignedDifferenceSets.FixedSubgroupRows' + NL)
    return NL.join(l.rstrip() for l in text.split(NL) if l == '' or l.strip())


def choose(rid, rows, ch):
    R, m, t = ch[rid][0]
    return Row(rows[rid], t, m)


def main():
    rows, ch = load_rows(), killing_choices()
    if sys.argv[1] == 'cost':
        for rid in sys.argv[2:]:
            R, m, t = ch[rid][0]
            r = Row(rows[rid], t, m)
            ok, st = r.search()
            print(f'{rid}\tt={t}\tm={m}\tR={R}\t|F|={len(r.fl)}\tgs={len(r.pgs)}\tus={r.us}\t'
                  f'killed={ok}\tsupp={st[0]}\tsign={st[1]}\tleaf={st[2]}', flush=True)
    elif sys.argv[1] == 'emit':
        part, budget, ids = sys.argv[2], int(sys.argv[3]), sys.argv[4:]
        bodies = []
        for rid in ids:
            body, total, nch = row_lean(rid, choose(rid, rows, ch), budget)
            sys.stderr.write(rid + ' ' + str(total) + ' ' + str(nch) + NL)
            bodies.append(body)
        sys.stdout.write(part_lean(part, bodies, ids))
    elif sys.argv[1] == 'nodes':
        budget = int(sys.argv[2])
        for rid in sys.argv[3:]:
            r = choose(rid, rows, ch)
            j, chunks = Search(r).chunks(budget)
            print(f'{rid}	{len(r.cls)}	{r.m}	{j}	{len(chunks)}	{sum(c[2] for c in chunks)}',
                  flush=True)
    elif sys.argv[1] == 'control':
        # control <id> <t>: an `exists` row; the checks hold and the search finds a survivor
        rid, t = sys.argv[2], int(sys.argv[3])
        r = Row(rows[rid], t)
        sr = Search(r)
        ok, nodes = sr.code_nodes(0, 0)
        sys.stderr.write(f'{rid} t={t} m={r.m} |F|={len(r.fl)} R={len(r.cls)} us={r.us} '
                         f'killed={ok} nodes={nodes}' + NL)
        rw, name = r.row, rid.lower()
        us = '[' + ', '.join(map(str, r.us)) + ']'
        ms = '[' + ', '.join(map(str, r.ms)) + ']'
        print(cert_def(name, r, sr, 0))
        print(f'example : FixedSub.FixedSubRow {ms} {rw["k"]} {lean_int(rw["lam"])} {r.t} {us} '
              f'{rw["s"]} {name}Cert := by' + NL + '  decide +kernel' + NL)
        print(f'example : FixedSub.chunkOk {name}Cert 0 1 = false := by' + NL +
              '  decide +kernel')
    elif sys.argv[1] == 'list':
        for rid in sorted(ch, key=lambda x: (ch[x][0][0], int(x[1:]))):
            R, m, t = ch[rid][0]
            print(f'{rid}\t{R}\t{m}\t{t}\t{rows[rid]["key"]}\t{rows[rid]["status"]}')


if __name__ == '__main__':
    main()

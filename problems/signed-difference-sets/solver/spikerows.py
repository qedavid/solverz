"""Row certificates for the spike rule (R94, S1-S5) on Z2 x V: `lean/SignedDifferenceSets/SpikeRuleRows/`.
Usage: python solver/spikerows.py  -> prints the parameters;
python solver/spikerows.py write <num> <id> ... [--split]  -> writes `Part<num>.lean`; --split splits the
`T` search of a `noT` row into `halfTop`/`halfSlice` declarations in chained modules `<Id>T<j>`
(memory per module)."""
import math, sys
from math import gcd

def factor(m):
    f, p = {}, 2
    while p * p <= m:
        while m % p == 0:
            f[p] = f.get(p, 0) + 1; m //= p
        p += 1
    if m > 1: f[m] = f.get(m, 0) + 1
    return f

def sc(q, m):
    if m <= 2: return True
    x = q % m
    for _ in range(m):
        if x == m - 1: return True
        x = x * q % m
    return False

# id, v, k, lam, ms, P prime, even branch (kind, data)
ROWS = [
    ('N13517', 234, 116, 16, [234], 13, 'noT'),
    ('N13560', 234, 202, 6, [3, 78], 13, 'noT'),
    ('N13561', 234, 202, 6, [234], 13, 'noT'),
    ('N25163', 306, 106, 6, [3, 102], 17, 'noT'),
    ('N25164', 306, 106, 6, [306], 17, 'noT'),
    ('N55137', 442, 226, 30, [442], 17, 'noT'),
    ('N55169', 442, 340, 16, [442], 17, 'noT'),
    ('N68905', 494, 342, 18, [494], 19, 'noT'),
    ('N19396', 270, 224, 160, [3, 3, 30], 5, 'sum'),
    ('N55116', 442, 148, 48, [442], 17, 'sum'),
    ('N25247', 306, 264, 8, [3, 102], 17, 'half'),
    ('N13516', 234, 116, 16, [3, 78], 13, 'noT'),
]

def params(rid, v, k, lam, ms, p, kind):
    n = k - lam; R = math.isqrt(n); assert R * R == n and R % 2 == 0
    s = math.isqrt(k + lam * (v - 1)); assert s * s == k + lam * (v - 1)
    i2 = [i for i, m in enumerate(ms) if m % 2 == 0]; assert len(i2) == 1 and ms[i2[0]] % 4 == 2
    j = i2[0]
    ds = [m // 2 if i == j else m for i, m in enumerate(ms)]
    as_ = [1 if i == j else 0 for i in range(len(ms))]
    us = [ds[j] if i == j else 0 for i in range(len(ms))]
    w = math.prod(ds)
    def ppart(d):
        t = 1
        while d % p == 0: d //= p; t *= p
        return t
    dp = [ppart(d) for d in ds]; dq = [d // a for d, a in zip(ds, dp)]
    P, Qn = math.prod(dp), math.prod(dq)
    assert P == p and gcd(P, Qn) == 1 and Qn % 2 == 1
    cP, cQ = Qn, P
    L = 1
    for d in dq: L = L * d // gcd(L, d)
    M = next(m for m in range(0, L * p, L) if m % p == 1)
    primes = list(factor(n))
    def is_mult(t):
        if gcd(t, w) != 1: return False
        for q in primes:
            if not any(all(t % d == pow(q, f, d) % d for d in ds) for f in range(w)): return False
        return True
    t = next(t for t in range(2, w) if is_mult(t) and t % p != 1)
    assert gcd(t - 1, P) == 1
    # self-conjugacy
    for q in factor(R): assert sc(q, p)
    assert all(sc(2, d) for d in dq if d > 1)
    out = dict(id=rid, ms=ms, ds=ds, dp=dp, dq=dq, as_=as_, us=us, k=k, lam=lam, n=n, t=t, s=s, R=R,
               cP=cP, cQ=cQ, M=M, kind=kind, v=v)
    if kind == 'noT':
        m4 = n // 4; f = factor(m4); assert len(f) == 1
        (q, e), = f.items(); assert gcd(q, w) == 1
        out.update(m=m4, q=q, e=e, s2=R // 2)
    elif kind == 'sum':
        assert (k + lam) ** 2 < 4 * s * s
    return out

if __name__ == '__main__' and len(sys.argv) == 1:
    for r in ROWS:
        print(params(*r))

def spike_ok(p, R, s, c):
    for sg in (1, -1):
        for e in (1, -1):
            for sg2 in (1, -1):
                for e2 in (1, -1):
                    a, b = sg * s - e * R, sg2 * R - e2 * R
                    if a % p or b % p: continue
                    be, be2 = a // p, b // p
                    if abs(be + be2 + (e + e2) * R) <= 2 * c and abs(be - be2 + (e - e2) * R) <= 2 * c:
                        return False
    return True

def zmod_group(ms):
    return ' × '.join(f'ZMod {m}' for m in ms)

def lst(xs):
    return '[' + ', '.join(str(x) for x in xs) + ']'

def noT_search(d):
    """`Halving.halfCheck v add 1 m 0 m p s₂`'s search, as in `halvingrows.search`."""
    from a7rows import Search
    S = Search(d['ds'], 1, d['m'], 0, d['q'], d['s2'])
    S.QN, S.T, S.k = d['m'], 0, d['m']
    S.root = lambda: (0, sum(z for _, z in S.cls), [], 0, 0, 0, d['m'])
    return S

def noT_proof(d):
    """(declarations, term) for the `T` search on `Grp ds`, split by `halvingrows.split`."""
    import textwrap
    import halvingrows
    total, dep, cuts = halvingrows.split(noT_search(d))
    if cuts is None:
        return [], "(by decide +kernel)"
    low, ds = d['id'].lower(), lst(d['ds'])
    targs = f"{ds} 1 {d['m']} {d['m']} {d['q']} {d['s2']} {dep}"
    sargs = f"{ds} 1 {d['m']} 0 {d['m']} {d['q']} {d['s2']} {dep}"
    out = [f"set_option maxRecDepth 100000 in\ntheorem {low}_top :\n"
           f"    Halving.halfTop {targs} {cuts[-1]} = true := by\n  decide +kernel\n"]
    for j, (a, b) in enumerate(zip(cuts, cuts[1:])):
        out.append(f"set_option maxRecDepth 100000 in\ntheorem {low}_slice{j} :\n"
                   f"    Halving.halfSlice {sargs} {a} {b} = true := by\n  decide +kernel\n")
    cl = textwrap.wrap(lst(cuts[1:]) + f" {low}_top <|", width=94, break_on_hyphens=False)
    body = "\n".join("    " + c for c in cl)
    chain = "".join(f"    .cons {low}_slice{j} <|\n" for j in range(len(cuts) - 1))
    out.append(f"/-- {d['id']}'s `T` search: cost {round(total)} in {len(cuts) - 1} slices at depth {dep}. -/\n"
               f"theorem {low}_noT :\n"
               f"    onGrp {ds} (fun v add => Halving.halfCheck v add 1 {d['m']} 0 {d['m']} {d['q']} {d['s2']})\n"
               f"      = true :=\n  Halving.halfSearch_of_slices\n{body}\n{chain}    .single\n")
    return out, f"{low}_noT"

PER = 15  # search declarations per module (~0.1 GB each on top of ~2.6 GB)

def search_modules(d):
    """{module name: text}: the `T` search of a `noT` row in chained modules of `PER` declarations."""
    decls, _ = noT_proof(d)
    mods, prev = {}, "SignedDifferenceSets.SpikeRuleRow"
    chunks = [decls[i:i + PER] for i in range(0, len(decls), PER)]
    for j, ch in enumerate(chunks, 1):
        name = f"{d['id']}T{j}"
        doc = wrapdoc(f"{d['id']}: the even branch's `T` search (`T T* = {d['m']}`, fixed by `x ↦ {d['q']}x` "
                      f"on `Grp {lst(d['ds'])}`), declarations chunk {j} of {len(chunks)} (generated by "
                      "`solver/spikerows.py --split`).", first='').removesuffix(' -/')
        mods[name] = "\n".join(["module", "", f"public import {prev}", "", "/-!",
                                f"# The spike rule's rows (R94): {d['id']}'s `T` search, part {j}", "", doc,
                                "-/", "", "@[expose] public section", "",
                                "namespace SignedDifferenceSets.SpikeRuleRows", "", "\n".join(ch),
                                "end SignedDifferenceSets.SpikeRuleRows", ""])
        prev = f"SignedDifferenceSets.SpikeRuleRows.{name}"
    return mods

def theorem(d, split=False):
    rid = d['id'].lower()
    key = f"SDS({d['v']},{d['k']},{d['lam']},[{','.join(map(str, d['ms']))}])"
    p = d['cQ']
    head = (f"    (ms := {lst(d['ms'])}) (ds := {lst(d['ds'])}) (dp := {lst(d['dp'])}) (dq := {lst(d['dq'])})\n"
            f"    (as := {lst(d['as_'])}) (us := {lst(d['us'])}) (k := {d['k']}) (t := {d['t']}) (cP := {d['cP']})"
            f" (cQ := {d['cQ']})\n    (M := {d['M']}) (lam := {d['lam']}) (s := {d['s']}) (R := {d['R']})")
    common = ("    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)\n"
              "    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)\n"
              "    (by decide +kernel)")
    if d['kind'] == 'noT':
        hT = noT_proof(d)[1] if split else "(by decide +kernel)"
        doc = (f"every fibre over `Grp {lst(d['ds'])}` is even (S5, `P` of order {p}), and no `T` with\n"
               f"`T T* = {d['m']}` is fixed by `x ↦ {d['q']}x`.")
        return (wrapdoc(f"{d['id']} {key}: {doc}") + "\n"
                f"theorem {rid}_not_hasSDS : ¬ HasSDS ({zmod_group(d['ms'])}) {d['k']} {d['lam']} :=\n"
                f"  not_hasSDS_of_spikeNoTRow\n{head}\n    (p := {d['q']}) (e := {d['e']}) (m := {d['m']})"
                f" (s₂ := {d['s2']})\n{common}\n"
                f"    (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num) {hT} _\n")
    if d['kind'] == 'sum':
        doc = (f"every fibre over `Grp {lst(d['ds'])}` is even (S5, `P` of order {p}), and then\n"
               f"`2 |s| = {2 * d['s']} > k + λ = {d['k'] + d['lam']}`.")
        return (wrapdoc(f"{d['id']} {key}: {doc}") + "\n"
                f"theorem {rid}_not_hasSDS : ¬ HasSDS ({zmod_group(d['ms'])}) {d['k']} {d['lam']} :=\n"
                f"  not_hasSDS_of_spikeSumRow\n{head}\n{common}\n    (by norm_num) _\n")
    if d['kind'] == 'half':
        kZ, lZ = (d['k'] + d['lam']) // 4, d['lam'] // 2
        doc = (f"every fibre over `Grp {lst(d['ds'])}` is even (S5, `P` of order {p}), so `X / 2`\n"
               f"is an SDS ({d['v'] // 2}, {kZ}, {lZ}) on `{zmod_group(d['ds'])}`: `none` by N5469.")
        return (wrapdoc(f"{d['id']} {key}: {doc}") + "\n"
                f"theorem {rid}_not_hasSDS : ¬ HasSDS ({zmod_group(d['ms'])}) {d['k']} {d['lam']} :=\n"
                f"  not_hasSDS_of_spikeHalfRow\n{head} (kZ := {kZ}) (lamZ := {lZ})\n{common}\n"
                f"    (by norm_num) (by norm_num)\n"
                f"    (fun _ => by convert OrbitRows.n5469_not_hasSDS) _\n")

def wrapdoc(text, first='/-- ', width=99):
    import textwrap
    lines = textwrap.wrap(first + text.replace('\n', ' ') + ' -/', width=width,
                          break_on_hyphens=False, break_long_words=False)
    return '\n'.join(lines)

def part(ids, num, split=False):
    rows = [params(*r) for r in ROWS if r[0] in ids]
    names = ', '.join(r['id'] for r in rows)
    out = ["module", "", "public import SignedDifferenceSets.SpikeRuleRow"]
    if any(r['kind'] == 'half' for r in rows):
        out.append("public import SignedDifferenceSets.OrbitRows.Part55")
    out += ["", "/-!", f"# Rows closed by the spike rule (R94, S1–S5), part {num:02d}", "",
            wrapdoc(f"{len(rows)} rows ({names}): every fibre over `V` is even (`even_of_spikeRow`), then the "
                    "even branch (generated by `solver/spikerows.py`).", first='').removesuffix(' -/'), "-/", "", "@[expose] public section", "",
            "namespace SignedDifferenceSets.SpikeRuleRows", "", "open SpikeRule", ""]
    extra = {}
    for r in rows:
        assert spike_ok(r['cQ'], r['R'], r['s'], r['cP'])
        if split and r['kind'] == 'noT':
            mods = search_modules(r)
            if mods:
                out.insert(3, f"public import SignedDifferenceSets.SpikeRuleRows.{list(mods)[-1]}")
            extra.update(mods)
        out.append(theorem(r, split))
    out.append("end SignedDifferenceSets.SpikeRuleRows")
    text = '\n'.join(out) + '\n'
    return (text, extra) if split else text

if __name__ == '__main__' and len(sys.argv) > 1 and sys.argv[1] == 'write':
    from pathlib import Path
    args = [a for a in sys.argv[2:] if a != '--split']
    out_path = (Path(__file__).resolve().parent.parent / "lean" / "SignedDifferenceSets" / "SpikeRuleRows"
                / f"Part{int(args[0]):02d}.lean")
    res = part(args[1:], int(args[0]), '--split' in sys.argv)
    text, extra = res if isinstance(res, tuple) else (res, {})
    for name, body in extra.items():
        (out_path.parent / f"{name}.lean").write_text(body, encoding="utf-8", newline="\n")
        print("wrote", out_path.parent / f"{name}.lean")
    out_path.write_text(text, encoding="utf-8", newline="\n")
    print("wrote", out_path)

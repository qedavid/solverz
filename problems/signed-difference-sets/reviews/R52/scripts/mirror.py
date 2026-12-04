"""Independent mirror of a ModQSplitRows module, read from the Lean sources the kernel sees.

Checks (own code, not solver/modqrows.py): RowOK from first principles (multiplier condition,
labels, periods by direct power sums mod (q, f), negRow from the orbit of -rep), every leaf by an
own reading of leafOK, the tree shape and every Concl / concl_cons type in the parts and the join,
and the final theorem (v, k, lam) against instances.csv.
Usage: python -I mirror.py ROWS_DIR ID INSTANCES_CSV [Part06,Part07]
"""
import ast, csv, math, re, sys
from pathlib import Path


def lean_defs(text):
    out = {}
    pat = r"^def (\w+) : ([^\n]*?) :=\n?(.*?)(?=^(?:/--|def |theorem |end )|\Z)"
    for m in re.finditer(pat, text, re.S | re.M):
        out[m.group(1)] = (m.group(2), m.group(3).strip())
    return out


def lit(body):
    return ast.literal_eval(body.replace("\n", " "))


def limbs(s):
    a = 0
    for d in lit(s):
        a = a * 10 ** 80 + d
    return a


def parse_leaf(body):
    m = re.match(r"⟨ofLimbs80 (\[.*?\]),\s*ofLimbs80 (\[.*?\]),\s*(\d+)⟩", body, re.S)
    return limbs(m.group(1)), limbs(m.group(2)), int(m.group(3))


def parse_tree(body):
    toks = re.findall(r"\.node|\.leaf|\(|\)|\w+", body)
    pos = 0

    def item():
        nonlocal pos
        t = toks[pos]
        if t == "(":
            pos += 1
            x = item()
            assert toks[pos] == ")"
            pos += 1
            return x
        if t == ".leaf":
            pos += 1
            name = toks[pos]
            pos += 1
            return ("leaf", name)
        if t == ".node":
            pos += 1
            a = item()
            b = item()
            return ("node", a, b)
        raise ValueError(t)

    x = item()
    assert pos == len(toks), (pos, len(toks))
    return x


def unpk(B, n, N):
    out = []
    for _ in range(n):
        out.append(N % B)
        N //= B
    return out


def centre(q, a):
    a %= q
    return a - q if 2 * a > q else a


def leaf_ok(q, r, P, B, acc, ys, xs):
    a = len(acc)
    Yd = unpk(256, (r - 1) * a, ys)
    Ys = [Yd[i * a:(i + 1) * a] for i in range(r - 1)]
    Xd = unpk(P, (r - 1) * (r - 1), xs)
    Xs = [Xd[i * (r - 1):(i + 1) * (r - 1)] for i in range(r - 1)]
    if not a * q * q < B or not (r - 1) * P * P < B or P < 3:
        return False, "bounds"
    if any(len(row) > r or any(e >= q for e in row) for row in acc):
        return False, "rows"
    if any(y >= q for Y in Ys for y in Y):
        return False, "Y digit >= q"
    Cs = []
    for Y in Ys:
        s = [0] * r
        for y, row in zip(Y, acc):
            for j, e in enumerate(row):
                s[j] += y * e
        c = [centre(q, x) for x in s]
        if sum(abs(x) for x in c) >= q:
            return False, "l1"
        Cs.append(c)
    for j in range(r - 1):
        w = [0] * r
        for x, c in zip(Xs[j], Cs):
            for i in range(r):
                w[i] += x * c[i]
        tgt = [0] * r
        tgt[j] += 1
        tgt[r - 1] -= 1
        if any((w[i] - tgt[i]) % P for i in range(r)):
            return False, "X row %d" % j
    return True, Cs


def rank_q(M):
    from fractions import Fraction
    A = [[Fraction(x) for x in row] for row in M]
    rk, col = 0, 0
    ncol = len(A[0]) if A else 0
    while rk < len(A) and col < ncol:
        piv = next((i for i in range(rk, len(A)) if A[i][col] != 0), None)
        if piv is None:
            col += 1
            continue
        A[rk], A[piv] = A[piv], A[rk]
        for i in range(len(A)):
            if i != rk and A[i][col] != 0:
                f = A[i][col] / A[rk][col]
                A[i] = [x - f * y for x, y in zip(A[i], A[rk])]
        rk += 1
        col += 1
    return rk


def periods(q, f, v, labs, r):
    d = len(f)
    T = [1] + [0] * (d - 1)
    per = [[0] * d for _ in range(r)]
    for y in range(v):
        c = labs[y]
        per[c] = [(a + b) % q for a, b in zip(per[c], T)]
        top = T[-1]
        T = [0] + T[:-1]
        T = [(a - top * b) % q for a, b in zip(T, f)]
    return per, T


def is_prime(n):
    return n >= 2 and all(n % p for p in range(2, math.isqrt(n) + 1))


def check_row(rows_dir, rid, rep):
    data = (rows_dir / rid / "Data.lean").read_text(encoding="utf-8")
    D = lean_defs(data)
    labs, exps, reps = lit(D["labs"][1]), lit(D["exps"][1]), lit(D["reps"][1])
    m = re.search(r"theorem row_ok : RowOK (\d+) (\d+) (-?\d+) (\d+) (\d+) labs exps reps fls rhos ps0", data)
    v, k, lam, t, q = map(int, m.groups())
    r = len(reps)
    n = k - lam
    rep.append("row %s: v=%d k=%d lam=%d n=%d t=%d q=%d r=%d" % (rid, v, k, lam, n, t, q, r))
    ok = 0 < k < v and n > 0 and math.gcd(v, n) == 1 and n % q == 0 and is_prime(q) and math.gcd(t, v) == 1
    for p in range(2, n + 1):
        if n % p == 0 and is_prime(p):
            ok = ok and any(t % v == pow(p, f, v) for f in range(v))
    s2 = n + lam * v
    rep.append("  arithmetic ok=%s; s^2 = n + lam v = %d square=%s" % (ok, s2, math.isqrt(s2) ** 2 == s2))
    lab_ok = len(labs) == v and len(exps) == v and all(
        labs[y] < r and (pow(t, exps[y]) * reps[labs[y]]) % v == y for y in range(v)) and all(x < v for x in reps)
    orb = {}
    for y in range(v):
        orb.setdefault(labs[y], set()).add(y)
    true_orb = all({(x * t) % v for x in O} == O for O in orb.values()) and len(orb) == r
    rep.append("  labels ok=%s; classes are the t-orbits=%s; orbit sizes=%s" % (
        lab_ok, true_orb, sorted({len(O) for O in orb.values()})))
    fnames = re.findall(r"\w+", D["fls"][1])
    rnames = re.findall(r"\w+", D["rhos"][1])
    neg = [labs[(v - x) % v] for x in reps]
    pair_ok = True
    for fn, rn in zip(fnames, rnames):
        f = lit(D[fn][1])
        rho = lit(D[rn][1])
        per, Tv = periods(q, f, v, labs, r)
        const = all(all(x == 0 for x in p[1:]) for p in per)
        good = len(f) > 0 and Tv == [1] + [0] * (len(f) - 1) and const
        good = good and [p[0] for p in per] == rho and sum(rho) % q == 0
        nb = [sum(rho[c] for c in range(r) if neg[c] == c2) for c2 in range(r)]
        good = good and nb == lit(D[rn[:-1] + "b"][1])
        pair_ok = pair_ok and good
    npairs = len(fnames)
    chain = all(D["ps%d" % i][1].replace(" ", "") == "(r%da,r%db)::ps%d" % (i, i, i + 1) for i in range(npairs))
    chain = chain and D["ps%d" % npairs][1] == "[]"
    rep.append("  pairs=%d, every pairOK and negRow ok=%s; ps chain ok=%s" % (npairs, pair_ok, chain))
    rows = {"r%d%s" % (i, s): lit(D["r%d%s" % (i, s)][1]) for i in range(npairs) for s in "ab"}
    return (v, k, lam, q, r, npairs, rows)


def check_parts(rows_dir, rid, q, r, npairs, rows, only_parts, rep):
    concl = {}
    stats = {"leaves": 0, "closed": 0}
    fails = []
    ranks = set()
    parts = sorted((rows_dir / rid).glob("Part*.lean"))
    cpat = (r"theorem (c\d+) : Concl (\d+) (\d+) ps(\d+) \[([^\]]*)\] :=\s*concl_of_treeOK "
            r"\(B := (\d+)\) _ _ (t\d+) \(by decide \+kernel\)")
    for pf in parts:
        txt = pf.read_text(encoding="utf-8")
        Dp = lean_defs(txt)
        for mm in re.finditer(cpat, txt):
            name, qq, rr, psi, accs, B, tn = mm.groups()
            qq, rr, psi, B = int(qq), int(rr), int(psi), int(B)
            accn = [x.strip() for x in accs.split(",") if x.strip()]
            concl[name] = (qq, rr, psi, accn)
            hdr = qq == q and rr == r and len(accn) == psi
            hdr = hdr and all(accn[j][:-1] == "r%d" % (psi - 1 - j) for j in range(psi))
            if not hdr:
                fails.append((name, "header"))
            if only_parts and pf.stem not in only_parts:
                continue
            tree = parse_tree(Dp[tn][1])

            def walk(tr, i, acc):
                if i == npairs:
                    if tr[0] != "leaf":
                        fails.append((name, "node at the end"))
                        return
                    ys, xs, P = parse_leaf(Dp[tr[1]][1])
                    stats["leaves"] += 1
                    res = leaf_ok(qq, rr, P, B, [rows[a] for a in acc], ys, xs)
                    if res[0]:
                        stats["closed"] += 1
                        if stats["leaves"] % 61 == 1:
                            ranks.add(rank_q(res[1]))
                    else:
                        fails.append((tr[1], res[1]))
                    return
                if tr[0] != "node":
                    fails.append((name, "leaf at depth %d" % i))
                    return
                walk(tr[1], i + 1, ["r%da" % i] + acc)
                walk(tr[2], i + 1, ["r%db" % i] + acc)

            walk(tree, psi, accn)
    rep.append("  parts=%d slices=%d leaves checked=%d closed=%d fails=%s ranks over Q (sample)=%s" % (
        len(parts), len(concl), stats["leaves"], stats["closed"], fails[:5], sorted(ranks)))
    return concl, fails


def check_join(rows_dir, rid, q, r, concl, fails, rep):
    jt = (rows_dir / (rid + ".lean")).read_text(encoding="utf-8")
    jpat = r"theorem (j\d*) : Concl (\d+) (\d+) ps(\d+) \[([^\]]*)\] :=\s*concl_cons (\w+) (\w+)"
    nj = 0
    for mm in re.finditer(jpat, jt):
        name, qq, rr, psi, accs, a, b = mm.groups()
        nj += 1
        concl[name] = (int(qq), int(rr), int(psi), [x.strip() for x in accs.split(",") if x.strip()])
        A, Bb, me = concl.get(a), concl.get(b), concl[name]
        good = bool(A and Bb) and A[2] == Bb[2] == me[2] + 1
        good = good and A[3] == ["r%da" % me[2]] + me[3] and Bb[3] == ["r%db" % me[2]] + me[3]
        good = good and me[0] == q and me[1] == r and A[:2] == Bb[:2] == me[:2]
        if not good:
            fails.append((name, "join type"))
    top = concl.get("j")
    fpat = r"theorem (\w+) : \S HasSDS \(ZMod (\d+)\) (\d+) (-?\d+) :=\s*not_hasSDS_of_modQ \(hq := prime_q\) row_ok j"
    mt = re.search(fpat, jt)
    rep.append("  join: %d concl_cons steps; top j = %s; final theorem %s; fails=%s" % (
        nj, top, mt.groups() if mt else None, fails[:5]))
    return mt


def main(rows_dir, rid, inst, only_parts=None):
    rows_dir = Path(rows_dir)
    rep = []
    v, k, lam, q, r, npairs, rows = check_row(rows_dir, rid, rep)
    concl, fails = check_parts(rows_dir, rid, q, r, npairs, rows, only_parts, rep)
    mt = check_join(rows_dir, rid, q, r, concl, fails, rep)
    key = {row["id"]: row for row in csv.DictReader(open(inst, encoding="utf-8"))}[rid]
    match = bool(mt) and (int(mt.group(2)), int(mt.group(3)), int(mt.group(4))) == (v, k, lam)
    match = match and key["key"] == "SDS(%d,%d,%d,[%d])" % (v, k, lam, v)
    rep.append("  instances.csv: %s status=%s; statement matches the key=%s" % (key["key"], key["status"], match))
    print("\n".join(rep), flush=True)


if __name__ == "__main__":
    main(*sys.argv[1:4], only_parts=sys.argv[4].split(",") if len(sys.argv) > 4 else None)

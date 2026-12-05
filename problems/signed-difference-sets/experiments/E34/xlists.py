"""E34: the contraction and channel lists of join.py, enumerated in exact arithmetic.

python xlists.py <key> [seconds]  -> one JSON line: contraction count (s > 0, both signs), per order u its list size
                                    ('all': with every V-translate, as join.py and the structure engine record it) or 'cut'

Same lists as engine/join.py (an unchanged copy of the join's and the structure engine's join.py): the same Row,
admissible t, Galois classes, orbit setups (forms A, B, C), value bound, fibre-value tests, form-B filter and
translate closure. What differs is every step where join.py used floating point:
- value sets beyond the raw patterns: Fincke-Pohst in exact rationals (join.py: floats, slack 1e-6); for a
  non-prime-power u the bound max |sigma(r)| <= |U| and the support bound ceil(max |sigma(r)|) are decided in
  certified fixed point, with an exact equality test where the bounds cannot separate;
- the orbit search (join.py: enumk.exe, a floating-point Cauchy-Schwarz filter with slack 1e-6): a depth-first search
  in Python whose only prune besides the integer budget and support tests is a certified one: the value of the
  trivial character of V under each embedding is kept in fixed point (2^-P units, cos/sin from 60-digit decimals) with
  a proven error bound, and a branch is cut only when the bound shows ||psi0(X)| - sqrt(n)| > sqrt(tail * w * rem);
- the leaf test (join.py: FFT with a 1e-6 filter, then rounding): X X^(-1) = n checked in exact integers in
  Z[zeta_u][V] (the contraction: c c^(-1) = n + lam |U| V in integers).
So no floating-point value decides whether a candidate is kept.
"""
import itertools
import json
import math
import os
import subprocess
import sys
import tempfile
import time
from decimal import Decimal, getcontext
from fractions import Fraction

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "engine"))
import join as J  # noqa: E402  (Row and the integer helpers; its float list builders are never called)

P = 48  # fixed-point bits of the embedding tables
PI60 = Decimal("3.141592653589793238462643383279502884197169399375105820974944592307816")
CAND_CAP = J.CAPS["cand_cap"]  # list size cap as join.py (a list over it is 'cut' there too)
VALUE_CAP = J.CAPS["value_cap"]
TMP = tempfile.gettempdir()


class Cut(Exception):
    pass


class NotExact(Exception):
    """A certified comparison could not be separated and no exact fallback applies (never silently decided)."""


# ---------------------------------------------------------------- embedding tables (certified)
def _cos_sin(num, den):
    getcontext().prec = 70
    x = 2 * PI60 * num / den
    c, s, term, k = Decimal(0), Decimal(0), Decimal(1), 0
    while True:  # term = x^k / k!
        if k % 4 == 0:
            c += term
        elif k % 4 == 1:
            s += term
        elif k % 4 == 2:
            c -= term
        else:
            s -= term
        k += 1
        term = term * x / k
        if abs(term) < Decimal(10) ** -65 and k > 10:
            break
    scale = Decimal(2) ** P
    return int((c * scale).to_integral_value()), int((s * scale).to_integral_value())


_EMB = {}


def emb(u):
    """(ks, C, S): one embedding per conjugate pair zeta -> exp(2 pi i k/u); C[k][j], S[k][j] = cos, sin(2 pi jk/u)
    in units of 2^-P, each within 1 unit."""
    if u not in _EMB:
        d = J.phi(u)
        ks = [k for k in range(1, u) if math.gcd(k, u) == 1 and k <= u - k] if u > 2 else [1]
        C = [[_cos_sin(j * k, u)[0] for j in range(d)] for k in ks]
        S = [[_cos_sin(j * k, u)[1] for j in range(d)] for k in ks]
        _EMB[u] = (ks, C, S)
    return _EMB[u]


def cert_vals(u, r):
    """Fixed-point (re_k, im_k) of r under each embedding, and the error bound (units) of each coordinate."""
    ks, C, S = emb(u)
    re = tuple(sum(a * c for a, c in zip(r, Ck)) for Ck in C)
    im = tuple(sum(a * s for a, s in zip(r, Sk)) for Sk in S)
    return re, im, sum(abs(a) for a in r)


def abs2_bounds(re, im, err):
    """Bounds (lo, hi) on |z|^2 in units of 2^-2P for |Re - re| <= err, |Im - im| <= err."""
    a, b = abs(re), abs(im)
    lo = max(0, a - err) ** 2 + max(0, b - err) ** 2
    hi = (a + err) ** 2 + (b + err) ** 2
    return lo, hi


# ---------------------------------------------------------------- exact ring arithmetic in Z[zeta_u]
def ring_mul(u, x, y):
    """x * y in reduced coordinates (lists of length phi(u))."""
    RM = J.redmat(u)
    acc = [0] * u
    for i, a in enumerate(x):
        if a:
            for j, b in enumerate(y):
                if b:
                    acc[(i + j) % u] += a * b
    return [int(t) for t in np.array(acc, dtype=object) @ RM.astype(object)]


def ring_conj(u, x):
    RM = J.redmat(u)
    acc = [0] * u
    for i, a in enumerate(x):
        acc[(-i) % u] += a
    return [int(t) for t in np.array(acc, dtype=object) @ RM.astype(object)]


def abs2_vs(u, r, m2):
    """Compare max over embeddings of |sigma(r)|^2 with the integer m2: -1, 0, +1 (exactly)."""
    re, im, err = cert_vals(u, r)
    M2 = m2 << (2 * P)
    any_gt, all_lt = False, True
    unsure = []
    for k in range(len(re)):
        lo, hi = abs2_bounds(re[k], im[k], err)
        if lo > M2:
            any_gt = True
        if hi >= M2:
            all_lt = False
            if lo <= M2:
                unsure.append(k)
    if any_gt:
        return 1
    if all_lt:
        return -1
    # some embedding cannot be separated from m2: exact test r * conj(r) == m2 (then every |sigma(r)|^2 = m2)
    w = ring_mul(u, r, ring_conj(u, r))
    if w == [m2] + [0] * (len(w) - 1):
        return 0
    raise NotExact(f"|sigma(r)|^2 vs {m2} for r = {r} (u = {u})")


# ---------------------------------------------------------------- value sets
def exact_short_vectors(G, B, cap):
    """All integer r with r^T G r <= B, Fincke-Pohst in exact rationals."""
    d = len(G)
    q = [[Fraction(G[i][j]) for j in range(d)] for i in range(d)]
    for i in range(d):
        for j in range(i + 1, d):
            q[j][i] = q[i][j]
            q[i][j] = q[i][j] / q[i][i]
        for a in range(i + 1, d):
            for b in range(a, d):
                q[a][b] -= q[a][i] * q[i][b]
    out, x = [], [0] * d

    def rec(i, rem):
        if i < 0:
            out.append(tuple(x))
            if len(out) > cap:
                raise Cut("value set")
            return
        c = sum((q[i][j] * x[j] for j in range(i + 1, d)), Fraction(0))
        t = rem / q[i][i]
        s = math.sqrt(max(float(t), 0.0))
        lo, hi = math.floor(-float(c) - s) - 2, math.ceil(-float(c) + s) + 2
        while lo <= hi and (lo + c) ** 2 > t:
            lo += 1
        while hi >= lo and (hi + c) ** 2 > t:
            hi -= 1
        assert (lo - 1 + c) ** 2 > t and (hi + 1 + c) ** 2 > t, "integer range not bracketed"
        for xi in range(lo, hi + 1):
            x[i] = xi
            rec(i - 1, rem - q[i][i] * (xi + c) ** 2)
        x[i] = 0

    rec(d - 1, Fraction(B))
    return out


def value_set(row, u, B):
    """As join.value_set: nonzero reduced r with T(r) <= B that can be a fibre value, sorted (T, min support, r)."""
    d = J.phi(u)
    G = [[J.ramanujan(u, i - j) for j in range(d)] for i in range(d)]
    Gm = np.array(G, dtype=np.int64)
    Mx = row.nU // u
    if (2 * Mx + 1) ** u <= J.RAW_CAP:  # join.py's raw path is integer arithmetic already
        C = np.array(list(itertools.product(range(-Mx, Mx + 1), repeat=u)), dtype=np.int64)
        R = C @ J.redmat(u)
        T = np.einsum("ni,ij,nj->n", R, Gm, R)
        S = np.abs(C).sum(axis=1)
        keep = (T > 0) & (T <= B) & (S <= row.k)
        R, T, S = R[keep], T[keep], S[keep]
        if len(R) == 0:
            return []
        uq, inv = np.unique(R, axis=0, return_inverse=True)
        inv = inv.ravel()
        ms = np.full(len(uq), 10 ** 9, dtype=np.int64)
        np.minimum.at(ms, inv, S)
        tt = np.zeros(len(uq), dtype=np.int64)
        tt[inv] = T
        return sorted((int(t), int(s), tuple(int(x) for x in r)) for t, s, r in zip(tt, ms, uq))
    vecs = exact_short_vectors(G, B, VALUE_CAP)
    pf = J.prime_factors(u)
    out = []
    step = u // pf[0] if len(pf) == 1 else None
    for r in vecs:
        if not any(r):
            continue
        T = sum(r[i] * G[i][j] * r[j] for i in range(d) for j in range(d))
        if T > B:
            continue
        if step is not None:
            raw = list(r) + [0] * (u - d)
            supp, ok = 0, True
            for j in range(step):
                sl = raw[j::step]
                lo, hi = -Mx - min(sl), Mx - max(sl)
                if lo > hi:
                    ok = False
                    break
                supp += min(sum(abs(a + sh) for a in sl) for sh in range(lo, hi + 1))
            if not ok:
                continue
        else:
            # join.py: reject if max|sigma r| > |U|; supp = max(1, ceil(max|sigma r|))
            if abs2_vs(u, list(r), row.nU ** 2) > 0:
                continue
            m = 1
            while abs2_vs(u, list(r), m * m) > 0:
                m += 1
            supp = m
        if supp > row.k:
            continue
        out.append((T, supp, tuple(r)))
    out.sort()
    return out


# ---------------------------------------------------------------- exact leaf tests
def exact_channel(row, u, X, n):
    """X X^(-1) = n exactly in Z[zeta_u][V]; X: (nV, phi(u)) int array."""
    nV, d = X.shape
    A = np.zeros((nV, u), dtype=np.int64)
    A[:, :d] = X
    B = A[:, (-np.arange(u)) % u]  # conjugate: coefficient of zeta^j moves to zeta^-j
    shift = (np.arange(u)[None, :] - np.arange(u)[:, None]) % u  # [j, m] -> (m - j) mod u
    Bs = B[:, shift]  # (nV, j, m) = B[h, (m - j) mod u]
    R = np.einsum("dhj,hjm->dm", A[row.addV], Bs)  # sum_h X_(h+delta) conj(X_h)
    red = R @ J.redmat(u)
    target = np.zeros((nV, d), dtype=np.int64)
    target[0, 0] = n
    return bool((red == target).all())


def exact_contraction(row, c, n, lam):
    want = np.full(row.nV, lam * row.nU, dtype=np.int64)
    want[0] += n
    R = (c[row.addV] * c[None, :]).sum(axis=1)  # sum_h c_(h+delta) c_h
    return bool((R == want).all())


# ---------------------------------------------------------------- the orbit search (xenum.exe, certified integers)
XENUM = os.environ.get("XENUM", os.path.join(HERE, "xenum.exe"))
FP = 20  # fixed-point bits of xenum's inputs; each input is within 1 unit of 2^-FP of its true value
BELOW_NORMAL = 0x4000
XENUM_SHARE = 0.35  # of a case's time cap, for the orbit search of one order before the spectral builder takes over
# every character of V tested at every node (1), or the trivial one inside the tree and all at the leaves (0, as
# enumk): the contraction always uses 1 (much faster there); the channel lists XENUM_ALLCHARS (default 0)
ALLCHARS = int(os.environ.get("XENUM_ALLCHARS", "0"))
_TAB = {}


def table(den):
    """e(t / den) for t < den as (cos, sin) ints in units 2^-P (P = 48), each within 1 unit."""
    if den not in _TAB:
        _TAB[den] = [_cos_sin(t, den) for t in range(den)]
    return _TAB[den]


def to_fp(x48, terms):
    """A sum of `terms` 48-bit values (each within 1 unit) -> FP bits, within 1 unit (needs terms < 2^(47 - FP))."""
    assert terms < 1 << (47 - FP)
    sh = P - FP
    return (x48 + (1 << (sh - 1))) >> sh


def run_xenum(row, orbs, vals, budget, kcap, w2, targets, deadline, allchars):
    """vals: [(cost, supp, (re, im) in FP units)]. -> (complete, [[(orbit, value index), ...], ...])."""
    E = row.expV
    tab = table(E)
    wts = [E // a for a in row.vinv]
    vel = row.vel
    pair = [[sum(a * h * w for a, h, w in zip(av, hv, wts)) % E for hv in vel] for av in vel]
    lines = [len(vel), len(orbs), len(vals), budget, kcap, w2, max(50, int((deadline - time.time()) * 1000)),
             CAND_CAP * 4, FP, allchars]
    lines += list(targets)
    lines += [len(o) for o in orbs]
    for o in orbs:
        for c in range(len(vel)):
            re = sum(tab[pair[c][h]][0] for h in o)
            im = sum(tab[pair[c][h]][1] for h in o)
            lines += [to_fp(re, len(o)), to_fp(im, len(o))]
    for cost, supp, (re, im) in vals:
        lines += [cost, supp, re, im]
    path = os.path.join(TMP, f"xenum_{os.getpid()}.txt")
    with open(path, "w", encoding="ascii") as f:
        f.write(" ".join(map(str, lines)))
    try:
        out = subprocess.run([XENUM, path], capture_output=True, text=True, creationflags=BELOW_NORMAL,
                             timeout=max(5.0, deadline - time.time() + 5)).stdout.split("\n")
    except subprocess.TimeoutExpired:
        raise Cut("xenum timeout")
    finally:
        try:
            os.remove(path)
        except OSError:
            pass
    if not out[0].startswith("status"):
        raise Cut("xenum failed")
    res = [[tuple(map(int, t.split(":"))) for t in line.split()[1:]] for line in out[2:] if line.startswith("x")]
    return out[0].split()[1] == "complete", res, out[1]


# ---------------------------------------------------------------- the contraction
def contraction_list(row, deadline, both_signs):
    n, k, lam, nU, nV = row.n, row.k, row.lam, row.nU, row.nV
    s2 = n + lam * row.v
    s = math.isqrt(s2) if s2 >= 0 else -1
    if s < 0 or s * s != s2:
        return []
    M = set(row.units())
    for q in J.prime_factors(n):
        M &= J.generated(q, row.expV)
    orbs = J.orbits_of_maps(nV, [row.mulV(t) for t in sorted(M)])
    orbs.sort(key=len, reverse=True)
    Q = n + lam * nU
    if Q < 0:
        return []
    signs = (s, -s) if (both_signs and s) else (s,)
    avals = [a for a in sorted(range(-nU, nU + 1), key=lambda a: (a * a, a)) if a]
    vals = [(a * a, abs(a), (a << FP, 0)) for a in avals]
    ok, cands, _ = run_xenum(row, orbs, vals, Q, k, 1, [s2] + [n] * (nV - 1), deadline, 1)
    if not ok:
        raise Cut("contraction")
    out = []
    for cand in cands:
        c = np.zeros(nV, dtype=np.int64)
        for i, vi in cand:
            c[orbs[i]] = avals[vi]
        if int(c.sum()) in signs and exact_contraction(row, c, n, lam):
            out.append(c)
    return out


# ---------------------------------------------------------------- one channel order
def channel_list(row, u, deadline):
    """As join.channel_list_raw for a class of order u, exactly. -> (info, number of X with all V-translates)."""
    n, k, nV = row.n, row.k, row.nV
    d = J.phi(u)
    T = row.admissible(u)
    Tn = [t for t in T if t % row.expV != 1 % row.expV]
    info = dict(u=u, T=len(T))
    zero = tuple([0] * len(row.vinv))
    t = None
    if not Tn:
        mode, setups = "C", [(zero, [np.array([h]) for h in range(nV)])]
    else:
        t0 = [t_ for t_ in Tn if math.gcd(t_ - 1, row.expV) == 1]
        if t0:
            mode = "A"
            setups = [(zero, J.orbits_of_maps(nV, [row.mulV(t_) for t_ in Tn]))]
        else:
            mode = "B"
            best = None
            for t_ in Tn[:60]:
                ncls = math.prod(math.gcd(t_ - 1, a) for a in row.vinv)
                norb = len(J.orbits_of_maps(nV, [row.mulV(t_)]))
                if best is None or (norb, ncls) < best[0]:
                    best = ((norb, ncls), t_)
            t = best[1]
            setups = [(g, J.orbits_of_maps(nV, [row.affV(t, g)]))
                      for g in itertools.product(*[range(math.gcd(t - 1, a)) for a in row.vinv])]
    info["mode"] = mode
    budget = d * n
    Lmin = min(len(o) for g, orbs in setups for o in orbs)
    vals = value_set(row, u, budget // Lmin)
    info["values"] = len(vals)
    tu = table(u)
    zv = []
    for _, _, r in vals:  # r under zeta -> e(1/u), within 1 unit of 2^-FP
        n1 = sum(abs(x) for x in r)
        zv.append((to_fp(sum(x * tu[m][0] for m, x in enumerate(r)), n1 + 1),
                   to_fp(sum(x * tu[m][1] for m, x in enumerate(r)), n1 + 1)))
    w2 = 1 if d == 1 else 2
    sols = []
    for g, orbs in setups:
        orbs = sorted(orbs, key=len, reverse=True)
        ok, cands, stat = run_xenum(row, orbs, [(tr, s_, z) for (tr, s_, _), z in zip(vals, zv)], budget, k, w2,
                                    [n] * nV, deadline, ALLCHARS)
        info["xenum"] = stat
        if not ok:
            raise Cut("channel")
        for cand in cands:
            Xr = np.zeros((nV, d), dtype=np.int64)
            for i, vi in cand:
                Xr[orbs[i]] = vals[vi][2]
            if exact_channel(row, u, Xr, n):
                sols.append(Xr)
    info["normal"] = len(sols)
    if not sols:
        return info, 0
    S = np.array(sols)
    if mode == "B" and len(S) * nV * nV * d <= 50_000_000:  # as join.py: X^(t2) = g X for the other t2
        keep = np.ones(len(S), dtype=bool)
        for t2 in Tn[:12]:
            if t2 == t:
                continue
            mt = row.mulV(t2)
            for i in range(len(S)):
                if not keep[i]:
                    continue
                Xt = S[i][mt]
                keep[i] = any((Xt == S[i][row.addV[a]]).all() for a in range(nV))
        S = S[keep]
        info["filtered"] = int(len(S))
    if mode != "C":
        if len(S) * nV > CAND_CAP * 4:
            raise Cut("list too long")
        allX = S[:, row.addV, :].reshape(len(S) * nV, nV, d)
        allX = np.unique(allX.reshape(len(allX), -1), axis=0).reshape(-1, nV, d)
    else:
        allX = S
    if len(allX) > CAND_CAP:
        raise Cut("list too long")
    return info, int(len(allX))


def run(key, sec):
    inv, k, lam = J.parse_key(key)
    row = J.Row(inv, k, lam)
    t0 = time.time()
    res = dict(key=key, U=row.uinv, V=row.vinv, n=row.n)
    if not row.P or row.nV == 1:
        res["status"] = "na"
        return res
    deadline = t0 + sec
    try:
        res["contr"] = len(contraction_list(row, deadline, both_signs=False))  # s > 0, as both engines record it
    except Cut:
        res["status"] = "cut"
        res["where"] = "contraction"
        res["sec"] = round(time.time() - t0, 2)
        return res
    us = sorted({cl["u"] for cl in row.classes()})
    res["orders"] = {}
    res["status"] = "complete"
    for u in us:  # smallest orders first; a cut order does not stop the others (a partial join uses some orders)
        try:
            try:  # the orbit search first (a share of the time), then the exact spectral builder (xspec.py)
                info, size = channel_list(row, u, min(deadline, time.time() + XENUM_SHARE * sec))
            except Cut as e1:
                import xspec  # imports this file as `xlists`: its Cut is not this module's Cut when run as a script
                try:
                    info, size = xspec.channel_list(row, u, deadline)
                except Exception as e2:  # noqa: BLE001
                    if type(e2).__name__ in ("Cut", "NotExact"):
                        raise (Cut if type(e2).__name__ == "Cut" else NotExact)(str(e2))
                    raise
                info["xenum"] = f"cut ({e1})"
            res["orders"][str(u)] = size
            res.setdefault("info", {})[str(u)] = info
            if size == 0:
                res["status"] = "empty list"  # a complete empty list: no SDS (given C10 and Thm 3.4)
                break
        except Cut as e:
            res["orders"][str(u)] = "cut"
            res["status"] = "partial"
            res.setdefault("where", []).append(f"u={u}: {e}")
        except NotExact as e:
            res["orders"][str(u)] = "notexact"
            res["status"] = "partial"
            res.setdefault("where", []).append(str(e))
    res["sec"] = round(time.time() - t0, 2)
    return res


if __name__ == "__main__":
    print(json.dumps(run(sys.argv[1], float(sys.argv[2]) if len(sys.argv) > 2 else 60.0)), flush=True)

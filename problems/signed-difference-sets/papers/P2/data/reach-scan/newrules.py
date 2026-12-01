"""Deciders for the A/B criteria outside the coverage mirror, each wrapping its generator's functions in solver/
(imported, never run). fn(v, k, lam, ms, key) -> truthy certificate excerpt or None. FN collects them."""
import contextlib
import functools
import io
import itertools
import math
import os
import sys

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
SOLVER = os.path.abspath(os.path.join(HERE, "..", "..", "..", "..", "solver"))
sys.path.insert(0, SOLVER)

import cuberule  # noqa: E402
import ruleerows  # noqa: E402
import ruleqrows  # noqa: E402
import ruleqsignrows  # noqa: E402
import macountrows  # noqa: E402
import macombrows  # noqa: E402
import marows  # noqa: E402
import descentrows  # noqa: E402
import halfrows  # noqa: E402

PAIRS = macombrows.ma_pairs()
FN = {}


def rule(name):
    def deco(f):
        FN[name] = f
        return f
    return deco


def primes_of(n):
    return marows.primes_of(abs(n)) if n else []


def sign_sum(v, k, lam):
    t = k + lam * (v - 1)
    return math.isqrt(t) if t >= 0 and math.isqrt(t) ** 2 == t else None


# --- C96: the cube rule (cuberule.cert redoes every kernel check; asserts mean "does not apply") -------------------

@rule("C96")
def c96(v, k, lam, ms, key):
    n = k - lam
    if n <= 0 or cuberule.split(n) is None:
        return None
    try:
        ds, r, x, u, j, N, p, m, a, b = cuberule.cert(ms, k, lam)
    except (AssertionError, StopIteration):
        return None
    return ("r", r, "j", j, "p", p, "m", m)


# --- C89: Rule E (ruleerows.cert: first map onto Z4 x Z8 x V found, then the box test) ------------------------------

@rule("C89")
def c89(v, k, lam, ms, key):
    c = ruleerows.cert(ms, k, lam)
    return c[:5] if c else None


# --- C91 L0: Rule Q plain bound (ruleqrows.certificate: every g of odd prime order, us = C9's M or C73's) ----------

def ram_primes(v, k, lam, ms):
    """Primes p with C73's setting (RamList): p || n, p || v, gcd(s, v/p) = 1, the other primes of n prime to v."""
    n = k - lam
    s = sign_sum(v, k, lam)
    out = []
    if n <= 0 or s is None:
        return out
    for p in primes_of(n):
        if n % (p * p) == 0 or v % p or (v // p) % p == 0 or math.gcd(s, v // p) != 1:
            continue
        if any(v % q == 0 for q in primes_of(n) if q != p):
            continue
        if any(math.lcm(*ms) % d for d in ms):
            continue
        out.append(p)
    return out


def with_ram(p, f, *args):
    """Run a ruleq function with C73's multipliers for prime p (the generator keys RAM by row id)."""
    tag = "__reach__"
    ruleqrows.RAM[tag] = p
    try:
        return f(*args, tag)
    finally:
        ruleqrows.RAM.pop(tag, None)


@rule("C91L0")
def c91_l0(v, k, lam, ms, key):
    n = k - lam
    if n > 0 and math.gcd(v, n) == 1:
        c = ruleqrows.certificate(key)
        if c:
            return ("C9", "m", c[5], "g", c[4], "U", c[6])
    for p in ram_primes(v, k, lam, ms):
        c = with_ram(p, ruleqrows.certificate, key)
        if c:
            return ("C73", p, "m", c[5], "g", c[4], "U", c[6])
    return None


# --- C91 signs L1/L2 (ruleqsignrows.certificate on P = <g>, every cyclic subgroup of prime-power order) -----------

def cyclic_pp_subgroups(ms):
    """(m, generator) for each cyclic subgroup of prime-power order m > 1 (one generator each)."""
    seen, out = set(), []
    for x in itertools.product(*[range(d) for d in ms]):
        order = math.lcm(*[d // math.gcd(a, d) for a, d in zip(x, ms)])
        if order == 1 or len(primes_of(order)) != 1:
            continue
        P = frozenset(tuple(i * a % d for a, d in zip(x, ms)) for i in range(order))
        if P in seen:
            continue
        seen.add(P)
        out.append((order, x))
    out.sort(key=lambda t: t[0])
    return out


@rule("C91S")
def c91_sign(v, k, lam, ms, key):
    n = k - lam
    if n <= 0 or sign_sum(v, k, lam) is None:
        return None
    modes = []
    if math.gcd(v, n) == 1:
        modes.append(None)
    modes += ram_primes(v, k, lam, ms)
    for mode in modes:
        for m, g in cyclic_pp_subgroups(ms):
            if mode is None:
                c = ruleqsignrows.certificate(key, m, g)
            else:
                c = with_ram(mode, ruleqsignrows.certificate, key, m, g)
            if not c[13]:
                return ("C9" if mode is None else ("C73", mode), "m", m, "g", g)
    return None


# --- C39: value counts below a Ma quotient (macountrows.kills, the mirror of MaCountCert.Kills) -------------------

def ma_candidates(ms, k, lam):
    """x_ma_iterated's (p, j, l, e): p^b || n with b >= 1, ZMod(p^j) from a factor, K = d self-conjugate, l <= min(b, j)."""
    n = k - lam
    v = math.prod(ms)
    seen = set()
    for p in primes_of(n):
        b = marows.vp(n, p) // 2
        if b == 0:
            continue
        odd = [m // p ** marows.vp(m, p) for m in ms]
        for si, m in enumerate(ms):
            for j in range(1, marows.vp(m, p) + 1):
                for d in itertools.product(*[macombrows.divisors(o) for o in odd]):
                    if marows.conj_exp(p, math.lcm(*d)) is None and math.lcm(*d) > 1:
                        continue
                    if v % (p ** j * math.prod(d)):
                        continue
                    for lv in range(1, min(b, j) + 1):
                        e = list(d)
                        e[si] *= p ** (j - lv)
                        if (p, lv, tuple(e)) in seen:
                            continue
                        seen.add((p, lv, tuple(e)))
                        yield p, j, lv, e


def deep(f, *args):
    """f(*args) in a thread with a large stack (macountrows.counts_go recurses once per value, up to 2c deep)."""
    import threading
    out = {}

    def run():
        try:
            out["r"] = f(*args)
        except BaseException as e:  # noqa: BLE001
            out["e"] = e
    sys.setrecursionlimit(200000)
    old = threading.stack_size(256 * 1024 * 1024 - 4096)
    try:
        t = threading.Thread(target=run)
        t.start()
    finally:
        threading.stack_size(old)
    t.join()
    if "e" in out:
        raise out["e"]
    return out["r"]


@rule("C39")
def c39(v, k, lam, ms, key):
    return deep(c39_body, v, k, lam, ms, key)


def c39_body(v, k, lam, ms, key):
    if k - lam <= 0 or sign_sum(v, k, lam) is None:
        return None
    for p, j, lv, e in ma_candidates(ms, k, lam):
        try:
            x = macountrows.cert(ms, k, lam, p, j, lv, e)
            ok = macountrows.kills(ms, k, lam, x, PAIRS)
        except (StopIteration, ValueError, TypeError, ZeroDivisionError):
            continue
        if ok:
            return ("p", p, "j", j, "l", lv, "e", e)
    return None


# --- C26 through the halved row (halfrows: the c = 1 setting, then the halved row killed by an A/B rule) ----------

@functools.lru_cache(maxsize=None)
def markedcounts():
    with contextlib.redirect_stdout(io.StringIO()):
        import markedcounts as mc
    return mc


def half_setting(v, k, lam, ms):
    """halfrows.main's checks on the row; returns (ms2, k2, lam2) of the halved row or None."""
    vp, crt = marows.vp, marows.crt
    n = k - lam
    even = [t for t, x in enumerate(ms) if x % 2 == 0]
    if n <= 0 or n % 4 or (k + lam) % 4 or lam % 2 or len(even) != 1:
        return None
    s_ix = even[0]
    pj = 2 ** vp(ms[s_ix], 2)
    r = pj // 2
    odd = [x // 2 ** vp(x, 2) for x in ms]
    src = [t for t, x in enumerate(odd) if x > 1]
    ks = [odd[t] for t in src] or [1]
    srcs = src or [s_ix]
    i = marows.conj_exp(2, math.lcm(*ks))
    if i is None or r not in halfrows.PAIRS:
        return None
    A = [[0] * s_ix + [1]] + [[0] * t + [1] for t in srcs]
    P = [[0] * s_ix + [crt(1, pj, 0, odd[s_ix])]]
    for t, d in zip(srcs, ks):
        P.append([0] * t + [crt(1, d, 0, pj) if t == s_ix else 1 % d])
    if not (marows.map_ok(ms, [2 * r] + ks, A) and marows.surj_cert(ms, [2 * r] + ks, A, P)
            and v == 2 * r * math.prod(ks)):
        return None
    ms2 = halfrows.inv_factors([r] + ks)
    if not halfrows.forms_onto(ms2, [r] + ks):
        return None
    return ms2, (k + lam) // 4, lam // 2


def halved_ab(ms2, k2, lam2):
    """The A/B killers halfrows cites for the halved row: C21 (marows), C26 descent, C7 (markedcounts)."""
    v2 = math.prod(ms2)
    if marows.cert(ms2, k2, lam2):
        return "C21"
    if descentrows.cert(ms2, k2, lam2):
        return "C26"
    if markedcounts().cert(v2, k2, lam2, ms2):
        return "C7"
    return None


@rule("C26half")
def c26_half(v, k, lam, ms, key):
    h = half_setting(v, k, lam, ms)
    if not h:
        return None
    why = halved_ab(*h)
    return (why, h) if why else None


@rule("C26halfOrb")
def c26_half_orb(v, k, lam, ms, key):
    """As C26half, the halved row also by the orbit search (<= MAX_LEAVES leaves, ORBIT_CAP nodes) halfrows makes."""
    h = half_setting(v, k, lam, ms)
    if not h:
        return None
    why = halved_ab(*h)
    if why:
        return (why, h)
    ms2, k2, lam2 = h
    v2, n2 = math.prod(ms2), k2 - lam2
    if n2 > 1 and math.gcd(v2, n2) == 1:
        s2 = sign_sum(v2, k2, lam2)
        if s2 is None:
            return None
        t = halfrows.orbitrows.generator(ms2, n2)
        sizes = halfrows.orbitrows.orbit_sizes(ms2, t)
        if (halfrows.orbitrows.leaves(tuple(sizes), (k2 + s2) // 2, (k2 - s2) // 2) <= halfrows.MAX_LEAVES
                and halfrows.orbit_none(ms2, k2, lam2, t, s2)):
            return ("orbit", h)
    return None


# --- C46: coset-type counts on a Ma quotient (macosetcountrows: quotients, cert, exact Kills mirror) -------------

import macosetcountrows as mcc  # noqa: E402

C46_MAX_TYPES = 300_000
C46_MAX_TUPLES = 3_000_000  # above this the exact check runs on multisets (same Boolean as types_ok, see below)


def c46_types(p, q, c, dmax):
    """Multisets of p values in [-c, c], pairwise congruent mod q, defect p Σy² − (Σy)² <= dmax (types_ok passes the
    others whatever the weights), as columns (1, Y, Y², S0, A, M)."""
    cols = []
    for r0 in range(min(q, 2 * c + 1)):
        cls = [y for y in range(-c, c + 1) if (y - r0) % q == 0]
        if math.comb(len(cls) + p - 1, p) + len(cols) > C46_MAX_TYPES:
            return None
        for t in itertools.combinations_with_replacement(cls, p):
            Y, S0 = sum(t), sum(y * y for y in t)
            if p * S0 - Y * Y > dmax:
                continue
            cols.append((1, Y, Y * Y, S0, sum(abs(y) for y in t), sum(mcc.max_marked(c, y) for y in t)))
    return cols


def c46_ok_multiset(cols):
    def check(w, p, q, c, dmax):
        return all(w[0] + w[1] * Y + w[2] * Y2 + w[3] * S0 + w[4] * A - w[5] * M >= 0 for _, Y, Y2, S0, A, M in cols)
    return check


def c46_weights(cols, rhs, k):
    """Integer Farkas weights (w0..w5) with w·col >= 0 on every type, w4, w5 >= 0, total < 0; or None."""
    import numpy as np
    from fractions import Fraction
    from scipy.optimize import linprog
    N1, s, Q1, Q0 = rhs
    obj = [N1, s, Q1, Q0, k, -k]
    A_ub = [[-a for a in col[:5]] + [col[5]] for col in cols] + [[-x for x in obj]]
    b_ub = [0] * len(cols) + [1]
    res = linprog(np.array(obj, dtype=float), A_ub=np.array(A_ub, dtype=float), b_ub=b_ub,
                  bounds=[(None, None)] * 4 + [(0, None)] * 2, method="highs")
    if res.status != 0 or res.fun > -1e-7:
        return None
    for den in (1, 2, 3, 4, 6, 8, 12, 16, 24, 36, 48, 72, 144, 720, 10 ** 4, 10 ** 6):
        w = [Fraction(x).limit_denominator(den) for x in res.x]
        if w[4] < 0 or w[5] < 0:
            continue
        L = math.lcm(*[f.denominator for f in w])
        wi = [int(f * L) for f in w]
        if all(sum(a * b for a, b in zip(wi[:5], col[:5])) - wi[5] * col[5] >= 0 for col in cols) and \
                sum(a * b for a, b in zip(wi, obj)) < 0:
            return wi
    return None


@rule("C46")
def c46(v, k, lam, ms, key):
    n = k - lam
    s = sign_sum(v, k, lam)
    if n <= 0 or s is None:
        return None
    for p in primes_of(n):
        if v % p or marows.vp(n, p) < 2:
            continue
        for si, j, d in mcc.ma_quotients(ms, p):
            if (p, p ** (j - 1)) not in PAIRS:
                continue
            for sg in (1, -1):
                x = mcc.cert(ms, k, lam, p, j, d, si, [0] * 6)
                x["s"] = sg * s
                c, q, dmax = x["c"], p ** x["b"], mcc.dmax_of(ms, k, lam, x)
                cols = c46_types(p, q, c, dmax)
                if cols is None:
                    continue
                rhs = (x["r"] * math.prod(x["ks"]), x["s"], k + lam * (p * c - 1), k + lam * (c - 1))
                w = c46_weights(cols, rhs, k)
                if w is None:
                    continue
                x["w"] = w
                tuples = sum(len(mcc.class_vals(q, y0, c)) ** (p - 1) for y0 in range(-c, c + 1))
                check = mcc.types_ok if tuples <= C46_MAX_TUPLES else c46_ok_multiset(cols)
                if mcc.kills(ms, k, lam, x, PAIRS, check):
                    return ("p", p, "j", j, "d", d, "s", x["s"], "w", w)
    return None


# --- C93: SC2 on 2-groups with n = 4^e (sc2rows: params, slice tables, row_check) ----------------------------------

import sc2rows  # noqa: E402

SC2_R = (1, 2, 3)  # sc2rows.DEPTH's r; r >= 4 needs 3^(2^r) >= 43M spectra per table


@functools.lru_cache(maxsize=None)
def sc2_table(r, c, e):
    return sc2rows.slice_table(r, c, e)


@rule("C93")
def c93(v, k, lam, ms, key):
    n = k - lam
    if n < 4 or v & (v - 1):
        return None
    try:
        p = sc2rows.params(v, k, lam, ms)
    except AssertionError:
        return None
    if p["r"] not in SC2_R:
        return None
    T = sc2_table(p["r"], p["c"], p["e"])
    if sc2rows.row_check(T, 1 << p["r"], p["c"], 1 << p["e"], p["s"], p["B"], p["NN"]):
        return ("r", p["r"], "c", p["c"], "e", p["e"], "B", p["B"])
    return None


# --- Rule T (C79, C83, C86): ruletrows/tanjrows/exemptrows setup, and a mirror of RuleT.ruleTSearch -----------------

import ruletrows  # noqa: E402
import exemptrows  # noqa: E402

RULET_NODES = 2_000_000


class Capped(Exception):
    pass


@functools.lru_cache(maxsize=None)
def rt_alpha(p, B):
    """RuleT.alpha grouped as RuleT.buckets: [(weight, [vectors])] in first-appearance order."""
    A = []
    for tail in itertools.product(range(-B, B + 1), repeat=p - 1):
        vec = (0,) + tail
        if max(vec) - min(vec) <= B:
            A.append(vec)
    order, by = [], {}
    for vec in A:
        w = p * sum(x * x for x in vec) - sum(vec) ** 2
        if w not in by:
            order.append(w)
            by[w] = []
        by[w].append(vec)
    return [(w, by[w]) for w in order]


def rt_search(p, r, M, B, reps, lab):
    """RuleT.ruleTSearch (k = 1): True when every assignment of weight (p − 1) M misses a gap. Raises Capped."""
    J = len(reps)
    sizes = [lab.count(j) for j in range(J)]
    cnt = [[[0] * J for _ in range(J)] for _ in range(r)]
    for g in range(r):
        for x in range(r):
            cnt[g][lab[x]][lab[(x + g) % r]] += 1
    Bk = rt_alpha(p, B)
    gcds = [0] * (J + 1)
    for j in range(J - 1, -1, -1):
        gcds[j] = math.gcd(sizes[j], gcds[j + 1])
    nodes = [0]

    def lcorr(a, b, t):
        return sum(a[j] * b[(j + t) % p] for j in range(p))

    def leaf_kill(cs):
        for g in range(r):
            for t in range(p):
                gap = sum(cnt[g][j][jj] * (lcorr(cs[j], cs[jj], t) - lcorr(cs[j], cs[jj], 0))
                          for j in range(J) for jj in range(J) if cnt[g][j][jj])
                if gap != (-M if (g == 0 and t != 0) else 0):
                    return True
        return False

    def go(j, rem, acc):
        nodes[0] += 1
        if nodes[0] > RULET_NODES:
            raise Capped
        if j == J:
            return rem != 0 or leaf_kill(acc)
        s = sizes[j]
        if rem % gcds[j] != 0:
            return True
        for w, vs in Bk:
            if rem < s * w:
                continue
            for vec in vs:
                acc.append(vec)
                ok = go(j + 1, rem - s * w, acc)
                acc.pop()
                if not ok:
                    return False
        return True

    return go(0, (p - 1) * M, [])


def tan_ok(m, t, n, exempt=False):
    """RuleT.TanOK / KroneckerExempt.ExemptOK by trial division."""
    for q in primes_of(n):
        good = False
        for a in range(3):
            if m % q ** a:
                continue
            mm = m // q ** a
            pw = {pow(q, e, mm) for e in range(m)}
            if t % m % mm in pw or (exempt and (m - 1) % mm in pw):
                good = True
                break
        if not good:
            return False
    return True


def rt_orbits(p, r, T):
    """tanjrows/ruletrows' t (t = 1 mod p, generator u of T mod r) and the orbit labels of w -> t w on ZMod r."""
    u = next(x for x in sorted(T) if len(ruletrows.powers(x, r)) == len(T))
    t = next(x for x in range(p * r) if x % p == 1 and x % r == u)
    lab, reps = [-1] * r, []
    for x in range(r):
        if lab[x] >= 0:
            continue
        j = len(reps)
        reps.append(x)
        y = x
        while lab[y] < 0:
            lab[y] = j
            y = y * t % r
    return u, t, reps, lab


def rule_t_choices(v, k, lam, ms):
    """(form, p, r, t, q, M, B, reps, lab) per prime pair p != r with p r | last factor, p | n, r does not divide n (tanjrows'
    setting; C79 when ms = [p, p r] and p² | n, C86 = C79 with Tan's group enlarged by exempt primes)."""
    n = k - lam
    if n <= 0:
        return
    m = ms[-1]
    for p in primes_of(m):
        if n % p:
            continue
        for r in primes_of(m):
            if r == p or m % (p * r) or n % r == 0:
                continue
            c = v // (p * r)
            i = ruletrows.sc_exp(p, r)
            sc_ok = bool(i) and n % (p * p) == 0 and (p, 1) in PAIRS
            q = p if sc_ok else 1
            forms = [("T", ruletrows.tgroup(p, r, n), False)]
            if ms == [p, p * r] and sc_ok:
                forms.append(("E", exemptrows.tgroup_exempt(p, r, n // (p * p)), True))
            for form, T, exempt in forms:
                if len(T) <= 1:
                    continue
                u, t, reps, lab = rt_orbits(p, r, T)
                if u == 1 or not tan_ok(p * r, t, n, exempt) or math.gcd(t, p * r) != 1:
                    continue
                if exempt and q != p:
                    continue
                yield form, p, r, t, q, n // (q * q), 2 * c // q, reps, lab


@rule("RuleT")
def rule_t(v, k, lam, ms, key):
    capped = False
    for form, p, r, t, q, M, B, reps, lab in rule_t_choices(v, k, lam, ms):
        try:
            if rt_search(p, r, M, B, reps, lab):
                return (form, "p", p, "r", r, "t", t, "q", q, "M", M, "B", B)
        except Capped:
            capped = True
    if capped:
        raise Capped("search over the node cap")
    return None


@rule("RuleT79")
def rule_t79(v, k, lam, ms, key):
    """Rule T only on Z_p x Z_pr itself (C79 and its exempt form C86; c = p, the generators' ruletrows setting)."""
    if len(ms) != 2 or ms[1] % ms[0] or not marows.is_prime_td(ms[0]):
        return None
    capped = False
    for form, p, r, t, q, M, B, reps, lab in rule_t_choices(v, k, lam, ms):
        if ms != [p, p * r]:
            continue
        try:
            if rt_search(p, r, M, B, reps, lab):
                return (form, "p", p, "r", r, "t", t, "q", q, "M", M, "B", B)
        except Capped:
            capped = True
    if capped:
        raise Capped("search over the node cap")
    return None


# --- C91 Q2: the two-level count on top of the signs (ruleq2rows.q2; added 2026-12-01 for E27, not in the 11-27 scan) -

import ruleq2rows  # noqa: E402


@rule("C91Q2")
def c91_q2(v, k, lam, ms, key):
    """As C91S over every cyclic P of prime-power order and every multiplier mode, killing by Q2's masked DP. Rule Q's
    narrow, relax and bits variants need no scan: each kills only rows that C91S's DP already kills (narrow widths and
    the (a, t) projection only add reachable states; bits keeps the verdict)."""
    n = k - lam
    if n <= 0 or sign_sum(v, k, lam) is None:
        return None
    modes = ([None] if math.gcd(v, n) == 1 else []) + ram_primes(v, k, lam, ms)
    for mode in modes:
        for m, g in cyclic_pp_subgroups(ms):
            res = ruleq2rows.q2(key, g, None) if mode is None else with_ram(mode, ruleq2rows.q2, key, g)
            if res:
                return ("C9" if mode is None else ("C73", mode), "m", m, "g", g, "r", res[1])
    return None

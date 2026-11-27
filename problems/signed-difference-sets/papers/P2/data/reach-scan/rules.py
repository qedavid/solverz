"""Cheap per-row decision functions of the type (a)/(b) rules, wrapped from solver/ mirrors.

Each rule: (id, claim, kind, fn) with fn(v, k, lam, ms, key) -> truthy certificate or None.
kind: 'a' theorem + arithmetic per row, 'b' theorem + small finite check (LP, small enumeration).
"""
import itertools
import math
import os
import sys

SOLVER = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "..", "solver")
sys.path.insert(0, os.path.abspath(SOLVER))
sys.dont_write_bytecode = True

import selfconj as sc  # noqa: E402
import types  # noqa: E402


def defs_only(name):
    """Load a solver script that does its work at top level: only the source before `rows = []`."""
    path = os.path.join(os.path.abspath(SOLVER), name + ".py")
    src = open(path, encoding="utf-8").read().split(chr(10) + "rows = []" + chr(10))[0]
    mod = types.ModuleType(name)
    mod.__file__ = path
    exec(compile(src, path, "exec"), mod.__dict__)
    return mod


parity = defs_only("parity")
realchars = defs_only("realchars")
import gausschars  # noqa: E402
import eisensteinchars  # noqa: E402
import marows  # noqa: E402
import sylowrows  # noqa: E402
import sylowtworows  # noqa: E402
import compositemodulus  # noqa: E402
import descentrows  # noqa: E402
import unramrows  # noqa: E402
import macombrows  # noqa: E402
import descentrows1  # noqa: E402
import maedgerows  # noqa: E402
import descentrows2  # noqa: E402
import sqrows  # noqa: E402
import comprows  # noqa: E402
import inertiarows  # noqa: E402
import wilbrinkrows  # noqa: E402
import g3rows  # noqa: E402
import confinerows  # noqa: E402
import channelrows  # noqa: E402
import markedcounts  # noqa: E402
import indexqrows  # noqa: E402
import indexqsignrows  # noqa: E402
import onezerorows  # noqa: E402
import lineblock_rows  # noqa: E402
import linebudget_rows  # noqa: E402
import matowerrows  # noqa: E402

MA_PAIRS = macombrows.ma_pairs()


def sc_quotients(v, k, lam, ms):
    """C5's (p, j, ds, c, q) candidates, as selfconj.cert enumerates them."""
    n = k - lam
    if n == 0:
        return
    for p in sc.primes_of(n):
        J, rest = 0, abs(n)
        while rest % (p * p) == 0:
            rest //= p * p
            J += 1
        for j in range(J, 0, -1):
            q = p ** j
            for ds in itertools.product(*[sc.divisors(m) for m in ms]):
                h = math.prod(ds)
                if h == 1 or h % p == 0:
                    continue
                if sc.conj_exp(p, math.lcm(*ds)) is None:
                    continue
                yield p, j, ds, h, v // h, q


def sign_sum(v, k, lam):
    S = k + lam * (v - 1)
    return math.isqrt(S) if S >= 0 and math.isqrt(S) ** 2 == S else None


def c5(v, k, lam, ms, key):
    for p, j, ds, h, c, q in sc_quotients(v, k, lam, ms):
        if 2 * c < q:
            return (p, j, ds)
    return None


def c13(v, k, lam, ms, key):
    s = sign_sum(v, k, lam)
    if s is None:
        return None
    for p, j, ds, h, c, q in sc_quotients(v, k, lam, ms):
        Q = k + lam * (c - 1)
        if not any(sc.moments_ok(h, q, sp, Q, t) for sp in (s, -s) for t in range(q)):
            return (p, j, ds)
    return None


def c14(v, k, lam, ms, key):
    s = sign_sum(v, k, lam)
    if s is None:
        return None
    for p, j, ds, h, c, q in sc_quotients(v, k, lam, ms):
        Q = k + lam * (c - 1)
        if not any(sc.box_ok(h, q, sp, Q, t, c) for sp in (s, -s) for t in range(q)):
            return (p, j, ds)
    return None


def c49(v, k, lam, ms, key):
    return (v, k, lam) == (256, 246, 182) and sum(1 for m in ms if m % 2 == 0) >= 4 or None


def inertia(v, k, lam, ms, key):
    c = inertiarows.certificate(key)
    return c if c and inertiarows.check(c) else None


def q_split(ms, q):
    """V's moduli when q divides exactly two factors, each once; else None."""
    if sum(1 for m in ms if m % q == 0) != 2 or any(m % (q * q) == 0 for m in ms):
        return None
    return [m // q if m % q == 0 else m for m in ms if (m // q if m % q == 0 else m) > 1]


def selfconj_on(q, vmods):
    try:
        lineblock_rows.selfconj_exp(q, vmods)
        return True
    except ValueError:
        return False


def c64(v, k, lam, ms, key):
    n = k - lam
    q = math.isqrt(n) if n > 0 else 0
    if q * q != n or q % 2 == 0 or not sc.primes_of(q) == [q]:
        return None
    vm = q_split(ms, q)
    if vm is None:
        return None
    c = math.prod(vm)
    if c < 2 or math.gcd(q, c) != 1 or not selfconj_on(q, vm):
        return None
    return (q, c) if lineblock_rows.excluded(q, c, k) else None


def c70(v, k, lam, ms, key):
    if (k - lam) % 9 or k - lam <= 0:
        return None
    vm = q_split(ms, 3)
    if vm is None:
        return None
    m = math.prod(vm)
    s = sign_sum(v, k, lam)
    if m < 2 or s is None or not selfconj_on(3, vm):
        return None
    return (m, s) if linebudget_rows.excluded(m, k, lam, s) else None


def c63(v, k, lam, ms, key):
    b = matowerrows.best(ms, k, lam, MA_PAIRS)
    return b[0] if b else None


RULES = [
    ("C5", "C5", "a", c5),
    ("C13", "C13", "a", c13),
    ("C14", "C14", "a", c14),
    ("C7", "C7", "b", lambda v, k, lam, ms, key: markedcounts.cert(v, k, lam, ms)),
    ("C8", "C8", "a", lambda v, k, lam, ms, key: parity.kills(v, k, lam) or None),
    ("C17", "C17", "a", lambda v, k, lam, ms, key: realchars.cert(v, k, lam, ms)),
    ("C19", "C19", "a", lambda v, k, lam, ms, key: gausschars.cert(v, k, lam, ms)),
    ("C20", "C20", "a", lambda v, k, lam, ms, key: eisensteinchars.cert(v, k, lam, ms)),
    ("C21", "C21", "a", lambda v, k, lam, ms, key: marows.cert(ms, k, lam)),
    ("C22", "C22", "a", lambda v, k, lam, ms, key: sylowrows.cert(v, k, lam, ms)),
    ("C22two", "C22", "a", lambda v, k, lam, ms, key: sylowtworows.cert(v, k, lam, ms)),
    ("C23", "C23", "a", lambda v, k, lam, ms, key: compositemodulus.cert(v, k, lam, ms)),
    ("C26", "C26", "a", lambda v, k, lam, ms, key: descentrows.cert(ms, k, lam)),
    ("C27", "C27", "a", lambda v, k, lam, ms, key: unramrows.cert(v, k, lam, ms)),
    ("C29", "C29", "a", lambda v, k, lam, ms, key: macombrows.cert(ms, k, lam, MA_PAIRS)),
    ("C32", "C32", "a", lambda v, k, lam, ms, key: descentrows1.cert(v, k, lam, ms)),
    ("C33", "C33", "a", lambda v, k, lam, ms, key: maedgerows.cert(ms, k, lam, MA_PAIRS)),
    ("C35", "C35", "a", lambda v, k, lam, ms, key: descentrows2.cert(v, k, lam, ms)),
    ("C44", "C44", "a", lambda v, k, lam, ms, key: sqrows.data(v, k, lam, ms)),
    ("C48", "C48", "a", lambda v, k, lam, ms, key: comprows.cert(v, k, lam, ms)),
    ("C49", "C49", "a", c49),
    ("C56", "C56", "a", inertia),
    ("C59", "C59", "a", lambda v, k, lam, ms, key: wilbrinkrows.w2row(ms, k, lam)),
    ("C60", "C60", "a", lambda v, k, lam, ms, key: wilbrinkrows.pzrow(ms, k, lam)),
    ("C69", "C69", "a", lambda v, k, lam, ms, key: g3rows.rule_p_prime(v, k, lam)),
    ("C72", "C72", "a", lambda v, k, lam, ms, key: confinerows.certificate(key)),
    ("C72two", "C72", "a", lambda v, k, lam, ms, key: confinerows.certificate_two(key)),
    ("C76", "C76", "a", lambda v, k, lam, ms, key: channelrows.certificate(key)),
    ("C64", "C64", "b", c64),
    ("C70", "C70", "b", c70),
    ("C63", "C63 (proved)", "b", c63),
    # in lean/ but not a claim and not in instances.csv yet
    ("IndexQ", "-", "b", lambda v, k, lam, ms, key: indexqrows.certificate(key)),
    ("IndexQSign", "-", "b", lambda v, k, lam, ms, key: indexqsignrows.certificate(key)),
    ("OneZero", "-", "a", lambda v, k, lam, ms, key: onezerorows.certificate(key)),
]

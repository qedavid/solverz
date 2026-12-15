"""Controls for Tests/ChannelMultiplierPow.lean: contractions of known sets onto ZMod (q w), q = p^(b+1).

For each case (object, p, q, w): onto homs G -> ZMod m, m = q w, (x_i) -> sum c_i x_i, give F; the units T of ZMod m
with the Kronecker condition (each prime l | n: T = l^e mod m / l^a for some l^a | m) must satisfy TwistProfile
(s = m / p), and those with T = 1 mod q also ShiftProfilePow; a unit outside the group that fails is a negative
control. Every F is checked to have autocorrelation n [g = 0] + lam c. Prints the Lean test module to stdout.
Usage: python solver/channelmultpow_tests.py > lean/SignedDifferenceSets/Tests/ChannelMultiplierPow.lean
"""
import itertools, math, pathlib, sys

sys.stdout.reconfigure(encoding="utf-8")

ROOT = pathlib.Path(__file__).resolve().parents[1]
# R80's non-product CW(52, 36) on Z4 x Z13 (reviews/R80/gw52.py), rows indexed by Z4.
CW52 = [[-1, -1, -1, -1, 0, 1, -1, 1, 0, 0, -1, 0, 1], [0, -1, 0, -1, 1, 0, 0, 1, 1, -1, 1, 1, 1],
        [1, 1, 1, 1, 0, -1, 1, -1, 0, 0, 1, 0, -1], [0, -1, 0, -1, 1, 0, 0, 1, 1, -1, 1, 1, 1]]
# (name, p, q, w, max homs, negatives?)
CASES = [("O25", 3, 3, 7, 2, True), ("O130", 2, 4, 5, 3, True), ("O215", 2, 4, 5, 1, True),
         ("O215", 2, 8, 5, 1, False), ("O215", 2, 16, 5, 1, False), ("CW52", 2, 4, 13, 1, True),
         ("O155", 3, 9, 7, 1, True), ("O60", 2, 8, 25, 1, False), ("O60", 5, 25, 8, 1, False)]
NEG_MAX_M = 70


def load(oid):
    if oid == "CW52":
        return [4, 13], {(i, x): CW52[i][x] for i in range(4) for x in range(13) if CW52[i][x]}, (52, 36, 0)
    lines = (ROOT / 'objects' / f'{oid}.txt').read_text().split('\n')
    head = lines[0].split()
    fac = [int(x) for x in head[0].replace('C', '').split('x')]
    par = tuple(int(x) for x in head[1].strip('()').split(','))
    D = {}
    for ln in lines[1:]:
        t = ln.split()
        if t:
            D[tuple(int(x) for x in t[:-1])] = 1 if t[-1] == '+' else -1
    return fac, D, par


def primes(n):
    return [l for l in range(2, n + 1) if n % l == 0 and all(l % d for d in range(2, l))]


def kronecker_group(m, n):
    out = []
    for T in range(1, m):
        if math.gcd(T, m) != 1:
            continue
        ok = True
        for l in primes(n):
            good = False
            a = 0
            while m % l ** a == 0:
                mod = m // l ** a
                if any((T - pow(l, e, mod)) % mod == 0 for e in range(2 * m)):
                    good = True
                a += 1
            ok = ok and good
        if ok:
            out.append(T)
    return out


def homs(fac, m, limit):
    choices = [[c for c in range(m) if (c * a) % m == 0] for a in fac]
    out = []
    for cs in itertools.product(*choices):
        g = 0
        for c in cs:
            g = math.gcd(g, c)
        if math.gcd(g, m) == 1:
            out.append(cs)
    return [out[i * len(out) // limit] for i in range(limit)]


def twist(F, T, s, m):
    for k in range(m):
        for e in (1, -1):
            if all(F[T * (x + s) % m] - F[T * x % m] == e * (F[(x + s - k) % m] - F[(x - k) % m])
                   for x in range(m)):
                return k, e
    return None


def shift(F, T, s, w, m):
    for g in range(m):
        if (w * g) % m == 0 and all(F[T * (x + s) % m] - F[T * x % m] == F[(x + s - g) % m] - F[(x - g) % m]
                                    for x in range(m)):
            return g
    return None


def lean_def(name, L):
    """A Lean `def` of an integer list, wrapped at 100 characters."""
    items = [str(x) for x in L]
    lines, cur = [], "  ["
    for i, it in enumerate(items):
        tok = it + ("," if i < len(items) - 1 else "]")
        if len(cur) + len(tok) > 98:
            lines.append(cur)
            cur = "  "
        cur += tok
    lines.append(cur)
    return f"def {name} : List ℤ :=\n" + "\n".join(lines)


print("""module

public import SignedDifferenceSets.ChannelMultiplierPow

/-!
# Tests for `ChannelMultiplierPow` (Tan 2018 Thm 3.4 at channel order `p^(b+1)`)

Controls (`solver/channelmultpow_tests.py`): contractions onto `ZMod (q w)` of `O25` (`q = 3`,
as C77), `O130`, `O215` (`q = 4, 8, 16`), R80's non-product CW(52, 36) on `Z4 × Z13` (`q = 4`),
`O155` (`q = 9`) and `O60` (`q = 8`, `q = 25`), each with autocorrelation `n [g = 0] + λ c`
(checked by the generator), satisfy `TwistProfile` for every unit `T` with the Kronecker
condition, and `ShiftProfilePow` when `T ≡ 1 (mod q)`; units outside that group fail, and so does
a broken list. At `b = 0` the pinned theorem restates C77's `exists_shift_of_channel`.
-/

@[expose] public section

open ComplexConjugate

namespace SignedDifferenceSets.ChannelMultiplier.PowTests

/-- A list as a function on `ZMod m`. -/
def ofList {m : ℕ} (L : List ℤ) (x : ZMod m) : ℤ := L.getD x.val 0

/-- At `b = 0` the pinned theorem is C77's `exists_shift_of_channel`. -/
example {m p w : ℕ} [NeZero m] [Fact p.Prime] (hm : m = p * w) (hpw : Nat.Coprime p w)
    {F : ZMod m → ℤ} {n : ℕ} {μ : ℤ} (hn : n ≠ 0) (hnw : Nat.Coprime n w)
    (hF : ∀ g, ∑ h, F h * F (h + g) = (if g = 0 then (n : ℤ) else 0) + μ)
    (T : (ZMod m)ˣ) (hT : (w : ZMod m) * T = w)
    (hrel : ∀ u : ZMod m, (w : ZMod m) * u ≠ 0 → ∃ η : ℂ, IsIntegral ℤ η ∧
      Descent.chi u (fun x => F (T * x)) * conj (Descent.chi u F) = n * η) :
    ∃ g : ZMod m, (w : ZMod m) * g = 0 ∧ ∃ C : ZMod m → ℤ, (∀ x, C (x + w) = C x) ∧
      ∀ x, F (T * x) = F (x - g) + C x :=
  exists_shift_of_channel_pow_of_mul_eq (b := 0) hm (by simp) hpw hn hnw hF T hT hrel
""")
counts = {"pos": 0, "shift": 0, "neg": 0}
broken_done = False
for oid, p, q, w, lim, neg in CASES:
    fac, D, (v, k, lam) = load(oid)
    n = k - lam
    m = q * w
    s = m // p
    assert math.gcd(n, w) == 1
    c = v // m
    K = kronecker_group(m, n)
    for hi, cs in enumerate(homs(fac, m, lim)):
        F = [0] * m
        for g, sg in D.items():
            F[sum(ci * gi for ci, gi in zip(cs, g)) % m] += sg
        for h in range(m):
            ac = sum(F[x] * F[(x + h) % m] for x in range(m))
            assert ac == (n if h == 0 else 0) + lam * c, (oid, h)
        name = f"f{oid}Q{q}H{hi}"
        print(f"/-- `{oid}` onto `ZMod {m}` (`q = {q}`, `w = {w}`) along `{list(cs)}`. -/")
        print(lean_def(name, F))
        print()
        for T in K:
            wit = twist(F, T, s, m)
            assert wit is not None, (oid, T)
            kk, e = wit
            print(f"example : TwistProfile (ofList (m := {m}) {name}) {T} {s} :=\n"
                  f"  ⟨{kk}, {e}, by decide, by decide +kernel⟩\n")
            counts["pos"] += 1
            if (T - 1) % q == 0:
                g = shift(F, T, s, w, m)
                assert g is not None, (oid, T)
                print(f"example : ShiftProfilePow (ofList (m := {m}) {name}) {T} {s} {w} :=\n"
                      f"  ⟨{g}, by decide, by decide +kernel⟩\n")
                counts["shift"] += 1
        if neg and m <= NEG_MAX_M:
            bad = [T for T in range(1, m) if math.gcd(T, m) == 1 and T not in K and twist(F, T, s, m) is None]
            for T in bad[:2]:
                print(f"example : ¬ TwistProfile (ofList (m := {m}) {name}) {T} {s} := by decide +kernel\n")
                counts["neg"] += 1
            if not broken_done:
                Fb = F[:]
                Fb[1] += 1
                assert twist(Fb, K[-1], s, m) is None
                print(f"/-- `{name}` with one entry changed. -/")
                print(lean_def(name + "Broken", Fb))
                print()
                print(f"example : ¬ TwistProfile (ofList (m := {m}) {name}Broken) {K[-1]} {s} := by "
                      f"decide +kernel\n")
                broken_done = True
                counts["neg"] += 1
print("end SignedDifferenceSets.ChannelMultiplier.PowTests")
print(counts, file=sys.stderr)

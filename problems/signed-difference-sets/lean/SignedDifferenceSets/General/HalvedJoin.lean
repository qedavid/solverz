module

public import SignedDifferenceSets.HalvedJoin
public import SignedDifferenceSets.General.Ma

/-!
# P2, general form: prop. halvedjoin on `ℤ_(2^j) × K`

`HalvedJoin.exists_halfPair` (prop. halvedjoin, C98: the halved contraction `Z₁` and the halved
twist `Z₂` along `G → ℤ_(2^(j−1)) × K` meet `VecDemands`, have sums `±s/2` and `±m`, and
`|Z₁| + |Z₂| ≤ c`) is stated on `ZMod (r * 2) × K` for any `r > 0` with `CycloFacts 2 r`.
`General.HalvedJoin.exists_halfPair` is it for `r = 2^J` (the setting (M), `j = J + 1`), with the
hypothesis discharged by `cycloFacts_pow`.
-/

@[expose] public section

namespace SignedDifferenceSets.General

local instance neZero_two_pow_mul_hj {J : ℕ} : NeZero (2 ^ J * 2) :=
  ⟨Nat.mul_ne_zero (pow_ne_zero _ two_ne_zero) two_ne_zero⟩

local instance neZero_two_pow_hj {J : ℕ} : NeZero (2 ^ J) := ⟨pow_ne_zero _ two_ne_zero⟩

/-- Prop. halvedjoin (C98) in the setting (M) with `p = 2`, `b = 1`: the halved contraction and
the halved twist along `ε`. -/
theorem HalvedJoin.exists_halfPair {G K : Type} [AddCommGroup G] [Fintype G] [AddCommGroup K]
    [Fintype K] {J i c k : ℕ} {lam : ℤ} {D : G → SignType} (hD : IsSDS k lam D)
    {ψ : G →+ ZMod (2 ^ J * 2) × K} (hψ : Function.Surjective ψ)
    (hcard : Fintype.card G = c * Fintype.card (ZMod (2 ^ J * 2) × K)) (hi : 0 < i)
    (hc : ∀ x : K, 2 ^ i • x = -x) (hn : (2 : ℤ) ^ 2 ∣ (k : ℤ) - lam)
    (ε : G →+ ZMod 2) {u : G} (hu : ψ u = 0) (hεu : ε u = 1) {s s₂ m Q t K₁ K₂ : ℤ}
    (hs : s * s = k + lam * ((Fintype.card G : ℤ) - 1)) (hs₂ : s = 2 * s₂)
    (hQ : 4 * Q = k + lam * (2 * c - 1)) (ht : 2 * t = lam * c) (hm : 4 * (m * m) = k - lam)
    (hK₁ : (K₁ - s₂) % 2 = 0) (hK₁' : (k : ℤ) < 2 * K₁ + 4) (hK₂ : (K₂ - m) % 2 = 0)
    (hK₂' : (k : ℤ) < 2 * K₂ + 4) :
    ∃ Z₁ Z₂ : ZMod (2 ^ J) × K → ℤ, VecDemands c Q t K₁ Z₁ ∧
      (∑ y, Z₁ y = s₂ ∨ ∑ y, Z₁ y = -s₂) ∧
      VecDemands c (m * m) 0 K₂ Z₂ ∧ (∑ y, Z₂ y = m ∨ ∑ y, Z₂ y = -m) ∧
      ∀ y, |Z₁ y| + |Z₂ y| ≤ c :=
  _root_.SignedDifferenceSets.HalvedJoin.exists_halfPair hD hψ hcard (pow_pos two_pos J) hi hc hn
    (cycloFacts_pow Nat.prime_two J) ε hu hεu hs hs₂ hQ ht hm hK₁ hK₁' hK₂ hK₂'

end SignedDifferenceSets.General

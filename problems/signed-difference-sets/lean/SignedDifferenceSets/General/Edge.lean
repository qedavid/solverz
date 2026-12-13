module

public import SignedDifferenceSets.EdgeBlocks
public import SignedDifferenceSets.General.Ma
public import SignedDifferenceSets.General.Card

/-!
# P2, general form: thm. edge and cor. edgeblocks on `ℤ_(2^j) × V`

The maps `π_i : G →+ ℤ_(2^j) × V` (`j = J + 1`, `ZMod (2^J * 2) × K` here, `2` self-conjugate
on `K`) send `h` to `(2^(j−1), 0)` and their kernels `K_i` satisfy
`(1 − [h]) Σ K_i = m (1 − [h])` (`hid`, coefficientwise), `2^b = 2m`, `4^b ∣ n`.

- `IsSDS.two_dvd_sub_of_edge` (thm. edge, C68 (A)): `D(x + h) ≡ D(x) (mod 2)`;
- `IsSDS.le_of_edgeBlocks` (cor. edgeblocks, C68 (A, E4c)): with `n = 4^b`, fibres of size
  `m`, and every `K_i ∪ (K_i + h)` the kernel `S` of one surjective `χ : G →+ H'`,
  `k + λ(v − 1) ≤ (|H'| − m)(k + λ(2m − 1))`.

They are `IsSDS.two_dvd_sub_of_edge` and `EdgeBlocks.not_hasSDS_of_blocks` with
`CycloFacts 2 (2^J)` by `cycloFacts_pow`; the second's `|G| = 2m |H'|` follows from
`|S| = 2 |K_i| = 2m` (`card_eq_fibre_mul`), and its conclusion is stated as the inequality.
-/

@[expose] public section

open Finset

namespace SignedDifferenceSets.General

local instance neZero_two_pow_mul_edge {J : ℕ} : NeZero (2 ^ J * 2) :=
  ⟨Nat.mul_ne_zero (pow_ne_zero _ two_ne_zero) two_ne_zero⟩

/-- Thm. edge (C68 (A)): `D(x + h) ≡ D(x) (mod 2)` for the maps `π_i` onto `ℤ_(2^j) × K`. -/
theorem IsSDS.two_dvd_sub_of_edge {G K : Type} [AddCommGroup G] [Fintype G] [AddCommGroup K]
    [Fintype K] [DecidableEq K] [DecidableEq G] {J i b c m k n : ℕ} {lam : ℤ}
    (φ : Fin n → G →+ ZMod (2 ^ J * 2) × K) (hφ : ∀ w, Function.Surjective (φ w))
    (hcard : Fintype.card G = c * Fintype.card (ZMod (2 ^ J * 2) × K)) (hi : 0 < i)
    (hc : ∀ x : K, 2 ^ i • x = -x) (hn : (2 : ℤ) ^ (2 * b) ∣ (k : ℤ) - lam) (h : G)
    (hh : ∀ w, φ w h = (((2 ^ J : ℕ) : ZMod (2 ^ J * 2)), 0)) (hm : 2 ^ b = 2 * m)
    (hid : ∀ t, ∑ w, ((if φ w t = 0 then 1 else 0) - (if φ w (t - h) = 0 then 1 else 0) : ℤ) =
      m * ((if t = 0 then 1 else 0) - (if t = h then 1 else 0)))
    {D : G → SignType} (hD : IsSDS k lam D) (x : G) :
    (2 : ℤ) ∣ D (x + h) - D x :=
  _root_.SignedDifferenceSets.IsSDS.two_dvd_sub_of_edge φ hφ hcard (pow_pos two_pos J) hi hc hn
    le_rfl (cycloFacts_pow Nat.prime_two J) h hh hm hid hD x

/-- Cor. edgeblocks (C68 (A, E4c)): with `n = 4^b`, fibres of size `m` and every
`K_i ∪ (K_i + h)` the kernel of one surjective `χ : G →+ H'`,
`k + λ(v − 1) ≤ (|H'| − m)(k + λ(2m − 1))`. -/
theorem IsSDS.le_of_edgeBlocks {G K : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup K] [Fintype K] [DecidableEq K] {J i b n k : ℕ} {lam : ℤ}
    (φ : Fin n → G →+ ZMod (2 ^ J * 2) × K) (hφ : ∀ w, Function.Surjective (φ w))
    (hcard : Fintype.card G = n * Fintype.card (ZMod (2 ^ J * 2) × K)) (hi : 0 < i)
    (hc : ∀ x : K, 2 ^ i • x = -x) (hn : (k : ℤ) - lam = 2 ^ (2 * b)) (h : G) (hh0 : h ≠ 0)
    (hh : ∀ w, φ w h = FibreBlock.pgen (2 ^ J) 2) (hm : 2 ^ b = 2 * n)
    (hid : ∀ t, ∑ w, ((if φ w t = 0 then 1 else 0) - (if φ w (t - h) = 0 then 1 else 0) : ℤ) =
      n * ((if t = 0 then 1 else 0) - (if t = h then 1 else 0)))
    {H : Type} [AddCommGroup H] [Fintype H] (χ : G →+ H) (hχ : Function.Surjective χ)
    (hker : ∀ w y, χ y = 0 ↔ (φ w y = 0 ∨ φ w y = FibreBlock.pgen (2 ^ J) 2))
    {D : G → SignType} (hD : IsSDS k lam D) :
    (k : ℤ) + lam * (Fintype.card G - 1) ≤
      ((Fintype.card H : ℤ) - n) * (k + lam * (2 * n - 1)) := by
  classical
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0, mul_zero] at hm
      exact absurd hm (pow_pos two_pos b).ne'
    · exact h0
  set w0 : Fin n := ⟨0, hn0⟩
  set u : ZMod (2 ^ J * 2) × K := FibreBlock.pgen (2 ^ J) 2 with hu
  have hu0 : u ≠ 0 := by
    intro h0
    have h1 := congrArg Prod.fst h0
    simp only [hu, FibreBlock.pgen, Prod.fst_zero, ZMod.natCast_eq_zero_iff] at h1
    have h2 := Nat.le_of_dvd (pow_pos two_pos J) h1
    linarith [pow_pos (two_pos : (0 : ℕ) < 2) J]
  -- `|S| = |K_0| + |K_0 + h| = 2 n`
  have hS : fibre χ 0 = fibre (φ w0) 0 ∪ fibre (φ w0) u := by
    ext y
    simp [fibre, hker w0 y]
  have hcardS : (fibre χ 0).card = 2 * n := by
    rw [hS, card_union_of_disjoint, card_fibre_eq (hφ w0) hcard, card_fibre_eq (hφ w0) hcard,
      two_mul]
    rw [disjoint_left]
    intro y hy1 hy2
    simp only [fibre, mem_filter, mem_univ, true_and] at hy1 hy2
    exact hu0 (hy2.symm.trans hy1)
  have hcardH : Fintype.card G = (2 * n) * Fintype.card H := by
    rw [card_eq_fibre_mul hχ, hcardS]
  by_contra hlt
  exact EdgeBlocks.not_hasSDS_of_blocks φ hφ hcard (pow_pos two_pos J) hi hc hn
    (cycloFacts_pow Nat.prime_two J) h hh0 hh hm hid χ hχ hcardH hker (lt_of_not_ge hlt) ⟨D, hD⟩

end SignedDifferenceSets.General

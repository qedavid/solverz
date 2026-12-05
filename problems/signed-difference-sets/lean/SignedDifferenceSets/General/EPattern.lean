module

public import SignedDifferenceSets.MaEPattern
public import SignedDifferenceSets.General.Ma

/-!
# P2, general form: the normal form along `P` (thm. epattern, C113)

In the setting (M) on `H = ZMod (p^J * p) × K` (`j = J + 1`, `p^i x = −x` on `K`, `i > 0`) with
`b ≥ 1`, `n = k − λ = p^(2b) n'`, `π = maQuot : H → H/P = ZMod (p^J) × K` and `Z = ā / p`
(`ā = p Z`, as in prop. divided (a), `ma_exists_divided`), `ma_exists_epattern` gives `E ≥ 0` with
`p^b E ≤ 2c`, vanishing somewhere on every coset of `P`, such that `a = (Z − p^(b−1) σ) ∘ π + p^b E`
with `σ(h̄) = Σ_{π x = h̄} E x`, and `(1 − [u]) E E^(−1) = n' (1 − [u])` coefficientwise for every
`u ∈ P = ker π` (so for every generator).

It is `IsSDS.exists_epattern` with `CycloFacts p (p^J)` discharged by `cycloFacts_pow`; summing
`a = α ∘ π + p^b E` over a coset of `P` gives `ā = p α + p^b σ`, so `α = Z − p^(b−1) σ`.
-/

@[expose] public section

namespace SignedDifferenceSets.General

open MaEPattern

local instance neZero_pow_mul_ep {p J : ℕ} [hp : Fact p.Prime] : NeZero (p ^ J * p) :=
  ⟨Nat.mul_ne_zero (pow_ne_zero _ hp.out.ne_zero) hp.out.ne_zero⟩

local instance neZero_pow_ep {p J : ℕ} [hp : Fact p.Prime] : NeZero (p ^ J) :=
  ⟨pow_ne_zero _ hp.out.ne_zero⟩

variable {G K : Type} [AddCommGroup G] [Fintype G] [AddCommGroup K] [Fintype K] [DecidableEq K]
  {p J i b c k : ℕ} {lam n' : ℤ} [hp : Fact p.Prime]

/-- Thm. epattern (C113), normal form along `P`: with `ā = p Z` on `H/P`, there is `E ≥ 0` on
`H = ZMod (p^J * p) × K` with `p^b E ≤ 2c`, `E = 0` somewhere on every coset of `P`,
`a = (Z − p^(b−1) σ) ∘ π + p^b E` (`σ(h̄) = Σ_{π x = h̄} E x`) and, for `u ∈ P`,
`C_E(g) − C_E(g − u) = n' ([g = 0] − [g = u])`, the coefficient at `g` of
`(1 − [u]) E E^(−1) = n' (1 − [u])`. -/
theorem ma_exists_epattern {φ : G →+ ZMod (p ^ J * p) × K} (hφ : Function.Surjective φ)
    (hcard : Fintype.card G = c * Fintype.card (ZMod (p ^ J * p) × K)) (hi : 0 < i)
    (hc : ∀ x : K, p ^ i • x = -x) (hn : (k : ℤ) - lam = (p : ℤ) ^ (2 * b) * n') (hb1 : 0 < b)
    {D : G → SignType} (hD : IsSDS k lam D) {Z : ZMod (p ^ J) × K → ℤ}
    (hZ : ∀ y, contract ((maQuot K (p ^ J) p).comp φ) D y = p * Z y) :
    ∃ E : ZMod (p ^ J * p) × K → ℤ,
      (∀ h, 0 ≤ E h) ∧ (∀ h, (p : ℤ) ^ b * E h ≤ 2 * c) ∧
      (∀ h, ∃ x ∈ fibre (maQuot K (p ^ J) p) (maQuot K (p ^ J) p h), E x = 0) ∧
      (∀ h, contract φ D h = Z (maQuot K (p ^ J) p h) -
        (p : ℤ) ^ (b - 1) * ∑ x ∈ fibre (maQuot K (p ^ J) p) (maQuot K (p ^ J) p h), E x +
        (p : ℤ) ^ b * E h) ∧
      ∀ u, maQuot K (p ^ J) p u = 0 → ∀ g, autoCorr E g - autoCorr E (g - u) =
        n' * ((if g = 0 then 1 else 0) - if g = u then 1 else 0) := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  obtain ⟨α, E, hYE, hE0, hEz, hEle, -⟩ :=
    hD.exists_epattern hφ hcard hi hc hn (cycloFacts_pow hp.out J)
  have hcardH : Fintype.card (ZMod (p ^ J * p) × K) = p * Fintype.card (ZMod (p ^ J) × K) := by
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card]
    ring
  have hfib : ∀ y, (fibre (maQuot K (p ^ J) p) y).card = p :=
    card_fibre_eq (maQuot_surjective K (p ^ J) p) hcardH
  -- summing over a coset of `P`: `ā = p α + p^b σ`, so `α = Z − p^(b−1) σ`
  have hα : ∀ y, α y = Z y - (p : ℤ) ^ (b - 1) * ∑ x ∈ fibre (maQuot K (p ^ J) p) y, E x := by
    intro y
    have hsum : contract ((maQuot K (p ^ J) p).comp φ) D y =
        p * α y + (p : ℤ) ^ b * ∑ x ∈ fibre (maQuot K (p ^ J) p) y, E x := by
      rw [contract_comp]
      change ∑ x ∈ fibre (maQuot K (p ^ J) p) y, contract φ D x = _
      have hx : ∀ x ∈ fibre (maQuot K (p ^ J) p) y, contract φ D x = α y + (p : ℤ) ^ b * E x :=
        fun x hx => by rw [hYE, (Finset.mem_filter.1 hx).2]
      rw [Finset.sum_congr rfl hx, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        hfib, nsmul_eq_mul]
    have hpb : (p : ℤ) ^ b = p * (p : ℤ) ^ (b - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have h2 : (p : ℤ) * Z y = p * (α y + (p : ℤ) ^ (b - 1) *
        ∑ x ∈ fibre (maQuot K (p ^ J) p) y, E x) := by
      rw [← hZ, hsum, hpb]
      ring
    rw [mul_left_cancel₀ hp0 h2]
    ring
  refine ⟨E, hE0, hEle, hEz, fun h => by rw [hYE, hα], fun u hu g => ?_⟩
  have key := autoCorr_sub_of_periodic (Y := contract φ D) (a := fun h => α (maQuot K (p ^ J) p h))
    (E := E) (q := (p : ℤ) ^ b) hYE (w := -u)
    (fun h => by simp only [map_add, map_neg, hu, neg_zero, add_zero]) g
  rw [← sub_eq_add_neg, IsSDS.autoCorr_contract hD hφ hcard,
    IsSDS.autoCorr_contract hD hφ hcard, hn, ← pow_mul, mul_comm b 2] at key
  simp only [sub_eq_zero] at key
  refine mul_left_cancel₀ (pow_ne_zero (2 * b) hp0) ?_
  rw [← key]
  split_ifs <;> ring

end SignedDifferenceSets.General

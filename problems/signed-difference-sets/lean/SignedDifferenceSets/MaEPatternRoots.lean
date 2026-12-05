module

public import SignedDifferenceSets.MaEPattern

/-!
# The root of the E-pattern (C113, (R) and box)

With `b ≥ 1` Theorem E's coset sums `Y = a ∘ π + p^b E` sum over a coset of `⟨u⟩` to
`p a + p^b σ = p ζ`, `ζ = a + p^(b−1) σ`: the coset sums along `π ∘ φ` (fibres `p c`) are `p ζ`.
So `|ζ| ≤ c`, `p Σ ζ = s`, `p² C_ζ(g) = λ p c + (k − λ) [g = 0]` (C3 on `ZMod r × K`), and
`Y = ζ ∘ π − p^(b−1) σ ∘ π + p^b E` keeps C3's box `|Y| ≤ c` (`IsSDS.exists_epattern_root`).
A root list `ζ` and a pattern `E` that admit no such pair leave no SDS.
-/

@[expose] public section

namespace SignedDifferenceSets

open MaEPattern

variable {G K : Type} [AddCommGroup G] [Fintype G] [AddCommGroup K] [Fintype K] [DecidableEq K]

/-- C113's Theorem E with its root: on a C21 quotient `ZMod (r p) × K` (fibres `c`) with
`k − λ = p^(2b) n'`, `b ≥ 1`, the coset sums are `ζ ∘ π − p^(b−1) σ_E ∘ π + p^b E` with `E` as in
`IsSDS.exists_epattern`, the coset sums along `π ∘ φ` equal `p ζ`, `|ζ| ≤ c`, `p Σ ζ = Σ D`,
`p² C_ζ(g) = λ p c + (k − λ) [g = 0]`, and the box `|Y| ≤ c` holds. -/
theorem IsSDS.exists_epattern_root {p r i b c k : ℕ} {lam n' : ℤ} [hp : Fact p.Prime]
    [NeZero (r * p)] [NeZero r] {φ : G →+ ZMod (r * p) × K} (hφ : Function.Surjective φ)
    (hcard : Fintype.card G = c * Fintype.card (ZMod (r * p) × K)) (hi : 0 < i)
    (hc : ∀ x : K, p ^ i • x = -x) (hn : (k : ℤ) - lam = (p : ℤ) ^ (2 * b) * n') (hb : 0 < b)
    (hcert : CycloFacts p r) {D : G → SignType} (hD : IsSDS k lam D) :
    ∃ (ζ : ZMod r × K → ℤ) (E : ZMod (r * p) × K → ℤ),
      (∀ h, contract φ D h = ζ (maQuot K r p h) -
        (p : ℤ) ^ (b - 1) * cosetSum K r p E (maQuot K r p h) + (p : ℤ) ^ b * E h) ∧
      (∀ h, 0 ≤ E h) ∧ (∀ h, ∃ x ∈ fibre (maQuot K r p) (maQuot K r p h), E x = 0) ∧
      (∀ h, (p : ℤ) ^ b * E h ≤ 2 * c) ∧
      (∀ g (d : ℕ), autoCorr E g - autoCorr E (g + d • maGen K r p) =
        n' * ((if g = 0 then 1 else 0) - if g + d • maGen K r p = 0 then 1 else 0)) ∧
      (∀ hb, contract ((maQuot K r p).comp φ) D hb = p * ζ hb) ∧
      (∀ hb, |ζ hb| ≤ c) ∧ (p : ℤ) * ∑ hb, ζ hb = ∑ x, (D x : ℤ) ∧
      (∀ g, (p : ℤ) ^ 2 * autoCorr ζ g = lam * (p * c) + if g = 0 then (k : ℤ) - lam else 0) ∧
      ∀ h, |ζ (maQuot K r p h) - (p : ℤ) ^ (b - 1) * cosetSum K r p E (maQuot K r p h) +
        (p : ℤ) ^ b * E h| ≤ c := by
  classical
  obtain ⟨a, E, hY, hE0, hEz, hEb, hE1⟩ := hD.exists_epattern hφ hcard hi hc hn hcert
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ZMod r × K → ℤ,
      ∀ hb, ζ hb = a hb + (p : ℤ) ^ (b - 1) * cosetSum K r p E hb := ⟨_, fun _ => rfl⟩
  have hYζ : ∀ h, contract φ D h = ζ (maQuot K r p h) -
      (p : ℤ) ^ (b - 1) * cosetSum K r p E (maQuot K r p h) + (p : ℤ) ^ b * E h := fun h => by
    rw [hY, hζ]
    ring
  have hq : (p : ℤ) ^ b = p * (p : ℤ) ^ (b - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hcardH : Fintype.card (ZMod (r * p) × K) = p * Fintype.card (ZMod r × K) := by
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card]
    ring
  have hcard2 : Fintype.card G = p * c * Fintype.card (ZMod r × K) := by
    rw [hcard, hcardH]
    ring
  have hφ2 : Function.Surjective ((maQuot K r p).comp φ) := (maQuot_surjective K r p).comp hφ
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
  have hR : ∀ hb, contract ((maQuot K r p).comp φ) D hb = p * ζ hb := by
    intro hb
    rw [contract_comp]
    change ∑ x ∈ fibre (maQuot K r p) hb, contract φ D x = _
    rw [Finset.sum_congr rfl fun x hx => by rw [hY x, (Finset.mem_filter.1 hx).2],
      Finset.sum_add_distrib, Finset.sum_const, card_fibre_eq (maQuot_surjective K r p) hcardH,
      ← Finset.mul_sum, nsmul_eq_mul, hζ, cosetSum, hq]
    ring
  refine ⟨ζ, E, hYζ, hE0, hEz, hEb, hE1, hR, fun hb => ?_, ?_, fun g => ?_, fun h => ?_⟩
  · have h1 := abs_contract_le ((maQuot K r p).comp φ) D hb
    rw [card_fibre_eq hφ2 hcard2, hR, abs_mul, abs_of_pos hp0] at h1
    push_cast at h1
    exact le_of_mul_le_mul_left h1 hp0
  · have hs : ∑ hb, contract ((maQuot K r p).comp φ) D hb = ∑ x, (D x : ℤ) :=
      sum_fibre _ fun x => (D x : ℤ)
    rw [← hs, Finset.mul_sum]
    exact Finset.sum_congr rfl fun hb _ => (hR hb).symm
  · have h1 := IsSDS.autoCorr_contract hD hφ2 hcard2 g
    have e : autoCorr (contract ((maQuot K r p).comp φ) D) g = (p : ℤ) ^ 2 * autoCorr ζ g := by
      simp only [autoCorr, hR, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e] at h1
    rw [h1]
    push_cast
    ring
  · rw [← hYζ]
    have := abs_contract_le φ D h
    rwa [card_fibre_eq hφ hcard h] at this

end SignedDifferenceSets

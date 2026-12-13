module

public import SignedDifferenceSets.FibreRules
public import SignedDifferenceSets.General.Ma

/-!
# P2, general form: prop. blockB and prop. blockM with `r_i` powers of `p`

The block setting of P2's Appendix A: `n = p^(2a)`, `ρ : G →+ V` onto `V` (`p` self-conjugate
on `V`), and maps `ψ_i : G →+ ℤ_(r_i p) × V` over `ρ` with `r_i` a power of `p`; the bracket
`B` is `FibreBlock.bracket`. `FibreBlock.false_of_blocking` and `FibreBlock.false_of_mass` take
`CycloFacts p r_i` (and `r_i = 1 ∨ p ∣ r_i`, `0 < r_i`) for each map; here they come from
`r_i = p^(e_i)` (`cycloFacts_pow`), and the conclusions are stated as printed:

- `card_le_of_blocking` (prop. blockB, C57 (B)): if `p^(a+1) ∣ B(x)` on `ker ρ` and
  `p^(a+1) ∤ t_y` for every fibre sum, at least `|V|` of the maps have `r_i = 1`;
- `le_of_mass` (prop. blockM, C57 (M1)): `p = 2`, `a ≥ 2`, `B(x) = |ker ρ| [x = 0]` on `ker ρ`;
  if `Σ_(x ∈ F) (1 − D x) = 2^a` for a fibre `F` of `ρ`, then `v − 2s + λ ≥ 2^a`.
-/

@[expose] public section

open Finset

namespace SignedDifferenceSets.General

open FibreBlock

variable {G V : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup V]
  [DecidableEq V]

omit [DecidableEq G] in
/-- Prop. blockB (C57 (B)): with `r_i` powers of `p`, `p^(a+1) ∣ B` on `ker ρ` and
`p^(a+1) ∤ t_y` for all `y`, at least `|V|` maps have `r_i = 1`. -/
theorem card_le_of_blocking [Fintype V] {p a k i J : ℕ} {lam : ℤ} [hp : Fact p.Prime]
    {D : G → SignType} (hD : IsSDS k lam D) (hn : (k : ℤ) - lam = (p : ℤ) ^ (2 * a))
    (hi : 0 < i) (hc : ∀ x : V, p ^ i • x = -x) (cls : Fin J → Cls G V p)
    (hr : ∀ j, ∃ e, (cls j).r = p ^ e) (hψ : ∀ j, Function.Surjective (cls j).ψ)
    (ρ : G →+ V) (hρ : ∀ j y, ((cls j).ψ y).2 = ρ y) (hρs : Function.Surjective ρ)
    (hId : ∀ y, ρ y = 0 → (p : ℤ) ^ (a + 1) ∣ bracket cls y)
    (ht : ∀ y, ¬ (p : ℤ) ^ (a + 1) ∣ contract ρ D y) :
    Fintype.card V ≤ (univ.filter fun j => (cls j).r = 1).card := by
  by_contra hlt
  refine false_of_blocking hD hn hi hc cls (fun j => ?_) (fun j => ?_) (fun j => ?_) hψ ρ hρ
    hρs hId (Nat.lt_of_not_le hlt) ht <;> obtain ⟨e, he⟩ := hr j <;> rw [he]
  · exact pow_pos hp.out.pos e
  · rcases e with _ | e
    · exact Or.inl (pow_zero p)
    · exact Or.inr (dvd_pow_self p (Nat.succ_ne_zero e))
  · exact cycloFacts_pow hp.out e

/-- Prop. blockM (C57 (M1)): `p = 2`, `a ≥ 2`, `r_i` powers of `2`, `B = |ker ρ| [x = 0]` on
`ker ρ`; a fibre `F` of `ρ` with `Σ_(x ∈ F) (1 − D x) = 2^a` gives `v − 2s + λ ≥ 2^a`. -/
theorem le_of_mass [Finite V] {a k i J : ℕ} {lam : ℤ} {D : G → SignType} (hD : IsSDS k lam D)
    (hn : (k : ℤ) - lam = 2 ^ (2 * a)) (ha : 2 ≤ a) (hi : 0 < i) (hc : ∀ x : V, 2 ^ i • x = -x)
    (cls : Fin J → Cls G V 2) (hr : ∀ j, ∃ e, (cls j).r = 2 ^ e)
    (hψ : ∀ j, Function.Surjective (cls j).ψ) (ρ : G →+ V) (hρ : ∀ j y, ((cls j).ψ y).2 = ρ y)
    (hId : ∀ y, ρ y = 0 → bracket cls y = (fibre ρ 0).card * if y = 0 then 1 else 0)
    (c₀ : V) (hF : ∑ x ∈ fibre ρ c₀, (1 - (D x : ℤ)) = 2 ^ a) :
    2 ^ a ≤ (Fintype.card G : ℤ) - 2 * ∑ x, (D x : ℤ) + lam := by
  have : Fintype V := Fintype.ofFinite V
  by_contra hlt
  have hN : ((fibre ρ 0).card : ℤ) ≠ 0 :=
    Nat.cast_ne_zero.2 (card_ne_zero.2 ⟨0, by simp [fibre]⟩)
  refine false_of_mass hD hn ha hi hc cls (fun j => ?_) (fun j => ?_) hψ ρ hρ hN hId c₀ ?_
    (lt_of_not_ge hlt)
  · obtain ⟨e, he⟩ := hr j
    rw [he]
    exact pow_pos two_pos e
  · obtain ⟨e, he⟩ := hr j
    rw [he]
    exact cycloFacts_pow Nat.prime_two e
  · rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] at hF
    change ((fibre ρ c₀).card : ℤ) - contract ρ D c₀ = 2 ^ a at hF
    linarith

end SignedDifferenceSets.General

module

public import SignedDifferenceSets.FibreData
public import SignedDifferenceSets.FibreParity

/-!
# Rule Z2 by parity on the table's groups: (486, 481, 400)

`not_hasSDS_of_parity243`: a row `Grp ms` of order 486 with `V = ZMod 2`, its classes as data
(`ClsData`, checked by `decide`) and the bracket `243 [y = 0]` on `ker ρ` has no SDS with
`(k, λ) = (481, 400)`. `s = ±441`; for `s = 441` (else `−D`) the fibre sums are
`b + 9 ε [c₀]` with `2 b + 9 ε = 441`, so one fibre has `225`, the other `216`
(`false_of_parity243`).
-/

@[expose] public section

open Finset

namespace SignedDifferenceSets

namespace FibreBlock

/-- (486, 481, 400) on a row given as data. -/
theorem not_hasSDS_of_parity243 {ms : List ℕ} [Fintype (Grp ms)] {J : ℕ}
    (data : Fin J → ClsData) (vA Pρ : List (List ℕ)) (hρ : MapOk ms [2] vA)
    (hρs : SurjCert ms [2] vA Pρ) (hok : ∀ j, (data j).Ok ms 2 [] vA 3)
    (hId : ∀ y, linMap ms [2] vA hρ y = 0 →
      bracket (fun j => (data j).toCls (hok j)) y = 243 * if y = 0 then 1 else 0)
    (hn : ((481 : ℕ) : ℤ) - 400 = (3 : ℕ) ^ (2 * 2))
    (hG : Fintype.card (Grp ms) = 486) :
    ¬ HasSDS (Grp ms) 481 400 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hρs' := linMap_surjective hρ hρs
  have hc2 : ∀ x : Grp [2], 3 ^ 1 • x = -x := by decide
  have hV2 : Fintype.card (Grp [2]) = 2 := ZMod.card 2
  have hcases : ∀ c c' : Grp [2], c = c' ∨ c = c' + 1 := by decide
  have hne : ∀ c : Grp [2], c + 1 ≠ c := by decide
  have key : ∀ D : Grp ms → SignType, IsSDS 481 400 D → 0 ≤ ∑ x, (D x : ℤ) → False := by
    intro D hD hs0
    obtain ⟨b, c₀, ε, hε, ht, hs⟩ := rigid_fibres_data (p := 3) (a := 2) hD hρ hρs hn
      (by norm_num) hc2 (by rw [hV2]; exact Int.isCoprime_iff_gcd_eq_one.2 (by norm_num))
      (by rw [hV2])
    have hs2 := hD.sum_sq
    rw [hG] at hs2
    rw [hV2] at hs
    norm_num at hs hs2
    have h441 : ∑ x, (D x : ℤ) = 441 := by
      have h : (∑ x, (D x : ℤ) - 441) * (∑ x, (D x : ℤ) + 441) = 0 := by nlinarith
      rcases mul_eq_zero.1 h with h | h <;> linarith
    rw [h441] at hs
    have hfin : ∀ cA : Grp [2], contract (linMap ms [2] vA hρ) D cA = 225 → False :=
      fun cA hTA => false_of_parity243 hD hn rfl hG (by norm_num) hc2
        (fun j => (data j).toCls (hok j)) (fun j => (hok j).2.2.1)
        (fun j => MaRows.cycloFacts_of_mem_maPairs (hok j).2.2.2.2)
        (fun j => linMap_surjective (hok j).1 (hok j).2.1) (linMap ms [2] vA hρ)
        (fun j y => linMap_snd (hok j).1 hρ (hok j).2.2.2.1 y) hId
        (fun c => card_fibre_eq hρs' (by rw [hG, hV2]) c) cA (cA + 1) (hne cA).symm
        (fun c => hcases c cA) hTA
    rcases hε with rfl | rfl
    · refine hfin c₀ ?_
      rw [ht c₀, ite_eq_left rfl]
      norm_num
      omega
    · refine hfin (c₀ + 1) ?_
      rw [ht, ite_eq_right (hne c₀)]
      omega
  rintro ⟨D, hD⟩
  rcases le_or_gt 0 (∑ x, (D x : ℤ)) with h | h
  · exact key D hD h
  · refine key _ hD.neg ?_
    simp only [SignType.coe_neg, sum_neg_distrib]
    linarith

end FibreBlock

end SignedDifferenceSets

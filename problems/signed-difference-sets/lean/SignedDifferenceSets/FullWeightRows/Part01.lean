module

public import SignedDifferenceSets.FullWeight
public import SignedDifferenceSets.LinearMaps

/-!
# G6 angle D rows: `k = v − 1` (R76)

D2 (`not_hasSDS_of_d2`): N1333 `(81, 80, 19)` on `Z₃⁴` (`t = 20, 60`, `β/4 = 5, 45`) and N24529
`(301, 300, 47)` on `Z₃₀₁` (`t = 90, 210`, `β/4 = 27, 147`): `β/4` odd and `2t ≠ v − 1`.
D3 (`not_hasSDS_of_d3`): `(243, 242, 161)` on the four groups of order 243 and exponent 9 or 27.
-/

@[expose] public section

namespace SignedDifferenceSets.FullWeightRows

/-- D2 on a table row: `k + 1 = v` odd, `4 ∣ λ − v + 2`, and every `t` with
`(v − 1 − 2t)² = k + λ(v − 1)` has `β/4` odd and `2t ≠ v − 1`. -/
theorem not_hasSDS_of_d2_row {ms : List ℕ} {k : ℕ} {lam : ℤ} (hk : k + 1 = ms.prod)
    (hodd : ms.prod % 2 = 1) (h4 : (4 : ℤ) ∣ lam - ms.prod + 2)
    (hkill : ∀ t : ℕ, t ≤ ms.prod → ((ms.prod : ℤ) - 1 - 2 * t) ^ 2 = k + lam * (ms.prod - 1) →
      ¬ (2 : ℤ) ∣ (lam - ms.prod + 2 + 4 * t) / 4 ∧ 2 * t ≠ ms.prod - 1)
    (inst : Fintype (Grp ms)) : ¬ @HasSDS (Grp ms) _ inst k lam := by
  have hc : Fintype.card (Grp ms) = ms.prod := Grp.card_eq ms
  have hk' : k = Fintype.card (Grp ms) - 1 := by omega
  rw [hk']
  refine not_hasSDS_of_d2 ?_ ?_ fun t ht hsq => ?_
  · rw [hc]
    exact Nat.odd_iff.2 hodd
  · rw [hc]
    exact h4
  · rw [hc] at ht hsq ⊢
    refine hkill t ht ?_
    rw [hsq, show ms.prod - 1 = k by omega]

/-- D3 on a table row of order 243 and exponent dividing 27 with an element `y`, `3y ≠ 0`. -/
theorem not_hasSDS_of_d3_row {ms : List ℕ} (hv : ms.prod = 243) (hexp : ∀ d ∈ ms, d ∣ 27)
    (y : List ℕ) (hy : 3 • Grp.ofList ms y ≠ 0) (inst : Fintype (Grp ms)) :
    ¬ @HasSDS (Grp ms) _ inst 242 161 :=
  not_hasSDS_of_d3 (by rw [Grp.card_eq, hv]) (Grp.nsmul_eq_zero ms hexp) ⟨_, hy⟩

/-- N1333: no SDS (81, 80, 19) on `Z₃⁴` (D2). -/
theorem n1333_not_hasSDS (inst : Fintype (Grp [3, 3, 3, 3])) :
    ¬ @HasSDS (Grp [3, 3, 3, 3]) _ inst 80 19 :=
  not_hasSDS_of_d2_row (by decide) (by decide) (by decide) (by decide) inst

/-- N24529: no SDS (301, 300, 47) on `Z₃₀₁` (D2). -/
theorem n24529_not_hasSDS (inst : Fintype (Grp [301])) :
    ¬ @HasSDS (Grp [301]) _ inst 300 47 :=
  not_hasSDS_of_d2_row (by decide) (by decide) (by decide) (by decide +kernel) inst

/-- N15235: no SDS (243, 242, 161) on `Z₃³ × Z₉` (D3). -/
theorem n15235_not_hasSDS (inst : Fintype (Grp [3, 3, 3, 9])) :
    ¬ @HasSDS (Grp [3, 3, 3, 9]) _ inst 242 161 :=
  not_hasSDS_of_d3_row (by decide) (by decide) [0, 0, 0, 1] (by decide +kernel) inst

/-- N15236: no SDS (243, 242, 161) on `Z₃² × Z₂₇` (D3). -/
theorem n15236_not_hasSDS (inst : Fintype (Grp [3, 3, 27])) :
    ¬ @HasSDS (Grp [3, 3, 27]) _ inst 242 161 :=
  not_hasSDS_of_d3_row (by decide) (by decide) [0, 0, 1] (by decide +kernel) inst

/-- N15237: no SDS (243, 242, 161) on `Z₃ × Z₉²` (D3). -/
theorem n15237_not_hasSDS (inst : Fintype (Grp [3, 9, 9])) :
    ¬ @HasSDS (Grp [3, 9, 9]) _ inst 242 161 :=
  not_hasSDS_of_d3_row (by decide) (by decide) [0, 0, 1] (by decide +kernel) inst

/-- N15239: no SDS (243, 242, 161) on `Z₉ × Z₂₇` (D3). -/
theorem n15239_not_hasSDS (inst : Fintype (Grp [9, 27])) :
    ¬ @HasSDS (Grp [9, 27]) _ inst 242 161 :=
  not_hasSDS_of_d3_row (by decide) (by decide) [0, 1] (by decide +kernel) inst

end SignedDifferenceSets.FullWeightRows

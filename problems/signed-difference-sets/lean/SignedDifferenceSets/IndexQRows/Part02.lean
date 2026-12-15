module

public import SignedDifferenceSets.IndexQSplit

/-!
# Rows killed by F4's index-q reduction, split case (H133), part 02

N4531 (140, 127, 6) and N4535 (140, 131, 10) in `ZMod 140`, `n = 121`. C9's multipliers `11` and
`71 = 11³` fix a translate `D`; `71 x = x + 70` for odd `x`, and the even `x` are
`ψ(ZMod 7 × ZMod 5) ∪ (ψ(ZMod 7 × ZMod 5) + 70)` for `ψ (b, a) = 20 b + 28 a`. So
`W = w ∘ ψ`, `w x = D x − D (x + 70)`, has `|W| ≤ 2`, autocorrelation `121 [h = 0]` and is fixed
by `11`, which fixes `ZMod 5`; `splitCheck` rules it out (`noSplit140`, once for both rows).
-/

@[expose] public section

namespace SignedDifferenceSets.IndexQRows

open IndexQ IndexQSplit

/-- `ψ (b, a) = 20 b + 28 a`: `ZMod 7 × ZMod 5` onto the multiples of `4` in `ZMod 140`. -/
def psi140 : ZMod 7 × ZMod 5 →+ ZMod 140 where
  toFun x := ((20 * x.1.val + 28 * x.2.val : ℕ) : ZMod 140)
  map_zero' := by decide
  map_add' := by decide +kernel

theorem psi140_injective : Function.Injective psi140 := by
  intro x y h
  revert x y
  decide +kernel

theorem psi140_ne : ∀ h, psi140 h ≠ 70 := by decide +kernel

theorem cover140 :
    ∀ x : ZMod 140, 71 • x = x + 70 ∨ (∃ h, psi140 h = x) ∨ ∃ h, psi140 h + 70 = x := by
  decide +kernel

/-- The search: no `W` on `ZMod 7 × ZMod 5` in `[−2, 2]`, fixed by `11`, with autocorrelation
`121 [h = 0]`. -/
theorem noSplit140 (W : ZMod 7 × ZMod 5 → ℤ) (hbox : ∀ z, |W z| ≤ 2)
    (hinv : ∀ z, W (11 • z) = W z)
    (hcorr : ∀ h, ∑ z, W z * W (z + h) = if h = 0 then 121 else 0) : False :=
  false_of_splitCheck (L := ZMod 7) (K := ZMod 5) (t := 11) (n := 121) (c := 2) (by norm_num)
    (by decide +kernel) W hbox hinv (by decide) hcorr

/-- No SDS on `ZMod 140` with `n = 121` (C9's hypotheses for `11`, `71`). -/
theorem not_hasSDS_z140 {k : ℕ} {lam : ℤ} (hc9 : C9List [140] k lam [11, 71])
    (hn : (k : ℤ) - lam = 121) : ¬ HasSDS (ZMod 140) k lam := by
  rintro ⟨D, hD⟩
  obtain ⟨a, hfix⟩ := exists_translate_fixed_list hc9 hD
  have hD' := hD.translate a
  have h11 : ∀ x, D (11 • x + a) = D (x + a) := hfix 11 (by simp)
  have h71 : ∀ x, D (71 • x + a) = D (x + a) := hfix 71 (by simp)
  have hcov : ∀ x : ZMod 140, D (x + 70 + a) = D (x + a) ∨ (∃ h, psi140 h = x) ∨
      ∃ h, psi140 h + 70 = x := fun x => by
    rcases cover140 x with h | h | h
    · left
      rw [← h, h71]
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hcorr := autocorr_split hD' (p := 70) (by decide) psi140 psi140_injective psi140_ne hcov
  refine noSplit140 (fun z => shiftDiff (fun x => D (x + a)) 70 (psi140 z))
    (fun z => abs_shiftDiff_le _ _ _) (fun z => ?_) (fun h => ?_)
  · rw [map_nsmul]
    exact shiftDiff_nsmul h11 (by decide) _
  · rw [hcorr h, hn]

/-- N4531: no SDS (140, 127, 6) in `ZMod 140`. -/
theorem n4531_not_hasSDS : ¬ HasSDS (ZMod 140) 127 6 :=
  not_hasSDS_z140 (by decide +kernel) (by norm_num)

/-- N4535: no SDS (140, 131, 10) in `ZMod 140`. -/
theorem n4535_not_hasSDS : ¬ HasSDS (ZMod 140) 131 10 :=
  not_hasSDS_z140 (by decide +kernel) (by norm_num)

end SignedDifferenceSets.IndexQRows

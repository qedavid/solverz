import SignedDifferenceSets.MaCombRows

/-! Refuter (cw195): re-prove CW(195, 100) nonexistence as in `reviews/R35/Probe2.lean`, then pin its type. -/

open SignedDifferenceSets

theorem cw195_100_not_hasSDS' : ¬ HasSDS (ZMod 195) 100 0 :=
  MaCombCert.not_hasSDS (w := ⟨0, [195], 100, 0⟩)
    (c := ⟨5, 1, 2, 2, 1, [13], [[1], [1]], [[26], [40]], [(2, 6, 1)]⟩) (by decide +kernel) _

/-- Standard instances. -/
example : ¬ @HasSDS (ZMod 195) (ZMod.commRing 195).toAddCommGroup (ZMod.fintype 195) 100 0 :=
  cw195_100_not_hasSDS'

/-- The plain CW statement, unfolded by hand: no ±1/0 first row of weight 100 with zero
off-peak periodic autocorrelation. -/
example : ¬ ∃ w : ZMod 195 → SignType, (Finset.univ.filter fun x => w x ≠ 0).card = 100 ∧
    ∀ g : ZMod 195, g ≠ 0 → ∑ x, ((w x : ℤ) * (w (x + g) : ℤ)) = 0 :=
  cw195_100_not_hasSDS'

/-- Non-vacuity of the λ = 0 reading: CW(7, 4) exists. -/
example : HasSDS (ZMod 7) 4 0 :=
  ⟨![1, -1, -1, 0, -1, 0, 0], by unfold IsSDS; decide⟩

/-- Control: the same certificate does not kill weight 25 on ℤ₁₉₅ (Q needs 2² | n). -/
example : ¬ (⟨5, 1, 2, 2, 1, [13], [[1], [1]], [[26], [40]], [(2, 6, 1)]⟩ : MaCombCert).Kills
    ⟨0, [195], 25, 0⟩ := by decide +kernel

/-- Control: without q = 2 the bound fails (2c = 6 ≥ 5). -/
example : ¬ (⟨5, 1, 2, 2, 1, [13], [[1], [1]], [[26], [40]], []⟩ : MaCombCert).Kills
    ⟨0, [195], 100, 0⟩ := by decide +kernel

#print axioms cw195_100_not_hasSDS'

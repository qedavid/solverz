import SignedThroughThirty

/-! Our 21 open rows (R121 finding 3) from 4ndrxxs' `norm_cofactor_through_thirty`, each on our group. -/

namespace Cases4n

open Signed39 Signed39.Contraction

/-- N4034 SDS(133,100,23,[133]): p = 7, s = 11. -/
theorem n4034_not_sds : ¬ ∃ f : ZMod 133 → ℤ, IsSDS 100 23 f := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  intro h
  have := (norm_cofactor_through_thirty (G := ZMod 133) (p := 7) (s := 11) (k := 100) (l := 23)
    (by simp only [Fintype.card_prod, ZMod.card]; norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).1 h
  exact absurd this.1 (by norm_num)

/-- N5629 SDS(155,99,19,[155]): p = 5, s = 16. -/
theorem n5629_not_sds : ¬ ∃ f : ZMod 155 → ℤ, IsSDS 99 19 f := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  intro h
  have := (norm_cofactor_through_thirty (G := ZMod 155) (p := 5) (s := 16) (k := 99) (l := 19)
    (by simp only [Fintype.card_prod, ZMod.card]; norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).1 h
  exact absurd this.1 (by norm_num)

/-- N8415 SDS(189,65,2,[3,3,21]): p = 7, s = 9. -/
theorem n8415_not_sds : ¬ ∃ f : ZMod 3 × ZMod 3 × ZMod 21 → ℤ, IsSDS 65 2 f := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  intro h
  have := (norm_cofactor_through_thirty (G := ZMod 3 × ZMod 3 × ZMod 21) (p := 7) (s := 9) (k := 65) (l := 2)
    (by simp only [Fintype.card_prod, ZMod.card]; norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).1 h
  exact absurd this.1 (by norm_num)

/-- N8416 SDS(189,65,2,[3,63]): p = 7, s = 9. -/
theorem n8416_not_sds : ¬ ∃ f : ZMod 3 × ZMod 63 → ℤ, IsSDS 65 2 f := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  intro h
  have := (norm_cofactor_through_thirty (G := ZMod 3 × ZMod 63) (p := 7) (s := 9) (k := 65) (l := 2)
    (by simp only [Fintype.card_prod, ZMod.card]; norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).1 h
  exact absurd this.1 (by norm_num)

/-- N8421 SDS(189,72,9,[3,3,21]): p = 7, s = 9. -/
theorem n8421_not_sds : ¬ ∃ f : ZMod 3 × ZMod 3 × ZMod 21 → ℤ, IsSDS 72 9 f := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  intro h
  have := (norm_cofactor_through_thirty (G := ZMod 3 × ZMod 3 × ZMod 21) (p := 7) (s := 9) (k := 72) (l := 9)
    (by simp only [Fintype.card_prod, ZMod.card]; norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).1 h
  exact absurd this.1 (by norm_num)

/-- N8422 SDS(189,72,9,[3,63]): p = 7, s = 9. -/
theorem n8422_not_sds : ¬ ∃ f : ZMod 3 × ZMod 63 → ℤ, IsSDS 72 9 f := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  intro h
  have := (norm_cofactor_through_thirty (G := ZMod 3 × ZMod 63) (p := 7) (s := 9) (k := 72) (l := 9)
    (by simp only [Fintype.card_prod, ZMod.card]; norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).1 h
  exact absurd this.1 (by norm_num)

/-- N8481 SDS(189,128,16,[3,3,21]): p = 7, s = 16. -/
theorem n8481_not_sds : ¬ ∃ f : ZMod 3 × ZMod 3 × ZMod 21 → ℤ, IsSDS 128 16 f := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  intro h
  have := (norm_cofactor_through_thirty (G := ZMod 3 × ZMod 3 × ZMod 21) (p := 7) (s := 16) (k := 128) (l := 16)
    (by simp only [Fintype.card_prod, ZMod.card]; norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).1 h
  exact absurd this.1 (by norm_num)

/-- N8482 SDS(189,128,16,[3,63]): p = 7, s = 16. -/
theorem n8482_not_sds : ¬ ∃ f : ZMod 3 × ZMod 63 → ℤ, IsSDS 128 16 f := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  intro h
  have := (norm_cofactor_through_thirty (G := ZMod 3 × ZMod 63) (p := 7) (s := 16) (k := 128) (l := 16)
    (by simp only [Fintype.card_prod, ZMod.card]; norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).1 h
  exact absurd this.1 (by norm_num)

/-- N10739 SDS(209,113,14,[209]): p = 11, s = 9. -/
theorem n10739_not_sds : ¬ ∃ f : ZMod 209 → ℤ, IsSDS 113 14 f := by
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  intro h
  have := (norm_cofactor_through_thirty (G := ZMod 209) (p := 11) (s := 9) (k := 113) (l := 14)
    (by simp only [Fintype.card_prod, ZMod.card]; norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).1 h
  exact absurd this.1 (by norm_num)

/-- N11615 SDS(217,144,32,[217]): p = 7, s = 16. -/
theorem n11615_not_sds : ¬ ∃ f : ZMod 217 → ℤ, IsSDS 144 32 f := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  intro h
  have := (norm_cofactor_through_thirty (G := ZMod 217) (p := 7) (s := 16) (k := 144) (l := 32)
    (by simp only [Fintype.card_prod, ZMod.card]; norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).1 h
  exact absurd this.1 (by norm_num)

/-- N33330 SDS(351,121,4,[3,3,39]): p = 13, s = 9. -/
theorem n33330_not_sds : ¬ ∃ f : ZMod 3 × ZMod 3 × ZMod 39 → ℤ, IsSDS 121 4 f := by
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  intro h
  have := (norm_cofactor_through_thirty (G := ZMod 3 × ZMod 3 × ZMod 39) (p := 13) (s := 9) (k := 121) (l := 4)
    (by simp only [Fintype.card_prod, ZMod.card]; norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).1 h
  exact absurd this.1 (by norm_num)

/-- N33331 SDS(351,121,4,[3,117]): p = 13, s = 9. -/
theorem n33331_not_sds : ¬ ∃ f : ZMod 3 × ZMod 117 → ℤ, IsSDS 121 4 f := by
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  intro h
  have := (norm_cofactor_through_thirty (G := ZMod 3 × ZMod 117) (p := 13) (s := 9) (k := 121) (l := 4)
    (by simp only [Fintype.card_prod, ZMod.card]; norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).1 h
  exact absurd this.1 (by norm_num)

/-- N33405 SDS(351,186,69,[3,3,39]): p = 13, s = 9. -/
theorem n33405_not_sds : ¬ ∃ f : ZMod 3 × ZMod 3 × ZMod 39 → ℤ, IsSDS 186 69 f := by
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  intro h
  have := (norm_cofactor_through_thirty (G := ZMod 3 × ZMod 3 × ZMod 39) (p := 13) (s := 9) (k := 186) (l := 69)
    (by simp only [Fintype.card_prod, ZMod.card]; norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).1 h
  exact absurd this.1 (by norm_num)

/-- N33406 SDS(351,186,69,[3,117]): p = 13, s = 9. -/
theorem n33406_not_sds : ¬ ∃ f : ZMod 3 × ZMod 117 → ℤ, IsSDS 186 69 f := by
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  intro h
  have := (norm_cofactor_through_thirty (G := ZMod 3 × ZMod 117) (p := 13) (s := 9) (k := 186) (l := 69)
    (by simp only [Fintype.card_prod, ZMod.card]; norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).1 h
  exact absurd this.1 (by norm_num)

/-- N33705 SDS(351,326,1,[3,3,39]): p = 13, s = 25. -/
theorem n33705_not_sds : ¬ ∃ f : ZMod 3 × ZMod 3 × ZMod 39 → ℤ, IsSDS 326 1 f := by
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  intro h
  have := (norm_cofactor_through_thirty (G := ZMod 3 × ZMod 3 × ZMod 39) (p := 13) (s := 25) (k := 326) (l := 1)
    (by simp only [Fintype.card_prod, ZMod.card]; norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).1 h
  exact absurd this.1 (by norm_num)

/-- N41317 SDS(385,100,1,[385]): p = 11, s = 9. -/
theorem n41317_not_sds : ¬ ∃ f : ZMod 385 → ℤ, IsSDS 100 1 f := by
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  intro h
  have := (norm_cofactor_through_thirty (G := ZMod 385) (p := 11) (s := 9) (k := 100) (l := 1)
    (by simp only [Fintype.card_prod, ZMod.card]; norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).1 h
  exact absurd this.1 (by norm_num)

/-- N41435 SDS(385,345,70,[385]): p = 11, s = 25. -/
theorem n41435_not_sds : ¬ ∃ f : ZMod 385 → ℤ, IsSDS 345 70 f := by
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  intro h
  have := (norm_cofactor_through_thirty (G := ZMod 385) (p := 11) (s := 25) (k := 345) (l := 70)
    (by simp only [Fintype.card_prod, ZMod.card]; norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).1 h
  exact absurd this.1 (by norm_num)

/-- N62969 SDS(473,265,12,[473]): p = 11, s = 23. -/
theorem n62969_not_sds : ¬ ∃ f : ZMod 473 → ℤ, IsSDS 265 12 f := by
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  intro h
  have := (norm_cofactor_through_thirty (G := ZMod 473) (p := 11) (s := 23) (k := 265) (l := 12)
    (by simp only [Fintype.card_prod, ZMod.card]; norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).1 h
  exact absurd this.1 (by norm_num)

/-- N41355 SDS(385,201,25,[385]): p = 11, s = 16. -/
theorem n41355_not_sds : ¬ ∃ f : ZMod 385 → ℤ, IsSDS 201 25 f := by
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  intro h
  have := (norm_cofactor_through_thirty (G := ZMod 385) (p := 11) (s := 16) (k := 201) (l := 25)
    (by simp only [Fintype.card_prod, ZMod.card]; norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).1 h
  exact absurd this.1 (by norm_num)

/-- N44082 SDS(399,208,96,[399]): p = 7, s = 16. -/
theorem n44082_not_sds : ¬ ∃ f : ZMod 399 → ℤ, IsSDS 208 96 f := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  intro h
  have := (norm_cofactor_through_thirty (G := ZMod 399) (p := 7) (s := 16) (k := 208) (l := 96)
    (by simp only [Fintype.card_prod, ZMod.card]; norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).1 h
  exact absurd this.1 (by norm_num)

/-- N44088 SDS(399,215,103,[399]): p = 7, s = 16. -/
theorem n44088_not_sds : ¬ ∃ f : ZMod 399 → ℤ, IsSDS 215 103 f := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  intro h
  have := (norm_cofactor_through_thirty (G := ZMod 399) (p := 7) (s := 16) (k := 215) (l := 103)
    (by simp only [Fintype.card_prod, ZMod.card]; norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).1 h
  exact absurd this.1 (by norm_num)

end Cases4n

#print axioms Cases4n.n4034_not_sds
#print axioms Cases4n.n5629_not_sds
#print axioms Cases4n.n8415_not_sds
#print axioms Cases4n.n8416_not_sds
#print axioms Cases4n.n8421_not_sds
#print axioms Cases4n.n8422_not_sds
#print axioms Cases4n.n8481_not_sds
#print axioms Cases4n.n8482_not_sds
#print axioms Cases4n.n10739_not_sds
#print axioms Cases4n.n11615_not_sds
#print axioms Cases4n.n33330_not_sds
#print axioms Cases4n.n33331_not_sds
#print axioms Cases4n.n33405_not_sds
#print axioms Cases4n.n33406_not_sds
#print axioms Cases4n.n33705_not_sds
#print axioms Cases4n.n41317_not_sds
#print axioms Cases4n.n41435_not_sds
#print axioms Cases4n.n62969_not_sds
#print axioms Cases4n.n41355_not_sds
#print axioms Cases4n.n44082_not_sds
#print axioms Cases4n.n44088_not_sds

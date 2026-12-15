module

public import SignedDifferenceSets.RdsSds

/-!
# Tests for SDSs from relative difference sets (C18, C30)

Each family on a small RDS, checked by `decide` and through the theorem:
* semiregular `{(x, y, xy)}` in `F_p³` relative to `{(0, 0, z)}`, p = 2, 3: `R − N` is (8, 4, 0),
  (27, 10, 1); `G − R − N` is (8, 4, 0), (27, 17, 8) (C30(1));
* affine (10, 2, 9, 4) in `C₂₀` relative to `⟨10⟩`: `R − N` (C18) and `G − R − 2N` (C30(2)(b)) are
  (20, 11, 2);
* affine (10, 8, 9, 1) in `C₈₀` relative to `⟨10⟩`: `G − 2R − N` is (80, 72, 36) (C30(2)(a)).
Refused: a broken set is no RDS; the affine (10, 4, 9, 2) RDS in `C₄₀` has λ ≠ n + 2, so its
`R − N` is no SDS (C18's converse, also by `decide`).
The RDSs were found by a backtracking search (`scratch/lean-c18-c30/find_rds.py`).
-/

@[expose] public section

namespace SignedDifferenceSets.Tests

/-! ### Semiregular, p = 2 -/

/-- `{(x, y, xy)}` in `F₂³`. -/
def rdsSemiR2 : Finset (ZMod 2 × ZMod 2 × ZMod 2) := {(0, 0, 0), (1, 0, 0), (0, 1, 0), (1, 1, 1)}

/-- `{(0, 0, z)}` in `F₂³`. -/
def rdsSemiN2 : Finset (ZMod 2 × ZMod 2 × ZMod 2) := {(0, 0, 0), (0, 0, 1)}

theorem rdsSemi2_isRDS : IsRDS rdsSemiR2 rdsSemiN2 2 :=
  ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

example : IsSDS 4 0 (rMinusN rdsSemiR2 rdsSemiN2) :=
  rdsSemi2_isRDS.isSDS_rMinusN_semiregular (by decide) (by decide) rfl (by decide)

example : IsSDS 4 0 (gMinusRMinusN rdsSemiR2 rdsSemiN2) :=
  rdsSemi2_isRDS.isSDS_gMinusRMinusN_semiregular (by decide) (by decide) rfl (by decide)

example : IsSDS 4 0 (rMinusN rdsSemiR2 rdsSemiN2) := by unfold IsSDS; decide +kernel

/-! ### Semiregular, p = 3 -/

/-- `{(x, y, xy)}` in `F₃³`. -/
def rdsSemiR3 : Finset (ZMod 3 × ZMod 3 × ZMod 3) :=
  {(0, 0, 0), (0, 1, 0), (0, 2, 0), (1, 0, 0), (1, 1, 1), (1, 2, 2), (2, 0, 0), (2, 1, 2),
    (2, 2, 1)}

/-- `{(0, 0, z)}` in `F₃³`. -/
def rdsSemiN3 : Finset (ZMod 3 × ZMod 3 × ZMod 3) := {(0, 0, 0), (0, 0, 1), (0, 0, 2)}

theorem rdsSemi3_isRDS : IsRDS rdsSemiR3 rdsSemiN3 3 :=
  ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

example : IsSDS 10 1 (rMinusN rdsSemiR3 rdsSemiN3) :=
  rdsSemi3_isRDS.isSDS_rMinusN_semiregular (by decide) (by decide) rfl (by decide)

example : IsSDS 17 8 (gMinusRMinusN rdsSemiR3 rdsSemiN3) :=
  rdsSemi3_isRDS.isSDS_gMinusRMinusN_semiregular (by decide) (by decide) rfl (by decide)

example : IsSDS 10 1 (rMinusN rdsSemiR3 rdsSemiN3) := by unfold IsSDS; decide +kernel

example : IsSDS 17 8 (gMinusRMinusN rdsSemiR3 rdsSemiN3) := by unfold IsSDS; decide +kernel

/-! ### Affine (10, 2, 9, 4) in `C₂₀`: C18 and C30(2)(b) -/

def rdsAffR20 : Finset (ZMod 20) := {1, 2, 4, 9, 13, 15, 16, 17, 18}

def rdsAffN20 : Finset (ZMod 20) := {0, 10}

theorem rdsAff20_isRDS : IsRDS rdsAffR20 rdsAffN20 4 := by
  unfold IsRDS IsSubgroupSet; decide +kernel

theorem rdsAff20_disjoint : Disjoint rdsAffR20 rdsAffN20 := by decide

-- C18 at n = 2, q = (n + 1)² = 9
example : IsSDS 11 2 (rMinusN rdsAffR20 rdsAffN20) :=
  rdsAff20_isRDS.isSDS_rMinusN_affine_sq (n := 2) (by decide) (by decide) rfl
    rdsAff20_disjoint le_rfl

example : ∃ mu : ℤ, IsSDS 11 mu (rMinusN rdsAffR20 rdsAffN20) :=
  (rdsAff20_isRDS.exists_isSDS_rMinusN_affine_iff (q := 9) (n := 2) (by decide) (by decide) rfl
    rdsAff20_disjoint le_rfl (by norm_num)).mpr rfl

-- C30(2)(b) at n = 2, q = (2n − 1)² = 9
example : IsSDS 11 2 (gMinusRMinusTwoN rdsAffR20 rdsAffN20) :=
  rdsAff20_isRDS.isSDS_gMinusRMinusTwoN_sq (q := 9) (n := 2) (by decide) (by decide) rfl
    rdsAff20_disjoint (by norm_num)

example : IsSDS 11 2 (rMinusN rdsAffR20 rdsAffN20) := by unfold IsSDS; decide +kernel

example : IsSDS 11 2 (gMinusRMinusTwoN rdsAffR20 rdsAffN20) := by unfold IsSDS; decide +kernel

/-! ### Affine (10, 8, 9, 1) in `C₈₀`: C30(2)(a) -/

def rdsAffR80 : Finset (ZMod 80) := {1, 2, 15, 37, 49, 53, 56, 58, 64}

def rdsAffN80 : Finset (ZMod 80) := {0, 10, 20, 30, 40, 50, 60, 70}

theorem rdsAff80_isRDS : IsRDS rdsAffR80 rdsAffN80 1 := by
  unfold IsRDS IsSubgroupSet; decide +kernel

-- n = 8, q = (n/2 − 1)² = 9
example : IsSDS 72 36 (gMinusTwoRMinusN rdsAffR80 rdsAffN80) :=
  rdsAff80_isRDS.isSDS_gMinusTwoRMinusN_sq (q := 9) (n := 8) (by decide) (by decide) rfl
    (by decide) (by norm_num) (by norm_num)

example : IsSDS 72 36 (gMinusTwoRMinusN rdsAffR80 rdsAffN80) := by
  unfold IsSDS; decide +kernel

/-! ### Refused inputs -/

-- a broken set (18 replaced by 8) is no RDS
example : ¬ IsRDS ({1, 2, 4, 9, 13, 15, 16, 17, 8} : Finset (ZMod 20)) rdsAffN20 4 := by
  unfold IsRDS IsSubgroupSet; decide +kernel

-- `{(x, y, xy)}` is no RDS relative to the wrong subgroup `{(0, z, 0)}`
example : ¬ IsRDS rdsSemiR2 {(0, 0, 0), (0, 1, 0)} 2 := fun h =>
  absurd (h.2 (0, 1, 0) (by decide)) (by decide +kernel)

/-- An affine (10, 4, 9, 2) RDS in `C₄₀`: λ = 2 ≠ n + 2 = 6. -/
def rdsAffR40 : Finset (ZMod 40) := {1, 2, 9, 13, 15, 16, 18, 24, 37}

def rdsAffN40 : Finset (ZMod 40) := {0, 10, 20, 30}

theorem rdsAff40_isRDS : IsRDS rdsAffR40 rdsAffN40 2 := by
  unfold IsRDS IsSubgroupSet; decide +kernel

-- C18's converse: `R − N` is no SDS for any λ
example : ¬ ∃ mu : ℤ, IsSDS 13 mu (rMinusN rdsAffR40 rdsAffN40) := by
  rw [rdsAff40_isRDS.exists_isSDS_rMinusN_affine_iff (q := 9) (n := 4) (by decide) (by decide)
    rfl (by decide) (by norm_num) (by norm_num)]
  decide

-- the same by `decide`: its correlation is `n = 4` on `N ∖ {0}` but `λ − 2 = 0` off `N`
example : ¬ IsSDS 13 4 (rMinusN rdsAffR40 rdsAffN40) := by unfold IsSDS; decide +kernel

example : ¬ IsSDS 13 0 (rMinusN rdsAffR40 rdsAffN40) := by unfold IsSDS; decide +kernel

end SignedDifferenceSets.Tests

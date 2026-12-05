import ForcedLabelRows0
import ForcedLabelRows1
import G1R175_154_3_175
import LocalMultiplierRows5
import OrbitSweepMultipleRows1
import OrbitSweepMultipleRows10
import OrbitSweepMultipleRows11
import OrbitSweepMultipleRows27
import OrbitSweepMultipleRows7
import OrbitSweepMultipleRows8
import OrbitSweepRows1
import OrbitSweepRows2
import OrbitSweepRows3
import OrbitSweepRows4
import OrbitSweepRows5
import OrbitSweepRows6
import OriginRows3_0
import OriginRows3_1
import OriginRows3_2
import OriginRows3_3
import OriginRows5_0
import OriginRows5_1
import OriginRows5_10
import OriginRows5_11
import OriginRows5_12
import OriginRows5_13
import OriginRows5_16
import OriginRows5_17
import OriginRows5_2
import OriginRows5_3
import OriginRows5_4
import OriginRows5_5
import OriginRows5_6
import OriginRows5_7
import OriginRows5_8
import OriginRows5_9
import RouteRows
import TheoremY
import TowerRows1
import TowerRows10
import TowerRows12
import TowerRows15
import TowerRows2
import TowerRows21
import TowerRows3
import TowerRows5
import TowerRows6
import TowerRows7
import TowerRows8
import Mathlib.Basic.Sign.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! R131: 70 of the 70 cases of the census that rest on A. J. Johnson's Lean package (v1.1), restated in our terms.
`IsSDS` and `HasSDS` are copied verbatim from `lean/SignedDifferenceSets/Statement.lean` (approved
2026-11-05); each theorem `¬ HasSDS G k λ` is proved from his declaration through `bridge`. -/

set_option autoImplicit false

namespace SignedDifferenceSets

/-- `D` marks each element of `G` with a sign, `0` meaning unmarked. It is a signed
difference set with parameters (|G|, k, λ) when it marks exactly `k` elements and for
every `g ≠ 0` the signed count `∑ₓ D(x) · D(x + g)` equals `λ`. -/
def IsSDS {G : Type*} [AddCommGroup G] [Fintype G] (k : ℕ) (lam : ℤ) (D : G → SignType) :
    Prop :=
  (Finset.univ.filter fun x => D x ≠ 0).card = k ∧
    ∀ g : G, g ≠ 0 → ∑ x, ((D x : ℤ) * (D (x + g) : ℤ)) = lam

/-- The group `G` has a signed difference set with parameters (|G|, k, λ). -/
def HasSDS (G : Type*) [AddCommGroup G] [Fintype G] (k : ℕ) (lam : ℤ) : Prop :=
  ∃ D : G → SignType, IsSDS k lam D

/-- Johnson's nonexistence statement for `G`, `k`, `λ` implies ours. -/
theorem bridge {G : Type*} [AddCommGroup G] [Fintype G] {k : ℕ} {lam : ℤ}
    (h : ∀ d : G → ℤ, ¬ RoundSix.PQ.SignedSet (k : ℤ) lam d) : ¬ HasSDS G k lam := by
  rintro ⟨D, hk, hl⟩
  refine h (fun x => (D x : ℤ)) ⟨fun x => ?_, ?_, fun t ht => ?_⟩
  · rcases D x with _ | _ | _ <;> simp
  · have sq : ∀ x, ((D x : ℤ)) ^ 2 = if D x ≠ 0 then 1 else 0 := by
      intro x; rcases D x with _ | _ | _ <;> simp
    simp only [sq, Finset.sum_boole, hk]
  · rw [← hl t ht]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _

namespace R131

/-- N912 SDS(71,50,5,[71]): Screens.OrbitSearch.ForcedRows.row_71_50_5_g71 (formal-orbit-search/ForcedLabelRows0.lean). -/
theorem n912 : ¬ HasSDS (ZMod 71) 50 (5) :=
  bridge (G := ZMod 71) (k := 50) (lam := 5) @Screens.OrbitSearch.ForcedRows.row_71_50_5_g71
#print axioms n912

/-- N915 SDS(71,51,21,[71]): Screens.OrbitSearch.ForcedRows.row_71_51_21_g71 (formal-orbit-search/ForcedLabelRows0.lean). -/
theorem n915 : ¬ HasSDS (ZMod 71) 51 (21) :=
  bridge (G := ZMod 71) (k := 51) (lam := 21) @Screens.OrbitSearch.ForcedRows.row_71_51_21_g71
#print axioms n915

/-- N2999 SDS(120,53,4,[120]): Screens.Tower.Rows.row_120_53_4_g120 (formal-lean-multiplier/TowerRows1.lean). -/
theorem n2999 : ¬ HasSDS (ZMod 120) 53 (4) :=
  bridge (G := ZMod 120) (k := 53) (lam := 4) @Screens.Tower.Rows.row_120_53_4_g120
#print axioms n2999

/-- N3246 SDS(125,32,7,[5,25]): RoundSix.RouteRows.row_125 (formal-round6/RouteRows.lean). -/
theorem n3246 : ¬ HasSDS (ZMod 5 × ZMod 25) 32 (7) :=
  bridge (G := ZMod 5 × ZMod 25) (k := 32) (lam := 7) @RoundSix.RouteRows.row_125
#print axioms n3246

/-- N3254 SDS(125,40,9,[5,5,5]): Hardening.CenteredOrigin.Rows.row_125_40_9_g5_5_5 (formal-lean-theorems/OriginRows5_0.lean). -/
theorem n3254 : ¬ HasSDS (ZMod 5 × ZMod 5 × ZMod 5) 40 (9) :=
  bridge (G := ZMod 5 × ZMod 5 × ZMod 5) (k := 40) (lam := 9) @Hardening.CenteredOrigin.Rows.row_125_40_9_g5_5_5
#print axioms n3254

/-- N3269 SDS(125,64,23,[5,5,5]): Hardening.CenteredOrigin.Rows.row_125_64_23_g5_5_5 (formal-lean-theorems/OriginRows5_1.lean). -/
theorem n3269 : ¬ HasSDS (ZMod 5 × ZMod 5 × ZMod 5) 64 (23) :=
  bridge (G := ZMod 5 × ZMod 5 × ZMod 5) (k := 64) (lam := 23) @Hardening.CenteredOrigin.Rows.row_125_64_23_g5_5_5
#print axioms n3269

/-- N3278 SDS(125,72,1,[5,5,5]): Hardening.CenteredOrigin.Rows.row_125_72_1_g5_5_5 (formal-lean-theorems/OriginRows5_2.lean). -/
theorem n3278 : ¬ HasSDS (ZMod 5 × ZMod 5 × ZMod 5) 72 (1) :=
  bridge (G := ZMod 5 × ZMod 5 × ZMod 5) (k := 72) (lam := 1) @Hardening.CenteredOrigin.Rows.row_125_72_1_g5_5_5
#print axioms n3278

/-- N3287 SDS(125,76,15,[5,5,5]): Hardening.CenteredOrigin.Rows.row_125_76_15_g5_5_5 (formal-lean-theorems/OriginRows5_3.lean). -/
theorem n3287 : ¬ HasSDS (ZMod 5 × ZMod 5 × ZMod 5) 76 (15) :=
  bridge (G := ZMod 5 × ZMod 5 × ZMod 5) (k := 76) (lam := 15) @Hardening.CenteredOrigin.Rows.row_125_76_15_g5_5_5
#print axioms n3287

/-- N3299 SDS(125,81,40,[5,5,5]): Hardening.CenteredOrigin.Rows.row_125_81_40_g5_5_5 (formal-lean-theorems/OriginRows5_4.lean). -/
theorem n3299 : ¬ HasSDS (ZMod 5 × ZMod 5 × ZMod 5) 81 (40) :=
  bridge (G := ZMod 5 × ZMod 5 × ZMod 5) (k := 81) (lam := 40) @Hardening.CenteredOrigin.Rows.row_125_81_40_g5_5_5
#print axioms n3299

/-- N3311 SDS(125,97,66,[5,5,5]): Hardening.CenteredOrigin.Rows.row_125_97_66_g5_5_5 (formal-lean-theorems/OriginRows5_5.lean). -/
theorem n3311 : ¬ HasSDS (ZMod 5 × ZMod 5 × ZMod 5) 97 (66) :=
  bridge (G := ZMod 5 × ZMod 5 × ZMod 5) (k := 97) (lam := 66) @Hardening.CenteredOrigin.Rows.row_125_97_66_g5_5_5
#print axioms n3311

/-- N6468 SDS(165,125,1,[165]): Screens.OrbitSearch.SweepMultipleRows.row_165_125_1_g165 (formal-orbit-sweep-multiple/OrbitSweepMultipleRows1.lean). -/
theorem n6468 : ¬ HasSDS (ZMod 165) 125 (1) :=
  bridge (G := ZMod 165) (k := 125) (lam := 1) @Screens.OrbitSearch.SweepMultipleRows.row_165_125_1_g165
#print axioms n6468

/-- N6471 SDS(165,128,4,[165]): Screens.OrbitSearch.SweepMultipleRows.row_165_128_4_g165 (formal-orbit-sweep-multiple/OrbitSweepMultipleRows1.lean). -/
theorem n6471 : ¬ HasSDS (ZMod 165) 128 (4) :=
  bridge (G := ZMod 165) (k := 128) (lam := 4) @Screens.OrbitSearch.SweepMultipleRows.row_165_128_4_g165
#print axioms n6471

/-- N6474 SDS(165,132,8,[165]): Screens.OrbitSearch.SweepMultipleRows.row_165_132_8_g165 (formal-orbit-sweep-multiple/OrbitSweepMultipleRows1.lean). -/
theorem n6474 : ¬ HasSDS (ZMod 165) 132 (8) :=
  bridge (G := ZMod 165) (k := 132) (lam := 8) @Screens.OrbitSearch.SweepMultipleRows.row_165_132_8_g165
#print axioms n6474

/-- N7307 SDS(175,154,3,[175]): RoundTen.G1.Rows.row_175_154_3_175 (formal-g1-prime-n/G1R175_154_3_175.lean). -/
theorem n7307 : ¬ HasSDS (ZMod 175) 154 (3) :=
  bridge (G := ZMod 175) (k := 154) (lam := 3) @RoundTen.G1.Rows.row_175_154_3_175
#print axioms n7307

/-- N7694 SDS(180,61,12,[3,60]): Screens.Tower.Rows.row_180_61_12_g3_60 (formal-lean-multiplier/TowerRows2.lean). -/
theorem n7694 : ¬ HasSDS (ZMod 3 × ZMod 60) 61 (12) :=
  bridge (G := ZMod 3 × ZMod 60) (k := 61) (lam := 12) @Screens.Tower.Rows.row_180_61_12_g3_60
#print axioms n7694

/-- N7710 SDS(180,87,38,[3,60]): Screens.Tower.Rows.row_180_87_38_g3_60 (formal-lean-multiplier/TowerRows2.lean). -/
theorem n7710 : ¬ HasSDS (ZMod 3 × ZMod 60) 87 (38) :=
  bridge (G := ZMod 3 × ZMod 60) (k := 87) (lam := 38) @Screens.Tower.Rows.row_180_87_38_g3_60
#print axioms n7710

/-- N10823 SDS(210,169,48,[210]): Screens.Tower.Rows.row_210_169_48_g210 (formal-lean-multiplier/TowerRows3.lean). -/
theorem n10823 : ¬ HasSDS (ZMod 210) 169 (48) :=
  bridge (G := ZMod 210) (k := 169) (lam := 48) @Screens.Tower.Rows.row_210_169_48_g210
#print axioms n10823

/-- N13057 SDS(229,153,24,[229]): Screens.OrbitSearch.ForcedRows.row_229_153_24_g229 (formal-orbit-search/ForcedLabelRows1.lean). -/
theorem n13057 : ¬ HasSDS (ZMod 229) 153 (24) :=
  bridge (G := ZMod 229) (k := 153) (lam := 24) @Screens.OrbitSearch.ForcedRows.row_229_153_24_g229
#print axioms n13057

/-- N14106 SDS(240,135,14,[240]): Screens.Tower.Rows.row_240_135_14_g240 (formal-lean-multiplier/TowerRows5.lean). -/
theorem n14106 : ¬ HasSDS (ZMod 240) 135 (14) :=
  bridge (G := ZMod 240) (k := 135) (lam := 14) @Screens.Tower.Rows.row_240_135_14_g240
#print axioms n14106

/-- N14618 SDS(243,125,58,[3,3,3,3,3]): Hardening.CenteredOrigin.Rows.row_243_125_58_g3_3_3_3_3 (formal-lean-theorems/OriginRows3_0.lean). -/
theorem n14618 : ¬ HasSDS (ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) 125 (58) :=
  bridge (G := ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) (k := 125) (lam := 58) @Hardening.CenteredOrigin.Rows.row_243_125_58_g3_3_3_3_3
#print axioms n14618

/-- N14639 SDS(243,130,57,[3,3,3,3,3]): Hardening.CenteredOrigin.Rows.row_243_130_57_g3_3_3_3_3 (formal-lean-theorems/OriginRows3_0.lean). -/
theorem n14639 : ¬ HasSDS (ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) 130 (57) :=
  bridge (G := ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) (k := 130) (lam := 57) @Hardening.CenteredOrigin.Rows.row_243_130_57_g3_3_3_3_3
#print axioms n14639

/-- N14646 SDS(243,130,63,[3,3,3,3,3]): Hardening.CenteredOrigin.Rows.row_243_130_63_g3_3_3_3_3 (formal-lean-theorems/OriginRows3_0.lean). -/
theorem n14646 : ¬ HasSDS (ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) 130 (63) :=
  bridge (G := ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) (k := 130) (lam := 63) @Hardening.CenteredOrigin.Rows.row_243_130_63_g3_3_3_3_3
#print axioms n14646

/-- N14681 SDS(243,137,64,[3,3,3,3,3]): Hardening.CenteredOrigin.Rows.row_243_137_64_g3_3_3_3_3 (formal-lean-theorems/OriginRows3_0.lean). -/
theorem n14681 : ¬ HasSDS (ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) 137 (64) :=
  bridge (G := ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) (k := 137) (lam := 64) @Hardening.CenteredOrigin.Rows.row_243_137_64_g3_3_3_3_3
#print axioms n14681

/-- N14682 SDS(243,137,64,[3,3,3,9]): Hardening.CenteredOrigin.Rows.row_243_137_64_g3_3_3_9 (formal-lean-theorems/OriginRows3_0.lean). -/
theorem n14682 : ¬ HasSDS (ZMod 3 × ZMod 3 × ZMod 3 × ZMod 9) 137 (64) :=
  bridge (G := ZMod 3 × ZMod 3 × ZMod 3 × ZMod 9) (k := 137) (lam := 64) @Hardening.CenteredOrigin.Rows.row_243_137_64_g3_3_3_9
#print axioms n14682

/-- N14737 SDS(243,157,54,[3,3,3,3,3]): Hardening.CenteredOrigin.Rows.row_243_157_54_g3_3_3_3_3 (formal-lean-theorems/OriginRows3_1.lean). -/
theorem n14737 : ¬ HasSDS (ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) 157 (54) :=
  bridge (G := ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) (k := 157) (lam := 54) @Hardening.CenteredOrigin.Rows.row_243_157_54_g3_3_3_3_3
#print axioms n14737

/-- N14940 SDS(243,202,51,[3,3,3,3,3]): Hardening.CenteredOrigin.Rows.row_243_202_51_g3_3_3_3_3 (formal-lean-theorems/OriginRows3_1.lean). -/
theorem n14940 : ¬ HasSDS (ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) 202 (51) :=
  bridge (G := ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) (k := 202) (lam := 51) @Hardening.CenteredOrigin.Rows.row_243_202_51_g3_3_3_3_3
#print axioms n14940

/-- N19940 SDS(273,256,177,[273]): Screens.OrbitSearch.SweepMultipleRows.row_273_256_177_g273 (formal-orbit-sweep-multiple/OrbitSweepMultipleRows7.lean). -/
theorem n19940 : ¬ HasSDS (ZMod 273) 256 (177) :=
  bridge (G := ZMod 273) (k := 256) (lam := 177) @Screens.OrbitSearch.SweepMultipleRows.row_273_256_177_g273
#print axioms n19940

/-- N20096 SDS(275,155,31,[275]): Screens.OrbitSearch.SweepRows.row_275_155_31_g275 (formal-orbit-sweep/OrbitSweepRows1.lean). -/
theorem n20096 : ¬ HasSDS (ZMod 275) 155 (31) :=
  bridge (G := ZMod 275) (k := 155) (lam := 31) @Screens.OrbitSearch.SweepRows.row_275_155_31_g275
#print axioms n20096

/-- N20758 SDS(279,245,178,[3,93]): Screens.OrbitSearch.SweepRows.row_279_245_178_g3_93 (formal-orbit-sweep/OrbitSweepRows2.lean). -/
theorem n20758 : ¬ HasSDS (ZMod 3 × ZMod 93) 245 (178) :=
  bridge (G := ZMod 3 × ZMod 93) (k := 245) (lam := 178) @Screens.OrbitSearch.SweepRows.row_279_245_178_g3_93
#print axioms n20758

/-- N20759 SDS(279,245,178,[279]): Screens.OrbitSearch.SweepRows.row_279_245_178_g279 (formal-orbit-sweep/OrbitSweepRows2.lean). -/
theorem n20759 : ¬ HasSDS (ZMod 279) 245 (178) :=
  bridge (G := ZMod 279) (k := 245) (lam := 178) @Screens.OrbitSearch.SweepRows.row_279_245_178_g279
#print axioms n20759

/-- N20934 SDS(280,225,104,[280]): Screens.Tower.Rows.row_280_225_104_g280 (formal-lean-multiplier/TowerRows6.lean). -/
theorem n20934 : ¬ HasSDS (ZMod 280) 225 (104) :=
  bridge (G := ZMod 280) (k := 225) (lam := 104) @Screens.Tower.Rows.row_280_225_104_g280
#print axioms n20934

/-- N20949 SDS(280,235,114,[280]): Screens.Tower.Rows.row_280_235_114_g280 (formal-lean-multiplier/TowerRows7.lean). -/
theorem n20949 : ¬ HasSDS (ZMod 280) 235 (114) :=
  bridge (G := ZMod 280) (k := 235) (lam := 114) @Screens.Tower.Rows.row_280_235_114_g280
#print axioms n20949

/-- N23218 SDS(294,237,116,[7,42]): Screens.Tower.Rows.row_294_237_116_g7_42 (formal-lean-multiplier/TowerRows8.lean). -/
theorem n23218 : ¬ HasSDS (ZMod 7 × ZMod 42) 237 (116) :=
  bridge (G := ZMod 7 × ZMod 42) (k := 237) (lam := 116) @Screens.Tower.Rows.row_294_237_116_g7_42
#print axioms n23218

/-- N23804 SDS(297,232,129,[3,3,33]): Screens.OrbitSearch.SweepMultipleRows.row_297_232_129_g3_3_33 (formal-orbit-sweep-multiple/OrbitSweepMultipleRows8.lean). -/
theorem n23804 : ¬ HasSDS (ZMod 3 × ZMod 3 × ZMod 33) 232 (129) :=
  bridge (G := ZMod 3 × ZMod 3 × ZMod 33) (k := 232) (lam := 129) @Screens.OrbitSearch.SweepMultipleRows.row_297_232_129_g3_3_33
#print axioms n23804

/-- N26314 SDS(315,138,17,[315]): Screens.Tower.Rows.row_315_138_17_g315 (formal-lean-multiplier/TowerRows10.lean). -/
theorem n26314 : ¬ HasSDS (ZMod 315) 138 (17) :=
  bridge (G := ZMod 315) (k := 138) (lam := 17) @Screens.Tower.Rows.row_315_138_17_g315
#print axioms n26314

/-- N30838 SDS(337,105,1,[337]): Screens.OrbitSearch.SweepMultipleRows.row_337_105_1_g337 (formal-orbit-sweep-multiple/OrbitSweepMultipleRows10.lean). -/
theorem n30838 : ¬ HasSDS (ZMod 337) 105 (1) :=
  bridge (G := ZMod 337) (k := 105) (lam := 1) @Screens.OrbitSearch.SweepMultipleRows.row_337_105_1_g337
#print axioms n30838

/-- N31537 SDS(341,305,238,[341]): Screens.OrbitSearch.SweepRows.row_341_305_238_g341 (formal-orbit-sweep/OrbitSweepRows3.lean). -/
theorem n31537 : ¬ HasSDS (ZMod 341) 305 (238) :=
  bridge (G := ZMod 341) (k := 305) (lam := 238) @Screens.OrbitSearch.SweepRows.row_341_305_238_g341
#print axioms n31537

/-- N31728 SDS(343,58,9,[7,49]): RoundSix.RouteRows.row_343 (formal-round6/RouteRows.lean). -/
theorem n31728 : ¬ HasSDS (ZMod 7 × ZMod 49) 58 (9) :=
  bridge (G := ZMod 7 × ZMod 49) (k := 58) (lam := 9) @RoundSix.RouteRows.row_343
#print axioms n31728

/-- N32141 SDS(343,313,264,[7,7,7]): RoundSeven.Y.row_343_313_264 (formal-round7/TheoremY.lean). -/
theorem n32141 : ¬ HasSDS (ZMod 7 × ZMod 7 × ZMod 7) 313 (264) :=
  bridge (G := ZMod 7 × ZMod 7 × ZMod 7) (k := 313) (lam := 264) @RoundSeven.Y.row_343_313_264
#print axioms n32141

/-- N33283 SDS(351,50,1,[3,117]): Screens.OrbitSearch.SweepMultipleRows.row_351_50_1_g3_117 (formal-orbit-sweep-multiple/OrbitSweepMultipleRows11.lean). -/
theorem n33283 : ¬ HasSDS (ZMod 3 × ZMod 117) 50 (1) :=
  bridge (G := ZMod 3 × ZMod 117) (k := 50) (lam := 1) @Screens.OrbitSearch.SweepMultipleRows.row_351_50_1_g3_117
#print axioms n33283

/-- N35519 SDS(360,303,14,[360]): Screens.Tower.Rows.row_360_303_14_g360 (formal-lean-multiplier/TowerRows12.lean). -/
theorem n35519 : ¬ HasSDS (ZMod 360) 303 (14) :=
  bridge (G := ZMod 360) (k := 303) (lam := 14) @Screens.Tower.Rows.row_360_303_14_g360
#print axioms n35519

/-- N38258 SDS(375,66,5,[5,5,15]): Hardening.CenteredOrigin.Rows.row_375_66_5_g5_5_15 (formal-lean-theorems/OriginRows5_6.lean). -/
theorem n38258 : ¬ HasSDS (ZMod 5 × ZMod 5 × ZMod 15) 66 (5) :=
  bridge (G := ZMod 5 × ZMod 5 × ZMod 15) (k := 66) (lam := 5) @Hardening.CenteredOrigin.Rows.row_375_66_5_g5_5_15
#print axioms n38258

/-- N38330 SDS(375,157,6,[5,5,15]): Hardening.CenteredOrigin.Rows.row_375_157_6_g5_5_15 (formal-lean-theorems/OriginRows5_7.lean). -/
theorem n38330 : ¬ HasSDS (ZMod 5 × ZMod 5 × ZMod 15) 157 (6) :=
  bridge (G := ZMod 5 × ZMod 5 × ZMod 15) (k := 157) (lam := 6) @Hardening.CenteredOrigin.Rows.row_375_157_6_g5_5_15
#print axioms n38330

/-- N38336 SDS(375,166,15,[5,5,15]): Hardening.CenteredOrigin.Rows.row_375_166_15_g5_5_15 (formal-lean-theorems/OriginRows5_8.lean). -/
theorem n38336 : ¬ HasSDS (ZMod 5 × ZMod 5 × ZMod 15) 166 (15) :=
  bridge (G := ZMod 5 × ZMod 5 × ZMod 15) (k := 166) (lam := 15) @Hardening.CenteredOrigin.Rows.row_375_166_15_g5_5_15
#print axioms n38336

/-- N38366 SDS(375,185,4,[5,5,15]): Hardening.CenteredOrigin.Rows.row_375_185_4_g5_5_15 (formal-lean-theorems/OriginRows5_9.lean). -/
theorem n38366 : ¬ HasSDS (ZMod 5 × ZMod 5 × ZMod 15) 185 (4) :=
  bridge (G := ZMod 5 × ZMod 5 × ZMod 15) (k := 185) (lam := 4) @Hardening.CenteredOrigin.Rows.row_375_185_4_g5_5_15
#print axioms n38366

/-- N38438 SDS(375,223,99,[5,5,15]): Hardening.CenteredOrigin.Rows.row_375_223_99_g5_5_15 (formal-lean-theorems/OriginRows5_10.lean). -/
theorem n38438 : ¬ HasSDS (ZMod 5 × ZMod 5 × ZMod 15) 223 (99) :=
  bridge (G := ZMod 5 × ZMod 5 × ZMod 15) (k := 223) (lam := 99) @Hardening.CenteredOrigin.Rows.row_375_223_99_g5_5_15
#print axioms n38438

/-- N38477 SDS(375,246,5,[5,5,15]): Hardening.CenteredOrigin.Rows.row_375_246_5_g5_5_15 (formal-lean-theorems/OriginRows5_11.lean). -/
theorem n38477 : ¬ HasSDS (ZMod 5 × ZMod 5 × ZMod 15) 246 (5) :=
  bridge (G := ZMod 5 × ZMod 5 × ZMod 15) (k := 246) (lam := 5) @Hardening.CenteredOrigin.Rows.row_375_246_5_g5_5_15
#print axioms n38477

/-- N38483 SDS(375,247,3,[5,5,15]): Hardening.CenteredOrigin.Rows.row_375_247_3_g5_5_15 (formal-lean-theorems/OriginRows5_12.lean). -/
theorem n38483 : ¬ HasSDS (ZMod 5 × ZMod 5 × ZMod 15) 247 (3) :=
  bridge (G := ZMod 5 × ZMod 5 × ZMod 15) (k := 247) (lam := 3) @Hardening.CenteredOrigin.Rows.row_375_247_3_g5_5_15
#print axioms n38483

/-- N38510 SDS(375,254,73,[5,5,15]): Hardening.CenteredOrigin.Rows.row_375_254_73_g5_5_15 (formal-lean-theorems/OriginRows5_13.lean). -/
theorem n38510 : ¬ HasSDS (ZMod 5 × ZMod 5 × ZMod 15) 254 (73) :=
  bridge (G := ZMod 5 × ZMod 5 × ZMod 15) (k := 254) (lam := 73) @Hardening.CenteredOrigin.Rows.row_375_254_73_g5_5_15
#print axioms n38510

/-- N38606 SDS(375,297,116,[5,5,15]): Hardening.CenteredOrigin.Rows.row_375_297_116_g5_5_15 (formal-lean-theorems/OriginRows5_16.lean). -/
theorem n38606 : ¬ HasSDS (ZMod 5 × ZMod 5 × ZMod 15) 297 (116) :=
  bridge (G := ZMod 5 × ZMod 5 × ZMod 15) (k := 297) (lam := 116) @Hardening.CenteredOrigin.Rows.row_375_297_116_g5_5_15
#print axioms n38606

/-- N38696 SDS(375,342,71,[5,5,15]): Hardening.CenteredOrigin.Rows.row_375_342_71_g5_5_15 (formal-lean-theorems/OriginRows5_17.lean). -/
theorem n38696 : ¬ HasSDS (ZMod 5 × ZMod 5 × ZMod 15) 342 (71) :=
  bridge (G := ZMod 5 × ZMod 5 × ZMod 15) (k := 342) (lam := 71) @Hardening.CenteredOrigin.Rows.row_375_342_71_g5_5_15
#print axioms n38696

/-- N39735 SDS(380,305,80,[380]): Screens.OrbitSearch.SweepRows.row_380_305_80_g380 (formal-orbit-sweep/OrbitSweepRows4.lean). -/
theorem n39735 : ¬ HasSDS (ZMod 380) 305 (80) :=
  bridge (G := ZMod 380) (k := 305) (lam := 80) @Screens.OrbitSearch.SweepRows.row_380_305_80_g380
#print axioms n39735

/-- N39765 SDS(380,335,110,[380]): Screens.OrbitSearch.SweepRows.row_380_335_110_g380 (formal-orbit-sweep/OrbitSweepRows4.lean). -/
theorem n39765 : ¬ HasSDS (ZMod 380) 335 (110) :=
  bridge (G := ZMod 380) (k := 335) (lam := 110) @Screens.OrbitSearch.SweepRows.row_380_335_110_g380
#print axioms n39765

/-- N42880 SDS(392,325,204,[7,56]): Screens.Tower.Rows.row_392_325_204_g7_56 (formal-lean-multiplier/TowerRows15.lean). -/
theorem n42880 : ¬ HasSDS (ZMod 7 × ZMod 56) 325 (204) :=
  bridge (G := ZMod 7 × ZMod 56) (k := 325) (lam := 204) @Screens.Tower.Rows.row_392_325_204_g7_56
#print axioms n42880

/-- N44066 SDS(399,175,3,[399]): Screens.OrbitSearch.SweepRows.row_399_175_3_g399 (formal-orbit-sweep/OrbitSweepRows4.lean). -/
theorem n44066 : ¬ HasSDS (ZMod 399) 175 (3) :=
  bridge (G := ZMod 399) (k := 175) (lam := 3) @Screens.OrbitSearch.SweepRows.row_399_175_3_g399
#print axioms n44066

/-- N44069 SDS(399,180,8,[399]): Screens.OrbitSearch.SweepRows.row_399_180_8_g399 (formal-orbit-sweep/OrbitSweepRows4.lean). -/
theorem n44069 : ¬ HasSDS (ZMod 399) 180 (8) :=
  bridge (G := ZMod 399) (k := 180) (lam := 8) @Screens.OrbitSearch.SweepRows.row_399_180_8_g399
#print axioms n44069

/-- N44105 SDS(399,244,72,[399]): Screens.OrbitSearch.SweepRows.row_399_244_72_g399 (formal-orbit-sweep/OrbitSweepRows4.lean). -/
theorem n44105 : ¬ HasSDS (ZMod 399) 244 (72) :=
  bridge (G := ZMod 399) (k := 244) (lam := 72) @Screens.OrbitSearch.SweepRows.row_399_244_72_g399
#print axioms n44105

/-- N44120 SDS(399,263,91,[399]): Screens.OrbitSearch.SweepRows.row_399_263_91_g399 (formal-orbit-sweep/OrbitSweepRows4.lean). -/
theorem n44120 : ¬ HasSDS (ZMod 399) 263 (91) :=
  bridge (G := ZMod 399) (k := 263) (lam := 91) @Screens.OrbitSearch.SweepRows.row_399_263_91_g399
#print axioms n44120

/-- N44130 SDS(399,280,108,[399]): Screens.OrbitSearch.SweepRows.row_399_280_108_g399 (formal-orbit-sweep/OrbitSweepRows4.lean). -/
theorem n44130 : ¬ HasSDS (ZMod 399) 280 (108) :=
  bridge (G := ZMod 399) (k := 280) (lam := 108) @Screens.OrbitSearch.SweepRows.row_399_280_108_g399
#print axioms n44130

/-- N44145 SDS(399,303,131,[399]): Screens.OrbitSearch.SweepRows.row_399_303_131_g399 (formal-orbit-sweep/OrbitSweepRows4.lean). -/
theorem n44145 : ¬ HasSDS (ZMod 399) 303 (131) :=
  bridge (G := ZMod 399) (k := 303) (lam := 131) @Screens.OrbitSearch.SweepRows.row_399_303_131_g399
#print axioms n44145

/-- N45445 SDS(403,328,4,[403]): Screens.LocalMultiplier.Rows.row_403_328_4_g403 (formal-local-multiplier/LocalMultiplierRows5.lean). -/
theorem n45445 : ¬ HasSDS (ZMod 403) 328 (4) :=
  bridge (G := ZMod 403) (k := 328) (lam := 4) @Screens.LocalMultiplier.Rows.row_403_328_4_g403
#print axioms n45445

/-- N45811 SDS(405,153,2,[3,3,3,15]): Hardening.CenteredOrigin.Rows.row_405_153_2_g3_3_3_15 (formal-lean-theorems/OriginRows3_2.lean). -/
theorem n45811 : ¬ HasSDS (ZMod 3 × ZMod 3 × ZMod 3 × ZMod 15) 153 (2) :=
  bridge (G := ZMod 3 × ZMod 3 × ZMod 3 × ZMod 15) (k := 153) (lam := 2) @Hardening.CenteredOrigin.Rows.row_405_153_2_g3_3_3_15
#print axioms n45811

/-- N45901 SDS(405,193,42,[3,3,3,15]): Hardening.CenteredOrigin.Rows.row_405_193_42_g3_3_3_15 (formal-lean-theorems/OriginRows3_2.lean). -/
theorem n45901 : ¬ HasSDS (ZMod 3 × ZMod 3 × ZMod 3 × ZMod 15) 193 (42) :=
  bridge (G := ZMod 3 × ZMod 3 × ZMod 3 × ZMod 15) (k := 193) (lam := 42) @Hardening.CenteredOrigin.Rows.row_405_193_42_g3_3_3_15
#print axioms n45901

/-- N46316 SDS(405,336,185,[3,3,3,15]): Hardening.CenteredOrigin.Rows.row_405_336_185_g3_3_3_15 (formal-lean-theorems/OriginRows3_3.lean). -/
theorem n46316 : ¬ HasSDS (ZMod 3 × ZMod 3 × ZMod 3 × ZMod 15) 336 (185) :=
  bridge (G := ZMod 3 × ZMod 3 × ZMod 3 × ZMod 15) (k := 336) (lam := 185) @Hardening.CenteredOrigin.Rows.row_405_336_185_g3_3_3_15
#print axioms n46316

/-- N47953 SDS(414,198,2,[3,138]): Screens.OrbitSearch.SweepRows.row_414_198_2_g3_138 (formal-orbit-sweep/OrbitSweepRows5.lean). -/
theorem n47953 : ¬ HasSDS (ZMod 3 × ZMod 138) 198 (2) :=
  bridge (G := ZMod 3 × ZMod 138) (k := 198) (lam := 2) @Screens.OrbitSearch.SweepRows.row_414_198_2_g3_138
#print axioms n47953

/-- N51446 SDS(429,357,249,[429]): Screens.OrbitSearch.SweepRows.row_429_357_249_g429 (formal-orbit-sweep/OrbitSweepRows5.lean). -/
theorem n51446 : ¬ HasSDS (ZMod 429) 357 (249) :=
  bridge (G := ZMod 429) (k := 357) (lam := 249) @Screens.OrbitSearch.SweepRows.row_429_357_249_g429
#print axioms n51446

/-- N58771 SDS(456,261,36,[456]): Screens.OrbitSearch.SweepRows.row_456_261_36_g456 (formal-orbit-sweep/OrbitSweepRows6.lean). -/
theorem n58771 : ¬ HasSDS (ZMod 456) 261 (36) :=
  bridge (G := ZMod 456) (k := 261) (lam := 36) @Screens.OrbitSearch.SweepRows.row_456_261_36_g456
#print axioms n58771

/-- N60368 SDS(462,297,72,[462]): Screens.OrbitSearch.SweepRows.row_462_297_72_g462 (formal-orbit-sweep/OrbitSweepRows6.lean). -/
theorem n60368 : ¬ HasSDS (ZMod 462) 297 (72) :=
  bridge (G := ZMod 462) (k := 297) (lam := 72) @Screens.OrbitSearch.SweepRows.row_462_297_72_g462
#print axioms n60368

/-- N64824 SDS(480,293,4,[480]): Screens.Tower.Rows.row_480_293_4_g480 (formal-lean-multiplier/TowerRows21.lean). -/
theorem n64824 : ¬ HasSDS (ZMod 480) 293 (4) :=
  bridge (G := ZMod 480) (k := 293) (lam := 4) @Screens.Tower.Rows.row_480_293_4_g480
#print axioms n64824

/-- N69157 SDS(495,308,184,[3,165]): Screens.OrbitSearch.SweepMultipleRows.row_495_308_184_g3_165 (formal-orbit-sweep-multiple/OrbitSweepMultipleRows27.lean). -/
theorem n69157 : ¬ HasSDS (ZMod 3 × ZMod 165) 308 (184) :=
  bridge (G := ZMod 3 × ZMod 165) (k := 308) (lam := 184) @Screens.OrbitSearch.SweepMultipleRows.row_495_308_184_g3_165
#print axioms n69157

end R131

end SignedDifferenceSets

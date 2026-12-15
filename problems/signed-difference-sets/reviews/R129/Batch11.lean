import SignedDifferenceSets.Statement
import SignedDifferenceSets.Answer.N28227
import SignedDifferenceSets.JoinCosetRows.Part36
import SignedDifferenceSets.JoinCosetRows.Part37
import SignedDifferenceSets.KleinJoinRows.Part05
import SignedDifferenceSets.KleinJoinRows.Part16
import SignedDifferenceSets.MaEPatternRows.Part01

open SignedDifferenceSets

-- N28227 SDS(324,137,56,[3,3,6,6])
example : HasSDS (ZMod 3 × ZMod 3 × ZMod 6 × ZMod 6) 137 (56 : ℤ) := SignedDifferenceSets.Answer.N28227.hasSDS
#print axioms SignedDifferenceSets.Answer.N28227.hasSDS

-- N16674 SDS(255,135,35,[255])
example : ¬ HasSDS (ZMod 255) 135 (35 : ℤ) := SignedDifferenceSets.MaEPatternRows.N16674.not_hasSDS
#print axioms SignedDifferenceSets.MaEPatternRows.N16674.not_hasSDS

-- N16721 SDS(255,200,100,[255])
example : ¬ HasSDS (ZMod 255) 200 (100 : ℤ) := SignedDifferenceSets.MaEPatternRows.N16721.not_hasSDS
#print axioms SignedDifferenceSets.MaEPatternRows.N16721.not_hasSDS

-- N41357 SDS(385,217,21,[385])
example : ¬ HasSDS (ZMod 385) 217 (21 : ℤ) := SignedDifferenceSets.MaEPatternRows.N41357.not_hasSDS
#print axioms SignedDifferenceSets.MaEPatternRows.N41357.not_hasSDS

-- N61286 SDS(465,384,60,[465])
example : ¬ HasSDS (ZMod 465) 384 (60 : ℤ) := SignedDifferenceSets.MaEPatternRows.N61286.not_hasSDS
#print axioms SignedDifferenceSets.MaEPatternRows.N61286.not_hasSDS

-- N51446 SDS(429,357,249,[429])
example : ¬ HasSDS (ZMod 429) 357 (249 : ℤ) := SignedDifferenceSets.JoinCosetRows.n51446_not_hasSDS _
#print axioms SignedDifferenceSets.JoinCosetRows.n51446_not_hasSDS

-- N60368 SDS(462,297,72,[462])
example : ¬ HasSDS (ZMod 462) 297 (72 : ℤ) := SignedDifferenceSets.JoinCosetRows.n60368_not_hasSDS _
#print axioms SignedDifferenceSets.JoinCosetRows.n60368_not_hasSDS

-- N23549 SDS(296,256,60,[2,2,74])
example : ¬ HasSDS (ZMod 2 × ZMod 2 × ZMod 74) 256 (60 : ℤ) := SignedDifferenceSets.KleinJoinRows.n23549_not_hasSDS _
#print axioms SignedDifferenceSets.KleinJoinRows.n23549_not_hasSDS

-- N23579 SDS(296,284,88,[2,2,74])
example : ¬ HasSDS (ZMod 2 × ZMod 2 × ZMod 74) 284 (88 : ℤ) := SignedDifferenceSets.KleinJoinRows.n23579_not_hasSDS _
#print axioms SignedDifferenceSets.KleinJoinRows.n23579_not_hasSDS

-- N3985 SDS(132,108,8,[2,66])
example : ¬ HasSDS (ZMod 2 × ZMod 66) 108 (8 : ℤ) := SignedDifferenceSets.KleinJoinRows.n3985_not_hasSDS _
#print axioms SignedDifferenceSets.KleinJoinRows.n3985_not_hasSDS

-- control N28227
example : HasSDS (ZMod 3 × ZMod 3 × ZMod 6 × ZMod 6) 138 (56 : ℤ) := by
  fail_if_success exact SignedDifferenceSets.Answer.N28227.hasSDS
  sorry

-- control N28227
example : HasSDS (ZMod 3 × ZMod 3 × ZMod 6 × ZMod 6) 137 (57 : ℤ) := by
  fail_if_success exact SignedDifferenceSets.Answer.N28227.hasSDS
  sorry

-- control N28227
example : HasSDS (ZMod 324) 137 (56 : ℤ) := by
  fail_if_success exact SignedDifferenceSets.Answer.N28227.hasSDS
  sorry

-- control N28227
example : ¬ HasSDS (ZMod 3 × ZMod 3 × ZMod 6 × ZMod 6) 137 (56 : ℤ) := by
  fail_if_success exact SignedDifferenceSets.Answer.N28227.hasSDS
  sorry

-- control N16674
example : ¬ HasSDS (ZMod 255) 136 (35 : ℤ) := by
  fail_if_success exact SignedDifferenceSets.MaEPatternRows.N16674.not_hasSDS
  sorry

-- control N16674
example : ¬ HasSDS (ZMod 255) 135 (36 : ℤ) := by
  fail_if_success exact SignedDifferenceSets.MaEPatternRows.N16674.not_hasSDS
  sorry

-- control N16674
example : HasSDS (ZMod 255) 135 (35 : ℤ) := by
  fail_if_success exact SignedDifferenceSets.MaEPatternRows.N16674.not_hasSDS
  sorry

-- control N16721
example : ¬ HasSDS (ZMod 255) 201 (100 : ℤ) := by
  fail_if_success exact SignedDifferenceSets.MaEPatternRows.N16721.not_hasSDS
  sorry

-- control N16721
example : ¬ HasSDS (ZMod 255) 200 (101 : ℤ) := by
  fail_if_success exact SignedDifferenceSets.MaEPatternRows.N16721.not_hasSDS
  sorry

-- control N16721
example : HasSDS (ZMod 255) 200 (100 : ℤ) := by
  fail_if_success exact SignedDifferenceSets.MaEPatternRows.N16721.not_hasSDS
  sorry

-- control N41357
example : ¬ HasSDS (ZMod 385) 218 (21 : ℤ) := by
  fail_if_success exact SignedDifferenceSets.MaEPatternRows.N41357.not_hasSDS
  sorry

-- control N41357
example : ¬ HasSDS (ZMod 385) 217 (22 : ℤ) := by
  fail_if_success exact SignedDifferenceSets.MaEPatternRows.N41357.not_hasSDS
  sorry

-- control N41357
example : HasSDS (ZMod 385) 217 (21 : ℤ) := by
  fail_if_success exact SignedDifferenceSets.MaEPatternRows.N41357.not_hasSDS
  sorry

-- control N61286
example : ¬ HasSDS (ZMod 465) 385 (60 : ℤ) := by
  fail_if_success exact SignedDifferenceSets.MaEPatternRows.N61286.not_hasSDS
  sorry

-- control N61286
example : ¬ HasSDS (ZMod 465) 384 (61 : ℤ) := by
  fail_if_success exact SignedDifferenceSets.MaEPatternRows.N61286.not_hasSDS
  sorry

-- control N61286
example : HasSDS (ZMod 465) 384 (60 : ℤ) := by
  fail_if_success exact SignedDifferenceSets.MaEPatternRows.N61286.not_hasSDS
  sorry

-- control N51446
example : ¬ HasSDS (ZMod 429) 358 (249 : ℤ) := by
  fail_if_success exact SignedDifferenceSets.JoinCosetRows.n51446_not_hasSDS _
  sorry

-- control N51446
example : ¬ HasSDS (ZMod 429) 357 (250 : ℤ) := by
  fail_if_success exact SignedDifferenceSets.JoinCosetRows.n51446_not_hasSDS _
  sorry

-- control N51446
example : HasSDS (ZMod 429) 357 (249 : ℤ) := by
  fail_if_success exact SignedDifferenceSets.JoinCosetRows.n51446_not_hasSDS _
  sorry

-- control N60368
example : ¬ HasSDS (ZMod 462) 298 (72 : ℤ) := by
  fail_if_success exact SignedDifferenceSets.JoinCosetRows.n60368_not_hasSDS _
  sorry

-- control N60368
example : ¬ HasSDS (ZMod 462) 297 (73 : ℤ) := by
  fail_if_success exact SignedDifferenceSets.JoinCosetRows.n60368_not_hasSDS _
  sorry

-- control N60368
example : HasSDS (ZMod 462) 297 (72 : ℤ) := by
  fail_if_success exact SignedDifferenceSets.JoinCosetRows.n60368_not_hasSDS _
  sorry

-- control N23549
example : ¬ HasSDS (ZMod 2 × ZMod 2 × ZMod 74) 257 (60 : ℤ) := by
  fail_if_success exact SignedDifferenceSets.KleinJoinRows.n23549_not_hasSDS _
  sorry

-- control N23549
example : ¬ HasSDS (ZMod 2 × ZMod 2 × ZMod 74) 256 (61 : ℤ) := by
  fail_if_success exact SignedDifferenceSets.KleinJoinRows.n23549_not_hasSDS _
  sorry

-- control N23549
example : ¬ HasSDS (ZMod 296) 256 (60 : ℤ) := by
  fail_if_success exact SignedDifferenceSets.KleinJoinRows.n23549_not_hasSDS _
  sorry

-- control N23549
example : HasSDS (ZMod 2 × ZMod 2 × ZMod 74) 256 (60 : ℤ) := by
  fail_if_success exact SignedDifferenceSets.KleinJoinRows.n23549_not_hasSDS _
  sorry

-- control N23579
example : ¬ HasSDS (ZMod 2 × ZMod 2 × ZMod 74) 285 (88 : ℤ) := by
  fail_if_success exact SignedDifferenceSets.KleinJoinRows.n23579_not_hasSDS _
  sorry

-- control N23579
example : ¬ HasSDS (ZMod 2 × ZMod 2 × ZMod 74) 284 (89 : ℤ) := by
  fail_if_success exact SignedDifferenceSets.KleinJoinRows.n23579_not_hasSDS _
  sorry

-- control N23579
example : ¬ HasSDS (ZMod 296) 284 (88 : ℤ) := by
  fail_if_success exact SignedDifferenceSets.KleinJoinRows.n23579_not_hasSDS _
  sorry

-- control N23579
example : HasSDS (ZMod 2 × ZMod 2 × ZMod 74) 284 (88 : ℤ) := by
  fail_if_success exact SignedDifferenceSets.KleinJoinRows.n23579_not_hasSDS _
  sorry

-- control N3985
example : ¬ HasSDS (ZMod 2 × ZMod 66) 109 (8 : ℤ) := by
  fail_if_success exact SignedDifferenceSets.KleinJoinRows.n3985_not_hasSDS _
  sorry

-- control N3985
example : ¬ HasSDS (ZMod 2 × ZMod 66) 108 (9 : ℤ) := by
  fail_if_success exact SignedDifferenceSets.KleinJoinRows.n3985_not_hasSDS _
  sorry

-- control N3985
example : ¬ HasSDS (ZMod 132) 108 (8 : ℤ) := by
  fail_if_success exact SignedDifferenceSets.KleinJoinRows.n3985_not_hasSDS _
  sorry

-- control N3985
example : HasSDS (ZMod 2 × ZMod 66) 108 (8 : ℤ) := by
  fail_if_success exact SignedDifferenceSets.KleinJoinRows.n3985_not_hasSDS _
  sorry

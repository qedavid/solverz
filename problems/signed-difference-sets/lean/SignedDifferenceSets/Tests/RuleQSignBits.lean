module

public import SignedDifferenceSets.RuleQSignBits
public import SignedDifferenceSets.Tests.RuleQ

/-!
# Tests for Rule Q's bitset options (`RuleQSignBits.lean`; C91, review R88)

`allowedB` holds exactly `allowed`'s pairs on sample class sizes. Control: the Singer (91, 10, 1)
set of `Tests.RuleQ`; both DPs on `allowedB` reach its true counts (`testBit_of_certB`,
`testBit_relax_of_certB`, and the kernel agrees), so `SignRowB` and `RelaxRowB` refuse its row.
Broken certificates (N929, N20259 with a group of cosets left out) are refused.
-/

@[expose] public section

namespace SignedDifferenceSets.Tests

open RuleQ IndexQ

example : (allowedB [1, 5, 5, 5, 5]).toFinset = (allowed [1, 5, 5, 5, 5]).toFinset := by
  decide +kernel

example : (allowedB [2, 1, 3, 1]).toFinset = (allowed [2, 1, 3, 1]).toFinset := by
  decide +kernel

/-- The control's true counts set the DP's bit. -/
example : (dpRun 10 0 16 2 34 (groupsB singerOs) 1).testBit (enc 2 34 10 0 16) = true :=
  testBit_of_certB singerR_isSDS singerR_fixed (by decide +kernel) (by decide)
    (fun i h1 h2 => by interval_cases i <;> decide +kernel)
    singerOs_cert (s := 10) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

example : (dp2Run 10 16 34 (relaxGroupsB singerOs) 1).testBit (enc2 34 10 16) = true :=
  testBit_relax_of_certB singerR_isSDS singerR_fixed (by decide +kernel) (by decide)
    (fun i h1 h2 => by interval_cases i <;> decide +kernel)
    singerOs_cert (s := 10) (B := 0) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

-- The kernel agrees, and the Singer row is refused.
example : (dpRun 10 0 16 2 34 (groupsB singerOs) 1).testBit (enc 2 34 10 0 16) = true := by
  decide +kernel

example : ¬ SignRowB [91] 10 1 [1, 3, 9, 27, 61, 81] 13 7 singerOs 10 10 0 16 2 34 := by
  decide +kernel

example : ¬ RelaxRowB [91] 10 1 [1, 3, 9, 27, 61, 81] 13 7 singerOs 10 10 0 16 34 := by
  decide +kernel

-- N929 with the last group of cosets left out of the transversal.
example : ¬ SignRowB [72] 27 2 [1, 5, 25, 49] 24 3
    [(0, [[0], [1, 2]], [(0, 1, 0, 1)]), (1, [[0, 1, 2]], [(1, 1, 0, 1), (5, 5, 0, 2)]),
      (2, [[0, 1, 2]], [(2, 1, 0, 1), (10, 5, 0, 2)]),
      (3, [[0], [1], [2]], [(3, 1, 0, 1), (15, 5, 0, 2)]),
      (4, [[0, 1, 2]], [(4, 1, 0, 1), (20, 5, 0, 2)]), (6, [[0, 1], [2]], [(6, 1, 0, 1)]),
      (7, [[0, 1, 2]], [(7, 1, 0, 1), (35, 5, 0, 2)]),
      (8, [[0, 1, 2]], [(8, 1, 0, 1), (40, 5, 0, 2)]),
      (9, [[0], [1], [2]], [(9, 1, 0, 1), (45, 5, 0, 2)]), (12, [[0, 2], [1]], [(12, 1, 0, 1)]),
      (13, [[0, 1, 2]], [(13, 1, 0, 1), (65, 5, 0, 2)]),
      (14, [[0, 1, 2]], [(14, 1, 0, 1), (70, 5, 0, 2)]), (18, [[0], [1, 2]], [(18, 1, 0, 1)])]
    13 20 7 31 16 64 := by
  decide +kernel

-- N20259 with its last group of cosets left out of the transversal.
example : ¬ RelaxRowB [5, 55] 270 19 [1, 16, 26, 31, 36] 5 11
    [(0, [[0], [1, 3, 4, 5, 9], [2, 6, 7, 8, 10]], [(0, 1, 0, 1)]), (1, [[0, 3, 5, 6, 7],
      [1, 4, 8, 9, 10], [2]], [(1, 1, 0, 1)]), (2, [[0, 1, 3, 6, 10], [2, 5, 7, 8, 9], [4]], [(2,
      1, 0, 1)]), (3, [[0, 4, 7, 9, 10], [1, 2, 3, 5, 8], [6]], [(3, 1, 0, 1)]), (4, [[0, 1, 2, 6,
      9], [3, 4, 5, 7, 10], [8]], [(4, 1, 0, 1)]), (55, [[0], [1, 3, 4, 5, 9], [2, 6, 7, 8, 10]],
      [(55, 1, 0, 1)]), (56, [[0, 3, 5, 6, 7], [1, 4, 8, 9, 10], [2]], [(56, 1, 0, 1)]), (57, [[0,
      1, 3, 6, 10], [2, 5, 7, 8, 9], [4]], [(57, 1, 0, 1)]), (58, [[0, 4, 7, 9, 10], [1, 2, 3, 5,
      8], [6]], [(58, 1, 0, 1)]), (59, [[0, 1, 2, 6, 9], [3, 4, 5, 7, 10], [8]], [(59, 1, 0, 1)]),
      (110, [[0], [1, 3, 4, 5, 9], [2, 6, 7, 8, 10]], [(110, 1, 0, 1)]), (111, [[0, 3, 5, 6, 7],
      [1, 4, 8, 9, 10], [2]], [(111, 1, 0, 1)]), (112, [[0, 1, 3, 6, 10], [2, 5, 7, 8, 9], [4]],
      [(112, 1, 0, 1)]), (113, [[0, 4, 7, 9, 10], [1, 2, 3, 5, 8], [6]], [(113, 1, 0, 1)]), (114,
      [[0, 1, 2, 6, 9], [3, 4, 5, 7, 10], [8]], [(114, 1, 0, 1)]), (165, [[0], [1, 3, 4, 5, 9],
      [2, 6, 7, 8, 10]], [(165, 1, 0, 1)]), (166, [[0, 3, 5, 6, 7], [1, 4, 8, 9, 10], [2]], [(166,
      1, 0, 1)]), (167, [[0, 1, 3, 6, 10], [2, 5, 7, 8, 9], [4]], [(167, 1, 0, 1)]), (168, [[0, 4,
      7, 9, 10], [1, 2, 3, 5, 8], [6]], [(168, 1, 0, 1)]), (169, [[0, 1, 2, 6, 9], [3, 4, 5, 7,
      10], [8]], [(169, 1, 0, 1)]), (220, [[0], [1, 3, 4, 5, 9], [2, 6, 7, 8, 10]], [(220, 1, 0,
      1)]), (221, [[0, 3, 5, 6, 7], [1, 4, 8, 9, 10], [2]], [(221, 1, 0, 1)]), (222, [[0, 1, 3, 6,
      10], [2, 5, 7, 8, 9], [4]], [(222, 1, 0, 1)]), (223, [[0, 4, 7, 9, 10], [1, 2, 3, 5, 8],
      [6]], [(223, 1, 0, 1)])]
    74 172 98 460 922 := by
  decide +kernel

end SignedDifferenceSets.Tests

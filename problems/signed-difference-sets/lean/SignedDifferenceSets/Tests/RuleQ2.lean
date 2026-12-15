module

public import SignedDifferenceSets.RuleQ2
public import SignedDifferenceSets.Tests.RuleQ

/-!
# Tests for Rule Q2 (`RuleQ2.lean`; review R88 Finding 7)

Control: the Singer (91, 10, 1) set of `Tests.RuleQ`, `P = ⟨13⟩`, `φ : ZMod 91 → ZMod 13`. Its
`Z = (1, 2, 0, 2, 1, 0, 0, 0, 0, 2, 1, 0, 1)` is constant on the groups `{0}`, `{1, 3, 9}`,
`{2, 5, 6}`, `{4, 10, 12}`, `{7, 8, 11}`; `exists_zEnum_of_q2` on the set gives a `Z` of
`zEnum` passing `corrOK` whose masked DP reaches `(10, 0, 16)`, and the kernel refuses the row.
Broken certificates are refused: an orbit in the wrong group (N5429), unbalanced blocks.
-/

@[expose] public section

namespace SignedDifferenceSets.Tests

open RuleQ IndexQ

/-- The Singer row's coset orbits grouped by blocks mod 13. -/
def singerGs : List (List ℕ × List Orbit) :=
  [([0], [(0, [[0], [1, 2, 3, 4, 5, 6]], [(0, 1, 0, 1)])]),
    ([1, 3, 9], [(1, [[0, 2], [1], [3, 6], [4, 5]], [(1, 1, 0, 1), (3, 3, 0, 3), (9, 9, 0, 2)])]),
    ([2, 5, 6], [(2, [[0, 4], [1, 3], [2], [5, 6]], [(2, 1, 0, 1), (6, 3, 0, 3),
      (18, 9, 0, 2)])]),
    ([4, 10, 12], [(4, [[0, 1], [2, 6], [3, 5], [4]], [(4, 1, 0, 1), (12, 3, 0, 3),
      (36, 9, 0, 2)])]),
    ([7, 8, 11], [(7, [[0], [1, 6], [2, 5], [3, 4]], [(7, 1, 0, 1), (21, 3, 0, 3),
      (63, 9, 0, 2)])])]

/-- The control: its true `Z` passes `zEnum` and `corrOK` and its counts set the DP's bit. -/
example : ∃ zs ∈ zEnum 7 [1, 3, 3, 3, 3] 10 (10 + 1 * ((7 : ℤ) - 1)).toNat,
    corrOK 13 (1 * 7) (singerGs.map (·.1)) zs = true ∧
    (q2Run 10 0 16 2 34 (singerGs.map fun gr => (gr.1.length, groupsB gr.2)) zs 0 1).testBit
      (enc 2 34 10 0 16) = true := by
  have hφ := lastHom_val 13 [91] (by decide) (by decide) (by decide)
  exact exists_zEnum_of_q2 singerR_isSDS singerR_fixed (by decide +kernel) (by decide)
    (fun i h1 h2 => by interval_cases i <;> decide +kernel) (gs := singerGs) singerOs_cert
    (s := 10) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
    (lastHom 13 [91]) (lastHom_surjective 13 [91] (by decide) (by decide))
    (by rw [← ZMod.val_eq_zero, hφ]; decide +kernel) (c := 7) (by rfl) (by decide)
    (by decide) (by simp only [hφ]; decide +kernel) (by simp only [hφ]; decide +kernel)

-- The kernel agrees: the Singer row is refused.
example : ¬ Q2Row [91] 10 1 [1, 3, 9, 27, 61, 81] 13 7 13 singerGs 10 10 0 16 2 34 := by
  decide +kernel

-- Broken: N5429 (killed in `RuleQ2Rows/Part01`) with its first orbit of label 0 moved to the
-- group of label 1.
example : ¬ Q2Row [2, 76] 125 4 [1, 7, 11, 39] 38 2 2
    [([0], [(2, [[0], [1]], [(2, 1, 0, 1), (14, 7, 0, 1), (22, 11, 0, 1)]), (4, [[0], [1]],
      [(4, 1, 0, 1), (28, 7, 0, 1), (44, 11, 0, 1)]), (8, [[0], [1]], [(8, 1, 0, 1), (56, 7, 0,
      1), (12, 11, 0, 1)]), (10, [[0], [1]], [(10, 1, 0, 1), (70, 7, 0, 1), (34, 11, 0, 1)]), (16,
      [[0], [1]], [(16, 1, 0, 1), (36, 7, 0, 1), (24, 11, 0, 1)]), (20, [[0], [1]], [(20, 1, 0,
      1), (64, 7, 0, 1), (68, 11, 0, 1)]), (76, [[0], [1]], [(76, 1, 0, 1)]), (78, [[0], [1]],
      [(78, 1, 0, 1), (90, 7, 0, 1), (98, 11, 0, 1)]), (80, [[0], [1]], [(80, 1, 0, 1), (104, 7,
      0, 1), (120, 11, 0, 1)]), (84, [[0], [1]], [(84, 1, 0, 1), (132, 7, 0, 1), (88, 11, 0, 1)]),
      (86, [[0], [1]], [(86, 1, 0, 1), (146, 7, 0, 1), (110, 11, 0, 1)]), (92, [[0], [1]], [(92,
      1, 0, 1), (112, 7, 0, 1), (100, 11, 0, 1)]), (96, [[0], [1]], [(96, 1, 0, 1), (140, 7, 0,
      1), (144, 11, 0, 1)])]), ([1], [(0, [[0], [1]], [(0, 1, 0, 1)]), (1, [[0, 1]], [(1, 1, 0,
      1), (7, 7, 0, 1), (11, 11, 0, 1)]), (3, [[0, 1]], [(3, 1, 0, 1), (21, 7, 0, 1), (33, 11, 0,
      1)]), (5, [[0, 1]], [(5, 1, 0, 1), (35, 7, 0, 1), (55, 11, 0, 1)]), (9, [[0, 1]], [(9, 1, 0,
      1), (63, 7, 0, 1), (23, 11, 0, 1)]), (13, [[0, 1]], [(13, 1, 0, 1), (15, 7, 0, 1), (67, 11,
      0, 1)]), (19, [[0, 1]], [(19, 1, 0, 1)]), (27, [[0, 1]], [(27, 1, 0, 1), (37, 7, 0, 1), (69,
      11, 0, 1)]), (77, [[0, 1]], [(77, 1, 0, 1), (83, 7, 0, 1), (87, 11, 0, 1)]), (79, [[0, 1]],
      [(79, 1, 0, 1), (97, 7, 0, 1), (109, 11, 0, 1)]), (81, [[0, 1]], [(81, 1, 0, 1), (111, 7, 0,
      1), (131, 11, 0, 1)]), (85, [[0, 1]], [(85, 1, 0, 1), (139, 7, 0, 1), (99, 11, 0, 1)]), (89,
      [[0, 1]], [(89, 1, 0, 1), (91, 7, 0, 1), (143, 11, 0, 1)]), (95, [[0, 1]], [(95, 1, 0, 1)]),
      (103, [[0, 1]], [(103, 1, 0, 1), (113, 7, 0, 1), (145, 11, 0, 1)])])]
    27 76 49 129 50 130 := by
  decide +kernel

-- Broken: the Singer groups with blocks `{1, 3}` and `{9}` (unbalanced orbit counts).
example : ¬ Q2Row [91] 10 1 [1, 3, 9, 27, 61, 81] 13 7 13
    ([([0], [(0, [[0], [1, 2, 3, 4, 5, 6]], [(0, 1, 0, 1)])]),
      ([1, 3], [(1, [[0, 2], [1], [3, 6], [4, 5]], [(1, 1, 0, 1), (3, 3, 0, 3), (9, 9, 0, 2)])]),
      ([9], [])] ++ singerGs.drop 2) 10 10 0 16 2 34 := by
  decide +kernel

end SignedDifferenceSets.Tests

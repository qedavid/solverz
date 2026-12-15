module

public import SignedDifferenceSets.ImageSearch

/-!
# Tests of the self-conjugate image search

Control: the known set O13 (32, 20, 4) on `ZMod 2 × ZMod 16` has its image on `ZMod 2 × ZMod 8`,
so the certificate checks and the search finds a path (`go = false`). Refusals: a changed
candidate, a dropped class, and a class of order 3 claimed self-conjugate for `n = 49`.
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.ImageSearch

open SignedDifferenceSets.ImageSearch

set_option maxRecDepth 100000

abbrev Q13 := ZMod 2 × ZMod 8

set_option maxHeartbeats 4000000 in
-- elaborating the long literal lists
def o13_c0 : ImageSearch.Cls :=
  { d := 2
    tab := [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1]
    one := 1
    ct := [1, -1]
    sg := [1]
    reps := [0]
    wit := [(0, 0), (0, 1)]
    candsN := [[20, 12, 20, 12, 20, 12, 20, 12, 20, 12, 20, 12, 20, 12, 20, 12]]
    chks := [⟨[0], 2, 16⟩] }

set_option maxHeartbeats 4000000 in
-- elaborating the long literal lists
def o13_c1 : ImageSearch.Cls :=
  { d := 2
    tab := [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1]
    one := 8
    ct := [1, -1]
    sg := [1]
    reps := [0]
    wit := [(0, 0), (0, 8)]
    candsN := [[20, 20, 20, 20, 20, 20, 20, 20, 12, 12, 12, 12, 12, 12, 12, 12]]
    chks := [⟨[0], 2, 16⟩] }

set_option maxHeartbeats 4000000 in
-- elaborating the long literal lists
def o13_c2 : ImageSearch.Cls :=
  { d := 2
    tab := [0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0]
    one := 1
    ct := [1, -1]
    sg := [1]
    reps := [0, 1]
    wit := [(0, 0), (1, 0)]
    candsN := [[20, 12, 20, 12, 20, 12, 20, 12, 12, 20, 12, 20, 12, 20, 12, 20], [12, 20, 12, 20,
      12, 20, 12, 20, 20, 12, 20, 12, 20, 12, 20, 12]]
    chks := [⟨[0], 2, 16⟩, ⟨[0, 1, 2], 4, 8⟩] }

set_option maxHeartbeats 4000000 in
-- elaborating the long literal lists
def o13_c3 : ImageSearch.Cls :=
  { d := 4
    tab := [0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3]
    one := 1
    ct := [2, 0, -2, 0]
    sg := [1]
    reps := [0, 1]
    wit := [(0, 0), (1, 0), (0, 2), (1, 2)]
    candsN := [[24, 16, 8, 16, 24, 16, 8, 16, 24, 16, 8, 16, 24, 16, 8, 16], [16, 24, 16, 8, 16, 24,
      16, 8, 16, 24, 16, 8, 16, 24, 16, 8]]
    chks := [⟨[0, 3], 4, 8⟩] }

set_option maxHeartbeats 4000000 in
-- elaborating the long literal lists
def o13_c4 : ImageSearch.Cls :=
  { d := 4
    tab := [0, 1, 2, 3, 0, 1, 2, 3, 2, 3, 0, 1, 2, 3, 0, 1]
    one := 1
    ct := [2, 0, -2, 0]
    sg := [1]
    reps := [0, 1, 2, 3]
    wit := [(0, 0), (1, 0), (2, 0), (3, 0)]
    candsN := [[24, 16, 8, 16, 24, 16, 8, 16, 8, 16, 24, 16, 8, 16, 24, 16], [16, 24, 16, 8, 16, 24,
      16, 8, 16, 8, 16, 24, 16, 8, 16, 24], [8, 16, 24, 16, 8, 16, 24, 16, 24, 16, 8, 16, 24, 16, 8,
      16], [16, 8, 16, 24, 16, 8, 16, 24, 16, 24, 16, 8, 16, 24, 16, 8]]
    chks := [⟨[0, 4], 4, 8⟩, ⟨[0, 1, 2, 3, 4], 8, 4⟩] }

set_option maxHeartbeats 4000000 in
-- elaborating the long literal lists
def o13_c5 : ImageSearch.Cls :=
  { d := 8
    tab := [0, 1, 2, 3, 4, 5, 6, 7, 0, 1, 2, 3, 4, 5, 6, 7]
    one := 1
    ct := [4, 0, 0, 0, -4, 0, 0, 0]
    sg := [1]
    reps := [0, 1, 2, 3]
    wit := [(0, 0), (1, 0), (2, 0), (3, 0), (0, 4), (1, 4), (2, 4), (3, 4)]
    candsN := [[32, 16, 16, 16, 0, 16, 16, 16, 32, 16, 16, 16, 0, 16, 16, 16], [16, 32, 16, 16, 16,
      0, 16, 16, 16, 32, 16, 16, 16, 0, 16, 16], [16, 16, 32, 16, 16, 16, 0, 16, 16, 16, 32, 16, 16,
      16, 0, 16], [16, 16, 16, 32, 16, 16, 16, 0, 16, 16, 16, 32, 16, 16, 16, 0]]
    chks := [⟨[0, 2, 5], 8, 4⟩] }

set_option maxHeartbeats 4000000 in
-- elaborating the long literal lists
def o13_c6 : ImageSearch.Cls :=
  { d := 8
    tab := [0, 1, 2, 3, 4, 5, 6, 7, 4, 5, 6, 7, 0, 1, 2, 3]
    one := 1
    ct := [4, 0, 0, 0, -4, 0, 0, 0]
    sg := [1]
    reps := [0, 1, 2, 3, 4, 5, 6, 7]
    wit := [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0)]
    candsN := [[32, 16, 16, 16, 0, 16, 16, 16, 0, 16, 16, 16, 32, 16, 16, 16], [16, 32, 16, 16, 16,
      0, 16, 16, 16, 0, 16, 16, 16, 32, 16, 16], [16, 16, 32, 16, 16, 16, 0, 16, 16, 16, 0, 16, 16,
      16, 32, 16], [16, 16, 16, 32, 16, 16, 16, 0, 16, 16, 16, 0, 16, 16, 16, 32], [0, 16, 16, 16,
      32, 16, 16, 16, 32, 16, 16, 16, 0, 16, 16, 16], [16, 0, 16, 16, 16, 32, 16, 16, 16, 32, 16,
      16, 16, 0, 16, 16], [16, 16, 0, 16, 16, 16, 32, 16, 16, 16, 32, 16, 16, 16, 0, 16], [16, 16,
      16, 0, 16, 16, 16, 32, 16, 16, 16, 32, 16, 16, 16, 0]]
    chks := [⟨[0, 3, 6], 8, 4⟩, ⟨[0, 1, 2, 3, 4, 5, 6], 16, 2⟩] }

def o13_cls : List ImageSearch.Cls :=
  [o13_c0, o13_c1, o13_c2, o13_c3, o13_c4, o13_c5, o13_c6]

theorem o13_all :
    ImageSearch.allOK (Indexed.size Q13) 2 4 (4 * 4) 16 (Indexed.addIdx Q13) [] o13_cls = true := by
  decide +kernel

theorem o13_fin :
    ImageSearch.finalOK (Indexed.size Q13) (ImageSearch.finalStack [] o13_cls) =
      true := by
  decide +kernel

/-- The control: a path passes, so the search does not kill O13's parameters. -/
theorem o13_go :
    ImageSearch.goN 24 12 16 (Indexed.size Q13) 2 20 (2 * Indexed.size Q13 - 20)
    (List.range o13_cls.length) (o13_cls.map fun c => (c.candsN, c.chks)) [] =
    false := by
  decide +kernel

set_option maxHeartbeats 4000000 in
-- elaborating the long literal lists
def o13_bad : ImageSearch.Cls :=
  { d := 8
    tab := [0, 1, 2, 3, 4, 5, 6, 7, 4, 5, 6, 7, 0, 1, 2, 3]
    one := 1
    ct := [4, 0, 0, 0, -4, 0, 0, 0]
    sg := [1]
    reps := [0, 1, 2, 3, 4, 5, 6, 7]
    wit := [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0)]
    candsN := [[33, 16, 16, 16, 0, 16, 16, 16, 0, 16, 16, 16, 32, 16, 16, 16], [16, 32, 16, 16, 16,
      0, 16, 16, 16, 0, 16, 16, 16, 32, 16, 16], [16, 16, 32, 16, 16, 16, 0, 16, 16, 16, 0, 16, 16,
      16, 32, 16], [16, 16, 16, 32, 16, 16, 16, 0, 16, 16, 16, 0, 16, 16, 16, 32], [0, 16, 16, 16,
      32, 16, 16, 16, 32, 16, 16, 16, 0, 16, 16, 16], [16, 0, 16, 16, 16, 32, 16, 16, 16, 32, 16,
      16, 16, 0, 16, 16], [16, 16, 0, 16, 16, 16, 32, 16, 16, 16, 32, 16, 16, 16, 0, 16], [16, 16,
      16, 0, 16, 16, 16, 32, 16, 16, 16, 32, 16, 16, 16, 0]]
    chks := [⟨[0, 3, 6], 8, 4⟩, ⟨[0, 1, 2, 3, 4, 5, 6], 16, 2⟩] }

/-- A changed candidate is refused. -/
theorem o13_bad_refused :
    ImageSearch.allOK (Indexed.size Q13) 2 4 (4 * 4) 16 (Indexed.addIdx Q13) []
      (o13_cls.dropLast ++ [o13_bad]) = false := by
  decide +kernel

/-- Without its last class the inversion fails. -/
theorem o13_drop_refused :
    ImageSearch.finalOK (Indexed.size Q13)
      (ImageSearch.finalStack [] o13_cls.dropLast) = false := by
  decide +kernel

set_option maxHeartbeats 4000000 in
-- elaborating the long literal lists
def z3_49 : ImageSearch.Cls :=
  { d := 3
    tab := [0, 1, 2]
    one := 1
    ct := [2, -1, -1]
    sg := [1, -1]
    reps := [0, 1, 2]
    wit := [(0, 0), (1, 0), (2, 0)]
    candsN := [[35, 14, 14], [14, 35, 14], [14, 14, 35], [7, 28, 28], [28, 7, 28], [28, 28, 7]]
    chks := [⟨[0], 3, 1⟩] }

/-- `n = 49` on `ZMod 3` is not in the self-conjugate class: refused. -/
theorem z3_49_refused :
    ImageSearch.allOK (Indexed.size (ZMod 3)) 1 7 (7 * 7) 21 (Indexed.addIdx (ZMod 3)) []
      [z3_49] = false := by
  decide +kernel

end SignedDifferenceSets.Tests.ImageSearch

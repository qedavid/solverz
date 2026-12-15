module

public import SignedDifferenceSets.RuleQRam
public import SignedDifferenceSets.SetCheck

/-!
# Tests for Rule Q (`RuleQ.lean`, `RuleQSign.lean`, `RuleQRam.lean`; review R88)

Control: the Singer (91, 10, 1) difference set in `ZMod 91` (`n = 9` prime to `91`, fixed by C9's
multipliers `3^i`). The plain bound `mul_le_unforced` holds on it for `P = ⟨13⟩` (order 7), and
`QRow` refuses its row; the sign-aware count reaches its true `(A, B, T) = (10, 0, 16)`
(`testBit_of_cert` on the set, and the kernel's DP agrees), so `SignRow` refuses it. Broken
certificates are refused: a wrong order `m`, a non-multiplier, a transversal missing a coset.
N63320 SDS(475, 241, 120) on `ZMod 475` (table: `exists`, a filing error, R88 Finding 6) is killed
by L0; a correction for the user, not a settled row.
-/

@[expose] public section

namespace SignedDifferenceSets.Tests

open RuleQ IndexQ

/-- The Singer (91, 10, 1) difference set `{0, 1, 3, 9, 27, 49, 56, 61, 77, 81}` in `ZMod 91`. -/
def singerR : ZMod 91 → SignType :=
  fun x => ofMasks (2 ^ 0 + 2 ^ 1 + 2 ^ 3 + 2 ^ 9 + 2 ^ 27 + 2 ^ 49 + 2 ^ 56 + 2 ^ 61 + 2 ^ 77 +
    2 ^ 81) 0 (Indexed.equiv x)

theorem singerR_isSDS : IsSDS 10 1 singerR :=
  isSDS_of_checkSet (G := ZMod 91) (by decide +kernel)

theorem singerR_fixed :
    ∀ u ∈ [1, 3, 9, 27, 61, 81], ∀ x : ZMod 91, singerR (u • x) = singerR x := by
  decide +kernel

/-- The plain bound holds on the control, `P = ⟨13⟩` of order 7. -/
example : (7 : ℤ) * ((7 - 1) * ((10 : ℤ) - 1)) ≤
    ((Finset.univ.filter fun x : ZMod 91 => ¬ Forced [1, 3, 9, 27, 61, 81] 13 7 x).card : ℤ) *
      ((7 : ℤ) * 7 - 1) :=
  mul_le_unforced singerR_isSDS (by decide)
    (fun i h1 h2 => by interval_cases i <;> decide) (by decide) _ singerR_fixed

-- The Singer row is refused by L0 (the set exists).
example : ¬ QRow [91] 10 1 [1, 3, 9, 27, 61, 81] 13 7 := by decide +kernel

/-- The Singer row's groups of cosets of `⟨13⟩` under `3^i`. -/
def singerOs : List Orbit :=
  [(0, [[0], [1, 2, 3, 4, 5, 6]], [(0, 1, 0, 1)]),
    (1, [[0, 2], [1], [3, 6], [4, 5]], [(1, 1, 0, 1), (3, 3, 0, 3), (9, 9, 0, 2)]),
    (2, [[0, 4], [1, 3], [2], [5, 6]], [(2, 1, 0, 1), (6, 3, 0, 3), (18, 9, 0, 2)]),
    (4, [[0, 1], [2, 6], [3, 5], [4]], [(4, 1, 0, 1), (12, 3, 0, 3), (36, 9, 0, 2)]),
    (7, [[0], [1, 6], [2, 5], [3, 4]], [(7, 1, 0, 1), (21, 3, 0, 3), (63, 9, 0, 2)])]

theorem singerOs_cert : Cert [1, 3, 9, 27, 61, 81] (toG : ℕ → ZMod 91) (toG 13) 7 singerOs :=
  cert_of_certCheck (by decide) (by decide +kernel)

/-- The control's true counts set the DP's bit. -/
example : (dpRun 10 0 16 2 34 (groups singerOs) 1).testBit (enc 2 34 10 0 16) = true :=
  testBit_of_cert singerR_isSDS singerR_fixed (by decide +kernel) (by decide)
    (fun i h1 h2 => by interval_cases i <;> decide +kernel)
    singerOs_cert (s := 10) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

-- The kernel's DP agrees, and the Singer row is refused by L1/L2.
example : (dpRun 10 0 16 2 34 (groups singerOs) 1).testBit (enc 2 34 10 0 16) = true := by
  decide +kernel

example : ¬ SignRow [91] 10 1 [1, 3, 9, 27, 61, 81] 13 7 singerOs 10 10 0 16 2 34 := by
  decide +kernel

-- Broken certificates: N4111 with a wrong order, with a non-multiplier.
example : ¬ QRow [3, 45] 62 1 [1, 16, 31] 15 5 := by decide +kernel

example : ¬ QRow [3, 45] 62 1 [1, 2, 16, 31] 15 3 := by decide +kernel

-- N929 with the last group of cosets left out of the transversal.
example : ¬ SignRow [72] 27 2 [1, 5, 25, 49] 24 3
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

/-- N63320 SDS(475, 241, 120) on `ZMod 475` (the table's `exists` mark is a filing error, R88
Finding 6): killed by L0 with `P = ⟨95⟩`. A correction for the user, not a settled row. -/
theorem n63320_not_hasSDS : ¬ HasSDS (ZMod 475) 241 120 :=
  not_hasSDS_of_qRow (ms := [475])
    (us := [1, 11, 26, 96, 106, 121, 191, 201, 216, 286, 296, 311, 381, 391, 406]) (g := 95)
    (m := 5) (by decide +kernel) _

end SignedDifferenceSets.Tests

module

public import SignedDifferenceSets.General.OneZeroDvd
public import SignedDifferenceSets.OneZero

/-!
# Tests for one zero and `m ∣ v` (`General/OneZeroDvd.lean`)

- The Paley set on `ZMod 3 × ZMod 3` (zero at `0`, `−1` on the two axes), an SDS `(9, 8, −1)` with
  `n = 9 = 3²`: the lemma applies and gives `3 ∣ s` and `3 ∣ 9`.
- `v ≥ 2` is needed: on `ZMod 1` the zero function is an SDS `(1, 0, −9)` with `n = 9 = 3²`,
  `9 ≡ 1 (mod 4)` and `3 ∤ 1`.
- N29069 survives the trace form (`OneZeroRow` fails, `15 ∣ s = 180`); `m ∣ v` kills it.
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.GeneralOneZeroDvd

open SignedDifferenceSets.General

/-- The Paley set on `ZMod 3 × ZMod 3`: `0` at `0`, `−1` on the axes, `+1` elsewhere. -/
def paley9 (x : ZMod 3 × ZMod 3) : SignType :=
  if x = 0 then 0 else if x.1 = 0 ∨ x.2 = 0 then -1 else 1

theorem card9 : Fintype.card (ZMod 3 × ZMod 3) = 9 := by
  rw [Fintype.card_prod, ZMod.card]

theorem isSDS_paley9 : IsSDS 8 (-1) paley9 := by
  unfold IsSDS; decide

/-- The lemma applies to `paley9`: `3 ∣ s` and `3 ∣ 9`. -/
example : (3 : ℤ) ∣ ∑ x, (paley9 x : ℤ) ∧ (3 : ℤ) ∣ (Fintype.card (ZMod 3 × ZMod 3) : ℤ) := by
  have h := isSDS_paley9
  rw [show (8 : ℕ) = Fintype.card (ZMod 3 × ZMod 3) - 1 by rw [card9]] at h
  exact General.IsSDS.dvd_of_oneZero h (by rw [card9]; norm_num) (by rw [card9]; norm_num)
    (by rw [card9]; norm_num)

/-- `v ≥ 2` is needed: `(1, 0, −9)` on `ZMod 1` has `n = 9 = 3²`, `9 ≡ 1 (mod 4)` and `3 ∤ 1`. -/
example : IsSDS (Fintype.card (ZMod 1) - 1) (-9) (fun _ : ZMod 1 => 0) ∧
    (3 : ℤ) * 3 = (Fintype.card (ZMod 1) : ℤ) - 1 - (-9) ∧
    ((Fintype.card (ZMod 1) : ℤ) - 1 - (-9)) % 4 = 1 ∧ ¬ (3 : ℤ) ∣ (Fintype.card (ZMod 1) : ℤ) := by
  rw [ZMod.card]
  exact ⟨by unfold IsSDS; decide, by norm_num, by norm_num, by norm_num⟩

/-- N29069 survives the trace form (`15 ∣ s = 180`), and `m ∣ v` kills it. -/
example : ¬ OneZero.OneZeroRow 325 99 180 ∧ ¬ HasSDS (ZMod 5 × ZMod 65) 324 99 :=
  ⟨by decide +kernel, n29069_not_hasSDS⟩

end SignedDifferenceSets.Tests.GeneralOneZeroDvd

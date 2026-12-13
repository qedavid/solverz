module

public import SignedDifferenceSets.General.SelfConjEven

/-!
# Tests for Turyn's parity and cor. exempt in general form (`General/SelfConjEven.lean`)

- `E = G − 2[0]`, an SDS `(5, 5, 1)` on `ℤ₅`, `n = 4`, `2² ≡ −1 mod 5`: `IsSDS.selfConjEven`
  gives `2^(2j) ∥ 4`, which forces `j = 1`.
- No integer vector on `ℤ₅` has autocorrelation `2 [g = 0] + μ` (`2 ∥ 2`, odd).
- Self-conjugacy is needed: the Fano set `{1, 2, 4}`, an SDS `(7, 3, 1)` on `ℤ₇`, has `n = 2`
  (`2` has order `3` mod `7`, so `−1 ∉ ⟨2⟩`).
- Cor. exempt without the clause: on `E` (`H = G`, `gcd(5, 4) = 1`), `t = 2` qualifies through
  self-conjugacy alone, and the translate it fixes is `E` itself.
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.GeneralSelfConjEven

open SignedDifferenceSets.General

/-- `E = G − 2[0]` on `ℤ₅`. -/
def e (x : ZMod 5) : SignType := if x = 0 then -1 else 1

theorem isSDS_e : IsSDS 5 1 e := by
  unfold IsSDS
  decide

theorem two_selfConj : ∀ x : ZMod 5, 2 ^ 2 • x = -x := by decide

/-- `2^(2j) ∥ 4` from the parity, and it forces `j = 1`. -/
example : ∃ j : ℕ, j = 1 ∧ ((2 : ℕ) : ℤ) ^ (2 * j) ∣ ((5 : ℕ) : ℤ) - 1 ∧
    ¬ ((2 : ℕ) : ℤ) ^ (2 * j + 1) ∣ ((5 : ℕ) : ℤ) - 1 := by
  obtain ⟨-, j, hj1, hj2⟩ := General.IsSDS.selfConjEven isSDS_e Nat.prime_two two_pos two_selfConj
    ⟨1, by decide⟩ (by norm_num)
  refine ⟨j, ?_, hj1, hj2⟩
  rcases j with _ | _ | j
  · exact absurd hj2 (by norm_num)
  · rfl
  · rw [show 2 * (j + 1 + 1) = 4 + 2 * j by ring, pow_add] at hj1
    exact absurd ((dvd_mul_right _ _).trans hj1) (by norm_num)

/-- No integer vector on `ℤ₅` has autocorrelation `2 [g = 0] + μ`. -/
example (a : ZMod 5 → ℤ) (μ : ℤ) :
    ¬ ∀ g, ∑ h, a h * a (h + g) = (if g = 0 then 2 else 0) + μ := by
  intro ha
  obtain ⟨-, j, hj1, hj2⟩ := selfConjEven_of_autocorr (p := 2) two_pos two_selfConj
    (by rw [ZMod.card]; decide) ⟨1, by decide⟩ two_ne_zero ha
  rcases j with _ | j
  · exact hj2 (by norm_num)
  · rw [show 2 * (j + 1) = 2 + 2 * j by ring, pow_add] at hj1
    exact absurd ((dvd_mul_right _ _).trans hj1) (by norm_num)

/-- The Fano set `{1, 2, 4}` on `ℤ₇`. -/
def fano (x : ZMod 7) : SignType := if x = 1 ∨ x = 2 ∨ x = 4 then 1 else 0

/-- It is an SDS `(7, 3, 1)` with `2 ∥ n = 2`: the parity needs self-conjugacy. -/
example : IsSDS 3 1 fano ∧ ¬ ∃ j : ℕ, (2 : ℤ) ^ (2 * j) ∣ (3 : ℕ) - 1 ∧
    ¬ (2 : ℤ) ^ (2 * j + 1) ∣ (3 : ℕ) - 1 := by
  refine ⟨by unfold IsSDS; decide, ?_⟩
  rintro ⟨j, hj1, hj2⟩
  rcases j with _ | j
  · exact hj2 (by norm_num)
  · rw [show 2 * (j + 1) = 2 + 2 * j by ring, pow_add] at hj1
    exact absurd ((dvd_mul_right _ _).trans hj1) (by norm_num)

/-- Cor. exempt without the clause: `t = 2` qualifies by self-conjugacy of `p = 2` alone, and the
translate it fixes is `E` itself. -/
example : ∃ b : ZMod 5, b = 0 ∧ ∀ h, contract (AddMonoidHom.id (ZMod 5)) e (2 • h + b) =
    contract (AddMonoidHom.id (ZMod 5)) e (h + b) := by
  obtain ⟨b, hb⟩ := General.IsSDS.exists_translate_fixed_contract_selfConj isSDS_e
    (AddMonoidHom.id (ZMod 5)) Function.surjective_id (c := 1) (one_mul _).symm (by norm_num)
    (by rw [ZMod.card]; exact Int.isCoprime_iff_gcd_eq_one.2 rfl)
  have h2 := hb 2 (by rw [ZMod.card]; norm_num) fun p hp hpn => Or.inr ⟨2, two_pos, fun x => by
    have hp2 : p = 2 := by
      have : (p : ℤ) ∣ 4 := by simpa using hpn
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1
        (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from Int.natCast_dvd.1 this))
    rw [hp2]; exact two_selfConj x⟩
  refine ⟨b, ?_, h2⟩
  clear hb
  revert b h2
  decide

end SignedDifferenceSets.Tests.GeneralSelfConjEven

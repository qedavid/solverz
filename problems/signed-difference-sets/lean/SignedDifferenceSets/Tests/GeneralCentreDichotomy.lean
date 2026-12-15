module

public import SignedDifferenceSets.General.CentreDichotomy

/-!
# Tests for thm. dichotomy as printed (`General/CentreDichotomy.lean`)

Control: `E = G − 2[0]`, an SDS `(15, 15, 11)` (`n = 4`) on `G = ℤ₃ × ℤ₅` (`p = 3`, `r = 5`,
`ψ = id`, `c = 1`), with `t = 4`: `4 ≡ 1 (mod 3)`, `4 ≢ 1 (mod 5)`, `4 = 2²` is in the
decomposition group of `2` modulo `15`, and `5 ∤ 4`. Every hypothesis holds; the first case
holds with `z = 0` (`E` is fixed by `x ↦ 4x`), and the second fails (`9 ∤ 4`).
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.GeneralCentreDichotomy

instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩

/-- `E = G − 2[0]`. -/
def e (x : ZMod 3 × ZMod 5) : SignType := if x = 0 then -1 else 1

theorem isSDS_e : IsSDS 15 11 e := by
  unfold IsSDS
  decide +kernel

theorem dec4 : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ ((15 : ℕ) : ℤ) - 11 →
    ∃ f : ℕ, 4 ≡ q ^ f [MOD 3 * 5 / q ^ (3 * 5).factorization q] := by
  intro q hq hq4
  have h4 : q ∣ 2 ^ 2 := by exact_mod_cast (show (q : ℤ) ∣ 4 by simpa using hq4)
  obtain rfl : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow h4)
  rw [Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
  exact ⟨2, by decide⟩

/-- The dichotomy on `E`, and its first case. -/
example : ∃ z : ZMod 5, ∀ a w, contract (AddMonoidHom.id _) e (a, ((4 : ℕ) : ZMod 5) * w + z) =
    contract (AddMonoidHom.id _) e (a, w + z) := by
  rcases General.dichotomy (p := 3) (r := 5) (c := 1) (t := 4) isSDS_e (by norm_num)
    (by norm_num) (AddMonoidHom.id _) Function.surjective_id
    (by simp [Fintype.card_prod, ZMod.card]) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) dec4 with h | ⟨-, h⟩
  · exact h
  · norm_num at h

end SignedDifferenceSets.Tests.GeneralCentreDichotomy

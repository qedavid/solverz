import ForcedLabelRows0
import Mathlib.Basic.Sign.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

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
/-- Control: k = 51 instead of 50 must not elaborate. -/
theorem wrong_k : ¬ HasSDS (ZMod 71) 51 (5) :=
  bridge (G := ZMod 71) (k := 51) (lam := 5) @Screens.OrbitSearch.ForcedRows.row_71_50_5_g71
/-- Control: group ZMod 71 vs the case's own, right parameters: must elaborate. -/
theorem right : ¬ HasSDS (ZMod 71) 50 (5) :=
  bridge (G := ZMod 71) (k := 50) (lam := 5) @Screens.OrbitSearch.ForcedRows.row_71_50_5_g71
end R131
end SignedDifferenceSets

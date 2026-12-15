module

public import SignedDifferenceSets.General.RamifiedTwo
public import SignedDifferenceSets.MultiplierSelfConj

/-!
# P2, general form: the second multiplier theorem (thm. defectmult, C65)

An SDS `D` on `G` with `n = k − λ = n₁ m` (`n₁, m > 0`), `gcd(v, n₁) = 1`, `t` prime to `v` with
`t ∈ M(n₁, exp G)` (`t x = p^f x` on `G` for each prime `p ∣ n₁`) and `n₁ > v − 2|s| + λ`
(`s = Σ D`): `t` is a multiplier of `D` (`D x = D (t x − g)`, `g ∈ (t − 1) G`) and a translate of
`D` is fixed by `x ↦ t x` (`exists_fixed_of_defect`).

`n₁ ∣ W(g) = Σₓ D x D (t x − g) − λ` prime by prime (`pow_dvd_cross`, CRT
`dvd_of_forall_prime_pow_dvd`), as in `Defect.exists_multiplier_of_defect`; then `pointmass` for
`D` or `−D`, as in `exists_fixed_of_ramified`. `IsSDS.exists_fixed_of_defect` gives only some SDS
fixed by `t`.
-/

@[expose] public section

namespace SignedDifferenceSets.General

variable {G : Type*} [AddCommGroup G] [Fintype G] {k : ℕ} {lam : ℤ} {D : G → SignType}

/-- Thm. defectmult (C65): with `n = n₁ m` (`n₁, m > 0`), `gcd(v, n₁) = 1`, `t` prime to `v`,
`t ∈ M(n₁, exp G)` and `n₁ > v − 2|s| + λ`, `t` is a multiplier of `D` (`D x = D (t x − g)`,
`g ∈ (t − 1) G`) and a translate of `D` is fixed by `x ↦ t x`. -/
theorem exists_fixed_of_defect (hD : IsSDS k lam D) {n₁ m : ℤ} (hnm : (k : ℤ) - lam = n₁ * m)
    (hn₁ : 0 < n₁) (hm : 0 < m) (hcop : IsCoprime (Fintype.card G : ℤ) n₁) {t : ℕ}
    (htv : Nat.Coprime t (Fintype.card G))
    (ht : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ n₁ → ∃ f : ℕ, ∀ x : G, t • x = p ^ f • x)
    (hL : (Fintype.card G : ℤ) - 2 * |∑ x, (D x : ℤ)| + lam < n₁) :
    (∃ g : G, (∃ x₀ : G, g = t • x₀ - x₀) ∧ ∀ x, D x = D (t • x - g)) ∧
      ∃ c : G, ∀ x, D (t • x + c) = D (x + c) := by
  classical
  have hn0 : (k : ℤ) - lam ≠ 0 := by rw [hnm]; positivity
  have hn₁n : n₁ ∣ (k : ℤ) - lam := ⟨m, hnm⟩
  -- `n₁ ∣ W(g)`, prime by prime
  have hW (E : G → SignType) (hE : IsSDS k lam E) (g : G) :
      n₁ ∣ ∑ x, (E x : ℤ) * E (t • x - g) - lam := by
    let σ := RM.smulEquiv G htv
    have hσ (x : G) : σ x = t • x := rfl
    rw [← sum_symm_mul_eq (fun x => (E x : ℤ)) σ hσ g]
    refine dvd_of_forall_prime_pow_dvd hn₁.ne' fun q hq hqn₁ => ?_
    have hqv : ¬ (q : ℤ) ∣ Fintype.card G := fun h => hq.one_lt.ne' (by
      have := Int.isUnit_iff_natAbs_eq.1 (hcop.isUnit_of_dvd' h hqn₁)
      simpa using this)
    obtain ⟨f, hf⟩ := ht q hq hqn₁
    refine ⟨((k : ℤ) - lam).natAbs.factorization q,
      pow_dvd_cross hE.autocorr hq ?_ hqv σ (fun x => (hσ x).trans (hf x)) g, fun h => ?_⟩
    · exact_mod_cast Int.natCast_dvd.2 (Nat.ordProj_dvd _ q)
    · exact Nat.pow_succ_factorization_not_dvd (Int.natAbs_ne_zero.2 hn0) hq
        (Int.natCast_dvd.1 (by exact_mod_cast h.trans hn₁n))
  rcases le_total 0 (∑ x, (D x : ℤ)) with hs | hs
  · rw [abs_of_nonneg hs] at hL
    exact pointmass hD hnm htv (hW D hD) (by linarith)
  · rw [abs_of_nonpos hs] at hL
    have hneg : ∑ x, ((-D x : SignType) : ℤ) = -∑ x, (D x : ℤ) := by
      simp only [SignType.coe_neg, Finset.sum_neg_distrib]
    obtain ⟨⟨g, hg, hgD⟩, c, hc⟩ := pointmass hD.neg hnm htv (hW _ hD.neg)
      (by rw [hneg]; linarith)
    exact ⟨⟨g, hg, fun x => neg_inj.1 (hgD x)⟩, c, fun x => neg_inj.1 (hc x)⟩

end SignedDifferenceSets.General

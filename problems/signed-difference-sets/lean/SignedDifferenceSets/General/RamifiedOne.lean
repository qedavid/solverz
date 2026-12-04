module

public import SignedDifferenceSets.General.RamifiedTwo

/-!
# P2, general form: multipliers at a prime dividing `v` once (thm. ramified, last statement, C92)

An SDS `D` with `n = k − λ = q^E n'` (`q ∤ n'`), `|G| = q v'` (`q ∤ v'`) and `t` prime to `|G|`
with `t ≡ q^f (mod v')`: `q^(E−1)` divides every coefficient of `D^(t) D^(−1) − λ G`
(`RM.pow_dvd_cross_ram`), so if `q^(E−1) > v − 2s + λ`, the point-mass lemma (`pointmass`, with
`n₁ = q^(E−1)`) makes `t` a multiplier of `D` that fixes a translate of `D`
(`exists_fixed_of_ramified_one`). Remark ramified, a second prime and `|s|`, is
`exists_fixed_of_ramified`.
-/

@[expose] public section

namespace SignedDifferenceSets.General

variable {G : Type*} [AddCommGroup G] [Fintype G] {k : ℕ} {lam : ℤ} {D : G → SignType}

/-- Thm. ramified (C92), last statement: with `n = k − λ = q^E n'` (`q` prime, `q ∤ n'`),
`|G| = q v'` (`q ∤ v'`), `t` prime to `|G|` with `t ≡ q^f (mod v')` and `q^(E−1) > v − 2s + λ`
(`s = Σ D`), `t` is a multiplier of `D` (`D x = D (t x − g)`, `g ∈ (t − 1) G`) and a translate of
`D` is fixed by `x ↦ t x`. -/
theorem exists_fixed_of_ramified_one (hD : IsSDS k lam D) {q E f t v' : ℕ} (hq : q.Prime)
    {n' : ℤ} (hn : (k : ℤ) - lam = (q : ℤ) ^ E * n') (hn' : ¬ (q : ℤ) ∣ n')
    (hv : Fintype.card G = q * v') (hqv : ¬ q ∣ v') (htv : Nat.Coprime t (Fintype.card G))
    (htf : t % v' = q ^ f % v')
    (hL : (Fintype.card G : ℤ) - 2 * ∑ x, (D x : ℤ) + lam < (q : ℤ) ^ (E - 1)) :
    (∃ g : G, (∃ x₀ : G, g = t • x₀ - x₀) ∧ ∀ x, D x = D (t • x - g)) ∧
      ∃ c : G, ∀ x, D (t • x + c) = D (x + c) := by
  classical
  obtain ⟨m, hm⟩ : (q : ℤ) ^ (E - 1) ∣ (k : ℤ) - lam := by
    rw [hn]
    exact (pow_dvd_pow _ (Nat.sub_le E 1)).mul_right _
  refine pointmass hD hm htv (fun g => ?_) hL
  let σ := RM.smulEquiv G htv
  rw [← sum_symm_mul_eq (fun x => (D x : ℤ)) σ (fun _ => rfl) g]
  exact RM.pow_dvd_cross_ram (a := fun x => (D x : ℤ)) hD.autocorr hq hn hn' hv hqv htv htf σ
    (fun _ => rfl) g

end SignedDifferenceSets.General

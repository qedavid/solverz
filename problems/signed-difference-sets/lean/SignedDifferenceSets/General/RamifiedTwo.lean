module

public import SignedDifferenceSets.MultiplierRam
public import SignedDifferenceSets.General.PointMass

/-!
# P2, general form: the ramified divisibility at a second prime (Remark ramified)

`a : G → ℤ` with autocorrelation `n·[g = 0] + μ`, `|G| = q v'`, `q` prime, `q ∤ v'`,
`n = q^E n'` with `q ∤ n'`, `t` prime to `|G|` with `t ≡ q^f (mod v')`; a second prime `r ∤ |G|`
with `r^e ∣ n'` and `t ≡ r^f' (mod exp G)`. Then `q^(E−1) r^e` divides every coefficient
`W(g) = ∑ₓ a x a (t x − g) − μ` of `a^(t) a^(−1) − μ G` (`pow_mul_pow_dvd_cross_ram`: the
ramified step `RM.pow_dvd_cross_ram` at `q`, the unramified `pow_dvd_cross` at `r`). For an SDS
`D` with `q^(E−1) r^e > v + λ − 2|∑ D|`, the point-mass lemma (`pointmass`, applied to `D` or
`−D`) makes `t` a multiplier fixing a translate of `D` (`exists_fixed_of_ramified`).
-/

@[expose] public section

namespace SignedDifferenceSets.General

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [Fintype G] [DecidableEq G] in
/-- `t ≡ r^f' (mod exp G)` makes `x ↦ t x` and `x ↦ r^f' x` agree. -/
theorem nsmul_eq_of_modEq {t m : ℕ} (h : t ≡ m [MOD AddMonoid.exponent G]) (x : G) :
    t • x = m • x := by
  rw [AddMonoid.nsmul_eq_mod_exponent, h, ← AddMonoid.nsmul_eq_mod_exponent]

omit [DecidableEq G] in
/-- The coefficients of `a^(t) a^(−1)` in the two forms used by `RM` and `pointmass`. -/
theorem sum_symm_mul_eq (a : G → ℤ) {t : ℕ} (σ : G ≃+ G) (hσ : ∀ x, σ x = t • x) (g : G) :
    ∑ h, a (σ.symm (h + g)) * a h = ∑ x, a x * a (t • x - g) := by
  refine (Fintype.sum_equiv (σ.toEquiv.trans (Equiv.subRight g)) _ _ fun x => ?_).symm
  change a x * a (t • x - g) = a (σ.symm (σ x - g + g)) * a (σ x - g)
  rw [sub_add_cancel, AddEquiv.symm_apply_apply, hσ]

/-- Remark ramified, the divisibility: `q^(E−1) r^e ∣ W(g)` for a second prime `r ∤ |G|` with
`r^e ∣ n'` and `t ≡ r^f' (mod exp G)`. -/
theorem pow_mul_pow_dvd_cross_ram {a : G → ℤ} {n μ : ℤ}
    (ha : ∀ g, ∑ h, a h * a (h + g) = (if g = 0 then n else 0) + μ) {q E f t v' r e f' : ℕ}
    (hq : q.Prime) {n' : ℤ} (hn : n = (q : ℤ) ^ E * n') (hn' : ¬ (q : ℤ) ∣ n')
    (hv : Fintype.card G = q * v') (hqv : ¬ q ∣ v') (htv : Nat.Coprime t (Fintype.card G))
    (htf : t % v' = q ^ f % v') (hr : r.Prime) (hrv : ¬ r ∣ Fintype.card G)
    (hre : (r : ℤ) ^ e ∣ n') (htr : t ≡ r ^ f' [MOD AddMonoid.exponent G]) (g : G) :
    (q : ℤ) ^ (E - 1) * (r : ℤ) ^ e ∣ ∑ x, a x * a (t • x - g) - μ := by
  let σ := RM.smulEquiv G htv
  have hσ (x : G) : σ x = t • x := rfl
  rw [← sum_symm_mul_eq a σ hσ g]
  have h1 := RM.pow_dvd_cross_ram ha hq hn hn' hv hqv htv htf σ hσ g
  have hrn : (r : ℤ) ^ e ∣ n := hn ▸ hre.mul_left _
  have h2 := pow_dvd_cross ha hr hrn (fun hd => hrv (Int.natCast_dvd_natCast.1 hd)) σ
    (fun x => (hσ x).trans (nsmul_eq_of_modEq htr x)) g
  have hrq : r ≠ q := by
    rintro rfl
    exact hrv ⟨v', hv⟩
  have hcop : IsCoprime ((q : ℤ) ^ (E - 1)) ((r : ℤ) ^ e) :=
    (Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hq hr).2 hrq.symm)).pow
  exact hcop.mul_dvd h1 h2

variable {k : ℕ} {lam : ℤ} {D : G → SignType}

omit [DecidableEq G] in
/-- Remark ramified, the consequence: with `n = k − λ` and the hypotheses of
`pow_mul_pow_dvd_cross_ram`, if `q^(E−1) r^e > v + λ − 2|s|` (`s = ∑ D`), then `t` is a
multiplier of `D` (`D x = D (t x − g)`, `g ∈ (t − 1) G`) and a translate of `D` is fixed by
`x ↦ t x`. -/
theorem exists_fixed_of_ramified (hD : IsSDS k lam D) {q E f t v' r e f' : ℕ}
    (hq : q.Prime) {n' : ℤ} (hn : (k : ℤ) - lam = (q : ℤ) ^ E * n') (hn' : ¬ (q : ℤ) ∣ n')
    (hv : Fintype.card G = q * v') (hqv : ¬ q ∣ v') (htv : Nat.Coprime t (Fintype.card G))
    (htf : t % v' = q ^ f % v') (hr : r.Prime) (hrv : ¬ r ∣ Fintype.card G)
    (hre : (r : ℤ) ^ e ∣ n') (htr : t ≡ r ^ f' [MOD AddMonoid.exponent G])
    (hL : (Fintype.card G : ℤ) + lam - 2 * |∑ x, (D x : ℤ)| < (q : ℤ) ^ (E - 1) * (r : ℤ) ^ e) :
    (∃ g : G, (∃ x₀ : G, g = t • x₀ - x₀) ∧ ∀ x, D x = D (t • x - g)) ∧
      ∃ c : G, ∀ x, D (t • x + c) = D (x + c) := by
  classical
  have hdvd : (q : ℤ) ^ (E - 1) * (r : ℤ) ^ e ∣ (k : ℤ) - lam := by
    rw [hn]
    exact mul_dvd_mul (pow_dvd_pow _ (Nat.sub_le E 1)) hre
  obtain ⟨m, hm⟩ := hdvd
  have hW (D' : G → SignType) (hD' : IsSDS k lam D') (g : G) :
      (q : ℤ) ^ (E - 1) * (r : ℤ) ^ e ∣ ∑ x, (D' x : ℤ) * D' (t • x - g) - lam :=
    pow_mul_pow_dvd_cross_ram (a := fun x => (D' x : ℤ)) hD'.autocorr hq hn hn' hv hqv htv htf
      hr hrv hre htr g
  rcases le_total 0 (∑ x, (D x : ℤ)) with hs | hs
  · rw [abs_of_nonneg hs] at hL
    exact pointmass hD hm htv (hW D hD) (by linarith)
  · rw [abs_of_nonpos hs] at hL
    have hneg : ∑ x, ((-D x : SignType) : ℤ) = -∑ x, (D x : ℤ) := by
      simp only [SignType.coe_neg, Finset.sum_neg_distrib]
    obtain ⟨⟨g, hg, hgD⟩, c, hc⟩ := pointmass hD.neg hm htv (hW _ hD.neg)
      (by rw [hneg]; linarith)
    exact ⟨⟨g, hg, fun x => neg_inj.1 (hgD x)⟩, c, fun x => neg_inj.1 (hc x)⟩

end SignedDifferenceSets.General

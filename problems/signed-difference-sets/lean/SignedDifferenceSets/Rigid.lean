module

public import SignedDifferenceSets.MultiplierSelfConj

/-!
# The rigidity lemma (O2's RL, hand-over H127)

Let `a : H → ℤ` have autocorrelation `q²·[g = 0] + μ` and be constant mod `q`, `|H| = N ≥ 2`. Then
`a = b + ε q [h]` for some `b`, `h` and `ε = ±1`. Write `a = a₀ + q T`: `T` has autocorrelation
`[g = 0] + ν`, so with `t = Σ T` and `S = Σ T²`, `N S = t² + N − 1` (C1), and the same holds for
every shift `T − m` with `t − mN` in place of `t`. With `m = ⌊t / N⌋` the remainder `0 ≤ r < N`
meets `N S = r² + N − 1` and `S ≥ Σ |T − m| ≥ r`, so `(r − 1)(r − (N − 1)) ≥ 0`; `r = 0` would give
`N S = N − 1`. So `r = 1` (or `r = N − 1`: shift once more, to `−1`), `S = 1`, and `T − m` is `±`
a point mass. No characters: only the value at `0` and the total sum of C3's autocorrelation.
`congr_mod_of_selfConj` supplies the congruence (C5 for each prime of `q`, CRT), and
`IsSDS.contract_rigid` gives the SDS form on a quotient (`n = q²`, every prime of `q`
self-conjugate on `H`, `|H|` prime to `q`). Credit: R60's restatement of O2's lemma; its `λ = 0`
case is Arasu–Gordon–Zhang's remark after their Thm 2.1 (Lander).
-/

@[expose] public section

namespace SignedDifferenceSets

namespace Rigid

section Integer

variable {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]

omit [AddCommGroup H] [DecidableEq H] in
/-- `Σ x² ≥ |Σ x|` for integer vectors. -/
theorem abs_sum_le_sum_sq (u : H → ℤ) : |∑ x, u x| ≤ ∑ x, u x * u x := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rcases eq_or_lt_of_le (abs_nonneg (u x)) with h0 | h0
  · rw [← h0]; exact mul_self_nonneg _
  · rw [← abs_mul_abs_self]; nlinarith

/-- An integer vector with autocorrelation `[g = 0] + ν` on a group of order `N ≥ 2` is a
constant plus `±` a point mass. -/
theorem eq_const_add_of_autocorr_one {T : H → ℤ} {ν : ℤ}
    (hT : ∀ g, ∑ h, T h * T (h + g) = (if g = 0 then 1 else 0) + ν)
    (hN : 2 ≤ Fintype.card H) :
    ∃ m : ℤ, ∃ h : H, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ∀ x, T x = m + if x = h then ε else 0 := by
  obtain ⟨N, hNdef⟩ : ∃ N : ℤ, N = Fintype.card H := ⟨_, rfl⟩
  have hN2 : (2 : ℤ) ≤ N := by rw [hNdef]; exact_mod_cast hN
  obtain ⟨t, ht⟩ : ∃ t, ∑ x, T x = t := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, ∑ x, T x * T x = S := ⟨_, rfl⟩
  have hS1 : S = 1 + ν := by
    have := hT 0
    simp only [add_zero, ite_true] at this
    rw [← hS, this]
  have ht2 : t ^ 2 = 1 + ν * N := by
    have := sum_sq_of_autocorr hT
    rwa [ht, ← hNdef] at this
  have hsum (m : ℤ) : ∑ x, (T x - m) = t - m * N := by
    rw [Finset.sum_sub_distrib, ht, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hNdef,
      mul_comm]
  have hsq (m : ℤ) : ∑ x, (T x - m) * (T x - m) = S - 2 * m * t + m * m * N := by
    have e : ∀ x, (T x - m) * (T x - m) = T x * T x - 2 * m * T x + m * m := fun x => by ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hS, ht,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hNdef]
    ring
  have key (m : ℤ) : N * ∑ x, (T x - m) * (T x - m) = (t - m * N) ^ 2 + N - 1 := by
    rw [hsq]
    linear_combination N * hS1 - ht2
  have hS'nn (m : ℤ) : 0 ≤ ∑ x, (T x - m) * (T x - m) :=
    Finset.sum_nonneg fun x _ => mul_self_nonneg _
  -- `m = ⌊t / N⌋`, `r = t mod N`
  obtain ⟨m, hm⟩ : ∃ m, m = t / N := ⟨_, rfl⟩
  obtain ⟨r, hrdef⟩ : ∃ r, r = t % N := ⟨_, rfl⟩
  have hr : t - m * N = r := by rw [hm, hrdef, Int.emod_def]; ring
  have hr0 : 0 ≤ r := hrdef ▸ Int.emod_nonneg _ (by omega)
  have hrN : r < N := hrdef ▸ Int.emod_lt_of_pos _ (by omega)
  have hk := key m
  rw [hr] at hk
  have hge : r ≤ ∑ x, (T x - m) * (T x - m) := by
    have := abs_sum_le_sum_sq (fun x => T x - m)
    rw [hsum m, hr] at this
    exact (le_abs_self r).trans this
  -- `r = 0` would give `N S = N − 1`
  have hr1 : 1 ≤ r := by
    by_contra h0
    have hr00 : r = 0 := by omega
    rw [hr00] at hk
    rcases le_or_gt (∑ x, (T x - m) * (T x - m)) 0 with h | h
    · have := mul_le_mul_of_nonneg_left h (by omega : (0 : ℤ) ≤ N)
      linarith
    · have := mul_le_mul_of_nonneg_left (Int.add_one_le_iff.2 h) (by omega : (0 : ℤ) ≤ N)
      linarith
  have hq : 0 ≤ (r - 1) * (r - (N - 1)) := by
    have := mul_le_mul_of_nonneg_left hge (by omega : (0 : ℤ) ≤ N)
    nlinarith
  rcases eq_or_lt_of_le hr1 with h1 | h1
  · -- `r = 1`: `T − m` is a point mass
    rw [← h1] at hk
    have hS'1 : ∑ x, (T x - m) * (T x - m) = 1 :=
      mul_left_cancel₀ (by omega : N ≠ 0) (by linarith)
    obtain ⟨h, hh⟩ := exists_eq_ite_of_sum_sq (fun x => T x - m) hS'1
      (by rw [hsum, hr, ← h1])
    refine ⟨m, h, 1, Or.inl rfl, fun x => ?_⟩
    have := hh x
    split_ifs at this ⊢ <;> linarith
  · -- `r = N − 1`: `T − (m + 1)` is minus a point mass
    have hrN1 : r = N - 1 := by
      by_contra hne
      have hlt : r < N - 1 := lt_of_le_of_ne (by omega) hne
      have : 0 < (r - 1) * ((N - 1) - r) := mul_pos (by omega) (by omega)
      nlinarith
    have hsum2 : t - (m + 1) * N = -1 := by
      have : t - (m + 1) * N = (t - m * N) - N := by ring
      rw [this, hr, hrN1]; ring
    have hk2 := key (m + 1)
    rw [hsum2] at hk2
    have hS2 : ∑ x, (T x - (m + 1)) * (T x - (m + 1)) = 1 :=
      mul_left_cancel₀ (by omega : N ≠ 0) (by linarith)
    obtain ⟨h, hh⟩ := exists_eq_ite_of_sum_sq (fun x => -(T x - (m + 1)))
      (by simpa only [neg_mul_neg] using hS2)
      (by rw [Finset.sum_neg_distrib, hsum, hsum2, neg_neg])
    refine ⟨m + 1, h, -1, Or.inr rfl, fun x => ?_⟩
    have := hh x
    split_ifs at this ⊢ <;> linarith

/-- The rigidity lemma for integer vectors: autocorrelation `q²·[g = 0] + μ`, constant mod
`q ≠ 0`, `|H| ≥ 2` give `a = b + ε q [h]`. -/
theorem eq_rigid {a : H → ℤ} {q μ : ℤ} (hq0 : q ≠ 0)
    (ha : ∀ g, ∑ h, a h * a (h + g) = (if g = 0 then q * q else 0) + μ)
    (hcong : ∀ x, a x ≡ a 0 [ZMOD q]) (hN : 2 ≤ Fintype.card H) :
    ∃ b : ℤ, ∃ h : H, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ∀ x, a x = b + if x = h then ε * q else 0 := by
  have hd (x : H) : ∃ T, a x = a 0 + q * T := by
    obtain ⟨T, hT⟩ := (Int.modEq_iff_dvd.1 (hcong x).symm)
    exact ⟨T, by linarith⟩
  choose T hT using hd
  obtain ⟨u, hu⟩ : ∃ u, ∑ x, T x = u := ⟨_, rfl⟩
  -- `T` has autocorrelation `[g = 0] + ν` with `ν = Σ T² − 1`
  have hTg (g : H) : q * q * ∑ h, T h * T (h + g) =
      (if g = 0 then q * q else 0) + μ - Fintype.card H * a 0 * a 0 - 2 * a 0 * q * u := by
    have e : ∑ h, a h * a (h + g) = ∑ h, (a 0 * a 0 + a 0 * q * T (h + g) + a 0 * q * T h +
        q * q * (T h * T (h + g))) :=
      Finset.sum_congr rfl fun h _ => by rw [hT h, hT (h + g)]; ring
    have hsh : ∑ h, T (h + g) = u := by
      rw [← hu]; exact Fintype.sum_equiv (Equiv.addRight g) _ _ fun _ => rfl
    rw [ha g] at e
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hsh, hu, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] at e
    linarith
  have hq2 : q * q ≠ 0 := mul_ne_zero hq0 hq0
  have hTac : ∀ g, ∑ h, T h * T (h + g) =
      (if g = 0 then 1 else 0) + (∑ h, T h * T h - 1) := by
    intro g
    refine mul_left_cancel₀ hq2 ?_
    have h0 := hTg 0
    simp only [add_zero, ite_true] at h0
    rw [hTg g, mul_add, mul_sub, h0]
    split_ifs <;> ring
  obtain ⟨m, h, ε, hε, hTm⟩ := eq_const_add_of_autocorr_one hTac hN
  refine ⟨a 0 + q * m, h, ε, hε, fun x => ?_⟩
  rw [hT x, hTm x]
  split_ifs <;> ring

/-- C5 for every prime of `q`, joined by CRT: an autocorrelation `q²·[g = 0] + μ` on `H`, every
prime of `q` self-conjugate on `H` and `|H|` prime to `q`, make `a` constant mod `q`. -/
theorem congr_mod_of_selfConj {a : H → ℤ} {q μ : ℤ} (hq0 : q ≠ 0)
    (ha : ∀ g, ∑ h, a h * a (h + g) = (if g = 0 then q * q else 0) + μ)
    (hsc : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ q → ∃ i : ℕ, 0 < i ∧ ∀ x : H, p ^ i • x = -x)
    (hcop : IsCoprime (Fintype.card H : ℤ) q) (hH1 : ∃ g : H, g ≠ 0) :
    ∀ x, a x ≡ a 0 [ZMOD q] := by
  intro x
  refine (Int.modEq_iff_dvd.2 (dvd_of_forall_prime_pow_dvd hq0 fun p hp hpq => ?_)).symm
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨i, hi, hc⟩ := hsc p hp hpq
  have hpv : ¬ (p : ℤ) ∣ Fintype.card H := fun h => hp.one_lt.ne' (by
    have := Int.isUnit_iff_natAbs_eq.1 (hcop.isUnit_of_dvd' h hpq)
    simpa using this)
  have hH : (Fintype.card H : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => hpv (Int.natCast_dvd_natCast.2 h)
  set E := q.natAbs.factorization p
  have hE : (p : ℤ) ^ E ∣ q := by exact_mod_cast Int.natCast_dvd.2 (Nat.ordProj_dvd q.natAbs p)
  have h2E : (p : ℤ) ^ (2 * E) ∣ q * q := by
    rw [two_mul, pow_add]; exact mul_dvd_mul hE hE
  refine ⟨E, ?_, fun h => ?_⟩
  · exact Int.modEq_iff_dvd.1 (congr_pow_of_autocorr hi hc hH hH1 E a (q * q) μ ha h2E x 0).symm
  · exact Nat.pow_succ_factorization_not_dvd (Int.natAbs_ne_zero.2 hq0) hp
      (Int.natCast_dvd.1 (by exact_mod_cast h))

end Integer

end Rigid

end SignedDifferenceSets

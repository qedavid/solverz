module

public import SignedDifferenceSets.Complement
public import SignedDifferenceSets.Multiplier
public import SignedDifferenceSets.Rows
public import SignedDifferenceSets.Square
public import SignedDifferenceSets.Symmetry

/-!
# The one-zero rule (T1411, trace form)

An SDS (v, v − 1, λ) has one zero. Translated to `0`, its minus points satisfy
`2 [g ∈ N] + 2 [−g ∈ N] ≡ μ = v − 2s + λ ≡ 1 − n (mod 4)` at `g ≠ 0` (`pairCount_compl`), so for
`n = v − 1 − λ ≡ 1 (mod 4)` it is symmetric (`symm_of_oneZero`). Its convolution matrix `A` then
has `A² = n + λ J`, `A J = J A = s J` and trace `0`. With `P = 1 − J/v`, `B = A − (s/v) J` and
`r = ±√n`, `E = (P + B/r)/2` is idempotent, so its trace is a rank, and
`−s = tr B = √n (tr E₊ − tr E₋)`. Hence `s = 0`, or `n = m²` with `m ∣ s`
(`IsSDS.sum_eq_zero_or`; R69's trace argument). `OneZeroRow` checks a row breaks this.
-/

@[expose] public section

namespace SignedDifferenceSets

namespace OneZero

open Matrix

/-! ### Idempotents in the algebra of `1`, `J`, `A` -/

section Matrices

variable {ι : Type*} [Fintype ι]

/-- The all-ones matrix `J`. -/
def ones : Matrix ι ι ℝ := Matrix.of fun _ _ => 1

theorem ones_mul_ones : (ones : Matrix ι ι ℝ) * ones = (Fintype.card ι : ℝ) • ones := by
  ext i j
  simp [ones, Matrix.mul_apply]

theorem trace_ones : (ones : Matrix ι ι ℝ).trace = Fintype.card ι := by
  simp [ones, Matrix.trace]

variable [DecidableEq ι]

/-- `a • 1 + b • J + c • A`. -/
def lin (A : Matrix ι ι ℝ) (a b c : ℝ) : Matrix ι ι ℝ := a • 1 + b • ones + c • A

theorem lin_mul {A : Matrix ι ι ℝ} {n lam s : ℝ} (hA2 : A * A = n • 1 + lam • ones)
    (hAJ : A * ones = s • ones) (hJA : ones * A = s • ones) (a b c a' b' c' : ℝ) :
    lin A a b c * lin A a' b' c' =
      lin A (a * a' + n * c * c')
        (a * b' + b * a' + Fintype.card ι * b * b' + s * (b * c' + c * b') + lam * c * c')
        (a * c' + c * a') := by
  simp only [lin, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hA2, hAJ,
    hJA, ones_mul_ones, smul_add, smul_smul]
  module

theorem trace_lin (A : Matrix ι ι ℝ) (a b c : ℝ) :
    (lin A a b c).trace = a * Fintype.card ι + b * Fintype.card ι + c * A.trace := by
  simp [lin, Matrix.trace_add, Matrix.trace_smul, trace_ones]

omit [DecidableEq ι] in
/-- An idempotent matrix has a natural number as its trace (its rank). -/
theorem exists_trace_eq_of_idem {E : Matrix ι ι ℝ} (h : E * E = E) :
    ∃ a : ℕ, E.trace = a := by
  classical
  have hE : IsIdempotentElem (Matrix.toLin' E) := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, h]
  exact ⟨_, by
    rw [← Matrix.trace_toLin'_eq, (LinearMap.IsIdempotentElem.isProj_range _ hE).trace]⟩

/-- `E = (P + B/r)/2` with `r² = n`. -/
noncomputable def idem (A : Matrix ι ι ℝ) (s r : ℝ) : Matrix ι ι ℝ :=
  lin A (1 / 2) (-(1 / (2 * Fintype.card ι)) - s / (2 * r * Fintype.card ι)) (1 / (2 * r))

theorem idem_mul_idem {A : Matrix ι ι ℝ} {n lam s r : ℝ} (hA2 : A * A = n • 1 + lam • ones)
    (hAJ : A * ones = s • ones) (hJA : ones * A = s • ones)
    (hs : s ^ 2 = n + lam * Fintype.card ι) (hr : r ^ 2 = n) (hr0 : r ≠ 0)
    (hv : (Fintype.card ι : ℝ) ≠ 0) : idem A s r * idem A s r = idem A s r := by
  rw [idem, lin_mul hA2 hAJ hJA]
  congr 1
  · field_simp
    linear_combination (-1 : ℝ) * hr
  · field_simp
    linear_combination hr - hs
  · field_simp
    ring

/-- The trace argument on matrices: `tr A − s` is `√n` times an integer. -/
theorem exists_trace_sub_eq {A : Matrix ι ι ℝ} {n lam s : ℝ} (hn : 0 < n)
    (hv : 0 < Fintype.card ι) (hA2 : A * A = n • 1 + lam • ones) (hAJ : A * ones = s • ones)
    (hJA : ones * A = s • ones) (hs : s ^ 2 = n + lam * Fintype.card ι) :
    ∃ a b : ℕ, A.trace - s = √n * ((a : ℝ) - b) := by
  have hr : √n ^ 2 = n := Real.sq_sqrt hn.le
  have hr' : (-√n) ^ 2 = n := by rw [neg_sq, hr]
  have hr0 : √n ≠ 0 := (Real.sqrt_pos.2 hn).ne'
  have hv' : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hv.ne'
  obtain ⟨a, ha⟩ := exists_trace_eq_of_idem (idem_mul_idem hA2 hAJ hJA hs hr hr0 hv')
  obtain ⟨b, hb⟩ := exists_trace_eq_of_idem
    (idem_mul_idem hA2 hAJ hJA hs hr' (neg_ne_zero.2 hr0) hv')
  refine ⟨a, b, ?_⟩
  rw [← ha, ← hb, idem, idem, trace_lin, trace_lin]
  field_simp
  ring

end Matrices

/-! ### The convolution matrix of a symmetric SDS -/

section Conv

variable {G : Type*} [AddCommGroup G] [Fintype G] {k : ℕ} {lam : ℤ} {D : G → SignType}

/-- The convolution matrix `A x y = D (y − x)`. -/
def conv (D : G → SignType) : Matrix G G ℝ := Matrix.of fun x y => ((D (y - x) : ℤ) : ℝ)

theorem conv_mul_conv [DecidableEq G] (hD : IsSDS k lam D) (hsym : ∀ x, D (-x) = D x) :
    conv D * conv D = (((k : ℤ) - lam : ℤ) : ℝ) • 1 + (lam : ℝ) • ones := by
  ext x y
  have h : ∑ z, ((D (z - x) : ℤ) : ℝ) * ((D (y - z) : ℤ) : ℝ) =
      (((∑ w, (D w : ℤ) * (D (w + (x - y)) : ℤ)) : ℤ) : ℝ) := by
    rw [Int.cast_sum]
    refine Fintype.sum_equiv (Equiv.subRight x) _ _ fun z => ?_
    rw [Equiv.subRight_apply, Int.cast_mul, show z - x + (x - y) = -(y - z) by abel, hsym]
  rw [Matrix.mul_apply]
  simp only [conv, Matrix.of_apply]
  rw [h, hD.autocorr]
  by_cases hxy : x = y
  · subst hxy
    simp only [sub_self, ite_true, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, ones,
      Matrix.of_apply, smul_eq_mul, mul_one]
    push_cast
    ring
  · simp only [sub_eq_zero, hxy, ite_false, zero_add, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply_ne hxy, ones, Matrix.of_apply, smul_eq_mul, mul_zero, mul_one]

theorem conv_mul_ones (D : G → SignType) :
    conv D * ones = ((∑ x, (D x : ℤ) : ℤ) : ℝ) • ones := by
  ext x y
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [conv, ones, Matrix.of_apply, mul_one, Int.cast_sum]
  exact Fintype.sum_equiv (Equiv.subRight x) _ _ fun z => rfl

theorem ones_mul_conv (D : G → SignType) :
    ones * conv D = ((∑ x, (D x : ℤ) : ℤ) : ℝ) • ones := by
  ext x y
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [conv, ones, Matrix.of_apply, one_mul, mul_one, Int.cast_sum]
  exact Fintype.sum_equiv (Equiv.subLeft y) _ _ fun z => rfl

theorem trace_conv (h0 : D 0 = 0) : (conv D).trace = 0 := by
  simp [Matrix.trace, conv, h0]

end Conv

/-! ### Symmetry of the one-zero translate -/

section Symm

variable {G : Type*} [AddCommGroup G] {k : ℕ} {lam : ℤ} {D : G → SignType}

theorem zInd_eq [DecidableEq G] (h0 : D 0 = 0) (hne : ∀ x, x ≠ 0 → D x ≠ 0) (x : G) :
    zInd D x = if x = 0 then 1 else 0 := by
  by_cases hx : x = 0
  · simp [zInd, hx, h0]
  · simp [zInd, hx, hne x hx]

/-- With its one zero at `0` and `μ = v − 2s + λ ≡ 0 (mod 4)`, the SDS is symmetric. -/
theorem symm_of_oneZero [Fintype G] (hD : IsSDS k lam D) (h0 : D 0 = 0) (hne : ∀ x, x ≠ 0 → D x ≠ 0)
    (h4 : ((Fintype.card G : ℤ) - 2 * ∑ x, (D x : ℤ) + lam) % 4 = 0) (x : G) :
    D (-x) = D x := by
  classical
  by_cases hx : x = 0
  · rw [hx, neg_zero]
  have hzz : pairCount (zInd D) (zInd D) x = 0 := by
    unfold pairCount
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [zInd_eq h0 hne, zInd_eq h0 hne]
    by_cases hy : y = 0
    · simp [hy, hx]
    · simp [hy]
  have hzn : pairCount (zInd D) (nInd D) x = nInd D x := by
    simp [pairCount, zInd_eq h0 hne]
  have hnz : pairCount (nInd D) (zInd D) x = nInd D (-x) := by
    simp only [pairCount, zInd_eq h0 hne, add_eq_zero_iff_eq_neg, mul_ite, mul_one, mul_zero]
    simp
  have hc := hD.pairCount_compl hx
  rw [pairCount_compl_eq, hzz, hzn, hnz] at hc
  have hx' : -x ≠ 0 := neg_ne_zero.2 hx
  have hD1 := hne x hx
  have hD2 := hne (-x) hx'
  have h1 : nInd D x = 0 ∨ nInd D x = 1 := by unfold nInd; split_ifs <;> simp
  have h2 : nInd D (-x) = 0 ∨ nInd D (-x) = 1 := by unfold nInd; split_ifs <;> simp
  have heq : nInd D (-x) = nInd D x := by omega
  unfold nInd at heq
  revert hD1 hD2 heq
  cases D x <;> cases D (-x) <;> simp

end Symm

/-! ### The trace rule -/

section Rule

variable {G : Type*} [AddCommGroup G] [Fintype G] {lam : ℤ} {D : G → SignType}

/-- `-s = √n (a − b)` makes `s = 0` or `n = m²` with `m ∣ s`. -/
theorem eq_zero_or_of_sqrt {n s : ℤ} (hn : 0 < n) {a b : ℕ}
    (h : -(s : ℝ) = √(n : ℝ) * ((a : ℝ) - b)) : s = 0 ∨ ∃ m : ℤ, m * m = n ∧ m ∣ s := by
  by_cases hab : a = b
  · left
    rw [hab, sub_self, mul_zero, neg_eq_zero] at h
    exact_mod_cast h
  right
  have hd : ((a : ℝ) - b) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hab)
  have hsq : √(n : ℝ) ^ 2 = ((n : ℤ) : ℝ) := Real.sq_sqrt (by exact_mod_cast hn.le)
  obtain ⟨y, hy⟩ : ∃ y : ℤ, √(n : ℝ) = y := by
    by_contra hy
    have hirr := irrational_nrt_of_notint_nrt 2 n hsq hy two_pos
    refine hirr ⟨(-s : ℚ) / ((a : ℚ) - b), ?_⟩
    push_cast
    rw [div_eq_iff hd]
    linarith
  refine ⟨y, ?_, ?_⟩
  · rw [hy] at hsq
    have h2 : ((y * y : ℤ) : ℝ) = ((n : ℤ) : ℝ) := by
      push_cast
      rw [← sq]
      exact hsq
    exact_mod_cast h2
  · rw [hy] at h
    refine ⟨-((a : ℤ) - b), ?_⟩
    have h2 : ((s : ℤ) : ℝ) = ((y * -((a : ℤ) - b) : ℤ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h2

/-- The one-zero rule: an SDS (v, v − 1, λ) with `n = v − 1 − λ > 0`, `n ≡ 1 (mod 4)` has sign
sum `s = 0`, or `n = m²` with `m ∣ s`. -/
theorem _root_.SignedDifferenceSets.IsSDS.sum_eq_zero_or
    (hD : IsSDS (Fintype.card G - 1) lam D) (hn : 0 < (Fintype.card G : ℤ) - 1 - lam)
    (h4 : ((Fintype.card G : ℤ) - 1 - lam) % 4 = 1) :
    ∑ x, (D x : ℤ) = 0 ∨
      ∃ m : ℤ, m * m = (Fintype.card G : ℤ) - 1 - lam ∧ m ∣ ∑ x, (D x : ℤ) := by
  classical
  have hv : 0 < Fintype.card G := Fintype.card_pos
  have hk : ((Fintype.card G - 1 : ℕ) : ℤ) = (Fintype.card G : ℤ) - 1 := by omega
  -- the one zero
  have hcz : (Finset.univ.filter fun x => D x = 0).card = 1 := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun x => D x ≠ 0)
    rw [hD.1, Finset.card_univ] at this
    simp only [not_not] at this
    omega
  obtain ⟨z, hz⟩ := Finset.card_eq_one.1 hcz
  have hz0 : D z = 0 := by
    have : z ∈ Finset.univ.filter fun x => D x = 0 := by rw [hz]; exact Finset.mem_singleton_self z
    exact (Finset.mem_filter.1 this).2
  have hzne : ∀ x, x ≠ z → D x ≠ 0 := fun x hx h => hx (by
    have : x ∈ Finset.univ.filter fun x => D x = 0 := Finset.mem_filter.2 ⟨Finset.mem_univ x, h⟩
    rwa [hz, Finset.mem_singleton] at this)
  -- translate it to `0`
  set D' : G → SignType := fun x => D (x + z) with hD'def
  have hD' : IsSDS (Fintype.card G - 1) lam D' := hD.translate z
  have h0 : D' 0 = 0 := by simp [D', hz0]
  have hne : ∀ x, x ≠ 0 → D' x ≠ 0 := fun x hx => hzne _ (fun h => hx (by
    simpa using congrArg (· - z) h))
  have hsum : ∑ x, (D' x : ℤ) = ∑ x, (D x : ℤ) :=
    sum_add_right (fun x => (D x : ℤ)) z
  -- symmetric: `μ ≡ 1 − n (mod 4)`
  have hm := hD'.two_sum_nInd
  have h4' : ((Fintype.card G : ℤ) - 2 * ∑ x, (D' x : ℤ) + lam) % 4 = 0 := by
    rw [hk] at hm
    omega
  have hsym := symm_of_oneZero hD' h0 hne h4'
  -- the matrix identities
  have hsq := hD'.sum_sq
  rw [hk] at hsq
  have hA2 := conv_mul_conv hD' hsym
  rw [hk] at hA2
  obtain ⟨a, b, hab⟩ := exists_trace_sub_eq (n := (((Fintype.card G : ℤ) - 1 - lam : ℤ) : ℝ))
    (lam := (lam : ℝ)) (by exact_mod_cast hn) hv hA2
    (conv_mul_ones D') (ones_mul_conv D') (by
      have : ((∑ x, (D' x : ℤ) : ℤ) : ℝ) ^ 2 =
          ((((Fintype.card G : ℤ) - 1 - lam : ℤ) + lam * Fintype.card G : ℤ) : ℝ) := by
        rw [← Int.cast_pow, hsq]
        push_cast
        ring
      rw [this]
      push_cast
      ring)
  rw [trace_conv h0, zero_sub] at hab
  rw [← hsum]
  exact eq_zero_or_of_sqrt hn hab

end Rule

/-! ### Rows -/

/-- A row `(v, v − 1, λ)` with sign sum `±s` breaks the one-zero rule: `n = v − 1 − λ > 0`,
`n ≡ 1 (mod 4)`, `s > 0`, `s² = n + λ v` (C1), and no `m ≤ s` has `m² = n` and `m ∣ s`. -/
def OneZeroRow (v : ℕ) (lam : ℤ) (s : ℕ) : Prop :=
  0 < (v : ℤ) - 1 - lam ∧ ((v : ℤ) - 1 - lam) % 4 = 1 ∧ 0 < s ∧
    (s : ℤ) * s = (v : ℤ) - 1 - lam + lam * v ∧
    ∀ m ∈ List.range (s + 1), (m : ℤ) * m ≠ (v : ℤ) - 1 - lam ∨ s % m ≠ 0

instance (v : ℕ) (lam : ℤ) (s : ℕ) : Decidable (OneZeroRow v lam s) := by
  unfold OneZeroRow; infer_instance

/-- No SDS on a group of order `v` for a row meeting `OneZeroRow`. -/
theorem not_hasSDS_of_oneZeroRow {G : Type*} [AddCommGroup G] [Fintype G] {k : ℕ} {lam : ℤ}
    {s : ℕ} (h : OneZeroRow (Fintype.card G) lam s) (hk : k + 1 = Fintype.card G) :
    ¬ HasSDS G k lam := by
  rintro ⟨D, hD⟩
  obtain ⟨hn, h4, hs0, hs, hm⟩ := h
  obtain rfl : k = Fintype.card G - 1 := by omega
  have hsq := hD.sum_sq
  have hk' : ((Fintype.card G - 1 : ℕ) : ℤ) = (Fintype.card G : ℤ) - 1 := by omega
  rw [hk'] at hsq
  have hss : (∑ x, (D x : ℤ)) * (∑ x, (D x : ℤ)) = (s : ℤ) * s := by
    linear_combination hsq - hs
  rcases hD.sum_eq_zero_or hn h4 with h0 | ⟨m, hmm, hdvd⟩
  · rw [h0, zero_mul] at hss
    have : (s : ℤ) = 0 := by nlinarith
    omega
  · have hds : m ∣ (s : ℤ) := by
      rcases mul_self_eq_mul_self_iff.1 hss with h1 | h1
      · rwa [← h1]
      · rw [← dvd_neg, ← h1]
        exact hdvd
    have hd : m.natAbs ∣ s := Int.natAbs_dvd_natAbs.2 hds
    have hle : m.natAbs ≤ s := Nat.le_of_dvd hs0 hd
    rcases hm m.natAbs (List.mem_range.2 (by omega)) with h1 | h1
    · apply h1
      rw [Int.natCast_natAbs, abs_mul_abs_self, hmm]
    · exact h1 (Nat.mod_eq_zero_of_dvd hd)

/-- `not_hasSDS_of_oneZeroRow` on a row `Grp ms`. -/
theorem not_hasSDS_of_oneZeroRow' {ms : List ℕ} {k : ℕ} {lam : ℤ} {s : ℕ}
    (h : OneZeroRow ms.prod lam s) (hk : k + 1 = ms.prod) (inst : Fintype (Grp ms)) :
    ¬ @HasSDS (Grp ms) _ inst k lam :=
  not_hasSDS_of_oneZeroRow (by rwa [Grp.card_eq]) (by rw [Grp.card_eq]; exact hk)

end OneZero

end SignedDifferenceSets

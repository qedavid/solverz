module

public import SignedDifferenceSets.TomographySquare
public import SignedDifferenceSets.MaDescent

/-!
# Coset ownership on a `Z_p × Z_p` Sylow part with `p² ∥ n` (G1e Angle 3, review R82)

`G = (ZMod p × ZMod p) × W`, `k − λ = p² n'`, `p` self-conjugate on `W`. A direction `j`
(`lineMap p j`) has line sums `ℓ_w(a)` in the coset `w`; they are `≡` mod `p` (Ma's step,
`lines_congr`) and have autocorrelation `p² n' [·= 0] + λ p` on `ZMod p × W` (`Chan`). On the
support `S` (cosets where `ℓ_w` is not constant) `corr 0 − corr t ≥ p²` (`gap_ge`), so
`|S| ≤ n'`; a difference of `S` met once makes a cross-correlation of two non-constant vectors
constant, impossible in `ℤ[ζ_p]` (`cross_const`); with `|S| = n'` the sums `σ` of `(ℓ − ℓ(0))/p`
have `σ² ≡ 1` and `Σ σ(w) σ(w + g) ≡ 0 (mod p)` (`Chan.sigma`). `SupportCert` (checked by
`supportB`) then leaves one coset, whose line sums `LocalOk` (checked by `localB`) pins down.
Rule A (`not_hasSDS_pigeon`): lines of both signs in each channel's coset, and `p + 1 > |W|`,
force two directions into one coset, where a `+1` line meets a `−1` line. Rule B
(`not_hasSDS_of_not_dvd`): all line sums `±p` there, so every coset is full, `0` or `±U`,
and `p² ∣ k`.
-/

@[expose] public section

open NumberField Polynomial Finset

namespace SignedDifferenceSets.CosetOwnership

variable {p : ℕ} [hp : Fact p.Prime]

open Tomography in
/-- `cross_const` in a `p`-th cyclotomic field `K`. -/
theorem cross_const_aux (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] (a b : ZMod p → ℤ)
    (h : ∀ t, ∑ j, a j * b (j + t) = ∑ j, a j * b j) :
    (∀ t, a t = a 0) ∨ (∀ t, b t = b 0) := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.out.one_lt.le
  set ζ := IsCyclotomicExtension.zeta p ℚ K
  have hζ : IsPrimitiveRoot ζ p := IsCyclotomicExtension.zeta_spec p ℚ K
  set z : 𝓞 K := hζ.toInteger with hzdef
  have hz : IsPrimitiveRoot z p := hζ.toInteger_isPrimitiveRoot
  set e : ZMod p → 𝓞 K := fun t => z ^ t.val with hedef
  have he (s t : ZMod p) : e (s + t) = e s * e t := pow_zmod_val_add hz.pow_eq_one s t
  have hgeom : ∑ i ∈ Finset.range p, z ^ i = 0 := hz.geom_sum_eq_zero hp.out.one_lt
  have hsum : ∑ t, e t = 0 := by
    rw [sum_zmod_eq_sum_range, ← hgeom]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [hedef, ZMod.val_cast_of_lt (Finset.mem_range.1 hi)]
  -- an integer vector with `Σ Y(t) ζ^t = 0` is constant
  have hconst : ∀ Y : ZMod p → ℤ, ∑ t, (Y t : 𝓞 K) * e t = 0 → ∀ t, Y t = Y 0 := by
    intro Y hY
    set last : ZMod p := ((p - 1 : ℕ) : ZMod p) with hlast
    have hrange : Finset.range p = Finset.range (p - 1 + 1) := by rw [hp1]
    have ha2 : ∑ t, (Y t : 𝓞 K) * e t =
        ∑ i ∈ Finset.range (p - 1), ((Y i - Y last : ℤ) : 𝓞 K) * z ^ i := by
      have h1 : ∑ t, (Y t : 𝓞 K) * e t =
          ∑ i ∈ Finset.range p, (Y (i : ZMod p) : 𝓞 K) * z ^ i := by
        rw [sum_zmod_eq_sum_range]
        refine Finset.sum_congr rfl fun i hi => ?_
        simp only [hedef, ZMod.val_cast_of_lt (Finset.mem_range.1 hi)]
      have h2 := hgeom
      rw [hrange, Finset.sum_range_succ] at h1 h2
      rw [h1, show z ^ (p - 1) = -∑ i ∈ Finset.range (p - 1), z ^ i by linear_combination h2]
      push_cast
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    set pb := hζ.integralPowerBasis with hpbdef
    have hdim : pb.dim = p - 1 := by rw [hζ.integralPowerBasis_dim, Nat.totient_prime hp.out]
    have hgen : pb.gen = z := hζ.integralPowerBasis_gen
    set g : Fin pb.dim → ℤ := fun i => Y (i : ℕ) - Y last with hgdef
    have hg : ∑ i, g i • pb.basis i = 0 := by
      rw [← hY, ha2]
      simp only [hgdef, PowerBasis.coe_basis, hgen, zsmul_eq_mul]
      rw [Fin.sum_univ_eq_sum_range (fun i => ((Y (i : ZMod p) - Y last : ℤ) : 𝓞 K) * z ^ i),
        hdim]
    have hli := Fintype.linearIndependent_iff.1 pb.basis.linearIndependent g hg
    have hall : ∀ t : ZMod p, Y t = Y last := by
      intro t
      rcases Nat.lt_or_ge t.val (p - 1) with ht | ht
      · have := hli ⟨t.val, by rw [hdim]; exact ht⟩
        simp only [hgdef, ZMod.natCast_zmod_val] at this
        linarith
      · have : t = last := by
          rw [hlast, ← ZMod.natCast_zmod_val t]
          congr 1
          have := ZMod.val_lt t
          omega
        rw [this]
    intro t
    rw [hall t, hall 0]
  set A : 𝓞 K := ∑ t, (a (-t) : 𝓞 K) * e t with hAdef
  set B : 𝓞 K := ∑ t, (b t : 𝓞 K) * e t with hBdef
  have hAB : B * A = ∑ g, ((∑ t, a t * b (t + g) : ℤ) : 𝓞 K) * e g := by
    have hA : A = ∑ t, (a t : 𝓞 K) * e (-t) :=
      Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ fun t => by simp
    rw [hA, hBdef, Finset.sum_mul_sum, Finset.sum_comm]
    have h2 (t : ZMod p) : ∑ s, (b s : 𝓞 K) * e s * ((a t : 𝓞 K) * e (-t)) =
        ∑ g, (a t : 𝓞 K) * b (t + g) * e g := by
      refine Fintype.sum_equiv (Equiv.subRight t) _ _ fun s => ?_
      have e1 : t + (s - t) = s := by abel
      have e2 : e s * e (-t) = e (s - t) := by rw [← he, sub_eq_add_neg]
      simp only [Equiv.subRight_apply, e1, ← e2]
      ring
    simp only [h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    push_cast
    rw [Finset.sum_mul]
  have h0 : B * A = 0 := by
    rw [hAB]
    simp only [h, ← Finset.mul_sum]
    rw [hsum, mul_zero]
  rcases mul_eq_zero.1 h0 with hB | hA
  · exact Or.inr (hconst b hB)
  · left
    have := hconst (fun t => a (-t)) hA
    intro t
    have h1 := this (-t)
    simp only [neg_neg, neg_zero] at h1
    exact h1

/-- Two integer vectors on `ZMod p` whose cross-correlation is constant: one is constant. -/
theorem cross_const (a b : ZMod p → ℤ) (h : ∀ t, ∑ j, a j * b (j + t) = ∑ j, a j * b j) :
    (∀ t, a t = a 0) ∨ (∀ t, b t = b 0) := by
  have : NeZero ((p : ℕ) : ℚ) := ⟨by exact_mod_cast hp.out.ne_zero⟩
  exact @cross_const_aux p hp (CyclotomicField p ℚ) _ _
    (CyclotomicField.isCyclotomicExtension p ℚ) a b h


/-- The cross-correlation of two vectors on `ZMod p` at `t`. -/
def corr {p : ℕ} [NeZero p] (a b : ZMod p → ℤ) (t : ZMod p) : ℤ := ∑ j, a j * b (j + t)


theorem sum_shift (b : ZMod p → ℤ) (t : ZMod p) : ∑ j, b (j + t) = ∑ j, b j :=
  Fintype.sum_equiv (Equiv.addRight t) _ _ fun _ => rfl


theorem corr_const_left {a : ZMod p → ℤ} (ha : ∀ t, a t = a 0) (b : ZMod p → ℤ) (t : ZMod p) :
    corr a b t = corr a b 0 := by
  simp only [corr, ha _, ← mul_sum, sum_shift, add_zero]


theorem corr_const_right (a : ZMod p → ℤ) {b : ZMod p → ℤ} (hb : ∀ t, b t = b 0) (t : ZMod p) :
    corr a b t = corr a b 0 := by
  simp only [corr, hb (_ + _)]


/-- `Σₜ corr a b t = (Σ a)(Σ b)`. -/
theorem sum_corr (a b : ZMod p → ℤ) : ∑ t, corr a b t = (∑ j, a j) * ∑ j, b j := by
  simp only [corr]
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.addLeft j) (fun i => b (j + i)) b fun _ => rfl


/-- `corr (c + p y) (c' + p y') t = p c c' + p c σ' + p c' σ + p² corr y y' t`. -/
theorem corr_affine (c c' : ℤ) (y y' : ZMod p → ℤ) (t : ZMod p) :
    corr (fun j => c + p * y j) (fun j => c' + p * y' j) t =
      p * c * c' + p * c * ∑ j, y' j + p * c' * ∑ j, y j + p ^ 2 * corr y y' t := by
  have h1 := sum_shift y' t
  simp only [corr]
  have e : ∀ j, (c + p * y j) * (c' + p * y' (j + t)) =
      c * c' + c * p * y' (j + t) + c' * p * y j + p ^ 2 * (y j * y' (j + t)) := fun j => by ring
  simp only [e, sum_add_distrib, ← mul_sum, h1, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  ring

/-- A vector `≡ const (mod p)` that is not constant has `corr 0 − corr t ≥ p²` at `t ≠ 0`. -/
theorem gap_ge {y : ZMod p → ℤ} (hc : ∀ a, (p : ℤ) ∣ y a - y 0) (hnc : ∃ a, y a ≠ y 0)
    {t : ZMod p} (ht : t ≠ 0) : (p : ℤ) ^ 2 ≤ corr y y 0 - corr y y t := by
  classical
  set d : ZMod p → ℤ := fun j => y j - y (j + t) with hd
  have h2 : 2 * (corr y y 0 - corr y y t) = ∑ j, d j ^ 2 := by
    have e0 : ∀ j, d j ^ 2 = y j ^ 2 - 2 * (y j * y (j + t)) + y (j + t) ^ 2 := fun j => by
      simp only [hd]; ring
    have e1 : ∑ j, y (j + t) ^ 2 = ∑ j, y j ^ 2 := sum_shift (fun j => y j ^ 2) t
    have e2 : corr y y 0 = ∑ j, y j ^ 2 := by simp only [corr, add_zero, sq]
    rw [sum_congr rfl fun j _ => e0 j, sum_add_distrib, sum_sub_distrib, ← mul_sum, e1, e2]
    simp only [corr]
    ring
  have hsum : ∑ j, d j = 0 := by
    simp only [hd]
    rw [sum_sub_distrib, sum_shift y t, sub_self]
  have hdvd : ∀ j, (p : ℤ) ∣ d j := fun j => by
    have := dvd_sub (hc j) (hc (j + t))
    simpa [hd] using this
  -- some difference is nonzero, else `y` has period `t`
  obtain ⟨j₀, hj₀⟩ : ∃ j, d j ≠ 0 := by
    by_contra hall
    push Not at hall
    have hper : ∀ m : ℕ, y (m * t) = y 0 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have := hall (m * t)
        simp only [hd, sub_eq_zero] at this
        rw [Nat.cast_succ, add_mul, one_mul, ← this, ih]
    obtain ⟨a, ha⟩ := hnc
    apply ha
    have : a = ((a * t⁻¹).val : ℕ) * t := by
      rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ ht, mul_one]
    rw [this, hper]
  obtain ⟨j₁, hj₁, hj₁'⟩ : ∃ j, j ≠ j₀ ∧ d j ≠ 0 := by
    by_contra hall
    push Not at hall
    have : ∑ j, d j = d j₀ := sum_eq_single j₀ (fun j _ hj => hall j hj) (by simp)
    exact hj₀ (this ▸ hsum)
  have hsq : ∀ j, d j ≠ 0 → (p : ℤ) ^ 2 ≤ d j ^ 2 := fun j hj => by
    obtain ⟨m, hm⟩ := hdvd j
    have hm0 : m ≠ 0 := by rintro rfl; rw [mul_zero] at hm; exact hj hm
    rw [hm, mul_pow]
    have h1 := Int.one_le_abs hm0
    have : 1 ≤ m ^ 2 := by rw [← sq_abs]; nlinarith
    exact le_mul_of_one_le_right (sq_nonneg _) this
  have hpair : d j₀ ^ 2 + d j₁ ^ 2 ≤ ∑ j, d j ^ 2 := by
    rw [← sum_pair (f := fun j => d j ^ 2) (Ne.symm hj₁)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => sq_nonneg _
  have := hsq j₀ hj₀
  have := hsq j₁ hj₁'
  linarith


/-! ### One direction: the cosets where its line sums are not constant -/

section Direction

variable {W : Type} [AddCommGroup W] [Fintype W] [DecidableEq W]

/-- The cosets where `ℓ` is not constant (the support of the channel). -/
def supp (ℓ : W → ZMod p → ℤ) : Finset W := univ.filter fun w => ∃ a, ℓ w a ≠ ℓ w 0

omit [AddCommGroup W] [DecidableEq W] in
theorem const_of_not_mem_supp {ℓ : W → ZMod p → ℤ} {w : W} (hw : w ∉ supp ℓ) (a : ZMod p) :
    ℓ w a = ℓ w 0 := by
  by_contra h
  exact hw (mem_filter.2 ⟨mem_univ _, a, h⟩)

/-- The sign pattern of `T ⊆ S` in `ZMod p`: `1` on `T`, `−1` on `S \ T`, `0` off `S`. -/
def sgn (p : ℕ) (S T : Finset W) (w : W) : ZMod p :=
  if w ∈ T then 1 else if w ∈ S then -1 else 0

/-- The support certificate on `W`: every `S` with `2 ≤ |S| ≤ n'` has a difference met once,
or `|S| = n'` and no sign pattern on `S` has `Σ s(w) s(w + g) = 0` in `ZMod p` for all `g ≠ 0`. -/
def SupportCert (p n' : ℕ) (W : Type) [AddCommGroup W] [Fintype W] [DecidableEq W] : Prop :=
  ∀ S : Finset W, 2 ≤ S.card → S.card ≤ n' →
    (∃ g : W, g ≠ 0 ∧ (S.filter fun w => w + g ∈ S).card = 1) ∨
    (S.card = n' ∧ ∀ T ⊆ S, ∃ g : W, g ≠ 0 ∧ ∑ w, sgn p S T w * sgn p S T (w + g) ≠ 0)

/-- The channel's equations: line sums `≡ const (mod p)` in each coset and autocorrelation
`p² n' [g = 0, t = 0] + μ` on `ZMod p × W`. -/
structure Chan (p : ℕ) [NeZero p] (n' : ℕ) (μ : ℤ) (ℓ : W → ZMod p → ℤ) : Prop where
  congr : ∀ w a, (p : ℤ) ∣ ℓ w a - ℓ w 0
  autocorr : ∀ g t, ∑ w, corr (ℓ w) (ℓ (w + g)) t =
    (if g = 0 ∧ t = 0 then (p : ℤ) ^ 2 * n' else 0) + μ

variable {ℓ : W → ZMod p → ℤ} {n' : ℕ} {μ : ℤ}

/-- `Σ_{w ∈ supp} (corr 0 − corr t) = p² n'` at `t ≠ 0`. -/
theorem Chan.gap_sum (h : Chan p n' μ ℓ) {t : ZMod p} (ht : t ≠ 0) :
    ∑ w ∈ supp ℓ, (corr (ℓ w) (ℓ w) 0 - corr (ℓ w) (ℓ w) t) = (p : ℤ) ^ 2 * n' := by
  have h0 := h.autocorr 0 0
  have h1 := h.autocorr 0 t
  simp only [add_zero, true_and, ↓reduceIte, ht, and_false, zero_add] at h0 h1
  rw [supp, sum_filter]
  rw [show (p : ℤ) ^ 2 * n' = ∑ w, (corr (ℓ w) (ℓ w) 0 - corr (ℓ w) (ℓ w) t) by
    rw [sum_sub_distrib, h0, h1]; ring]
  refine sum_congr rfl fun w _ => ?_
  split_ifs with hw
  · rfl
  · push Not at hw
    rw [corr_const_left hw (ℓ w) t, sub_self]

theorem one_ne_zero_zmod : (1 : ZMod p) ≠ 0 := by
  have : Fact (1 < p) := ⟨hp.out.one_lt⟩
  exact one_ne_zero

/-- At most `n'` cosets carry the channel. -/
theorem Chan.card_supp_le (h : Chan p n' μ ℓ) : (supp ℓ).card ≤ n' := by
  have hs := h.gap_sum (one_ne_zero_zmod (p := p))
  have hle : ∑ w ∈ supp ℓ, (p : ℤ) ^ 2 ≤ (p : ℤ) ^ 2 * n' := by
    rw [← hs]
    exact sum_le_sum fun w hw => gap_ge (h.congr w) (mem_filter.1 hw).2 one_ne_zero_zmod
  rw [sum_const, nsmul_eq_mul] at hle
  have hp2 : (0 : ℤ) < (p : ℤ) ^ 2 := by have := hp.out.pos; positivity
  have : ((supp ℓ).card : ℤ) ≤ n' := by nlinarith
  exact_mod_cast this

/-- The channel has a coset when `n' > 0`. -/
theorem Chan.supp_nonempty (h : Chan p n' μ ℓ) (hn : 0 < n') : (supp ℓ).Nonempty := by
  rw [nonempty_iff_ne_empty]
  intro he
  have hs := h.gap_sum (one_ne_zero_zmod (p := p))
  rw [he, sum_empty] at hs
  have : (0 : ℤ) < (p : ℤ) ^ 2 * n' := by have := hp.out.pos; positivity
  omega

/-- No difference of the support is met exactly once (the channel's coefficient there would be
a product of two nonzero elements of `ℤ[ζ_p]`). -/
theorem Chan.not_once (h : Chan p n' μ ℓ) {g : W} (hg : g ≠ 0) :
    ((supp ℓ).filter fun w => w + g ∈ supp ℓ).card ≠ 1 := by
  intro h1
  obtain ⟨w₀, hw₀⟩ := card_eq_one.1 h1
  have hm : w₀ ∈ (supp ℓ).filter fun w => w + g ∈ supp ℓ := by
    rw [hw₀]; exact mem_singleton_self _
  have hw₀S := (mem_filter.1 hm).1
  have hw₀g := (mem_filter.1 hm).2
  have hcon : ∀ t, corr (ℓ w₀) (ℓ (w₀ + g)) t = corr (ℓ w₀) (ℓ (w₀ + g)) 0 := by
    intro t
    have ht := h.autocorr g t
    have h0 := h.autocorr g 0
    simp only [hg, false_and, ↓reduceIte, zero_add] at ht h0
    have hd : ∑ w, (corr (ℓ w) (ℓ (w + g)) t - corr (ℓ w) (ℓ (w + g)) 0) = 0 := by
      rw [sum_sub_distrib, ht, h0, sub_self]
    rw [sum_eq_single w₀ (fun w _ hw => ?_) (by simp)] at hd
    · linarith
    · by_cases hS : w ∈ supp ℓ
      · have hS' : w + g ∉ supp ℓ := fun h' => hw (mem_singleton.1
          (hw₀ ▸ mem_filter.2 ⟨hS, h'⟩))
        rw [corr_const_right _ (fun a => const_of_not_mem_supp hS' a) t, sub_self]
      · rw [corr_const_left (fun a => const_of_not_mem_supp hS a), sub_self]
  rcases cross_const (ℓ w₀) (ℓ (w₀ + g)) (fun t => by
    have := hcon t; simp only [corr, add_zero] at this; exact this) with hc | hc
  · obtain ⟨a, ha⟩ := (mem_filter.1 hw₀S).2; exact ha (hc a)
  · obtain ⟨a, ha⟩ := (mem_filter.1 hw₀g).2; exact ha (hc a)

/-- The divided deviations `y = (ℓ − ℓ(0))/p`. -/
def dev (ℓ : W → ZMod p → ℤ) (w : W) (a : ZMod p) : ℤ := (ℓ w a - ℓ w 0) / p

theorem Chan.eq_dev (h : Chan p n' μ ℓ) (w : W) :
    ℓ w = fun a => ℓ w 0 + p * dev ℓ w a := by
  funext a
  rw [dev, Int.mul_ediv_cancel' (h.congr w a)]
  ring

/-- With `n'` cosets every coset's sum `σ` of `y` has `σ² ≡ 1`, and
`Σ σ(w) σ(w + g) ≡ 0 (mod p)` at `g ≠ 0`. -/
theorem Chan.sigma (h : Chan p n' μ ℓ) (hcard : (supp ℓ).card = n') :
    (∀ w ∈ supp ℓ, ((∑ a, dev ℓ w a : ℤ) : ZMod p) ^ 2 = 1) ∧
    (∀ w ∉ supp ℓ, ((∑ a, dev ℓ w a : ℤ) : ZMod p) = 0) ∧
    (∀ g : W, g ≠ 0 → ∑ w, ((∑ a, dev ℓ w a : ℤ) : ZMod p) *
      ((∑ a, dev ℓ (w + g) a : ℤ) : ZMod p) = 0) := by
  classical
  have hp2 : (0 : ℤ) < (p : ℤ) ^ 2 := by have := hp.out.pos; positivity
  set σ : W → ℤ := fun w => ∑ a, dev ℓ w a with hσ
  have haff (w w' : W) (t : ZMod p) : corr (ℓ w) (ℓ w') t =
      p * ℓ w 0 * ℓ w' 0 + p * ℓ w 0 * σ w' + p * ℓ w' 0 * σ w +
        p ^ 2 * corr (dev ℓ w) (dev ℓ w') t := by
    have e := corr_affine (ℓ w 0) (ℓ w' 0) (dev ℓ w) (dev ℓ w') t
    rw [← h.eq_dev w, ← h.eq_dev w'] at e
    exact e
  refine ⟨fun w hw => ?_, fun w hw => ?_, fun g hg => ?_⟩
  · -- every gap is exactly `p²`
    have hexact : ∀ t, t ≠ 0 → corr (ℓ w) (ℓ w) 0 - corr (ℓ w) (ℓ w) t = (p : ℤ) ^ 2 := by
      intro t ht
      have hs := h.gap_sum ht
      have hz : ∑ v ∈ supp ℓ, (corr (ℓ v) (ℓ v) 0 - corr (ℓ v) (ℓ v) t - (p : ℤ) ^ 2) = 0 := by
        rw [sum_sub_distrib, hs, sum_const, hcard, nsmul_eq_mul]; ring
      have := (sum_eq_zero_iff_of_nonneg fun v hv => sub_nonneg.2
        (gap_ge (h.congr v) (mem_filter.1 hv).2 ht)).1 hz w hw
      linarith
    have hsum : ∑ t, (corr (ℓ w) (ℓ w) 0 - corr (ℓ w) (ℓ w) t) = ((p : ℤ) - 1) * p ^ 2 := by
      rw [← sum_erase_add _ _ (mem_univ (0 : ZMod p)), sub_self, add_zero,
        sum_congr rfl fun t ht => hexact t (ne_of_mem_erase ht), sum_const, card_erase_of_mem
          (mem_univ _), card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_sub hp.out.one_le]
      ring
    rw [sum_sub_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul, sum_corr] at hsum
    have e1 := haff w w 0
    have e2 : ∑ a, ℓ w a = p * ℓ w 0 + p * σ w := by
      conv_lhs => rw [h.eq_dev w]
      simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, ZMod.card, nsmul_eq_mul, hσ]
    rw [e1, e2] at hsum
    have key : (p : ℤ) * corr (dev ℓ w) (dev ℓ w) 0 - σ w ^ 2 = p - 1 := by
      have : (p : ℤ) ^ 2 * ((p : ℤ) * corr (dev ℓ w) (dev ℓ w) 0 - σ w ^ 2 - (p - 1)) = 0 := by
        linear_combination hsum
      rcases mul_eq_zero.1 this with h0 | h0
      · exact absurd h0 hp2.ne'
      · linarith
    have e : σ w ^ 2 = 1 + p * (corr (dev ℓ w) (dev ℓ w) 0 - 1) := by linarith
    have : ((σ w ^ 2 : ℤ) : ZMod p) = 1 := by
      rw [e]
      push_cast
      rw [ZMod.natCast_self]
      ring
    push_cast at this
    exact this
  · have : ∀ a, dev ℓ w a = 0 := fun a => by
      rw [dev, const_of_not_mem_supp hw a, sub_self, Int.zero_ediv]
    simp [this]
  · -- `F(t) = Σ_w corr (y w) (y (w + g)) t` is constant in `t`
    set F : ZMod p → ℤ := fun t => ∑ w, corr (dev ℓ w) (dev ℓ (w + g)) t with hF
    set E : ℤ := ∑ w, (p * ℓ w 0 * ℓ (w + g) 0 + p * ℓ w 0 * σ (w + g) +
      p * ℓ (w + g) 0 * σ w) with hE
    have hFt : ∀ t, (p : ℤ) ^ 2 * F t = μ - E := by
      intro t
      have := h.autocorr g t
      simp only [hg, false_and, ↓reduceIte, zero_add] at this
      rw [← this, hF, hE, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun w _ => ?_
      rw [haff]
      ring
    have hF0 : ∀ t, F t = F 0 := fun t => by
      have := hFt t
      rw [← hFt 0] at this
      exact mul_left_cancel₀ hp2.ne' this
    have hsumF : ∑ t, F t = ∑ w, σ w * σ (w + g) := by
      rw [hF, sum_comm]
      exact sum_congr rfl fun w _ => sum_corr _ _
    rw [sum_congr rfl fun t _ => hF0 t, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
      at hsumF
    have : ((∑ w, σ w * σ (w + g) : ℤ) : ZMod p) = 0 := by
      rw [← hsumF]; push_cast; rw [ZMod.natCast_self, zero_mul]
    push_cast at this
    exact this

/-- With the support certificate the channel lives on exactly one coset. -/
theorem Chan.supp_eq_singleton (h : Chan p n' μ ℓ) (hcert : SupportCert p n' W) {w : W}
    (hw : w ∈ supp ℓ) : supp ℓ = {w} := by
  classical
  have hle := h.card_supp_le
  by_cases h2 : 2 ≤ (supp ℓ).card
  · exfalso
    rcases hcert _ h2 hle with ⟨g, hg, h1⟩ | ⟨hc, hT⟩
    · exact h.not_once hg h1
    · obtain ⟨hsq, hzero, hcorr⟩ := h.sigma hc
      set s : W → ZMod p := fun w => ((∑ a, dev ℓ w a : ℤ) : ZMod p) with hs
      set T := (supp ℓ).filter fun w => s w = 1 with hTdef
      obtain ⟨g, hg, hne⟩ := hT T (filter_subset _ _)
      apply hne
      have e : ∀ v, sgn p (supp ℓ) T v = s v := by
        intro v
        unfold sgn
        by_cases hvT : v ∈ T
        · simp only [hvT, ↓reduceIte]; exact ((mem_filter.1 hvT).2).symm
        · simp only [hvT, ↓reduceIte]
          by_cases hvS : v ∈ supp ℓ
          · simp only [hvS, ↓reduceIte]
            have h1 : s v ≠ 1 := fun h' => hvT (mem_filter.2 ⟨hvS, h'⟩)
            have h2 : (s v - 1) * (s v + 1) = 0 := by
              have := hsq v hvS
              linear_combination this
            rcases mul_eq_zero.1 h2 with h3 | h3
            · exact absurd (sub_eq_zero.1 h3) h1
            · exact (eq_neg_of_add_eq_zero_left h3).symm
          · simp only [hvS, ↓reduceIte]; exact (hzero v hvS).symm
      simp only [e]
      exact hcorr g hg
  · have h1 : (supp ℓ).card ≤ 1 := by omega
    obtain ⟨x, hx⟩ := card_le_one_iff_subset_singleton.1 h1
    have hxw : w = x := mem_singleton.1 (hx hw)
    subst hxw
    exact Subset.antisymm hx (singleton_subset_iff.2 hw)

/-- On its one coset the channel's gaps are `p² n'`. -/
theorem Chan.gap_single (h : Chan p n' μ ℓ) {w : W} (hS : supp ℓ = {w}) {t : ZMod p}
    (ht : t ≠ 0) : corr (ℓ w) (ℓ w) 0 - corr (ℓ w) (ℓ w) t = (p : ℤ) ^ 2 * n' := by
  have := h.gap_sum ht
  rwa [hS, sum_singleton] at this

end Direction

/-! ### The setting `G = (ZMod p × ZMod p) × W` -/

section Setting

open Tomography

variable {W : Type} [AddCommGroup W] [Fintype W] [DecidableEq W]

/-- Direction `j`: `(u, w) ↦ (lineMap p j u, w)`. -/
def dir (p : ℕ) (W : Type) [AddCommGroup W] (j : ℕ) : (ZMod p × ZMod p) × W →+ ZMod p × W :=
  (lineMap p j).prodMap (AddMonoidHom.id W)

/-- The line sums of direction `j` in the coset `w`. -/
def lines (D : (ZMod p × ZMod p) × W → SignType) (j : ℕ) (w : W) (a : ZMod p) : ℤ :=
  contract (dir p W j) D (a, w)

/-- A direction's line sums, when the channel's gaps are `p² n'` (`LocalOk p n' Q`). -/
def LocalOk (p n' : ℕ) [NeZero p] (Q : (ZMod p → ℤ) → Prop) : Prop :=
  ∀ ℓ : ZMod p → ℤ, (∀ a, |ℓ a| ≤ p) → (∀ a, (p : ℤ) ∣ ℓ a - ℓ 0) →
    (∀ t, t ≠ 0 → corr ℓ ℓ 0 - corr ℓ ℓ t = (p : ℤ) ^ 2 * n') → Q ℓ

/-- A line of sum `p` and one of sum `−p`. -/
def BothSigns (p : ℕ) (ℓ : ZMod p → ℤ) : Prop := ∃ a b, ℓ a = p ∧ ℓ b = -p

/-- Every line has sum `±p`. -/
def AllSigns (p : ℕ) (ℓ : ZMod p → ℤ) : Prop := ∀ a, ℓ a = p ∨ ℓ a = -p

omit hp [Fintype W] [DecidableEq W] in
theorem dir_surjective (j : ℕ) : Function.Surjective (dir p W j) := fun ⟨a, w⟩ => by
  obtain ⟨u, hu⟩ := lineMap_surjective p j a
  exact ⟨(u, w), by simp [dir, hu]⟩

omit [AddCommGroup W] [DecidableEq W] in
theorem card_eq : Fintype.card ((ZMod p × ZMod p) × W) = p * Fintype.card (ZMod p × W) := by
  simp only [Fintype.card_prod, ZMod.card]; ring

theorem card_fibre_dir (j : ℕ) (h : ZMod p × W) : (fibre (dir p W j) h).card = p :=
  card_fibre_eq (dir_surjective j) card_eq h

theorem abs_lines_le (D : (ZMod p × ZMod p) × W → SignType) (j : ℕ) (w : W) (a : ZMod p) :
    |lines D j w a| ≤ p := by
  have := abs_contract_le (dir p W j) D (a, w)
  rwa [card_fibre_dir] at this

/-- Ma's step on a direction: its line sums in a coset are congruent mod `p`. -/
theorem lines_congr {k i : ℕ} {lam : ℤ} {D : (ZMod p × ZMod p) × W → SignType}
    (hD : IsSDS k lam D) (hn : (p : ℤ) ^ 2 ∣ (k : ℤ) - lam) (hi : 0 < i)
    (hc : ∀ x : W, p ^ i • x = -x) (hcert : CycloFacts p 1) (j : ℕ) (w : W) (a : ZMod p) :
    (p : ℤ) ∣ lines D j w a - lines D j w 0 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have key : ∀ (m : ℕ) (_ : m = 1 * p) [NeZero m] (φ : (ZMod p × ZMod p) × W →+ ZMod m × W),
      Function.Surjective φ →
      Fintype.card ((ZMod p × ZMod p) × W) = p * Fintype.card (ZMod m × W) →
      ∀ x w, (p : ℤ) ∣ contract φ D (x + 1, w) - contract φ D (x, w) := by
    intro m hm
    subst hm
    intro _ φ hφ hcard x w
    have h := Ma.dvd_contract_sub (r := 1) (e := 2) (b := 1) (c := p) hφ hcard one_pos hi hc hn
      (by norm_num) hcert hD x w
    simpa using h
  have step := key p (one_mul p).symm (dir p W j) (dir_surjective j) card_eq
  have hind : ∀ t : ℕ, (p : ℤ) ∣ lines D j w (t : ZMod p) - lines D j w 0 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have e : lines D j w ((t + 1 : ℕ) : ZMod p) - lines D j w 0 =
          (contract (dir p W j) D ((t : ZMod p) + 1, w) -
            contract (dir p W j) D ((t : ZMod p), w)) + (lines D j w t - lines D j w 0) := by
        unfold lines; push_cast; ring
      rw [e]
      exact dvd_add (step _ w) ih
  have := hind a.val
  rwa [ZMod.natCast_zmod_val] at this

/-- A direction of an SDS with `k − λ = p² n'` is a channel. -/
theorem chan_lines {k i n' : ℕ} {lam : ℤ} {D : (ZMod p × ZMod p) × W → SignType}
    (hD : IsSDS k lam D) (hn : (k : ℤ) - lam = p ^ 2 * n') (hi : 0 < i)
    (hc : ∀ x : W, p ^ i • x = -x) (hcert : CycloFacts p 1) (j : ℕ) :
    Chan p n' (lam * p) (lines D j) where
  congr := lines_congr hD ⟨n', hn⟩ hi hc hcert j
  autocorr g t := by
    have hsum : ∑ w, corr (lines D j w) (lines D j (w + g)) t = ∑ h : ZMod p × W,
        contract (dir p W j) D h * contract (dir p W j) D (h + (t, g)) := by
      rw [Fintype.sum_prod_type, sum_comm]
      rfl
    rw [hsum]
    by_cases h0 : g = 0 ∧ t = 0
    · obtain ⟨rfl, rfl⟩ := h0
      have := hD.contract_sq (dir p W j)
      rw [card_fibre_dir] at this
      simp only [Prod.mk_zero_zero, add_zero, this, and_self, ↓reduceIte]
      rw [Nat.cast_sub hp.out.one_le]
      push_cast
      linear_combination hn
    · rw [hD.contract_autocorr _ _ (fun h => h0 ⟨congrArg Prod.snd h, congrArg Prod.fst h⟩),
        card_fibre_dir]
      simp only [h0, ↓reduceIte]
      ring

omit [Fintype W] in
/-- A fibre whose sum is its size is all `1`. -/
theorem eq_one_of_contract {G H : Type} [AddCommGroup G] [Fintype G] [AddCommGroup H]
    [DecidableEq H] {φ : G →+ H} {D : G → SignType} {h : H}
    (hc : contract φ D h = (fibre φ h).card) {x : G} (hx : φ x = h) : (D x : ℤ) = 1 := by
  have hz : ∑ y ∈ fibre φ h, (1 - (D y : ℤ)) = 0 := by
    rw [sum_sub_distrib, sum_const, nsmul_one]
    change _ - contract φ D h = 0
    rw [hc, sub_self]
  have hx' : x ∈ fibre φ h := mem_filter.2 ⟨mem_univ _, hx⟩
  have := (sum_eq_zero_iff_of_nonneg fun y _ => by
    cases D y <;> simp).1 hz x hx'
  linarith

omit [Fintype W] in
/-- A fibre whose sum is minus its size is all `−1`. -/
theorem eq_neg_one_of_contract {G H : Type} [AddCommGroup G] [Fintype G] [AddCommGroup H]
    [DecidableEq H] {φ : G →+ H} {D : G → SignType} {h : H}
    (hc : contract φ D h = -(fibre φ h).card) {x : G} (hx : φ x = h) : (D x : ℤ) = -1 := by
  have hz : ∑ y ∈ fibre φ h, (1 + (D y : ℤ)) = 0 := by
    rw [sum_add_distrib, sum_const, nsmul_one]
    change _ + contract φ D h = 0
    rw [hc, add_neg_cancel]
  have hx' : x ∈ fibre φ h := mem_filter.2 ⟨mem_univ _, hx⟩
  have := (sum_eq_zero_iff_of_nonneg fun y _ => by
    cases D y <;> simp).1 hz x hx'
  linarith

/-- Two lines of different directions meet. -/
theorem exists_meet {j j' : ℕ} (hj : j ≤ p) (hj' : j' ≤ p) (hne : j ≠ j') (a b : ZMod p) :
    ∃ u, lineMap p j u = a ∧ lineMap p j' u = b := by
  set f : ZMod p × ZMod p → ZMod p × ZMod p := fun u => (lineMap p j u, lineMap p j' u)
  have hinj : Function.Injective f := by
    intro u v huv
    simp only [f, Prod.mk.injEq] at huv
    by_contra h
    have hz : u - v ≠ 0 := sub_ne_zero.2 h
    have h1 := card_lines_eq_one hz
    have hm : ({j, j'} : Finset ℕ) ⊆ (range (p + 1)).filter fun i => lineMap p i (u - v) = 0 := by
      intro i hi
      rcases mem_insert.1 hi with rfl | hi
      · exact mem_filter.2 ⟨mem_range.2 (by omega), by rw [map_sub, huv.1, sub_self]⟩
      · rw [mem_singleton.1 hi]
        exact mem_filter.2 ⟨mem_range.2 (by omega), by rw [map_sub, huv.2, sub_self]⟩
    have := card_le_card hm
    rw [card_pair hne, h1] at this
    omega
  obtain ⟨u, hu⟩ := (Finite.injective_iff_surjective.1 hinj) (a, b)
  exact ⟨u, congrArg Prod.fst hu, congrArg Prod.snd hu⟩

/-- In one coset a line of sum `p` and a line of sum `−p` of different directions conflict. -/
theorem lines_conflict (D : (ZMod p × ZMod p) × W → SignType) {j j' : ℕ} (hj : j ≤ p)
    (hj' : j' ≤ p) (hne : j ≠ j') {w : W} {a b : ZMod p} (ha : lines D j w a = p)
    (hb : lines D j' w b = -p) : False := by
  obtain ⟨u, hu, hu'⟩ := exists_meet hj hj' hne a b
  have h1 := eq_one_of_contract (φ := dir p W j) (h := (a, w)) (x := (u, w))
    (by rw [card_fibre_dir]; exact ha) (by simp [dir, hu])
  have h2 := eq_neg_one_of_contract (φ := dir p W j') (h := (b, w)) (x := (u, w))
    (by rw [card_fibre_dir]; exact hb) (by simp [dir, hu'])
  rw [h1] at h2
  norm_num at h2

/-- S8 at `n = 4p²`, rule A: when every channel of `(p, W, n')` is one coset with lines of both
signs, the `p + 1` directions need `p + 1` distinct cosets. -/
theorem not_hasSDS_pigeon {k i n' : ℕ} {lam : ℤ} (hn : (k : ℤ) - lam = p ^ 2 * n')
    (hn' : 0 < n') (hi : 0 < i) (hc : ∀ x : W, p ^ i • x = -x) (hcert : CycloFacts p 1)
    (hsc : SupportCert p n' W) (hloc : LocalOk p n' (BothSigns p))
    (hW : Fintype.card W < p + 1) : ¬ HasSDS ((ZMod p × ZMod p) × W) k lam := by
  classical
  rintro ⟨D, hD⟩
  have hch := fun j => chan_lines (W := W) hD hn hi hc hcert j
  set f : ℕ → W := fun j => ((hch j).supp_nonempty hn').choose with hf
  have hmem : ∀ j, f j ∈ supp (lines D j) := fun j => ((hch j).supp_nonempty hn').choose_spec
  have hboth : ∀ j, BothSigns p (lines D j (f j)) := fun j =>
    hloc _ (abs_lines_le D j _) ((hch j).congr _) fun t ht =>
      (hch j).gap_single ((hch j).supp_eq_singleton hsc (hmem j)) ht
  obtain ⟨x, hx, y, hy, hxy, hfxy⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := range (p + 1)) (t := (univ : Finset W)) (by rwa [card_range, card_univ])
    (f := f) (fun _ _ => mem_univ _)
  obtain ⟨a, -, ha, -⟩ := hboth x
  obtain ⟨-, b, -, hb⟩ := hboth y
  rw [hfxy] at ha
  exact lines_conflict D (by have := mem_range.1 hx; omega) (by have := mem_range.1 hy; omega)
    hxy ha hb

/-- The line sums of the slice of a coset. -/
theorem contract_slice (D : (ZMod p × ZMod p) × W → SignType) (j : ℕ) (w : W) (a : ZMod p) :
    contract (lineMap p j) (fun u => D (u, w)) a = lines D j w a := by
  unfold lines contract
  refine sum_nbij' (fun x => (x, w)) (fun y => y.1) (fun x hx => ?_) (fun y hy => ?_)
    (fun x _ => rfl) (fun y hy => ?_) (fun x _ => rfl)
  · simp only [mem_filter, mem_univ, true_and] at hx ⊢
    simp [dir, hx]
  · simp only [mem_filter, mem_univ, true_and] at hy ⊢
    have h' : (lineMap p j y.1, y.2) = (a, w) := hy
    exact congrArg Prod.fst h'
  · simp only [mem_filter, mem_univ, true_and] at hy
    have h' : (lineMap p j y.1, y.2) = (a, w) := hy
    exact Prod.ext rfl (congrArg Prod.snd h').symm

/-- S8 at `n = 4p²`, rule B: when every channel is one coset all of whose lines have sum `±p`,
each coset is `0`, `±U` or full, so `p² ∣ k`. -/
theorem sq_dvd_k {k i n' : ℕ} {lam : ℤ} {D : (ZMod p × ZMod p) × W → SignType}
    (hD : IsSDS k lam D) (hn : (k : ℤ) - lam = p ^ 2 * n') (hi : 0 < i)
    (hc : ∀ x : W, p ^ i • x = -x) (hcert : CycloFacts p 1) (hsc : SupportCert p n' W)
    (hloc : LocalOk p n' (AllSigns p)) : (p : ℤ) ^ 2 ∣ k := by
  classical
  have hch := fun j => chan_lines (W := W) hD hn hi hc hcert j
  rw [← hD.sum_abs, Fintype.sum_prod_type, sum_comm]
  refine dvd_sum fun w _ => ?_
  by_cases hS : ∃ j, w ∈ supp (lines D j)
  · obtain ⟨j, hj⟩ := hS
    have hall : AllSigns p (lines D j w) :=
      hloc _ (abs_lines_le D j w) ((hch j).congr w) fun t ht =>
        (hch j).gap_single ((hch j).supp_eq_singleton hsc hj) ht
    have hone : ∀ u, |((D (u, w) : SignType) : ℤ)| = 1 := by
      intro u
      rcases hall (lineMap p j u) with h | h
      · rw [eq_one_of_contract (φ := dir p W j) (h := (lineMap p j u, w)) (x := (u, w))
          (by rw [card_fibre_dir]; exact h) (by simp [dir])]
        simp
      · rw [eq_neg_one_of_contract (φ := dir p W j) (h := (lineMap p j u, w)) (x := (u, w))
          (by rw [card_fibre_dir]; exact h) (by simp [dir])]
        simp
    rw [sum_congr rfl fun u _ => hone u, sum_const, card_univ, Fintype.card_prod, ZMod.card]
    simp [sq]
  · push Not at hS
    have hconst : ∀ g : ZMod p × ZMod p, (D (g, w) : ℤ) = D (0, w) := by
      have e : ∀ g : ZMod p × ZMod p, p * (D (g, w) : ℤ) =
          ∑ j ∈ range (p + 1), lines D j w 0 - ∑ y, (D (y, w) : ℤ) := by
        intro g
        have := sum_contract_lines (fun u => D (u, w)) g
        simp only [contract_slice] at this
        rw [sum_congr rfl fun j _ => const_of_not_mem_supp (hS j) _] at this
        linarith
      intro g
      have h1 := e g
      rw [← e 0] at h1
      exact mul_left_cancel₀ (by exact_mod_cast hp.out.ne_zero) h1
    rw [sum_congr rfl fun g _ => by rw [hconst g], sum_const, card_univ, Fintype.card_prod,
      ZMod.card, nsmul_eq_mul]
    exact ⟨|(D (0, w) : ℤ)|, by push_cast; ring⟩

/-- Rule B: no SDS when `p² ∤ k`. -/
theorem not_hasSDS_of_not_dvd {k i n' : ℕ} {lam : ℤ} (hn : (k : ℤ) - lam = p ^ 2 * n')
    (hi : 0 < i) (hc : ∀ x : W, p ^ i • x = -x) (hcert : CycloFacts p 1)
    (hsc : SupportCert p n' W) (hloc : LocalOk p n' (AllSigns p)) (hk : ¬ p ^ 2 ∣ k) :
    ¬ HasSDS ((ZMod p × ZMod p) × W) k lam := by
  rintro ⟨D, hD⟩
  have h2 : ((p ^ 2 : ℕ) : ℤ) ∣ (k : ℤ) := by exact_mod_cast sq_dvd_k hD hn hi hc hcert hsc hloc
  exact hk (Int.natCast_dvd_natCast.1 h2)

end Setting

/-! ### The certificates as list checks -/

section Lists

variable {W : Type} [AddCommGroup W] [Fintype W] [DecidableEq W]

/-- Some `g ≠ 0` is a difference of `L` met once. -/
def onceB (els L : List W) : Bool :=
  els.any fun g => g != 0 && (L.filter fun w => L.contains (w + g)).length == 1

/-- The sign pattern of `T ⊆ L`. -/
def sgnL (p : ℕ) (L T : List W) (w : W) : ZMod p :=
  if T.contains w then 1 else if L.contains w then -1 else 0

/-- Every sign pattern on `L` has some `g ≠ 0` with `Σ s(w) s(w + g) ≠ 0`. -/
def signsB (p : ℕ) (els L : List W) : Bool :=
  L.sublists.all fun T => els.any fun g =>
    g != 0 && (els.map fun w => sgnL p L T w * sgnL p L T (w + g)).sum != 0

/-- `SupportCert` as a check over the sublists of `els` (all of `W`, no repeats). -/
def supportB (p n' : ℕ) (els : List W) : Bool :=
  (List.range (n' + 1)).all fun m => decide (m < 2) ||
    (els.sublistsLen m).all fun L => onceB els L || (m == n' && signsB p els L)

theorem supportCert_of_supportB {n' : ℕ} {els : List W} (hnd : els.Nodup) (hall : ∀ w, w ∈ els)
    (h : supportB p n' els = true) : SupportCert p n' W := by
  classical
  intro S h2 hle
  set L := els.filter fun w => decide (w ∈ S) with hL
  have hLnd : L.Nodup := hnd.filter _
  have hLmem : ∀ w, w ∈ L ↔ w ∈ S := fun w => by simp [hL, hall]
  have hLfs : L.toFinset = S := Finset.ext fun w => by simp [hLmem]
  have hLlen : L.length = S.card := by rw [← hLfs, List.toFinset_card_of_nodup hLnd]
  have hLsub : L ∈ els.sublistsLen S.card := List.mem_sublistsLen.2 ⟨List.filter_sublist, hLlen⟩
  have hm := List.all_eq_true.1 h S.card (List.mem_range.2 (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq, show ¬ S.card < 2 by omega, false_or] at hm
  have hLc := List.all_eq_true.1 hm L hLsub
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hLc
  rcases hLc with h1 | ⟨hcn, hs⟩
  · left
    obtain ⟨g, -, hg⟩ := List.any_eq_true.1 h1
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hg
    refine ⟨g, hg.1, ?_⟩
    rw [← hg.2]
    have hfnd : (L.filter fun w => L.contains (w + g)).Nodup := hLnd.filter _
    rw [← List.toFinset_card_of_nodup hfnd]
    congr 1
    ext w
    simp [hLmem]
  · right
    refine ⟨hcn, fun T hT => ?_⟩
    set TL := L.filter fun w => decide (w ∈ T) with hTL
    have hTLs : TL ∈ L.sublists := List.mem_sublists.2 List.filter_sublist
    obtain ⟨g, -, hg⟩ := List.any_eq_true.1 (List.all_eq_true.1 hs TL hTLs)
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hg
    refine ⟨g, hg.1, ?_⟩
    have e : ∀ w, sgnL p L TL w = sgn p S T w := by
      intro w
      unfold sgnL sgn
      by_cases hw : w ∈ T
      · have h1 : w ∈ TL := by
          rw [hTL, List.mem_filter]; exact ⟨(hLmem w).2 (hT hw), by simpa using hw⟩
        simp [h1, hw]
      · have h1 : w ∉ TL := by rw [hTL, List.mem_filter]; simp [hw]
        by_cases hw' : w ∈ S
        · have h2 : w ∈ L := (hLmem w).2 hw'
          simp [h1, h2, hw, hw']
        · have h2 : w ∉ L := fun h => hw' ((hLmem w).1 h)
          simp [h1, h2, hw, hw']
    have hsum : ∑ w, sgn p S T w * sgn p S T (w + g) =
        (els.map fun w => sgnL p L TL w * sgnL p L TL (w + g)).sum := by
      rw [← List.sum_toFinset _ hnd]
      have : els.toFinset = univ := Finset.eq_univ_of_forall fun w => List.mem_toFinset.2 (hall w)
      rw [this]
      exact sum_congr rfl fun w _ => by rw [e, e]
    rw [hsum]
    exact hg.2

end Lists

section Local

open Tomography

/-- All integer lists of length `m` with entries in `[−2, 2]`. -/
def box2 : ℕ → List (List ℤ)
  | 0 => [[]]
  | m + 1 => (box2 m).flatMap fun v => [-2, -1, 0, 1, 2].map fun x => x :: v

theorem mem_box2 : ∀ (m : ℕ) (v : List ℤ), v.length = m → (∀ x ∈ v, -2 ≤ x ∧ x ≤ 2) →
    v ∈ box2 m
  | 0, v, hl, _ => by rw [List.length_eq_zero_iff.1 hl]; simp [box2]
  | m + 1, [], hl, _ => by simp at hl
  | m + 1, x :: v, hl, hb => by
    simp only [box2, List.mem_flatMap, List.mem_map]
    refine ⟨v, mem_box2 m v (by simpa using hl) (fun y hy => hb y (by simp [hy])), x, ?_, rfl⟩
    have := hb x (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega

/-- The autocorrelation of a list read on `ZMod p`. -/
def lcorr (p : ℕ) (v : List ℤ) (t : ℕ) : ℤ :=
  sumTo (fun j => v.getD j 0 * v.getD ((j + t) % p) 0) p

/-- Lists `0 :: v`, `v ∈ box2 m`, with gaps `n'` at every `t ≠ 0` (`p = m + 1`) pass `q`. -/
def localB (p m n' : ℕ) (q : List ℤ → Bool) : Bool :=
  (box2 m).all fun v =>
    !(allTo (fun t => t == 0 || lcorr p (0 :: v) 0 - lcorr p (0 :: v) t == n') p) || q (0 :: v)

/-- Some pair of entries differs by `2`. -/
def qBoth (v : List ℤ) : Bool := v.any fun x => v.any fun z => x - z == 2

/-- Two values differing by `2` and nothing else. -/
def qAll (v : List ℤ) : Bool :=
  v.any fun x => v.any fun z => x - z == 2 && v.all fun u => u == x || u == z

theorem lcorr_vecOf (y : ZMod p → ℤ) {t : ℕ} :
    lcorr p (vecOf p y) t = corr y y (t : ZMod p) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rw [lcorr, sumTo_eq, corr, sum_zmod_eq_sum_range]
  refine sum_congr rfl fun j hj => ?_
  rw [vecOf_getD _ (mem_range.1 hj), vecOf_getD _ (Nat.mod_lt _ hp.out.pos), ZMod.natCast_mod]
  push_cast
  rfl

/-- The core of the local check: a vector meeting `LocalOk`'s hypotheses has its divided
deviations `y` in the box, `y 0 = 0`, and `q (vecOf p y)`. -/
theorem local_core {m n' : ℕ} (hm : p = m + 1) {q : List ℤ → Bool}
    (h : localB p m n' q = true) {ℓ : ZMod p → ℤ} (hb : ∀ a, |ℓ a| ≤ p)
    (hc : ∀ a, (p : ℤ) ∣ ℓ a - ℓ 0)
    (hg : ∀ t, t ≠ 0 → corr ℓ ℓ 0 - corr ℓ ℓ t = (p : ℤ) ^ 2 * n') :
    ∃ y : ZMod p → ℤ, (∀ a, ℓ a = ℓ 0 + p * y a) ∧ q (vecOf p y) = true := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
  set y : ZMod p → ℤ := fun a => (ℓ a - ℓ 0) / p with hy
  have hℓ : ∀ a, ℓ a = ℓ 0 + p * y a := fun a => by
    rw [hy]; simp only; rw [Int.mul_ediv_cancel' (hc a)]; ring
  refine ⟨y, hℓ, ?_⟩
  have hy0 : y 0 = 0 := by simp [hy]
  have hyb : ∀ a, -2 ≤ y a ∧ y a ≤ 2 := by
    intro a
    have h1 := abs_le.1 (hb a)
    have h2 := abs_le.1 (hb 0)
    have e := hℓ a
    constructor <;> nlinarith
  have hfun : ℓ = fun a => ℓ 0 + p * y a := funext hℓ
  have hgy : ∀ t, t ≠ 0 → corr y y 0 - corr y y t = n' := by
    intro t ht
    have h1 := hg t ht
    rw [hfun, corr_affine, corr_affine] at h1
    have : (p : ℤ) ^ 2 * (corr y y 0 - corr y y t - n') = 0 := by linear_combination h1
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 (by positivity)
    · linarith
  subst hm
  have hv : vecOf (m + 1) y = 0 :: List.ofFn fun i : Fin m => y ((i.succ : ℕ)) := by
    rw [vecOf, List.ofFn_succ]
    simp [hy0]
  have hmem : (List.ofFn fun i : Fin m => y ((i.succ : ℕ))) ∈ box2 m :=
    mem_box2 m _ (List.length_ofFn) fun x hx => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      exact hyb _
  have hall := List.all_eq_true.1 h _ hmem
  rw [← hv] at hall
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at hall
  rcases hall with hno | hq
  · exfalso
    rw [Bool.eq_false_iff] at hno
    apply hno
    rw [allTo_iff]
    intro t ht
    simp only [Bool.or_eq_true, beq_iff_eq]
    by_cases t0 : t = 0
    · left; exact t0
    · right
      rw [lcorr_vecOf, lcorr_vecOf, Nat.cast_zero]
      apply hgy
      intro h0
      have h1 := congrArg ZMod.val h0
      rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt ht] at h1
      exact t0 h1
  · exact hq

theorem localOk_both {m n' : ℕ} (hm : p = m + 1) (h : localB p m n' qBoth = true) :
    LocalOk p n' (BothSigns p) := by
  intro ℓ hb hc hg
  obtain ⟨y, hℓ, hq⟩ := local_core hm h hb hc hg
  obtain ⟨x, hx, hx'⟩ := List.any_eq_true.1 hq
  obtain ⟨z, hz, hxz⟩ := List.any_eq_true.1 hx'
  simp only [beq_iff_eq] at hxz
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hz
  refine ⟨((i : ℕ) : ZMod p), ((j : ℕ) : ZMod p), ?_, ?_⟩ <;>
  · have h1 := abs_le.1 (hb ((i : ℕ) : ZMod p))
    have h2 := abs_le.1 (hb ((j : ℕ) : ZMod p))
    have e1 := hℓ ((i : ℕ) : ZMod p)
    have e2 := hℓ ((j : ℕ) : ZMod p)
    nlinarith

theorem localOk_all {m n' : ℕ} (hm : p = m + 1) (h : localB p m n' qAll = true) :
    LocalOk p n' (AllSigns p) := by
  intro ℓ hb hc hg
  obtain ⟨y, hℓ, hq⟩ := local_core hm h hb hc hg
  obtain ⟨x, hx, hx'⟩ := List.any_eq_true.1 hq
  obtain ⟨z, hz, hxz⟩ := List.any_eq_true.1 hx'
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true] at hxz
  obtain ⟨hd, hu⟩ := hxz
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hz
  have h1 := abs_le.1 (hb ((i : ℕ) : ZMod p))
  have h2 := abs_le.1 (hb ((j : ℕ) : ZMod p))
  have e1 := hℓ ((i : ℕ) : ZMod p)
  have e2 := hℓ ((j : ℕ) : ZMod p)
  have hi : ℓ ((i : ℕ) : ZMod p) = p := by nlinarith
  have hj : ℓ ((j : ℕ) : ZMod p) = -p := by nlinarith
  intro a
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have ha : y a ∈ vecOf p y := by
    rw [vecOf, List.mem_ofFn]
    exact ⟨⟨a.val, ZMod.val_lt a⟩, by simp⟩
  rcases hu _ ha with h | h
  · left; rw [hℓ a, h, ← e1, hi]
  · right; rw [hℓ a, h, ← e2, hj]

end Local

end SignedDifferenceSets.CosetOwnership

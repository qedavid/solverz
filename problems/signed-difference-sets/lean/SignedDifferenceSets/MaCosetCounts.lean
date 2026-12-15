module

public import SignedDifferenceSets.MaDividedCounts

/-!
# Coset-type counts on a Ma quotient (I24)

On a C21 quotient `H = ZMod (r p) × K` (fibres `c`) the coset sums `Y` agree mod `p^b` along
`u = (r, 0)` (`Ma.dvd_contract_sub`), so each `u`-coset `{h + i u : i < p}` (a fibre of
`maQuot : H → ZMod r × K`) carries `p` values of `[−c, c]` congruent mod `p^b`. Summed over the
cosets: their number `r |K|`, `Σ Y = ±s`, `Σ_cosets (Σ_coset Y)² = Q1 = k + λ (p c − 1)` (C3
below), `Σ Y² = Q0 = k + λ (c − 1)` (C3), `Σ |Y| ≤ k` and `k ≤ Σ maxMarked c Y` (C7's marking).
Each coset's defect `p Σy² − (Σy)²` is `≥ 0` (Cauchy–Schwarz) and they add up to `p Q0 − Q1`, so
none exceeds it. Integer weights `w` (`CosetWeights`, `wA, wM ≥ 0`) whose weighted row is `≥ 0`
on every coset's values within that defect (`typesOk`, a finite search that drops a branch once
its partial defect exceeds the bound) while the weighted right sides add up to `< 0` (an LP
Farkas certificate) leave no SDS (`IsSDS.false_of_cosetWeights`); `−s` is covered by negating
`Y`. `MaCosetCert.Kills` checks a row by `decide +kernel`.
-/

@[expose] public section

namespace SignedDifferenceSets

open Ma

/-! ### The weights and the type check -/

/-- Weights on a coset's values `y₀ … y_{p−1}`: the row is
`w0 + w1 Σy + w2 (Σy)² + Σ (w3 y² + wA |y| − wM maxMarked c y)`. -/
structure CosetWeights where
  w0 : ℤ
  w1 : ℤ
  w2 : ℤ
  w3 : ℤ
  wA : ℤ
  wM : ℤ
  deriving DecidableEq

/-- One value's part of the weighted row. -/
def CosetWeights.val (w : CosetWeights) (c y : ℤ) : ℤ :=
  w.w3 * (y * y) + w.wA * |y| - w.wM * maxMarked c y

/-- The part of the weighted row through the coset's sum `S`. -/
def CosetWeights.head (w : CosetWeights) (S : ℤ) : ℤ := w.w0 + w.w1 * S + w.w2 * (S * S)

/-- Every `m` further values from `vs`, added to `j` values with sum `S`, square sum `T` and value
part `V`, keep the weighted row `≥ 0`; a branch stops once the defect `j T − S²` of the values so
far exceeds `dmax` (adding values only raises it, `defect_le`). -/
def tuplesOk (w : CosetWeights) (c dmax : ℤ) (vs : List ℤ) : ℕ → ℤ → ℤ → ℤ → ℤ → Bool
  | 0, j, S, T, V => decide (dmax < j * T - S * S) || decide (0 ≤ w.head S + V)
  | m + 1, j, S, T, V => decide (dmax < j * T - S * S) || vs.all fun y =>
    tuplesOk w c dmax vs m (j + 1) (S + y) (T + y * y) (V + w.val c y)

/-- The type check: for every `y₀ ∈ [−c, c]` and `p − 1` more values of `[−c, c]` congruent to
`y₀` mod `q` whose defect `p Σy² − (Σy)²` is at most `dmax`, the weighted row is `≥ 0`. -/
def typesOk (w : CosetWeights) (p : ℕ) (q c dmax : ℤ) : Bool :=
  (classVals 1 0 c).all fun y0 =>
    tuplesOk w c dmax (classVals q y0 c) (p - 1) 1 y0 (y0 * y0) (w.val c y0)

/-- One more value `y` raises the defect `j T − S²` of `j ≥ 1` values (with `S² ≤ j T`). -/
theorem defect_step {j S T : ℤ} (hj : 1 ≤ j) (hinv : S * S ≤ j * T) (y : ℤ) :
    j * T - S * S ≤ (j + 1) * (T + y * y) - (S + y) * (S + y) := by
  have h1 : 0 ≤ j * (T + j * y * y - 2 * S * y) := by nlinarith [sq_nonneg (j * y - S)]
  have h2 : 0 ≤ T + j * y * y - 2 * S * y := by nlinarith
  nlinarith

/-- Adding values only raises the defect. -/
theorem defect_le : ∀ (m : ℕ) (j S T : ℤ) (f : ℕ → ℤ), 1 ≤ j → S * S ≤ j * T →
    j * T - S * S ≤ (j + m) * (T + ∑ i ∈ Finset.range m, f i * f i) -
      (S + ∑ i ∈ Finset.range m, f i) * (S + ∑ i ∈ Finset.range m, f i)
  | 0, j, S, T, f, _, _ => by simp
  | m + 1, j, S, T, f, hj, hinv => by
    have h1 := defect_step hj hinv (f 0)
    have h2 := defect_le m (j + 1) (S + f 0) (T + f 0 * f 0) (fun i => f (i + 1)) (by omega)
      (by linarith)
    simp only [Finset.sum_range_succ']
    push_cast
    have e : (j + 1 + (m : ℤ)) * (T + f 0 * f 0 + ∑ i ∈ Finset.range m, f (i + 1) * f (i + 1)) -
        (S + f 0 + ∑ i ∈ Finset.range m, f (i + 1)) * (S + f 0 + ∑ i ∈ Finset.range m, f (i + 1)) =
        (j + ((m : ℤ) + 1)) * (T + (∑ i ∈ Finset.range m, f (i + 1) * f (i + 1) + f 0 * f 0)) -
        (S + (∑ i ∈ Finset.range m, f (i + 1) + f 0)) *
          (S + (∑ i ∈ Finset.range m, f (i + 1) + f 0)) := by ring
    linarith

theorem tuplesOk_sound (w : CosetWeights) (c dmax : ℤ) (vs : List ℤ) :
    ∀ (m : ℕ) (j S T V : ℤ) (f : ℕ → ℤ), tuplesOk w c dmax vs m j S T V = true → 1 ≤ j →
      S * S ≤ j * T → (∀ i < m, f i ∈ vs) →
      (j + m) * (T + ∑ i ∈ Finset.range m, f i * f i) - (S + ∑ i ∈ Finset.range m, f i) *
        (S + ∑ i ∈ Finset.range m, f i) ≤ dmax →
      0 ≤ w.head (S + ∑ i ∈ Finset.range m, f i) + (V + ∑ i ∈ Finset.range m, w.val c (f i))
  | 0, j, S, T, V, f, h, _, _, _, hd => by
    simp only [tuplesOk, Bool.or_eq_true, decide_eq_true_eq] at h
    simp only [Finset.range_zero, Finset.sum_empty, add_zero, Nat.cast_zero] at hd ⊢
    exact h.resolve_left (not_lt.2 hd)
  | m + 1, j, S, T, V, f, h, hj, hinv, hf, hd => by
    simp only [tuplesOk, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    rcases h with h | h
    · exact absurd (h.trans_le ((defect_le (m + 1) j S T f hj hinv).trans hd)) (lt_irrefl _)
    have hinv' : (S + f 0) * (S + f 0) ≤ (j + 1) * (T + f 0 * f 0) := by
      have := defect_step hj hinv (f 0)
      linarith
    have := tuplesOk_sound w c dmax vs m (j + 1) (S + f 0) (T + f 0 * f 0) (V + w.val c (f 0))
      (fun i => f (i + 1)) (h (f 0) (hf 0 (Nat.succ_pos m))) (by omega) hinv'
      (fun i hi => hf (i + 1) (by omega))
    simp only [Finset.sum_range_succ'] at hd ⊢
    push_cast at hd
    have e1 : S + (∑ i ∈ Finset.range m, f (i + 1) + f 0) =
        S + f 0 + ∑ i ∈ Finset.range m, f (i + 1) := by ring
    have e2 : V + (∑ i ∈ Finset.range m, w.val c (f (i + 1)) + w.val c (f 0)) =
        V + w.val c (f 0) + ∑ i ∈ Finset.range m, w.val c (f (i + 1)) := by ring
    rw [e1, e2]
    refine this (le_of_eq_of_le ?_ hd)
    ring

/-- The type check bounds from below by `0` the weighted row of every coset whose defect is at
most `dmax`. -/
theorem typesOk_sound {w : CosetWeights} {p : ℕ} {q c dmax : ℤ}
    (h : typesOk w p q c dmax = true) (hp : 0 < p) (y : ℕ → ℤ) (hb : ∀ i < p, |y i| ≤ c)
    (hc : ∀ i < p, q ∣ y i - y 0)
    (hd : (p : ℤ) * ∑ i ∈ Finset.range p, y i * y i -
      (∑ i ∈ Finset.range p, y i) * ∑ i ∈ Finset.range p, y i ≤ dmax) :
    0 ≤ w.head (∑ i ∈ Finset.range p, y i) + ∑ i ∈ Finset.range p, w.val c (y i) := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  unfold typesOk at h
  rw [List.all_eq_true] at h
  have h0 := h (y 0) (mem_classVals (hb 0 (by omega)) (one_dvd _))
  rw [Nat.add_sub_cancel] at h0
  have := tuplesOk_sound w c dmax _ m 1 (y 0) (y 0 * y 0) (w.val c (y 0)) (fun i => y (i + 1)) h0
    le_rfl (by rw [one_mul])
    (fun i hi => mem_classVals (hb (i + 1) (by omega)) (hc (i + 1) (by omega)))
  simp only [Finset.sum_range_succ'] at hd ⊢
  rw [add_comm _ (y 0), add_comm _ (w.val c (y 0))]
  refine this (le_of_eq_of_le ?_ hd)
  push_cast
  ring

theorem maxMarked_neg (c x : ℤ) : maxMarked c (-x) = maxMarked c x := by
  unfold maxMarked
  split_ifs <;> omega

/-! ### The cosets of `u = (r, 0)` -/

section Cosets

variable {K : Type} [AddCommGroup K]

/-- `u = (r, 0)`, of order `p`, generating the kernel of `maQuot`. -/
def maGen (K : Type) [AddCommGroup K] (r p : ℕ) : ZMod (r * p) × K := ((r : ZMod (r * p)), 0)

theorem maQuot_maGen (r p : ℕ) : maQuot K r p (maGen K r p) = 0 := by
  simp [maQuot, maGen]

theorem maQuot_add_nsmul (r p : ℕ) (h : ZMod (r * p) × K) (i : ℕ) :
    maQuot K r p (h + i • maGen K r p) = maQuot K r p h := by
  rw [map_add, map_nsmul, maQuot_maGen, smul_zero, add_zero]

theorem nsmul_maGen_inj {r p : ℕ} (hr : 0 < r) {i i' : ℕ} (hi : i < p) (hi' : i' < p)
    (h : i • maGen K r p = i' • maGen K r p) : i = i' := by
  have h1 : ((i * r : ℕ) : ZMod (r * p)) = ((i' * r : ℕ) : ZMod (r * p)) := by
    have := congrArg Prod.fst h
    simpa [maGen, nsmul_eq_mul] using this
  rw [ZMod.natCast_eq_natCast_iff'] at h1
  have hlt : ∀ j < p, j * r < r * p := fun j hj => by nlinarith
  rw [Nat.mod_eq_of_lt (hlt i hi), Nat.mod_eq_of_lt (hlt i' hi')] at h1
  exact Nat.eq_of_mul_eq_mul_right hr h1

variable [Fintype K] [DecidableEq K]

/-- The fibre of `maQuot` through `h` is the coset `{h + i u : i < p}`. -/
theorem fibre_maQuot {r p : ℕ} [NeZero (r * p)] [NeZero r] (h : ZMod (r * p) × K) :
    fibre (maQuot K r p) (maQuot K r p h) =
      (Finset.range p).image fun i => h + i • maGen K r p := by
  have hr : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hcardH : Fintype.card (ZMod (r * p) × K) = p * Fintype.card (ZMod r × K) := by
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card]
    ring
  symm
  refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    simp [fibre, maQuot_add_nsmul]
  · rw [card_fibre_eq (maQuot_surjective K r p) hcardH, Finset.card_image_of_injOn,
      Finset.card_range]
    intro i hi i' hi' hii'
    exact nsmul_maGen_inj hr (Finset.mem_range.1 hi) (Finset.mem_range.1 hi')
      (add_left_cancel hii')

/-- A sum over the fibre of `maQuot` through `h` runs over `h + i u`, `i < p`. -/
theorem sum_fibre_maQuot {r p : ℕ} [NeZero (r * p)] [NeZero r] (h : ZMod (r * p) × K)
    (F : ZMod (r * p) × K → ℤ) :
    ∑ x ∈ fibre (maQuot K r p) (maQuot K r p h), F x =
      ∑ i ∈ Finset.range p, F (h + i • maGen K r p) := by
  have hr : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  rw [fibre_maQuot, Finset.sum_image]
  intro i hi i' hi' hii'
  exact nsmul_maGen_inj hr (Finset.mem_range.1 hi) (Finset.mem_range.1 hi')
    (add_left_cancel hii')

/-! ### The count system's Farkas certificate -/

/-- A vector `Y` on `ZMod (r p) × K` meeting the coset demands with `Σ Y = s` admits no weights
passing the type check whose weighted right sides add up to `< 0`. -/
theorem false_of_cosetWeights_of_sum {r p b c k : ℕ} [NeZero (r * p)] [NeZero r] (hp : 0 < p)
    {Y : ZMod (r * p) × K → ℤ} {s Q0 Q1 : ℤ} (hbound : ∀ h, |Y h| ≤ c)
    (hcong : ∀ h (i : ℕ), (p : ℤ) ^ b ∣ Y (h + i • maGen K r p) - Y h) (hsum : ∑ h, Y h = s)
    (hQ0 : ∑ h, Y h * Y h = Q0)
    (hQ1 : ∑ q, (∑ h ∈ fibre (maQuot K r p) q, Y h) * ∑ h ∈ fibre (maQuot K r p) q, Y h = Q1)
    (habs : ∑ h, |Y h| ≤ k) (hmark : (k : ℤ) ≤ ∑ h, maxMarked c (Y h)) {w : CosetWeights}
    (hA : 0 ≤ w.wA) (hM : 0 ≤ w.wM)
    (htypes : typesOk w p ((p : ℤ) ^ b) c (p * Q0 - Q1) = true)
    (htot : w.w0 * ((r * Fintype.card K : ℕ) : ℤ) + w.w1 * s + w.w2 * Q1 + w.w3 * Q0 +
      (w.wA - w.wM) * k < 0) : False := by
  -- each coset's defect `p Σy² − (Σy)²` is `≥ 0`; they add up to `p Q0 − Q1`
  set dq : ZMod r × K → ℤ := fun q => (p : ℤ) * ∑ x ∈ fibre (maQuot K r p) q, Y x * Y x -
    (∑ x ∈ fibre (maQuot K r p) q, Y x) * ∑ x ∈ fibre (maQuot K r p) q, Y x with hdq
  have hdq0 : ∀ q, 0 ≤ dq q := by
    intro q
    obtain ⟨h, rfl⟩ := maQuot_surjective K r p q
    have := sq_sum_le_card_mul_sum_sq (s := fibre (maQuot K r p) (maQuot K r p h)) (f := Y)
    rw [fibre_maQuot, Finset.card_image_of_injOn, Finset.card_range, ← fibre_maQuot] at this
    · simp only [hdq, sq] at this ⊢
      linarith
    · intro i hi i' hi' hii'
      exact nsmul_maGen_inj (Nat.pos_of_ne_zero (NeZero.ne r)) (Finset.mem_range.1 hi)
        (Finset.mem_range.1 hi') (add_left_cancel hii')
  have hdsum : ∑ q, dq q = p * Q0 - Q1 := by
    simp only [hdq, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [sum_fibre, hQ0, hQ1]
  have hdle : ∀ q, dq q ≤ p * Q0 - Q1 := fun q =>
    hdsum ▸ Finset.single_le_sum (fun q _ => hdq0 q) (Finset.mem_univ q)
  have hcos : ∀ q, 0 ≤ w.head (∑ x ∈ fibre (maQuot K r p) q, Y x) +
      ∑ x ∈ fibre (maQuot K r p) q, w.val c (Y x) := by
    intro q
    have hd := hdle q
    obtain ⟨h, rfl⟩ := maQuot_surjective K r p q
    simp only [hdq] at hd
    rw [sum_fibre_maQuot, sum_fibre_maQuot] at hd ⊢
    refine typesOk_sound htypes hp (fun i => Y (h + i • maGen K r p)) (fun i _ => hbound _)
      (fun i _ => ?_) hd
    simpa using hcong h i
  have hall := Finset.sum_nonneg fun q (_ : q ∈ Finset.univ) => hcos q
  rw [Finset.sum_add_distrib, sum_fibre] at hall
  have e1 : ∑ q, w.head (∑ x ∈ fibre (maQuot K r p) q, Y x) =
      w.w0 * ((r * Fintype.card K : ℕ) : ℤ) + w.w1 * s + w.w2 * Q1 := by
    simp only [CosetWeights.head, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    rw [sum_fibre, hsum, hQ1, Fintype.card_prod, ZMod.card]
    push_cast
    ring
  have e3 : ∑ x, w.val c (Y x) =
      w.w3 * Q0 + w.wA * ∑ x, |Y x| - w.wM * ∑ x, maxMarked c (Y x) := by
    simp only [CosetWeights.val, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hQ0]
  rw [e1, e3] at hall
  have h1 := mul_le_mul_of_nonneg_left habs hA
  have h2 := mul_le_mul_of_nonneg_left hmark hM
  linarith

/-- As `false_of_cosetWeights_of_sum` with `(Σ Y)² = s²`: all demands hold for `−Y` too. -/
theorem false_of_cosetWeights_of_sq {r p b c k : ℕ} [NeZero (r * p)] [NeZero r] (hp : 0 < p)
    {Y : ZMod (r * p) × K → ℤ} {s Q0 Q1 : ℤ} (hbound : ∀ h, |Y h| ≤ c)
    (hcong : ∀ h (i : ℕ), (p : ℤ) ^ b ∣ Y (h + i • maGen K r p) - Y h)
    (hsum : (∑ h, Y h) * ∑ h, Y h = s * s) (hQ0 : ∑ h, Y h * Y h = Q0)
    (hQ1 : ∑ q, (∑ h ∈ fibre (maQuot K r p) q, Y h) * ∑ h ∈ fibre (maQuot K r p) q, Y h = Q1)
    (habs : ∑ h, |Y h| ≤ k) (hmark : (k : ℤ) ≤ ∑ h, maxMarked c (Y h)) {w : CosetWeights}
    (hA : 0 ≤ w.wA) (hM : 0 ≤ w.wM)
    (htypes : typesOk w p ((p : ℤ) ^ b) c (p * Q0 - Q1) = true)
    (htot : w.w0 * ((r * Fintype.card K : ℕ) : ℤ) + w.w1 * s + w.w2 * Q1 + w.w3 * Q0 +
      (w.wA - w.wM) * k < 0) : False := by
  rcases mul_self_eq_mul_self_iff.1 hsum with h | h
  · exact false_of_cosetWeights_of_sum hp hbound hcong h hQ0 hQ1 habs hmark hA hM htypes htot
  · refine false_of_cosetWeights_of_sum (Y := fun x => -Y x) hp (fun x => ?_) (fun x i => ?_)
      ?_ ?_ ?_ ?_ ?_ hA hM htypes htot
    · rw [abs_neg]; exact hbound x
    · rw [show -Y (x + i • maGen K r p) - -Y x = -(Y (x + i • maGen K r p) - Y x) by ring]
      exact dvd_neg.2 (hcong x i)
    · rw [Finset.sum_neg_distrib, h, neg_neg]
    · simpa only [neg_mul_neg] using hQ0
    · simpa only [Finset.sum_neg_distrib, neg_mul_neg] using hQ1
    · simpa only [abs_neg] using habs
    · simpa only [maxMarked_neg] using hmark

end Cosets

/-- I24 at level 0: on a C21 quotient `ZMod (r p) × K` (fibres `c`), weights passing the type
check (values congruent mod `p^b`) whose weighted right sides add up to `< 0` leave no SDS. -/
theorem IsSDS.false_of_cosetWeights {G K : Type} [AddCommGroup G] [Fintype G] [AddCommGroup K]
    [Fintype K] {p r i e b c k : ℕ} {lam : ℤ} [hp : Fact p.Prime]
    [NeZero (r * p)] [NeZero r] {φ : G →+ ZMod (r * p) × K} (hφ : Function.Surjective φ)
    (hcard : Fintype.card G = c * Fintype.card (ZMod (r * p) × K)) (hr : 0 < r) (hi : 0 < i)
    (hc : ∀ x : K, p ^ i • x = -x) (hn : (p : ℤ) ^ e ∣ (k : ℤ) - lam) (hb : 2 * b ≤ e)
    (hcert : CycloFacts p r) {s : ℤ} (hs : s * s = k + lam * ((Fintype.card G : ℤ) - 1))
    {w : CosetWeights} (hA : 0 ≤ w.wA) (hM : 0 ≤ w.wM)
    (htypes : typesOk w p ((p : ℤ) ^ b) c
      (p * (k + lam * ((c : ℤ) - 1)) - (k + lam * ((p : ℤ) * c - 1))) = true)
    (htot : w.w0 * ((r * Fintype.card K : ℕ) : ℤ) + w.w1 * s +
      w.w2 * (k + lam * ((p : ℤ) * c - 1)) + w.w3 * (k + lam * ((c : ℤ) - 1)) +
      (w.wA - w.wM) * k < 0)
    {D : G → SignType} (hD : IsSDS k lam D) : False := by
  classical
  have hfib := card_fibre_eq hφ hcard
  have hc1 : 1 ≤ c := one_le_of_card hcard
  have hψ := maQuot_surjective K r p
  have hχ : Function.Surjective ((maQuot K r p).comp φ) := hψ.comp hφ
  have hcardp : Fintype.card G = p * c * Fintype.card (ZMod r × K) := by
    rw [hcard, Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card]
    ring
  have hpc1 : 1 ≤ p * c := Nat.one_le_iff_ne_zero.2
    (Nat.mul_ne_zero hp.out.ne_zero (by omega))
  -- C21's step, iterated along `u`
  have hstep : ∀ h, (p : ℤ) ^ b ∣ contract φ D (h + maGen K r p) - contract φ D h := by
    rintro ⟨x, kk⟩
    simpa [maGen] using Ma.dvd_contract_sub hφ hcard hr hi hc hn hb hcert hD x kk
  have hiter : ∀ (m : ℕ) h, (p : ℤ) ^ b ∣ contract φ D (h + m • maGen K r p) - contract φ D h := by
    intro m
    induction m with
    | zero => intro h; simp
    | succ m ih =>
      intro h
      have := dvd_add (hstep (h + m • maGen K r p)) (ih h)
      rw [succ_nsmul, ← add_assoc]
      convert this using 1
      ring
  refine false_of_cosetWeights_of_sq (Y := contract φ D) (k := k) (c := c) hp.out.pos (fun h => ?_)
    (fun h m => hiter m h) ?_ ?_ ?_ (hD.sum_abs_contract_le φ) ?_ hA hM htypes htot
  · have := abs_contract_le φ D h
    rwa [hfib h] at this
  · rw [← sq, hD.sum_contract_sq φ hφ hcard, hs, hcard]
    push_cast
    ring
  · rw [hD.contract_sq φ, hfib 0, Nat.cast_sub hc1, Nat.cast_one]
  · have e : ∀ q, ∑ h ∈ fibre (maQuot K r p) q, contract φ D h =
        contract ((maQuot K r p).comp φ) D q := fun q => (contract_comp φ (maQuot K r p) D q).symm
    simp only [e]
    rw [hD.contract_sq, card_fibre_eq hχ hcardp 0, Nat.cast_sub hpc1]
    push_cast
    ring
  · calc (k : ℤ) = ∑ h, (marked φ D h : ℤ) := (hD.sum_marked φ).symm
      _ ≤ ∑ h, maxMarked c (contract φ D h) := Finset.sum_le_sum fun h _ =>
          marked_le_maxMarked φ D h (by
            have := marked_le_card φ D h
            rw [hfib h] at this
            exact_mod_cast this)

/-! ### Rows -/

/-- A coset-type certificate: C21's fields (`p`, `r = p^(j−1)`, `i`, `e`, `b`, `ks ≠ []`, forms
`A` onto `ZMod (r p) × Grp ks` with preimages `P`), the sign sum `s` and the weights. -/
structure MaCosetCert where
  p : ℕ
  r : ℕ
  i : ℕ
  e : ℕ
  b : ℕ
  ks : List ℕ
  A : List (List ℕ)
  P : List (List ℕ)
  s : ℤ
  w : CosetWeights
  deriving DecidableEq

/-- The fibre size `c = |G| / (r p |K|)` of the certificate's quotient. -/
def MaCosetCert.fib (w : Row) (c : MaCosetCert) : ℕ := w.ms.prod / (c.r * c.p * c.ks.prod)

/-- C21's hypotheses (`(p, r)` among `MaRows.maPairs`), `s² = k + λ (v − 1)` and `wA, wM ≥ 0`. -/
def MaCosetCert.Valid (w : Row) (c : MaCosetCert) : Prop :=
  IsPrimeTD c.p ∧ 0 < c.r ∧ 0 < c.i ∧ c.ks ≠ [] ∧ (∀ d ∈ c.ks, d ∣ c.p ^ c.i + 1) ∧
    MapOk w.ms (c.r * c.p :: c.ks) c.A ∧ SurjCert w.ms (c.r * c.p :: c.ks) c.A c.P ∧
    c.r * c.p * c.ks.prod ∣ w.ms.prod ∧ (c.p : ℤ) ^ c.e ∣ w.k - w.lam ∧ 2 * c.b ≤ c.e ∧
    (c.p, c.r) ∈ MaRows.maPairs ∧ c.s * c.s = w.k + w.lam * ((w.ms.prod : ℤ) - 1) ∧
    0 ≤ c.w.wA ∧ 0 ≤ c.w.wM

/-- The weighted right sides: `w0 r |K| + w1 s + w2 (k + λ (p c − 1)) + w3 (k + λ (c − 1)) +
(wA − wM) k`. -/
def MaCosetCert.total (w : Row) (c : MaCosetCert) : ℤ :=
  c.w.w0 * ((c.r * c.ks.prod : ℕ) : ℤ) + c.w.w1 * c.s +
    c.w.w2 * (w.k + w.lam * ((c.p : ℤ) * (c.fib w : ℕ) - 1)) +
    c.w.w3 * (w.k + w.lam * (((c.fib w : ℕ) : ℤ) - 1)) + (c.w.wA - c.w.wM) * w.k

/-- The defect bound `p Q0 − Q1 = p (k + λ (c − 1)) − (k + λ (p c − 1))`. -/
def MaCosetCert.dmax (w : Row) (c : MaCosetCert) : ℤ :=
  c.p * (w.k + w.lam * (((c.fib w : ℕ) : ℤ) - 1)) - (w.k + w.lam * ((c.p : ℤ) * (c.fib w : ℕ) - 1))

/-- The hypotheses, the type check, and the weighted right sides `< 0`. -/
def MaCosetCert.Kills (w : Row) (c : MaCosetCert) : Prop :=
  c.Valid w ∧ typesOk c.w c.p ((c.p : ℤ) ^ c.b) (c.fib w) (c.dmax w) = true ∧ c.total w < 0

instance MaCosetCert.instDecidableValid (w : Row) (c : MaCosetCert) : Decidable (c.Valid w) := by
  unfold MaCosetCert.Valid; infer_instance

instance MaCosetCert.instDecidableKills (w : Row) (c : MaCosetCert) : Decidable (c.Kills w) := by
  unfold MaCosetCert.Kills MaCosetCert.total MaCosetCert.dmax MaCosetCert.fib; infer_instance

/-- A row a coset-type certificate kills has no SDS, whatever `Fintype` instance its group
carries. -/
theorem MaCosetCert.not_hasSDS {w : Row} {c : MaCosetCert} (h : c.Kills w)
    (inst : Fintype (Grp w.ms)) : ¬ @HasSDS (Grp w.ms) _ inst w.k w.lam := by
  obtain ⟨p, r, i, e, b, ks, A, P, s, wt⟩ := c
  obtain ⟨⟨hp, hr, hi, hne, hks, hmap, hsurj, hprod, hn', hbe, hpair, hs, hA, hM⟩, htypes, htot⟩ :=
    h
  dsimp only [MaCosetCert.total, MaCosetCert.dmax, MaCosetCert.fib] at *
  rintro ⟨D, hD⟩
  obtain ⟨k₀, ks, rfl⟩ := List.exists_cons_of_ne_nil hne
  have : Fact p.Prime := ⟨hp.prime⟩
  have : NeZero r := ⟨hr.ne'⟩
  have : NeZero (r * p) := ⟨(Nat.mul_pos hr hp.prime.pos).ne'⟩
  let _ : Fintype (Grp (k₀ :: ks)) :=
    Grp.fintype _ fun d hd => Nat.pos_of_dvd_of_pos (hks d hd) (by positivity)
  have hconj (x : Grp (k₀ :: ks)) : p ^ i • x = -x := by
    have := Grp.nsmul_eq_zero (N := p ^ i + 1) (k₀ :: ks) hks x
    rw [add_smul, one_smul] at this
    exact eq_neg_of_add_eq_zero_left this
  let φ : Grp w.ms →+ ZMod (r * p) × Grp (k₀ :: ks) := linMap w.ms (r * p :: k₀ :: ks) A hmap
  have hφ : Function.Surjective φ := linMap_surjective hmap hsurj
  have hcard : Fintype.card (Grp w.ms) = w.ms.prod / (r * p * (k₀ :: ks).prod) *
      Fintype.card (ZMod (r * p) × Grp (k₀ :: ks)) := by
    rw [Fintype.card_prod, ZMod.card, Grp.card_eq, Grp.card_eq, Nat.div_mul_cancel hprod]
  refine hD.false_of_cosetWeights hφ hcard hr hi hconj hn' hbe
    (MaRows.cycloFacts_of_mem_maPairs hpair) (by rw [Grp.card_eq]; exact hs) hA hM htypes ?_
  rwa [Grp.card_eq]

end SignedDifferenceSets

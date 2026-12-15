module

public import SignedDifferenceSets.CubeRule
public import SignedDifferenceSets.MultiplierWitt
public import SignedDifferenceSets.Symmetry

/-!
# The quadratic period pair (R92, Q1–Q3 for exponent 3 and `n = p ≡ 1 mod 3`)

`G = F × Z_r`, `n = p` prime. C9 with `t = p` gives a translate `D` with `D(f, p b) = D(f, b)`;
when the powers of `p` mod `r` reach every class of `cls` from its representative, `D(f, a)`
depends on `f` and `cls a` only (`D₀, D₁, D₂` on `F`). With `z = 2D₀ − D₁ − D₂`, `v = D₁ − D₂`
the SDS equations at `(f, 0), (f, b₁), (f, b₂)` combine (class counts checked by `decide`) to
`z z* + r v v* = 4n δ` and `z v* = v z*` (Q1). For `3F = 0` every character gives
`ψ(z) = a₁ + b₁ω`, `ψ(v) = a₂ + b₂ω` with `N(ψ z) + r N(ψ v) = 4n` and `a₁b₂ = a₂b₁`, so
`N(ψ z) N(ψ v)` is a square (the two kinds of Q2, as arithmetic). Rules:
* Q3b: every admissible `N(ψ z) ≥ X` with `X > 16 |F|`: Parseval `|F| Σ z_f² ≥ |F| X`, `|z_f| ≤ 4`.
* Q3a: every admissible `N(ψ v)` has only elements `≡ 0` mod 4: inversion gives `4 ∣ |F| v_f`,
  so `v = 0` (`|v_f| ≤ 2`, `|F|` odd), and the trivial character gives `(Σ z)² = 4n`, no square.
-/

@[expose] public section

open ComplexConjugate

namespace SignedDifferenceSets

namespace PeriodPair

/-! ### Class counts -/

/-- `z = 2D₀ − D₁ − D₂`. -/
def zc : Fin 3 → ℤ
  | 0 => 2
  | 1 => -1
  | 2 => -1

/-- `v = D₁ − D₂`. -/
def vc : Fin 3 → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => -1

variable {r : ℕ} [NeZero r]

/-- The number of `a` with `cls a = i` and `cls (a + b) = j`. -/
def clsCount (cls : ZMod r → Fin 3) (b : ZMod r) (i j : Fin 3) : ℤ :=
  ((Finset.univ.filter fun a : ZMod r => (cls a, cls (a + b)) = (i, j)).card : ℤ)

theorem sum_cls (cls : ZMod r → Fin 3) (b : ZMod r) (X Y : Fin 3 → ℤ) :
    ∑ a : ZMod r, X (cls a) * Y (cls (a + b)) =
      ∑ i, ∑ j, clsCount cls b i j * X i * Y j := by
  rw [← Finset.sum_fiberwise Finset.univ (fun a => (cls a, cls (a + b))), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e : ∀ a ∈ Finset.univ.filter (fun a : ZMod r => (cls a, cls (a + b)) = (i, j)),
      X (cls a) * Y (cls (a + b)) = X i * Y j := by
    intro a ha
    have h := (Finset.mem_filter.1 ha).2
    rw [Prod.mk.injEq] at h
    rw [h.1, h.2]
  rw [Finset.sum_congr rfl e, Finset.sum_const, nsmul_eq_mul, clsCount]
  ring

/-! ### The pair -/

variable {F : Type*} [AddCommGroup F] [Fintype F]

/-- The correlation `Σ_y a y · b (y + f)`. -/
def corr (a b : F → ℤ) (f : F) : ℤ := ∑ y, a y * b (y + f)

/-- `D` on the class representatives. -/
def dc (D : F × ZMod r → SignType) (rep : Fin 3 → ZMod r) (f : F) (i : Fin 3) : ℤ :=
  (D (f, rep i) : ℤ)

/-- `z = 2D₀ − D₁ − D₂`. -/
def pz (D : F × ZMod r → SignType) (rep : Fin 3 → ZMod r) (f : F) : ℤ :=
  ∑ i, zc i * dc D rep f i

/-- `v = D₁ − D₂`. -/
def pv (D : F × ZMod r → SignType) (rep : Fin 3 → ZMod r) (f : F) : ℤ :=
  ∑ i, vc i * dc D rep f i

theorem acorr_split (D : F × ZMod r → SignType) (cls : ZMod r → Fin 3)
    (rep : Fin 3 → ZMod r) (hrep : ∀ f a, D (f, a) = D (f, rep (cls a))) (f : F) (b : ZMod r) :
    ∑ x, (D x : ℤ) * D (x + (f, b)) =
      ∑ f', ∑ i, ∑ j, clsCount cls b i j * dc D rep f' i * dc D rep (f' + f) j := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun f' _ => ?_
  rw [← sum_cls cls b (dc D rep f') (dc D rep (f' + f))]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Prod.mk_add_mk, dc, ← hrep]

/-- Q1: `z z* + r v v* = 4n δ` and `z v* = v z*`. -/
theorem pair_corr [DecidableEq F] {k : ℕ} {lam : ℤ} {D : F × ZMod r → SignType}
    (hD : IsSDS k lam D) (cls : ZMod r → Fin 3) (rep : Fin 3 → ZMod r)
    (hrep : ∀ f a, D (f, a) = D (f, rep (cls a))) {b₁ b₂ : ZMod r} (hb₁ : b₁ ≠ 0)
    (hb₂ : b₂ ≠ 0)
    (hM : ∀ i j, 4 * clsCount cls 0 i j - 2 * clsCount cls b₁ i j - 2 * clsCount cls b₂ i j =
      zc i * zc j + r * (vc i * vc j))
    (hM' : ∀ i j, zc i * vc j - vc i * zc j = 2 * (clsCount cls b₁ i j - clsCount cls b₂ i j))
    (f : F) :
    corr (pz D rep) (pz D rep) f + r * corr (pv D rep) (pv D rep) f =
        (if f = 0 then 4 * ((k : ℤ) - lam) else 0) ∧
      corr (pz D rep) (pv D rep) f - corr (pv D rep) (pz D rep) f = 0 := by
  set S : ZMod r → F → ℤ := fun b f' =>
    ∑ i, ∑ j, clsCount cls b i j * dc D rep f' i * dc D rep (f' + f) j with hS
  have e0 := hD.autocorr (f, 0)
  have e1 := hD.autocorr (f, b₁)
  have e2 := hD.autocorr (f, b₂)
  rw [acorr_split D cls rep hrep] at e0 e1 e2
  simp only [Prod.mk_eq_zero, hb₁, hb₂, and_true, and_false, ↓reduceIte, zero_add] at e0 e1 e2
  have k1 : ∀ f', pz D rep f' * pz D rep (f' + f) + r * (pv D rep f' * pv D rep (f' + f)) =
      4 * S 0 f' - 2 * S b₁ f' - 2 * S b₂ f' := by
    intro f'
    have h : ∑ i, ∑ j, (4 * clsCount cls 0 i j - 2 * clsCount cls b₁ i j -
        2 * clsCount cls b₂ i j) * dc D rep f' i * dc D rep (f' + f) j =
        ∑ i, ∑ j, (zc i * zc j + r * (vc i * vc j)) * dc D rep f' i * dc D rep (f' + f) j :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hM]
    simp only [hS, pz, pv, Fin.sum_univ_three] at h ⊢
    linear_combination (-1 : ℤ) * h
  have k2 : ∀ f', pz D rep f' * pv D rep (f' + f) - pv D rep f' * pz D rep (f' + f) =
      2 * S b₁ f' - 2 * S b₂ f' := by
    intro f'
    have h : ∑ i, ∑ j, (zc i * vc j - vc i * zc j) * dc D rep f' i * dc D rep (f' + f) j =
        ∑ i, ∑ j, (2 * (clsCount cls b₁ i j - clsCount cls b₂ i j)) * dc D rep f' i *
          dc D rep (f' + f) j :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hM']
    simp only [hS, pz, pv, Fin.sum_univ_three] at h ⊢
    linear_combination h
  constructor
  · rw [corr, corr, Finset.mul_sum, ← Finset.sum_add_distrib,
      Finset.sum_congr rfl fun f' _ => k1 f']
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hS]
    rw [e0, e1, e2]
    split_ifs <;> ring
  · rw [corr, corr, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun f' _ => k2 f']
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hS]
    rw [e1, e2]
    ring

/-! ### Characters of `F` -/

theorem charT_corr [Finite F] (a b : F → ℤ) (ψ : AddChar F ℂ) :
    conj (charT a ψ) * charT b ψ = charT (corr a b) ψ := by
  calc conj (charT a ψ) * charT b ψ
      = ∑ y, ∑ x, ((a y : ℂ) * ψ (-y)) * ((b x : ℂ) * ψ x) := by
        rw [charT, charT, map_sum, Finset.sum_mul_sum]
        simp only [map_mul, map_intCast, AddChar.map_neg_eq_conj]
    _ = ∑ y, ∑ f, (a y : ℂ) * b (y + f) * ψ f := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← Equiv.sum_comp (Equiv.addLeft y)]
        refine Finset.sum_congr rfl fun f _ => ?_
        simp only [Equiv.coe_addLeft]
        rw [show ψ (y + f) = ψ y * ψ f from AddChar.map_add_eq_mul ψ y f]
        have : ψ (-y) * ψ y = 1 := by
          rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
        linear_combination ((a y : ℂ) * b (y + f) * ψ f) * this
    _ = charT (corr a b) ψ := by
        rw [Finset.sum_comm, charT]
        simp only [corr, Int.cast_sum, Int.cast_mul, Finset.sum_mul]

/-- `ψ(w) = A + Bω` in Eisenstein coordinates. -/
noncomputable def eA (w : F → ℤ) (ψ : AddChar F ℂ) : ℤ := ∑ f, w f * charEisA ψ f

/-- `B` in `ψ(w) = A + Bω`. -/
noncomputable def eB (w : F → ℤ) (ψ : AddChar F ℂ) : ℤ := ∑ f, w f * charEisB ψ f

theorem charT_eq_eis (h3 : ∀ f : F, 3 • f = 0) (w : F → ℤ) (ψ : AddChar F ℂ) :
    charT w ψ = (eA w ψ : ℂ) + eB w ψ * eisOmega := by
  simp only [charT, eA, eB, Int.cast_sum, Int.cast_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← charEisA_add_charEisB h3 ψ f]
  ring

theorem conj_eis (a b : ℤ) :
    conj ((a : ℂ) + b * eisOmega) = ((a - b : ℤ) : ℂ) + (-b : ℤ) * eisOmega := by
  simp only [map_add, map_mul, map_intCast, conj_eisOmega]
  push_cast
  ring

/-- The norm equation and the reality condition in coordinates. -/
theorem pair_coords [DecidableEq F] (h3 : ∀ f : F, 3 • f = 0) {z v : F → ℤ} {n : ℤ} {r' : ℤ}
    (h1 : ∀ f, corr z z f + r' * corr v v f = if f = 0 then 4 * n else 0)
    (h2 : ∀ f, corr z v f - corr v z f = 0) (ψ : AddChar F ℂ) :
    (eA z ψ ^ 2 - eA z ψ * eB z ψ + eB z ψ ^ 2) +
        r' * (eA v ψ ^ 2 - eA v ψ * eB v ψ + eB v ψ ^ 2) = 4 * n ∧
      eA z ψ * eB v ψ = eA v ψ * eB z ψ := by
  have hN : conj (charT z ψ) * charT z ψ + r' * (conj (charT v ψ) * charT v ψ) = 4 * n := by
    rw [charT_corr, charT_corr, charT, charT, Finset.mul_sum, ← Finset.sum_add_distrib]
    have e : ∀ f, (corr z z f : ℂ) * ψ f + r' * ((corr v v f : ℂ) * ψ f) =
        ((if f = 0 then 4 * n else 0 : ℤ) : ℂ) * ψ f := by
      intro f
      rw [← h1 f]
      push_cast
      ring
    simp only [e]
    simp
  have hR : conj (charT z ψ) * charT v ψ - conj (charT v ψ) * charT z ψ = 0 := by
    rw [charT_corr, charT_corr, charT, charT, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun f _ => ?_
    have := h2 f
    have : (corr z v f : ℂ) = corr v z f := by exact_mod_cast (sub_eq_zero.1 this)
    rw [this, sub_self]
  rw [charT_eq_eis h3, charT_eq_eis h3, conj_eis, conj_eis] at hN hR
  set a₁ := eA z ψ
  set b₁ := eB z ψ
  set a₂ := eA v ψ
  set b₂ := eB v ψ
  have hω := eisOmega_sq_add
  constructor
  · have e : (((a₁ ^ 2 - a₁ * b₁ + b₁ ^ 2) + r' * (a₂ ^ 2 - a₂ * b₂ + b₂ ^ 2) : ℤ) : ℂ) =
        ((4 * n : ℤ) : ℂ) := by
      push_cast at hN ⊢
      linear_combination hN + (b₁ ^ 2 + r' * b₂ ^ 2 : ℂ) * hω
    exact_mod_cast e
  · have e : ((a₁ * b₂ - a₂ * b₁ : ℤ) : ℂ) * (2 * eisOmega + 1) = 0 := by
      push_cast at hR ⊢
      linear_combination hR + (2 * (b₁ : ℂ) * b₂ - 2 * b₁ * b₂) * hω
    have hne : (2 * eisOmega + 1 : ℂ) ≠ 0 := by
      intro h0
      have := congrArg Complex.im h0
      simp only [Complex.add_im, Complex.mul_im, eisOmega, Complex.one_im] at this
      norm_num at this
    have := (mul_eq_zero.1 e).resolve_right hne
    have : a₁ * b₂ - a₂ * b₁ = 0 := by exact_mod_cast this
    linarith

/-! ### The checks -/

/-- `b` is an admissible `N(ψ v)`: `a = 4n − r b ≥ 0` and `a b` is a square. -/
def admissible (n r b : ℕ) : Bool :=
  decide (r * b ≤ 4 * n) && (List.range (4 * n + 1)).any fun s => s * s == (4 * n - r * b) * b

/-- Q3b: every admissible `N(ψ z) = 4n − r b` is at least `X`. -/
def checkB (n r X : ℕ) : Bool :=
  (List.range (4 * n + 1)).all fun b => !admissible n r b || decide (X ≤ 4 * n - r * b)

/-- Q3a: for every admissible `b`, every `c + dω` of norm `b` has `4 ∣ c, d` (box `N`); and
`4n` is not a square. -/
def checkA (n r N : ℕ) : Bool :=
  ((List.range (4 * n + 1)).all fun b => !admissible n r b ||
    (decide (4 * (b : ℤ) < 3 * ((N : ℤ) + 1) ^ 2) &&
      (List.range (2 * N + 1)).all fun i => (List.range (2 * N + 1)).all fun i' =>
        let c : ℤ := (i : ℤ) - N
        let d : ℤ := (i' : ℤ) - N
        decide (c ^ 2 - c * d + d ^ 2 ≠ b) || decide (c % 4 = 0 ∧ d % 4 = 0))) &&
    (List.range (4 * n + 1)).all fun s => s * s != 4 * n

theorem admissible_of {n r : ℕ} (hr : 1 ≤ r) {Nz Nv P : ℤ} (hz : 0 ≤ Nz) (hv : 0 ≤ Nv)
    (hsum : Nz + r * Nv = 4 * n) (hsq : Nz * Nv = P ^ 2) :
    admissible n r Nv.toNat = true ∧ Nz = ((4 * n - r * Nv.toNat : ℕ) : ℤ) := by
  have hv' : (Nv.toNat : ℤ) = Nv := Int.toNat_of_nonneg hv
  have hle : r * Nv.toNat ≤ 4 * n := by
    have : (r : ℤ) * (Nv.toNat : ℤ) ≤ 4 * n := by rw [hv']; linarith
    exact_mod_cast this
  have hNz : Nz = ((4 * n - r * Nv.toNat : ℕ) : ℤ) := by
    rw [Nat.cast_sub hle]
    push_cast
    rw [hv']
    linarith
  refine ⟨?_, hNz⟩
  unfold admissible
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range, beq_iff_eq]
  refine ⟨hle, P.natAbs, ?_, ?_⟩
  · have hNzle : Nz ≤ 4 * n := by nlinarith
    have hNvle : Nv ≤ 4 * n := by
      have : (r : ℤ) ≥ 1 := by exact_mod_cast hr
      nlinarith
    have hP : (P.natAbs : ℤ) ^ 2 ≤ (4 * n) ^ 2 := by
      rw [Int.natAbs_sq, ← hsq]
      nlinarith
    have : (P.natAbs : ℤ) ≤ 4 * n := by
      have h0 : (0 : ℤ) ≤ 4 * n := by positivity
      exact (pow_le_pow_iff_left₀ (by positivity) h0 two_ne_zero).1 hP
    omega
  · have : ((P.natAbs * P.natAbs : ℕ) : ℤ) = (((4 * n - r * Nv.toNat) * Nv.toNat : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_mul, ← hNz, hv', Int.natCast_natAbs, abs_mul_abs_self, hsq, sq]
    exact_mod_cast this

theorem checkB_sound {n r X : ℕ} (hc : checkB n r X = true) {b : ℕ}
    (hb : admissible n r b = true) (hb4 : b < 4 * n + 1) : X ≤ 4 * n - r * b := by
  unfold checkB at hc
  rw [List.all_eq_true] at hc
  have := hc b (List.mem_range.2 hb4)
  simp only [hb, Bool.not_true, Bool.false_or, decide_eq_true_eq] at this
  exact this

theorem checkA_sound {n r N : ℕ} (hc : checkA n r N = true) :
    (∀ b : ℕ, admissible n r b = true → b < 4 * n + 1 → ∀ c d : ℤ, c ^ 2 - c * d + d ^ 2 = b →
      4 ∣ c ∧ 4 ∣ d) ∧ ∀ s : ℕ, s < 4 * n + 1 → s * s ≠ 4 * n := by
  unfold checkA at hc
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  obtain ⟨h1, h2⟩ := hc
  refine ⟨fun b hb hb4 c d hcd => ?_, fun s hs => by simpa using h2 s hs⟩
  have := h1 b hb4
  simp only [hb, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range] at this
  obtain ⟨hN, hbox⟩ := this
  obtain ⟨e1, e2, e3, e4⟩ := eis_abs_le hcd hN
  have hi := hbox (c + N).toNat (by omega) (d + N).toNat (by omega)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hi
  rw [show ((c + N).toNat : ℤ) - N = c by omega, show ((d + N).toNat : ℤ) - N = d by omega]
    at hi
  rcases hi with h | ⟨h, h'⟩
  · exact absurd hcd h
  · exact ⟨Int.dvd_of_emod_eq_zero h, Int.dvd_of_emod_eq_zero h'⟩

/-- Q3a or Q3b for `n`, `r`, `|F| = c` (box `N`, bound `X`). -/
def PairKills (n r c N X : ℕ) : Prop :=
  (checkA n r N = true ∧ Nat.gcd 4 c = 1) ∨ (checkB n r X = true ∧ 16 * c < X)

instance (n r c N X : ℕ) : Decidable (PairKills n r c N X) := by
  unfold PairKills; infer_instance

omit [Fintype F] in
theorem nsmul_eq_self_of_three (h3 : ∀ f : F, 3 • f = 0) {p : ℕ} (hp3 : p % 3 = 1) (f : F) :
    p • f = f := by
  rw [← Nat.div_add_mod p 3, hp3, add_nsmul, one_nsmul, mul_comm 3, ← smul_smul, h3,
    smul_zero, zero_add]

theorem norm_nonneg' (a b : ℤ) : 0 ≤ a ^ 2 - a * b + b ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg a, sq_nonneg b]

theorem conj_mul_self_eis (a b : ℤ) :
    conj ((a : ℂ) + b * eisOmega) * ((a : ℂ) + b * eisOmega) =
      ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℂ) := by
  rw [conj_eis]
  push_cast
  linear_combination -(b : ℂ) ^ 2 * eisOmega_sq_add

/-- Q1–Q3: no SDS in `F × Z_r` (`3F = 0`, `n = p ≡ 1 mod 3` prime) when the class counts give
the pair and Q3a or Q3b kills it. -/
theorem not_hasSDS_pair (h3 : ∀ f : F, 3 • f = 0) {k : ℕ} {lam : ℤ} {p : ℕ}
    (hp : p.Prime) (hn : (k : ℤ) - lam = p) (hp3 : p % 3 = 1)
    (hcop : Nat.Coprime p (Fintype.card F * r)) (hr1 : 1 ≤ r)
    (cls : ZMod r → Fin 3) (rep : Fin 3 → ZMod r)
    (hP : ∀ a : ZMod r, ∃ i : ℕ, (p : ZMod r) ^ i * rep (cls a) = a)
    {b₁ b₂ : ZMod r} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (hM : ∀ i j, 4 * clsCount cls 0 i j - 2 * clsCount cls b₁ i j - 2 * clsCount cls b₂ i j =
      zc i * zc j + r * (vc i * vc j))
    (hM' : ∀ i j, zc i * vc j - vc i * zc j = 2 * (clsCount cls b₁ i j - clsCount cls b₂ i j))
    {c N X : ℕ} (hc : Fintype.card F = c) (hkill : PairKills p r c N X) :
    ¬ HasSDS (F × ZMod r) k lam := by
  classical
  rintro ⟨D₀, hD₀⟩
  have hcard : Fintype.card (F × ZMod r) = Fintype.card F * r := by
    rw [Fintype.card_prod, ZMod.card]
  have hn0 : (k : ℤ) - lam ≠ 0 := by rw [hn]; exact_mod_cast hp.ne_zero
  have hcopG : IsCoprime (Fintype.card (F × ZMod r) : ℤ) ((k : ℤ) - lam) := by
    rw [hn, hcard, Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
    exact hcop.symm
  obtain ⟨a, ha⟩ := hD₀.exists_translate_fixed' hn0 hcopG
  have hfix := ha p (by rw [hcard]; exact hcop) (fun q hq hqn => ⟨1, fun x => by
    have hq' : q = p := by
      rw [hn] at hqn
      exact (Nat.prime_dvd_prime_iff_eq hq hp).1 (Int.natCast_dvd_natCast.1 hqn)
    rw [hq', pow_one]⟩)
  set D : F × ZMod r → SignType := fun x => D₀ (x + a) with hDdef
  have hD : IsSDS k lam D := hD₀.translate a
  have hinv : ∀ f b, D (f, (p : ZMod r) * b) = D (f, b) := by
    intro f b
    have := hfix (f, b)
    simp only [Prod.smul_mk, nsmul_eq_self_of_three h3 hp3, nsmul_eq_mul] at this
    exact this
  have hpow : ∀ f b (i : ℕ), D (f, (p : ZMod r) ^ i * b) = D (f, b) := by
    intro f b i
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', mul_assoc, hinv, ih]
  have hrep : ∀ f a', D (f, a') = D (f, rep (cls a')) := by
    intro f a'
    obtain ⟨i, hi⟩ := hP a'
    conv_lhs => rw [← hi]
    exact hpow f _ i
  have hpc := pair_corr hD cls rep hrep hb₁ hb₂ hM hM'
  set z := pz D rep with hz
  set v := pv D rep with hv
  have hco := pair_coords (n := (k : ℤ) - lam) (r' := r) h3 (fun f => (hpc f).1)
    (fun f => (hpc f).2)
  -- `|D| ≤ 1`, so `|z| ≤ 4`, `|v| ≤ 2`
  have hdc : ∀ f i, -1 ≤ dc D rep f i ∧ dc D rep f i ≤ 1 := by
    intro f i
    unfold dc
    cases D (f, rep i) <;> simp
  have hzb : ∀ f, -4 ≤ z f ∧ z f ≤ 4 := by
    intro f
    simp only [hz, pz, Fin.sum_univ_three, zc]
    have := hdc f 0
    have := hdc f 1
    have := hdc f 2
    constructor <;> linarith
  have hvb : ∀ f, -2 ≤ v f ∧ v f ≤ 2 := by
    intro f
    simp only [hv, pv, Fin.sum_univ_three, vc]
    have := hdc f 1
    have := hdc f 2
    constructor <;> linarith
  -- per character: the norms and the square
  have hbound : ∀ ψ : AddChar F ℂ,
      (eA v ψ ^ 2 - eA v ψ * eB v ψ + eB v ψ ^ 2).toNat < 4 * p + 1 := by
    intro ψ
    obtain ⟨e1, -⟩ := hco ψ
    rw [hn] at e1
    have := norm_nonneg' (eA z ψ) (eB z ψ)
    have := norm_nonneg' (eA v ψ) (eB v ψ)
    have hr' : (1 : ℤ) ≤ r := by exact_mod_cast hr1
    have : eA v ψ ^ 2 - eA v ψ * eB v ψ + eB v ψ ^ 2 ≤ 4 * p := by nlinarith
    omega
  have hadm : ∀ ψ : AddChar F ℂ,
      admissible p r (eA v ψ ^ 2 - eA v ψ * eB v ψ + eB v ψ ^ 2).toNat = true ∧
        eA z ψ ^ 2 - eA z ψ * eB z ψ + eB z ψ ^ 2 =
          ((4 * p - r * (eA v ψ ^ 2 - eA v ψ * eB v ψ + eB v ψ ^ 2).toNat : ℕ) : ℤ) := by
    intro ψ
    obtain ⟨e1, e2⟩ := hco ψ
    rw [hn] at e1
    refine admissible_of hr1 (norm_nonneg' _ _) (norm_nonneg' _ _) e1
      (P := eA z ψ * eA v ψ - eB z ψ * eA v ψ + eB z ψ * eB v ψ) ?_
    linear_combination (eA z ψ * eB v ψ - eA v ψ * eB z ψ -
      (eA z ψ * eA v ψ - eB z ψ * eA v ψ + eB z ψ * eB v ψ)) * e2
  rcases hkill with ⟨hA, hgcd⟩ | ⟨hB, hX⟩
  · -- Q3a: `v ≡ 0` mod 4, so `v = 0`
    obtain ⟨hA1, hA2⟩ := checkA_sound hA
    have h4 : ∀ ψ : AddChar F ℂ, 4 ∣ eA v ψ ∧ 4 ∣ eB v ψ := fun ψ =>
      hA1 _ (hadm ψ).1 (hbound ψ) _ _ (Int.toNat_of_nonneg (norm_nonneg' _ _)).symm
    have hv0 : ∀ f, v f = 0 := by
      intro f
      have hinv' := sum_charT_mul v f
      set α : ℤ := ∑ ψ : AddChar F ℂ,
        (eA v ψ * charEisA ψ (-f) - eB v ψ * charEisB ψ (-f)) with hα
      set β : ℤ := ∑ ψ : AddChar F ℂ, (eA v ψ * charEisB ψ (-f) +
        eB v ψ * charEisA ψ (-f) - eB v ψ * charEisB ψ (-f)) with hβ
      have hsum : ∑ ψ : AddChar F ℂ, charT v ψ * ψ (-f) = (α : ℂ) + β * eisOmega := by
        simp only [hα, hβ, Int.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ψ _ => ?_
        rw [charT_eq_eis h3, ← charEisA_add_charEisB h3 ψ (-f)]
        push_cast
        linear_combination (eB v ψ : ℂ) * charEisB ψ (-f) * eisOmega_sq_add
      rw [hsum] at hinv'
      have hαv := (eis_coord_inj (a := α) (b := β) (a' := (Fintype.card F : ℤ) * v f)
        (b' := 0) (by rw [hinv']; push_cast; ring)).1
      have h4α : (4 : ℤ) ∣ α := Finset.dvd_sum fun ψ _ =>
        dvd_sub (dvd_mul_of_dvd_left (h4 ψ).1 _) (dvd_mul_of_dvd_left (h4 ψ).2 _)
      rw [hαv, hc] at h4α
      have hcop4 : IsCoprime (4 : ℤ) c := by
        rw [Int.isCoprime_iff_gcd_eq_one]
        exact_mod_cast hgcd
      have h4v := hcop4.dvd_of_dvd_mul_left h4α
      have := hvb f
      omega
    have hzero : eA v 0 = 0 ∧ eB v 0 = 0 ∧ eB z 0 = 0 := by
      simp [eA, eB, charEisA, charEisB, hv0]
    obtain ⟨e1, -⟩ := hco 0
    rw [hzero.1, hzero.2.1, hzero.2.2, hn] at e1
    have hS : (eA z 0).natAbs * (eA z 0).natAbs = 4 * p := by
      have : (((eA z 0).natAbs * (eA z 0).natAbs : ℕ) : ℤ) = ((4 * p : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Int.natCast_natAbs, abs_mul_abs_self]
        push_cast
        linarith
      exact_mod_cast this
    have hlt : (eA z 0).natAbs < 4 * p + 1 := by nlinarith
    exact hA2 _ hlt hS
  · -- Q3b: Parseval
    have hge : ∀ ψ : AddChar F ℂ, (X : ℤ) ≤ eA z ψ ^ 2 - eA z ψ * eB z ψ + eB z ψ ^ 2 := by
      intro ψ
      rw [(hadm ψ).2]
      exact_mod_cast checkB_sound hB (hadm ψ).1 (hbound ψ)
    have hpars : ∑ ψ : AddChar F ℂ, ((eA z ψ ^ 2 - eA z ψ * eB z ψ + eB z ψ ^ 2 : ℤ) : ℂ) =
        Fintype.card F * ((corr z z 0 : ℤ) : ℂ) := by
      have h0 := sum_charT_mul (corr z z) 0
      simp only [neg_zero, AddChar.map_zero_eq_one, mul_one] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun ψ _ => ?_
      rw [← conj_mul_self_eis, ← charT_eq_eis h3, charT_corr]
    have hcorr : corr z z 0 = ∑ y, z y ^ 2 := by
      simp [corr, sq]
    have hpars' : ∑ ψ : AddChar F ℂ, (eA z ψ ^ 2 - eA z ψ * eB z ψ + eB z ψ ^ 2) =
        c * ∑ y, z y ^ 2 := by
      rw [← hc, ← hcorr]
      exact_mod_cast hpars
    have hlow : (c : ℤ) * X ≤ c * ∑ y, z y ^ 2 := by
      rw [← hpars']
      have := Finset.sum_le_sum fun ψ (_ : ψ ∈ Finset.univ) => hge ψ
      rw [Finset.sum_const, Finset.card_univ, AddChar.card_eq, hc, nsmul_eq_mul] at this
      exact this
    have hup : ∑ y, z y ^ 2 ≤ 16 * c := by
      have : ∑ y, z y ^ 2 ≤ ∑ _y : F, (16 : ℤ) :=
        Finset.sum_le_sum fun y _ => by have := hzb y; nlinarith
      rw [Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul] at this
      linarith
    have hcF : (0 : ℤ) < c := by rw [← hc]; exact_mod_cast Fintype.card_pos
    have hX' : (16 * c : ℤ) < X := by exact_mod_cast hX
    nlinarith

end PeriodPair

end SignedDifferenceSets

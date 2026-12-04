module

public import SignedDifferenceSets.CosetOwnership
public import SignedDifferenceSets.Rigid
public import SignedDifferenceSets.Square

/-!
# Rule D: line signs on a `Z_p × Z_p` Sylow part (contrast round 3, review R85)

`G = (ZMod p × ZMod p) × W`, `k − λ = p² m²`, `p ∤ m`, `p` self-conjugate on `W`, every prime of
`m` self-conjugate on `W` and on `ZMod p`, `|W|` prime to `p m`.

* The contraction `X₀` onto `W` is rigid (C54: `Rigid.eq_rigid`), `X₀ = b + ε₀ p m [h₀]` with
  `p ∣ b`, so `X₀ = p Δ` with `Δ ∈ {d₀, d₁ = d₀ + ε₀ m}`.
* Direction `j`: the line sums `F(a, w) = lines D j w a` have `|F| ≤ p`, are `≡` mod `p` in each
  coset (`lines_congr`), sum to `p Δ(w)`, and `Σ_{w,a} (F − Δ)² = C` with
  `p C = p (k + λ (p − 1)) − (k + λ (p² − 1))` (C3 twice).
* The image `Z_j` on `ZMod p` is rigid, `Z_j = b_j + ε_j p m [h_j]` (`zL_rigid`), so the columns'
  gains `F(h_j, w) − Δ(w)` add up to `ε_j (p − 1) m` at total cost `C`. Each column is one of the
  enumerated `types p (Δ w)`; the knapsack over the cosets (`reachN`, `step`) decides which signs
  are feasible.
* `Σ_j Z_j(0) ≡ Σ D (mod p)` (every point off `0` lies on one line) gives
  `Σ D ≡ p m Σ_j ε_j (mod p²)` (D2's congruence).

`ruleDCheck` (by `decide`) checks every case of `Σ D = ±s` and `ε₀`: no sign is feasible, or only
one is and the congruence fails. `not_hasSDS` closes the row.
-/

@[expose] public section

open Finset

namespace SignedDifferenceSets.RuleD

open Tomography CosetOwnership

/-! ### Column types and the knapsack (decidable) -/

/-- The entries of `[-p, p]` congruent to `r` mod `p`. -/
def vals (p : ℕ) (r : ℤ) : List ℤ :=
  ((List.range (2 * p + 1)).map fun i : ℕ => (i : ℤ) - p).filter fun v => (v - r) % p == 0

/-- All lists of length `n` with entries in `opts`. -/
def allLists (opts : List ℤ) : ℕ → List (List ℤ)
  | 0 => [[]]
  | n + 1 => opts.flatMap fun x => (allLists opts n).map (x :: ·)

theorem mem_allLists (opts : List ℤ) :
    ∀ (n : ℕ) (l : List ℤ), l.length = n → (∀ x ∈ l, x ∈ opts) → l ∈ allLists opts n
  | 0, [], _, _ => by simp [allLists]
  | n + 1, x :: l, hl, h => by
    simp only [allLists, List.mem_flatMap, List.mem_map]
    exact ⟨x, h x (by simp), l,
      mem_allLists opts n l (by simpa using hl) (fun y hy => h y (by simp [hy])), rfl⟩

/-- The (gain, cost) pairs of the columns of mean `d`: entries in `[-p, p]`, congruent mod `p`,
sum `p d`; the gain `a_i − d` at any position `i`, the cost `Σ_j (a_j − d)²`. -/
def types (p : ℕ) (d : ℤ) : List (ℤ × ℤ) :=
  ((List.range p).flatMap fun r : ℕ =>
    ((allLists (vals p r) p).filter fun l => l.sum == p * d).flatMap fun l =>
      l.map fun y => (y - d, (l.map fun z => (z - d) * (z - d)).sum)).dedup

/-- Pairwise sums with cost at most `C`. -/
def step (S T : List (ℤ × ℤ)) (C : ℤ) : List (ℤ × ℤ) :=
  ((S.flatMap fun x => T.map fun y => (x.1 + y.1, x.2 + y.2)).filter fun z => z.2 ≤ C).dedup

/-- Sums of `n` pairs from `T` with cost at most `C`. -/
def reachN (T : List (ℤ × ℤ)) (C : ℤ) : ℕ → List (ℤ × ℤ)
  | 0 => [(0, 0)]
  | n + 1 => step (reachN T C n) T C

theorem mem_step {S T : List (ℤ × ℤ)} {C : ℤ} {x y : ℤ × ℤ} (hx : x ∈ S) (hy : y ∈ T)
    (hC : x.2 + y.2 ≤ C) : (x.1 + y.1, x.2 + y.2) ∈ step S T C := by
  simp only [step, List.mem_dedup, List.mem_filter, List.mem_flatMap, List.mem_map,
    decide_eq_true_eq]
  exact ⟨⟨x, hx, y, hy, rfl⟩, hC⟩

theorem sum_mem_reachN {ι : Type*} (T : List (ℤ × ℤ)) (C : ℤ) (f : ι → ℤ × ℤ) :
    ∀ s : Finset ι, (∀ i ∈ s, f i ∈ T) → (∀ i ∈ s, 0 ≤ (f i).2) → ∑ i ∈ s, (f i).2 ≤ C →
      (∑ i ∈ s, (f i).1, ∑ i ∈ s, (f i).2) ∈ reachN T C s.card := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => intros; simp [reachN]
  | insert a s ha ih =>
    intro hT hnn hC
    rw [Finset.card_insert_of_notMem ha, reachN, Finset.sum_insert ha, Finset.sum_insert ha]
    have h0 : 0 ≤ (f a).2 := hnn a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha] at hC
    have hrec := ih (fun i hi => hT i (Finset.mem_insert_of_mem hi))
      (fun i hi => hnn i (Finset.mem_insert_of_mem hi)) (by linarith)
    have := mem_step (C := C) hrec (hT a (Finset.mem_insert_self a s)) (by simp only; linarith)
    simpa only [add_comm] using this

/-- The signs: none feasible, or one and the congruence `t ≡ p m Σ ε (mod p²)` fails. -/
def signsOK (p m N : ℕ) (C t d0 d1 : ℤ) : Bool :=
  let F := step (reachN (types p d0) C (N - 1)) (types p d1) C
  let fp := decide ((((p : ℤ) - 1) * m, C) ∈ F)
  let fm := decide ((-(((p : ℤ) - 1) * m), C) ∈ F)
  (!fp && !fm) || (fp && !fm && (t - p * m * (p + 1)) % (p * p) != 0) ||
    (fm && !fp && (t + p * m * (p + 1)) % (p * p) != 0)

/-- One case `Σ D = t`, `X₀ = b + ε₀ p m [h₀]` with `N b = t − ε₀ p m`, `d₀ = b / p`. -/
def caseOK (p m N : ℕ) (C t e0 : ℤ) : Bool :=
  if (t - e0 * p * m) % N = 0 ∧ (t - e0 * p * m) / N % p = 0 then
    signsOK p m N C t ((t - e0 * p * m) / N / p) ((t - e0 * p * m) / N / p + e0 * m)
  else true

/-- The row check of rule D (`N = |W|`, `s ≥ 0`, `s² = k + λ (v − 1)`, the total cost `C`). -/
def ruleDCheck (p m N k : ℕ) (lam s C : ℤ) : Bool :=
  decide (0 ≤ s) && decide (s * s = k + lam * ((p * p * N : ℕ) - 1)) &&
    decide (p * C = p * (k + lam * (p - 1)) - (k + lam * (p * p - 1))) &&
    caseOK p m N C s 1 && caseOK p m N C s (-1) && caseOK p m N C (-s) 1 &&
    caseOK p m N C (-s) (-1)

/-! ### Columns -/

variable {p : ℕ} [hp : Fact p.Prime]

theorem sum_map_range (g : ℕ → ℤ) :
    ∀ n, ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ,
      sum_map_range g n]
    simp

/-- A column (entries `≡` mod `p` in `[-p, p]`, sum `p d`) has one of the enumerated types. -/
theorem mem_types (a : ZMod p → ℤ) (d : ℤ) (hab : ∀ j, |a j| ≤ p)
    (hc : ∀ j, (p : ℤ) ∣ a j - a 0) (hs : ∑ j, a j = p * d) (h : ZMod p) :
    (a h - d, ∑ j, (a j - d) * (a j - d)) ∈ types p d := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
  set l := (List.range p).map fun i : ℕ => a (i : ZMod p) with hl
  have hsum (f : ℤ → ℤ) : (l.map f).sum = ∑ j, f (a j) := by
    rw [hl, List.map_map, sum_zmod_eq_sum_range, ← sum_map_range]
    rfl
  set r : ℕ := (a 0 % p).toNat with hr
  have hr' : (r : ℤ) = a 0 % p := Int.toNat_of_nonneg (Int.emod_nonneg _ hp0.ne')
  have hrp : r < p := by
    have := Int.emod_lt_of_pos (a 0) hp0
    omega
  have hmem : ∀ x ∈ l, x ∈ vals p r := by
    intro x hx
    rw [hl, List.mem_map] at hx
    obtain ⟨i, -, rfl⟩ := hx
    have hb := abs_le.1 (hab (i : ZMod p))
    simp only [vals, List.mem_filter, List.mem_map, List.mem_range, beq_iff_eq]
    refine ⟨⟨(a (i : ZMod p) + p).toNat, by omega, by omega⟩, ?_⟩
    rw [hr']
    obtain ⟨c, hc'⟩ := hc (i : ZMod p)
    have : a (i : ZMod p) - a 0 % p = p * c + p * (a 0 / p) := by
      have := Int.emod_add_ediv_mul (a 0) p
      linear_combination hc' - this
    rw [this, ← mul_add, Int.mul_emod_right]
  have hlen : l.length = p := by simp [hl]
  have hall := mem_allLists (vals p r) p l hlen hmem
  have hls : l.sum = p * d := by
    have := hsum id
    simp only [List.map_id] at this
    rw [this]
    exact hs
  have hah : a h ∈ l := by
    rw [hl, List.mem_map]
    exact ⟨h.val, List.mem_range.2 (ZMod.val_lt h), by rw [ZMod.natCast_zmod_val]⟩
  simp only [types, List.mem_dedup, List.mem_flatMap, List.mem_range, List.mem_filter,
    List.mem_map, beq_iff_eq]
  refine ⟨r, hrp, l, ⟨hall, hls⟩, a h, hah, ?_⟩
  rw [hsum]

/-! ### The setting -/

variable {W : Type} [AddCommGroup W] [Fintype W] [DecidableEq W]

/-- The coset sums along a composite map add up the coset sums along the first map
(as `MaDescentFull.contract_comp`). -/
theorem contract_comp' {G H L : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H]
    [Fintype H] [DecidableEq H] [AddCommGroup L] [DecidableEq L] (φ : G →+ H) (ψ : H →+ L)
    (D : G → SignType) (l : L) :
    contract (ψ.comp φ) D l = ∑ h ∈ Finset.univ.filter (fun h => ψ h = l), contract φ D h := by
  simp only [contract, AddMonoidHom.coe_comp, Function.comp_apply]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun x => ψ (φ x) = l))
    (t := Finset.univ.filter (fun h => ψ h = l)) (g := φ) (fun x hx => by simpa using hx)]
  refine Finset.sum_congr rfl fun h hh => Finset.sum_congr ?_ fun _ _ => rfl
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
  constructor
  · exact fun hx => hx.2
  · intro hx
    exact ⟨by rw [hx, hh], hx⟩

/-- The contraction onto `W`. -/
def cW (D : (ZMod p × ZMod p) × W → SignType) : W → ℤ :=
  contract (AddMonoidHom.snd (ZMod p × ZMod p) W) D

/-- The image of direction `j` on `ZMod p`. -/
def zL (D : (ZMod p × ZMod p) × W → SignType) (j : ℕ) : ZMod p → ℤ :=
  contract ((lineMap p j).comp (AddMonoidHom.fst (ZMod p × ZMod p) W)) D

theorem cW_eq_sum (D : (ZMod p × ZMod p) × W → SignType) (j : ℕ) (w : W) :
    cW D w = ∑ a, lines D j w a := by
  have e : AddMonoidHom.snd (ZMod p × ZMod p) W =
      (AddMonoidHom.snd (ZMod p) W).comp (dir p W j) := AddMonoidHom.ext fun _ => rfl
  rw [cW, e, contract_comp', Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single w (fun b _ hb => by simp [hb]) (by simp)]
  simp [lines]

theorem zL_eq_sum (D : (ZMod p × ZMod p) × W → SignType) (j : ℕ) (a : ZMod p) :
    zL D j a = ∑ w, lines D j w a := by
  have e : (lineMap p j).comp (AddMonoidHom.fst (ZMod p × ZMod p) W) =
      (AddMonoidHom.fst (ZMod p) W).comp (dir p W j) := AddMonoidHom.ext fun _ => rfl
  rw [zL, e, contract_comp', Finset.sum_filter, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
  simp [lines]

omit [AddCommGroup W] [DecidableEq W] in
theorem card_G : Fintype.card ((ZMod p × ZMod p) × W) = (p * p) * Fintype.card W := by
  simp [ZMod.card]

/-- C3 on a surjection with fibres of size `c`: autocorrelation `q² [g = 0] + λ c`. -/
theorem autocorr_of_card {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
    [DecidableEq H] {k : ℕ} {lam : ℤ} {D : G → SignType} (hD : IsSDS k lam D) {φ : G →+ H}
    (hφ : Function.Surjective φ) {c : ℕ} (hc1 : 1 ≤ c)
    (hcard : Fintype.card G = c * Fintype.card H) {q : ℤ} (hq : (k : ℤ) - lam = q * q) (g : H) :
    ∑ h, contract φ D h * contract φ D (h + g) = (if g = 0 then q * q else 0) + lam * c := by
  by_cases hg : g = 0
  · subst hg
    simp only [add_zero, ↓reduceIte]
    rw [hD.contract_sq, card_fibre_eq hφ hcard, Nat.cast_sub hc1]
    push_cast
    linarith
  · rw [hD.contract_autocorr φ g hg, card_fibre_eq hφ hcard]
    simp [hg]

/-- Constant mod `p` and mod every prime power of `m` (C5 on `ZMod p`): constant mod `p m`. -/
theorem congr_pm {m : ℕ} (Z : ZMod p → ℤ) (μ : ℤ)
    (hZ : ∀ g, ∑ h, Z h * Z (h + g) =
      (if g = 0 then ((p : ℤ) * m) * ((p : ℤ) * m) else 0) + μ)
    (hcp : ∀ a, (p : ℤ) ∣ Z a - Z 0) (hpm : ¬ (p : ℤ) ∣ m) (hm0 : 0 < m)
    (hscP : ∀ r : ℕ, r.Prime → (r : ℤ) ∣ m → ∃ i, 0 < i ∧ ∀ x : ZMod p, r ^ i • x = -x)
    (a : ZMod p) : ((p : ℤ) * m) ∣ Z a - Z 0 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hq0 : ((p : ℤ) * m) ≠ 0 := mul_ne_zero (by exact_mod_cast hp.out.ne_zero) (by omega)
  refine dvd_of_forall_prime_pow_dvd hq0 fun r hr hrq => ?_
  by_cases hrp : r = p
  · subst hrp
    refine ⟨1, by simpa using hcp a, fun h => hpm ?_⟩
    rw [pow_succ, pow_one] at h
    exact (mul_dvd_mul_iff_left (by exact_mod_cast hp.out.ne_zero)).1 h
  · have hrm : (r : ℤ) ∣ m := by
      rcases (Int.Prime.dvd_mul' hr hrq) with h | h
      · exfalso
        have h' : r ∣ p := Int.natCast_dvd_natCast.1 h
        exact hrp ((Nat.prime_dvd_prime_iff_eq hr hp.out).1 h')
      · exact h
    have : Fact r.Prime := ⟨hr⟩
    obtain ⟨i, hi, hc⟩ := hscP r hr hrm
    have hH : (Fintype.card (ZMod p) : ZMod r) ≠ 0 := by
      rw [ZMod.card, Ne, ZMod.natCast_eq_zero_iff]
      exact fun h => hrp ((Nat.prime_dvd_prime_iff_eq hr hp.out).1 h)
    set E := ((p : ℤ) * m).natAbs.factorization r
    have hE : (r : ℤ) ^ E ∣ (p : ℤ) * m := by
      have h1 : r ^ E ∣ ((p : ℤ) * m).natAbs := Nat.ordProj_dvd _ r
      have h2 := Int.natCast_dvd.2 h1
      push_cast at h2
      exact h2
    have h2E : (r : ℤ) ^ (2 * E) ∣ ((p : ℤ) * m) * ((p : ℤ) * m) := by
      rw [two_mul, pow_add]; exact mul_dvd_mul hE hE
    refine ⟨E, ?_, fun h => ?_⟩
    · exact Int.modEq_iff_dvd.1
        (congr_pow_of_autocorr hi hc hH ⟨1, one_ne_zero_zmod⟩ E Z _ μ hZ h2E 0 a)
    · exact Nat.pow_succ_factorization_not_dvd (Int.natAbs_ne_zero.2 hq0) hr
        (Int.natCast_dvd.1 (by exact_mod_cast h))

omit [DecidableEq W] in
/-- `Σ_j Z_j(0) ≡ Σ D (mod p)`: a point `(u, w)` with `u ≠ 0` lies on one line through `0`. -/
theorem dvd_sum_zL (D : (ZMod p × ZMod p) × W → SignType) :
    (p : ℤ) ∣ ∑ j ∈ Finset.range (p + 1), zL D j 0 - ∑ x, (D x : ℤ) := by
  have h1 (j : ℕ) : zL D j 0 = ∑ x, if lineMap p j x.1 = 0 then (D x : ℤ) else 0 := by
    rw [zL, contract, Finset.sum_filter]
    rfl
  simp only [h1]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun x _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  by_cases hx : x.1 = 0
  · rw [hx]
    simp only [map_zero, Finset.filter_true_of_mem (fun _ _ => trivial), Finset.card_range]
    exact ⟨D x, by push_cast; ring⟩
  · rw [card_lines_eq_one hx]
    simp

/-! ### One direction -/

variable {k : ℕ} {lam : ℤ} {D : (ZMod p × ZMod p) × W → SignType}

omit [DecidableEq W] in
/-- The image of direction `j` is rigid: `Z_j = b_j + ε_j p m [h_j]`. -/
theorem zL_rigid (hD : IsSDS k lam D) {m : ℕ} (hn : (k : ℤ) - lam = p ^ 2 * m ^ 2)
    (hm0 : 0 < m) (hpm : ¬ (p : ℤ) ∣ m) {i : ℕ} (hi : 0 < i) (hc : ∀ x : W, p ^ i • x = -x)
    (hcert : CycloFacts p 1)
    (hscP : ∀ r : ℕ, r.Prime → (r : ℤ) ∣ m → ∃ i, 0 < i ∧ ∀ x : ZMod p, r ^ i • x = -x)
    (j : ℕ) : ∃ bj : ℤ, ∃ hj : ZMod p, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ∀ a, zL D j a = bj + if a = hj then ε * (p * m) else 0 := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hq : (k : ℤ) - lam = ((p : ℤ) * m) * ((p : ℤ) * m) := by rw [hn]; ring
  have hcong := lines_congr hD ⟨m ^ 2, hn⟩ hi hc hcert j
  have hφ : Function.Surjective ((lineMap p j).comp (AddMonoidHom.fst (ZMod p × ZMod p) W)) :=
    fun a => by
      obtain ⟨u, hu⟩ := lineMap_surjective p j a
      exact ⟨(u, 0), hu⟩
  have hNpos : 0 < Fintype.card W := Fintype.card_pos
  have hcardφ : Fintype.card ((ZMod p × ZMod p) × W) =
      (p * Fintype.card W) * Fintype.card (ZMod p) := by
    rw [card_G, ZMod.card]; ring
  have hZac : ∀ g, ∑ h, zL D j h * zL D j (h + g) =
      (if g = 0 then ((p : ℤ) * m) * ((p : ℤ) * m) else 0) + lam * (p * Fintype.card W : ℕ) :=
    autocorr_of_card hD hφ (Nat.one_le_iff_ne_zero.2
      (Nat.mul_ne_zero hp.out.ne_zero hNpos.ne')) hcardφ hq
  have hZp (a : ZMod p) : (p : ℤ) ∣ zL D j a - zL D j 0 := by
    rw [zL_eq_sum, zL_eq_sum, ← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun w _ => hcong w a
  have hZpm := congr_pm (zL D j) _ hZac hZp hpm hm0 hscP
  exact Rigid.eq_rigid (a := zL D j) (q := (p : ℤ) * m)
    (mul_ne_zero hp0 (by exact_mod_cast hm0.ne')) hZac
    (fun x => (Int.modEq_iff_dvd.2 (hZpm x)).symm) (by rw [ZMod.card]; exact hp.out.two_le)

/-- The total cost of a direction: `Σ_{w,a} (F − Δ)² = C`. -/
theorem cost_eq (hD : IsSDS k lam D) (Δ : W → ℤ) (hΔ : ∀ w, p * Δ w = cW D w) {C : ℤ}
    (hC : p * C = p * (k + lam * (p - 1)) - (k + lam * (p * p - 1))) (j : ℕ) :
    ∑ w, ∑ a, (lines D j w a - Δ w) * (lines D j w a - Δ w) = C := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hp1 : 1 ≤ p := hp.out.one_lt.le
  have hlsum (w : W) : ∑ a, lines D j w a = p * Δ w := by rw [hΔ, cW_eq_sum D j]
  refine mul_left_cancel₀ hp0 ?_
  have hS2 : ∑ w, ∑ a, lines D j w a * lines D j w a = k + lam * (p - 1) := by
    have h := hD.contract_sq (dir p W j)
    rw [card_fibre_dir, Fintype.sum_prod_type, Finset.sum_comm, Nat.cast_sub hp1] at h
    simpa [lines] using h
  have hX2 : ∑ w, cW D w * cW D w = k + lam * (p * p - 1) := by
    have h := hD.contract_sq (AddMonoidHom.snd (ZMod p × ZMod p) W)
    rw [card_fibre_eq (fun w => ⟨(0, w), rfl⟩) card_G, Nat.cast_sub (Nat.one_le_iff_ne_zero.2
      (Nat.mul_ne_zero hp.out.ne_zero hp.out.ne_zero))] at h
    simpa [cW] using h
  have e1 (w : W) : ∑ a, (lines D j w a - Δ w) * (lines D j w a - Δ w) =
      ∑ a, lines D j w a * lines D j w a - 2 * Δ w * ∑ a, lines D j w a +
        p * (Δ w * Δ w) := by
    have h3 : ∑ a : ZMod p, Δ w * Δ w = p * (Δ w * Δ w) := by
      simp [Finset.sum_const, Finset.card_univ, ZMod.card]
    rw [← h3, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  have e2 : ∑ w, ∑ a, (lines D j w a - Δ w) * (lines D j w a - Δ w) =
      ∑ w, ∑ a, lines D j w a * lines D j w a - ∑ w, p * (Δ w * Δ w) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [e1, hlsum]
    ring
  have e3 : ∑ w, cW D w * cW D w = p * ∑ w, p * (Δ w * Δ w) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← hΔ]
    ring
  rw [e2, hS2, mul_sub, ← e3, hX2, hC]

/-- `Σ_x D x` as a sum of coset sums. -/
theorem sum_contract' {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
    [DecidableEq H] (φ : G →+ H) (D : G → SignType) :
    ∑ h, contract φ D h = ∑ x, (D x : ℤ) :=
  sum_fibre φ fun x => (D x : ℤ)

/-- Direction `j`: the image `Z_j = b_j + ε_j p m [h_j]`, gains `ε_j (p − 1) m` at total
cost `C`. -/
theorem dir_facts (hD : IsSDS k lam D) {m : ℕ} (hn : (k : ℤ) - lam = p ^ 2 * m ^ 2)
    (hm0 : 0 < m) (hpm : ¬ (p : ℤ) ∣ m) {i : ℕ} (hi : 0 < i) (hc : ∀ x : W, p ^ i • x = -x)
    (hcert : CycloFacts p 1)
    (hscP : ∀ r : ℕ, r.Prime → (r : ℤ) ∣ m → ∃ i, 0 < i ∧ ∀ x : ZMod p, r ^ i • x = -x)
    (Δ : W → ℤ) (hΔ : ∀ w, p * Δ w = cW D w) {C : ℤ}
    (hC : p * C = p * (k + lam * (p - 1)) - (k + lam * (p * p - 1))) (j : ℕ) :
    ∃ ε bj : ℤ, (ε = 1 ∨ ε = -1) ∧ p * bj = (∑ x, (D x : ℤ)) - ε * (p * m) ∧
      (p : ℤ) ∣ zL D j 0 - bj ∧ ∃ hj : ZMod p,
        ∑ w, (lines D j w hj - Δ w) = ε * ((p : ℤ) - 1) * m ∧
        ∑ w, ∑ a, (lines D j w a - Δ w) * (lines D j w a - Δ w) = C := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  obtain ⟨bj, hj, ε, hε, hZ⟩ := zL_rigid hD hn hm0 hpm hi hc hcert hscP j
  have hsumZ : ∑ a, zL D j a = ∑ x, (D x : ℤ) := sum_contract' _ D
  have hsumZ' : ∑ a, zL D j a = p * bj + ε * (p * m) := by
    simp only [hZ, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsumΔ : p * ∑ w, Δ w = ∑ x, (D x : ℤ) := by
    rw [Finset.mul_sum]
    simp only [hΔ]
    exact sum_contract' _ D
  refine ⟨ε, bj, hε, by linarith, ?_, hj, ?_, cost_eq hD Δ hΔ hC j⟩
  · rw [hZ 0]
    split_ifs
    · exact ⟨ε * m, by ring⟩
    · simp
  · refine mul_left_cancel₀ hp0 ?_
    rw [Finset.sum_sub_distrib, mul_sub, hsumΔ, ← zL_eq_sum, hZ hj]
    simp only [↓reduceIte]
    linear_combination -(hsumZ.symm.trans hsumZ')

/-! ### The rule -/

section Rule

variable {m i : ℕ} (hD : IsSDS k lam D) (hn : (k : ℤ) - lam = p ^ 2 * m ^ 2) (hm0 : 0 < m)
  (hpm : ¬ (p : ℤ) ∣ m) (hi : 0 < i) (hc : ∀ x : W, p ^ i • x = -x) (hcert : CycloFacts p 1)

include hD hn hm0 hpm hi hc hcert

/-- `X₀ = p d₀ + ε₀ p m [h₀]` (C54) and `Σ D = |W| p d₀ + ε₀ p m`. -/
theorem exists_rigid
    (hscW : ∀ r : ℕ, r.Prime → (r : ℤ) ∣ m → ∃ i, 0 < i ∧ ∀ x : W, r ^ i • x = -x)
    (hcopW : IsCoprime (Fintype.card W : ℤ) ((p : ℤ) * m)) (hW : 2 ≤ Fintype.card W) :
    ∃ d0 : ℤ, ∃ h0 : W, ∃ e0 : ℤ, (e0 = 1 ∨ e0 = -1) ∧
      (∀ w, cW D w = p * d0 + if w = h0 then e0 * (p * m) else 0) ∧
      ∑ x, (D x : ℤ) = Fintype.card W * (p * d0) + e0 * (p * m) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hq : (k : ℤ) - lam = ((p : ℤ) * m) * ((p : ℤ) * m) := by rw [hn]; ring
  have hcong := lines_congr hD ⟨m ^ 2, hn⟩ hi hc hcert
  have hψ : Function.Surjective (AddMonoidHom.snd (ZMod p × ZMod p) W) := fun w => ⟨(0, w), rfl⟩
  have hXac := autocorr_of_card hD hψ (Nat.one_le_iff_ne_zero.2
    (Nat.mul_ne_zero hp.out.ne_zero hp.out.ne_zero)) card_G hq
  have hX1 : ∃ g : W, g ≠ 0 := Fintype.exists_ne_of_one_lt_card (by omega) 0
  have hsc : ∀ r : ℕ, r.Prime → (r : ℤ) ∣ (p : ℤ) * m →
      ∃ i : ℕ, 0 < i ∧ ∀ x : W, r ^ i • x = -x := by
    intro r hr hrq
    rcases Int.Prime.dvd_mul' hr hrq with h | h
    · have : r = p := (Nat.prime_dvd_prime_iff_eq hr hp.out).1 (Int.natCast_dvd_natCast.1 h)
      subst this
      exact ⟨i, hi, hc⟩
    · exact hscW r hr h
  have hq0 : (p : ℤ) * m ≠ 0 := mul_ne_zero hp0 (by exact_mod_cast hm0.ne')
  have hXc := Rigid.congr_mod_of_selfConj (a := cW D) hq0 hXac hsc hcopW hX1
  obtain ⟨b, h0, e0, he0, hX⟩ := Rigid.eq_rigid (a := cW D) hq0 hXac hXc hW
  have hXp (w : W) : (p : ℤ) ∣ cW D w := by
    rw [cW_eq_sum D 0]
    have : ∑ a, lines D 0 w a = ∑ a, (lines D 0 w a - lines D 0 w 0) + p * lines D 0 w 0 := by
      rw [Finset.sum_sub_distrib]
      simp [ZMod.card]
    rw [this]
    exact dvd_add (Finset.dvd_sum fun a _ => hcong 0 w a) (dvd_mul_right _ _)
  obtain ⟨w1, hw1⟩ := Fintype.exists_ne_of_one_lt_card (by omega) h0
  have hpb : (p : ℤ) ∣ b := by
    have := hXp w1
    rw [hX w1] at this
    simpa [hw1] using this
  obtain ⟨d0, hd0⟩ := hpb
  refine ⟨d0, h0, e0, he0, fun w => by rw [hX w, hd0], ?_⟩
  have := sum_contract' (AddMonoidHom.snd (ZMod p × ZMod p) W) D
  change ∑ w, cW D w = _ at this
  simp only [hX, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at this
  rw [← this, hd0]

/-- Direction `j` after `exists_rigid`: its sign and image, and the knapsack over the cosets
`w ≠ h₀` reaching the gain and cost left for the coset `h₀`. -/
theorem dir_rest
    (hscP : ∀ r : ℕ, r.Prime → (r : ℤ) ∣ m → ∃ i, 0 < i ∧ ∀ x : ZMod p, r ^ i • x = -x)
    {C : ℤ} (hC : p * C = p * (k + lam * (p - 1)) - (k + lam * (p * p - 1)))
    {d0 e0 : ℤ} {h0 : W} (hX : ∀ w, cW D w = p * d0 + if w = h0 then e0 * (p * m) else 0)
    (j : ℕ) :
    ∃ ε bj : ℤ, ∃ hj : ZMod p, (ε = 1 ∨ ε = -1) ∧ p * bj = (∑ x, (D x : ℤ)) - ε * (p * m) ∧
      (p : ℤ) ∣ zL D j 0 - bj ∧
      (ε * ((p : ℤ) - 1) * m - (lines D j h0 hj - (d0 + e0 * m)),
        C - ∑ a, (lines D j h0 a - (d0 + e0 * m)) * (lines D j h0 a - (d0 + e0 * m))) ∈
        reachN (types p d0) C (Fintype.card W - 1) := by
  set Δ : W → ℤ := fun w => d0 + if w = h0 then e0 * m else 0 with hΔdef
  have hΔ (w : W) : p * Δ w = cW D w := by
    rw [hX w]
    simp only [hΔdef]
    split_ifs <;> ring
  have hcong := lines_congr hD ⟨m ^ 2, hn⟩ hi hc hcert j
  obtain ⟨ε, bj, hε, hbj, hzb, hj, hgain, hcost⟩ :=
    dir_facts hD hn hm0 hpm hi hc hcert hscP Δ hΔ hC j
  refine ⟨ε, bj, hj, hε, hbj, hzb, ?_⟩
  set f : W → ℤ × ℤ := fun w => (lines D j w hj - Δ w,
    ∑ a, (lines D j w a - Δ w) * (lines D j w a - Δ w)) with hf
  have hnn (w : W) : 0 ≤ (f w).2 := Finset.sum_nonneg fun a _ => mul_self_nonneg _
  have hsplit (g : W → ℤ) : ∑ w, g w = g h0 + ∑ w ∈ Finset.univ.erase h0, g w := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ h0)]
  have hcard : (Finset.univ.erase h0).card = Fintype.card W - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have h2 := hsplit (fun w => (f w).2)
  have h1 := hsplit (fun w => (f w).1)
  simp only [hf] at h1 h2
  rw [hgain] at h1
  rw [hcost] at h2
  have hR := sum_mem_reachN (types p d0) C f (Finset.univ.erase h0)
    (fun w hw => by
      have := mem_types (lines D j w) (Δ w) (abs_lines_le D j w) (hcong w)
        (by rw [hΔ, cW_eq_sum D j]) hj
      simpa only [hf, hΔdef, Finset.ne_of_mem_erase hw, ↓reduceIte, add_zero] using this)
    (fun w _ => hnn w) (by simp only [hf]; linarith [hnn h0])
  rw [hcard] at hR
  have hΔ0 : Δ h0 = d0 + e0 * m := by simp [hΔdef]
  simp only [hf, hΔ0] at hR h1 h2
  have e1 : ε * ((p : ℤ) - 1) * m - (lines D j h0 hj - (d0 + e0 * m)) =
      ∑ w ∈ Finset.univ.erase h0, (lines D j w hj - Δ w) := by linarith
  have e2 : C - ∑ a, (lines D j h0 a - (d0 + e0 * m)) * (lines D j h0 a - (d0 + e0 * m)) =
      ∑ w ∈ Finset.univ.erase h0,
        ∑ a, (lines D j w a - Δ w) * (lines D j w a - Δ w) := by linarith
  rw [e1, e2]
  exact hR

end Rule

omit [DecidableEq W] in
/-- D2's congruence: `Σ D ≡ p m Σ_j ε_j (mod p²)`. -/
theorem sq_dvd_sub (D : (ZMod p × ZMod p) × W → SignType) {m : ℕ} (ε bj : ℕ → ℤ)
    (hbj : ∀ j, p * bj j = (∑ x, (D x : ℤ)) - ε j * (p * m))
    (hzb : ∀ j, (p : ℤ) ∣ zL D j 0 - bj j) :
    (p : ℤ) ^ 2 ∣ (∑ x, (D x : ℤ)) - p * m * ∑ j ∈ Finset.range (p + 1), ε j := by
  set t := ∑ x, (D x : ℤ)
  have h1 : (p : ℤ) ∣ ∑ j ∈ Finset.range (p + 1), bj j - t := by
    have e : ∑ j ∈ Finset.range (p + 1), bj j - t =
        (∑ j ∈ Finset.range (p + 1), zL D j 0 - t) -
          ∑ j ∈ Finset.range (p + 1), (zL D j 0 - bj j) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [e]
    exact dvd_sub (dvd_sum_zL D) (Finset.dvd_sum fun j _ => hzb j)
  obtain ⟨c, hcd⟩ := h1
  refine ⟨c, ?_⟩
  have e1 : (p : ℤ) * ∑ j ∈ Finset.range (p + 1), bj j =
      ∑ j ∈ Finset.range (p + 1), (t - ε j * (p * m)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => hbj j
  have e2 : (p : ℤ) * ∑ j ∈ Finset.range (p + 1), bj j =
      (p + 1) * t - p * m * ∑ j ∈ Finset.range (p + 1), ε j := by
    rw [e1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.sum_mul]
    push_cast
    ring
  linear_combination (p : ℤ) * hcd - e2

omit [DecidableEq W] in
/-- `Σ D = ±s` from C1. -/
theorem sum_eq_or (D : (ZMod p × ZMod p) × W → SignType) (hD : IsSDS k lam D) {s : ℤ}
    (hs2 : s * s = k + lam * ((p * p * Fintype.card W : ℕ) - 1)) :
    ∑ x, (D x : ℤ) = s ∨ ∑ x, (D x : ℤ) = -s := by
  have h2 := hD.sum_sq
  rw [card_G] at h2
  have : (∑ x, (D x : ℤ)) * (∑ x, (D x : ℤ)) = s * s := by
    rw [hs2, ← sq, h2]
  exact mul_self_eq_mul_self_iff.1 this

/-- Unfolds `caseOK` at the actual case. -/
theorem caseOK_iff {m N : ℕ} {C t e0 d0 : ℤ} (hN : 0 < N)
    (ht : t = N * (p * d0) + e0 * (p * m)) :
    caseOK p m N C t e0 = signsOK p m N C t d0 (d0 + e0 * m) := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hN0 : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  have hnum : t - e0 * p * m = N * (p * d0) := by rw [ht]; ring
  have hdiv : (t - e0 * p * m) / N = p * d0 := by rw [hnum, Int.mul_ediv_cancel_left _ hN0]
  have hcond : (t - e0 * p * m) % N = 0 ∧ (t - e0 * p * m) / N % p = 0 :=
    ⟨by rw [hnum]; exact Int.mul_emod_right _ _, by rw [hdiv]; exact Int.mul_emod_right _ _⟩
  rw [caseOK]
  simp only [hcond, and_self, ↓reduceIte]
  rw [hdiv, Int.mul_ediv_cancel_left _ hp0]

omit hp in
/-- `signsOK` and the directions' feasible signs with the congruence: a contradiction. -/
theorem false_of_signsOK {m N : ℕ} {C t d0 d1 : ℤ} (h : signsOK p m N C t d0 d1 = true)
    (ε : ℕ → ℤ) (hε : ∀ j, ε j = 1 ∨ ε j = -1)
    (hfeas : ∀ j, (ε j * ((p : ℤ) - 1) * m, C) ∈
      step (reachN (types p d0) C (N - 1)) (types p d1) C)
    (hsumcong : (p : ℤ) ^ 2 ∣ t - p * m * ∑ j ∈ Finset.range (p + 1), ε j) : False := by
  set F := step (reachN (types p d0) C (N - 1)) (types p d1) C
  have hall (e : ℤ) (he : e = 1 ∨ e = -1)
      (hno : (e * ((p : ℤ) - 1) * m, C) ∉ F) : ∀ j, ε j = -e := by
    intro j
    have hf := hfeas j
    rcases hε j with h | h <;> rw [h] at hf ⊢ <;> rcases he with rfl | rfl <;>
      first | exact absurd hf hno | norm_num
  have hsq : ((p : ℤ) * p) ∣ t - p * m * ∑ j ∈ Finset.range (p + 1), ε j := by
    rwa [← sq]
  simp only [signsOK, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  rcases h with (⟨hfp, hfm⟩ | ⟨⟨hfp, hfm⟩, hmod⟩) | ⟨⟨hfm, hfp⟩, hmod⟩
  · rcases hε 0 with h | h
    · exact hfp (by have := hfeas 0; rwa [h, one_mul] at this)
    · exact hfm (by have := hfeas 0; rwa [h, neg_one_mul, neg_mul] at this)
  · have hm1 := hall (-1) (Or.inr rfl) (by rwa [neg_one_mul, neg_mul])
    simp only [hm1, neg_neg, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsq
    apply hmod
    apply Int.emod_eq_zero_of_dvd
    obtain ⟨c, hc⟩ := hsq
    exact ⟨c, by push_cast at hc ⊢; linear_combination hc⟩
  · have hp1 := hall 1 (Or.inl rfl) (by rwa [one_mul])
    simp only [hp1, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at hsq
    apply hmod
    apply Int.emod_eq_zero_of_dvd
    obtain ⟨c, hc⟩ := hsq
    exact ⟨c, by push_cast at hc ⊢; linear_combination hc⟩

omit [DecidableEq W] in
/-- Rule D: no SDS when `ruleDCheck` holds. -/
theorem not_hasSDS {m : ℕ} {s C : ℤ} (hn : (k : ℤ) - lam = p ^ 2 * m ^ 2) (hm0 : 0 < m)
    (hpm : ¬ (p : ℤ) ∣ m) {i : ℕ} (hi : 0 < i) (hc : ∀ x : W, p ^ i • x = -x)
    (hcert : CycloFacts p 1)
    (hscW : ∀ r : ℕ, r.Prime → (r : ℤ) ∣ m → ∃ i, 0 < i ∧ ∀ x : W, r ^ i • x = -x)
    (hcopW : IsCoprime (Fintype.card W : ℤ) ((p : ℤ) * m))
    (hscP : ∀ r : ℕ, r.Prime → (r : ℤ) ∣ m → ∃ i, 0 < i ∧ ∀ x : ZMod p, r ^ i • x = -x)
    (hW : 2 ≤ Fintype.card W)
    (hchk : ruleDCheck p m (Fintype.card W) k lam s C = true) :
    ¬ HasSDS ((ZMod p × ZMod p) × W) k lam := by
  classical
  rintro ⟨D, hD⟩
  simp only [ruleDCheck, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨-, hs2⟩, hC⟩, c1⟩, c2⟩, c3⟩, c4⟩ := hchk
  obtain ⟨d0, h0, e0, he0, hX, ht⟩ :=
    exists_rigid hD hn hm0 hpm hi hc hcert hscW hcopW hW
  have hdir := fun j => dir_rest hD hn hm0 hpm hi hc hcert hscP hC hX j
  choose ε bj hj hε hbj hzb hR using hdir
  have hfeas (j : ℕ) : (ε j * ((p : ℤ) - 1) * m, C) ∈
      step (reachN (types p d0) C (Fintype.card W - 1)) (types p (d0 + e0 * m)) C := by
    have hcong := lines_congr hD ⟨m ^ 2, hn⟩ hi hc hcert j
    have hT := mem_types (lines D j h0) (d0 + e0 * m) (abs_lines_le D j h0) (hcong h0)
      (by
        rw [← cW_eq_sum D j, hX]
        simp only [↓reduceIte]
        ring) (hj j)
    have := mem_step (C := C) (hR j) hT (by simp)
    simp only [sub_add_cancel] at this
    exact this
  have hcase : caseOK p m (Fintype.card W) C (∑ x, (D x : ℤ)) e0 = true := by
    rcases sum_eq_or D hD hs2 with h | h <;> rcases he0 with h' | h' <;> rw [h, h'] <;>
      assumption
  rw [caseOK_iff Fintype.card_pos ht] at hcase
  exact false_of_signsOK hcase ε hε hfeas (sq_dvd_sub D ε bj hbj hzb)

end SignedDifferenceSets.RuleD

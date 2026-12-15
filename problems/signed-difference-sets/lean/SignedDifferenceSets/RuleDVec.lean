module

public import SignedDifferenceSets.RuleDJoint

/-!
# Rule D with an enumerated contraction (`W = ZMod N`, `X₀` not rigid)

When the primes of `m` are not self-conjugate on `W`, `X₀ = p Δ` is not rigid; then every `Δ`
is enumerated: an integer vector on `ZMod N` with `|Δ| ≤ p` (`|X₀| ≤ p²`), sum `Σ D / p`, square
sum `Q` (`p² Q = k + λ (p² − 1)`, C3) and autocorrelation `λ` off `0` (`vecs`, pruned by
Cauchy–Schwarz, `mem_vecs`; `autoOK`). Each `Δ` is closed by the knapsack over all cosets
(`signsF`: no sign feasible, or one and the congruence fails) or by the joined columns of one
coset `x₀` (`jsearch` with the other cosets' knapsack, as in `RuleDJoint.lean`). `vecCheck` runs
this for `Σ D = ±s`; `not_hasSDS_vec` closes the row.
-/

@[expose] public section

open Finset

namespace SignedDifferenceSets.RuleD

open Tomography CosetOwnership

/-! ### Vectors (decidable) -/

/-- Lists of length `n`, entries in `[-B, B]`, sum `T`, square sum `Q`. -/
def vecs (B : ℕ) : ℕ → ℤ → ℤ → List (List ℤ)
  | 0, T, Q => if T = 0 ∧ Q = 0 then [[]] else []
  | n + 1, T, Q => ((List.range (2 * B + 1)).map fun i : ℕ => (i : ℤ) - B).flatMap fun x =>
      if x * x ≤ Q ∧ (T - x) * (T - x) ≤ n * (Q - x * x) then
        (vecs B n (T - x) (Q - x * x)).map (x :: ·)
      else []

/-- Cauchy–Schwarz for a list. -/
theorem list_cs : ∀ l : List ℤ, l.sum * l.sum ≤ l.length * (l.map fun x => x * x).sum
  | [] => by simp
  | a :: l => by
    have ih := list_cs l
    have hq : 0 ≤ (l.map fun x => x * x).sum :=
      List.sum_nonneg fun y hy => by
        obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
        exact mul_self_nonneg x
    simp only [List.sum_cons, List.length_cons, List.map_cons]
    push_cast
    set n : ℤ := (l.length : ℤ)
    set S := l.sum
    set Q := (l.map fun x => x * x).sum
    have hn : 0 ≤ n := by positivity
    rcases eq_or_lt_of_le hn with h0 | hpos
    · have hS : S * S ≤ 0 := by rw [← h0] at ih; simpa using ih
      have : S = 0 := by nlinarith [mul_self_nonneg S]
      rw [this, ← h0]
      nlinarith [mul_self_nonneg a]
    · nlinarith [mul_self_nonneg (n * a - S), mul_nonneg (by linarith : (0 : ℤ) ≤ n + 1)
        (by linarith : 0 ≤ n * Q - S * S)]

theorem mem_vecs (B : ℕ) : ∀ (l : List ℤ) (T Q : ℤ), (∀ x ∈ l, |x| ≤ B) → l.sum = T →
    (l.map fun x => x * x).sum = Q → l ∈ vecs B l.length T Q
  | [], T, Q, _, hT, hQ => by
    simp only [List.sum_nil, List.map_nil] at hT hQ
    simp [vecs, ← hT, ← hQ]
  | a :: l, T, Q, hB, hT, hQ => by
    simp only [List.sum_cons, List.map_cons] at hT hQ
    have hq : 0 ≤ (l.map fun x => x * x).sum :=
      List.sum_nonneg fun y hy => by
        obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
        exact mul_self_nonneg x
    have hcs := list_cs l
    have ha := abs_le.1 (hB a (by simp))
    have hrec := mem_vecs B l (T - a) (Q - a * a) (fun x hx => hB x (by simp [hx]))
      (by linarith) (by linarith)
    simp only [List.length_cons, vecs, List.mem_flatMap, List.mem_map, List.mem_range]
    refine ⟨a, ⟨(a + B).toNat, by omega, by omega⟩, ?_⟩
    have hc : a * a ≤ Q ∧ (T - a) * (T - a) ≤ (l.length : ℤ) * (Q - a * a) := ⟨by linarith, by
      have e1 : T - a = l.sum := by linarith
      have e2 : Q - a * a = (l.map fun x => x * x).sum := by linarith
      rw [e1, e2]; exact hcs⟩
    simp only [hc, and_self, ↓reduceIte]
    exact List.mem_map.2 ⟨l, hrec, rfl⟩

/-- Autocorrelation `λ` at every nonzero shift of a list read cyclically. -/
def autoOK (N : ℕ) (l : List ℤ) (lam : ℤ) : Bool :=
  (List.range N).all fun g => g == 0 ||
    ((List.range N).map fun i => l.getD i 0 * l.getD ((i + g) % N) 0).sum == lam

/-- Sums of one pair from each list, cost at most `C`. -/
def reachL (C : ℤ) : List (List (ℤ × ℤ)) → List (ℤ × ℤ)
  | [] => [(0, 0)]
  | T :: Ts => step (reachL C Ts) T C

theorem mem_reachL (C : ℤ) (f : ℕ → ℤ × ℤ) (T : ℕ → List (ℤ × ℤ)) :
    ∀ is : List ℕ, (∀ i ∈ is, f i ∈ T i) → (∀ i ∈ is, 0 ≤ (f i).2) →
      (is.map fun i => (f i).2).sum ≤ C →
      ((is.map fun i => (f i).1).sum, (is.map fun i => (f i).2).sum) ∈ reachL C (is.map T)
  | [] => by intros; simp [reachL]
  | i :: is => by
    intro hT hnn hC
    simp only [List.map_cons, List.sum_cons, reachL] at hC ⊢
    have h0 := hnn i (by simp)
    have hnn' : ∀ j ∈ is, 0 ≤ (f j).2 := fun j hj => hnn j (by simp [hj])
    have hs0 : 0 ≤ (is.map fun i => (f i).2).sum :=
      List.sum_nonneg fun y hy => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
        exact hnn' x hx
    have hrest := mem_reachL C f T is (fun j hj => hT j (by simp [hj])) hnn' (by linarith)
    have := mem_step (C := C) hrest (hT i (by simp)) (by dsimp only; linarith)
    simpa only [add_comm] using this

/-- Signs over a knapsack set `F`: none feasible, or one and the congruence fails. -/
def signsF (p m : ℕ) (C t : ℤ) (F : List (ℤ × ℤ)) : Bool :=
  let fp := decide ((((p : ℤ) - 1) * m, C) ∈ F)
  let fm := decide ((-(((p : ℤ) - 1) * m), C) ∈ F)
  (!fp && !fm) || (fp && !fm && (t - p * m * (p + 1)) % (p * p) != 0) ||
    (fm && !fp && (t + p * m * (p + 1)) % (p * p) != 0)

theorem false_of_signsF {p m : ℕ} {C t : ℤ} {F : List (ℤ × ℤ)} (h : signsF p m C t F = true)
    (ε : ℕ → ℤ) (hε : ∀ j, ε j = 1 ∨ ε j = -1)
    (hfeas : ∀ j, (ε j * ((p : ℤ) - 1) * m, C) ∈ F)
    (hsumcong : (p : ℤ) ^ 2 ∣ t - p * m * ∑ j ∈ Finset.range (p + 1), ε j) : False := by
  have hall (e : ℤ) (he : e = 1 ∨ e = -1)
      (hno : (e * ((p : ℤ) - 1) * m, C) ∉ F) : ∀ j, ε j = -e := by
    intro j
    have hf := hfeas j
    rcases hε j with h | h <;> rw [h] at hf ⊢ <;> rcases he with rfl | rfl <;>
      first | exact absurd hf hno | norm_num
  have hsq : ((p : ℤ) * p) ∣ t - p * m * ∑ j ∈ Finset.range (p + 1), ε j := by
    rwa [← sq]
  simp only [signsF, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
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

/-- The options at a coset of mean `d₁`, given the other cosets' knapsack `R`. -/
def optsR (p m : ℕ) (C d1 : ℤ) (R : List (ℤ × ℤ)) : List (ℤ × List ℤ) :=
  (cols p d1).flatMap fun l => ([1, -1] : List ℤ).filterMap fun e =>
    if (List.range p).any (fun i => decide ((e * ((p : ℤ) - 1) * m - (l.getD i 0 - d1),
        C - cost d1 l) ∈ R)) then some (e, l) else none

/-- The indices `≠ x₀` below `N`. -/
def others (N x0 : ℕ) : List ℕ := (List.range N).filter (· ≠ x0)

/-- The joined columns of coset `x₀` admit no choice. -/
def jointAt (p m N : ℕ) (C t : ℤ) (l : List ℤ) (x0 : ℕ) : Bool :=
  jsearch p m t (l.getD x0 0)
    (optsR p m C (l.getD x0 0) (reachL C ((others N x0).map fun i => types p (l.getD i 0))))
    (p + 1) 0 (List.replicate (p * p) 0) 0

/-- One contraction `Δ` (as a list): not one, or closed by the signs or by one coset. -/
def vecCase (p m N : ℕ) (lam C t : ℤ) (l : List ℤ) : Bool :=
  !autoOK N l lam ||
    signsF p m C t (reachL C ((List.range N).map fun i => types p (l.getD i 0))) ||
    (List.range N).any (jointAt p m N C t l)

/-- The row check (`N = |W|`, `s² = k + λ (v − 1)`, total cost `C`, `p² Q = k + λ (p² − 1)`). -/
def vecCheck (p m N k : ℕ) (lam s C Q : ℤ) : Bool :=
  decide (0 ≤ s) && decide (s * s = k + lam * ((p * p * N : ℕ) - 1)) &&
    decide (p * C = p * (k + lam * (p - 1)) - (k + lam * (p * p - 1))) &&
    decide ((p : ℤ) * p * Q = k + lam * (p * p - 1)) && decide ((p : ℤ) ∣ s) &&
    (vecs p N (s / p) Q).all (vecCase p m N lam C s) &&
    (vecs p N (-s / p) Q).all (vecCase p m N lam C (-s))

/-- `vecCase` at one given coset `x₀` (a certificate: no other coset is tried). -/
def vecCaseAt (p m N : ℕ) (lam C t : ℤ) (l : List ℤ) (x0 : ℕ) : Bool :=
  !autoOK N l lam ||
    signsF p m C t (reachL C ((List.range N).map fun i => types p (l.getD i 0))) ||
    (decide (x0 < N) && jointAt p m N C t l x0)

theorem vecCase_of_at {p m N : ℕ} {lam C t : ℤ} {l : List ℤ} {x0 : ℕ}
    (h : vecCaseAt p m N lam C t l x0 = true) : vecCase p m N lam C t l = true := by
  simp only [vecCaseAt, vecCase, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  rcases h with h | ⟨hx, hj⟩
  · exact Or.inl h
  · exact Or.inr (List.any_eq_true.2 ⟨x0, List.mem_range.2 hx, hj⟩)

/-- `vecCheck` from its parts, so that the vectors can be checked one declaration at a time. -/
theorem vecCheck_of {p m N k : ℕ} {lam s C Q : ℤ} (h0 : 0 ≤ s)
    (hs2 : s * s = k + lam * ((p * p * N : ℕ) - 1))
    (hC : p * C = p * (k + lam * (p - 1)) - (k + lam * (p * p - 1)))
    (hQ : (p : ℤ) * p * Q = k + lam * (p * p - 1)) (hps : (p : ℤ) ∣ s)
    (hp : (vecs p N (s / p) Q).all (vecCase p m N lam C s) = true)
    (hn : (vecs p N (-s / p) Q).all (vecCase p m N lam C (-s)) = true) :
    vecCheck p m N k lam s C Q = true := by
  simp only [vecCheck, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨h0, hs2⟩, hC⟩, hQ⟩, hps⟩, hp⟩, hn⟩

/-! ### Sums over `ZMod N` as list sums -/

theorem sum_zmodN {N : ℕ} [NeZero N] (F : ZMod N → ℤ) :
    ∑ w, F w = ((List.range N).map fun i : ℕ => F (i : ZMod N)).sum := by
  rw [sum_map_range]
  refine Finset.sum_bij' (fun t _ => t.val) (fun i _ => (i : ZMod N)) (fun t _ => ?_)
    (fun i _ => Finset.mem_univ _) (fun t _ => ZMod.natCast_zmod_val t)
    (fun i hi => ZMod.val_cast_of_lt (Finset.mem_range.1 hi)) (fun t _ => ?_)
  · exact Finset.mem_range.2 (ZMod.val_lt t)
  · rw [ZMod.natCast_zmod_val]

theorem sum_range_split (g : ℕ → ℤ) : ∀ (n x0 : ℕ), x0 < n →
    ((List.range n).map g).sum = g x0 + ((others n x0).map g).sum
  | 0, x0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, x0, h => by
    simp only [others, List.range_succ, List.filter_append, List.map_append, List.sum_append]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h' | rfl
    · have ih := sum_range_split g n x0 h'
      simp only [others] at ih
      have hne : x0 ≠ n := by omega
      have hB : ([n].filter fun x => decide (x ≠ x0)) = [n] := by simp [hne.symm]
      rw [ih, hB]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      ring
    · have hf : ((List.range x0).filter fun x => decide (x ≠ x0)) = List.range x0 := by
        rw [List.filter_eq_self]
        intro a ha
        simp only [List.mem_range] at ha
        simp only [ne_eq, decide_eq_true_eq]
        omega
      have hB : ([x0].filter fun x => decide (x ≠ x0)) = [] := by simp
      rw [hf, hB]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      ring

/-! ### The row -/

variable {p : ℕ}

theorem getD_map_range {N : ℕ} (Δ : ℕ → ℤ) {i : ℕ} (hi : i < N) :
    ((List.range N).map Δ).getD i 0 = Δ i := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- Rule D with an enumerated contraction on `W = ZMod N`: no SDS when `vecCheck` holds. -/
theorem not_hasSDS_vec {N : ℕ} [NeZero N] {k : ℕ} {lam : ℤ} {m : ℕ} {s C Q : ℤ}
    [Fact p.Prime] (hn : (k : ℤ) - lam = p ^ 2 * m ^ 2) (hm0 : 0 < m)
    (hpm : ¬ (p : ℤ) ∣ m) {i : ℕ} (hi : 0 < i) (hc : ∀ x : ZMod N, p ^ i • x = -x)
    (hcert : CycloFacts p 1)
    (hscP : ∀ r : ℕ, r.Prime → (r : ℤ) ∣ m → ∃ i, 0 < i ∧ ∀ x : ZMod p, r ^ i • x = -x)
    (hchk : vecCheck p m N k lam s C Q = true) :
    ¬ HasSDS ((ZMod p × ZMod p) × ZMod N) k lam := by
  rintro ⟨D, hD⟩
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hpP : p.Prime := Fact.out
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hpP.ne_zero
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  simp only [vecCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨-, hs2⟩, hC⟩, hQ⟩, -⟩, cpos⟩, cneg⟩ := hchk
  have hcong := fun j => lines_congr hD ⟨m ^ 2, hn⟩ hi hc hcert j
  -- `X₀ = p Δ`
  have hXp (w : ZMod N) : (p : ℤ) ∣ cW D w := by
    rw [cW_eq_sum D 0]
    have e : ∑ a, lines D 0 w a =
        ∑ a, (lines D 0 w a - lines D 0 w 0) + p * lines D 0 w 0 := by
      rw [Finset.sum_sub_distrib]
      simp [ZMod.card]
    rw [e]
    exact dvd_add (Finset.dvd_sum fun a _ => hcong 0 w a) (dvd_mul_right _ _)
  set Δ : ZMod N → ℤ := fun w => cW D w / p with hΔdef
  have hΔ (w : ZMod N) : p * Δ w = cW D w := Int.mul_ediv_cancel' (hXp w)
  set l : List ℤ := (List.range N).map fun i : ℕ => Δ (i : ZMod N) with hl
  have hlget {i : ℕ} (hi : i < N) : l.getD i 0 = Δ (i : ZMod N) :=
    getD_map_range (fun i : ℕ => Δ (i : ZMod N)) hi
  -- the facts on `Δ`
  have hcardW : Fintype.card ((ZMod p × ZMod p) × ZMod N) =
      (p * p) * Fintype.card (ZMod N) := card_G
  have hψ : Function.Surjective (AddMonoidHom.snd (ZMod p × ZMod p) (ZMod N)) :=
    fun w => ⟨(0, w), rfl⟩
  have hbd (w : ZMod N) : |Δ w| ≤ p := by
    have h1 := abs_contract_le (AddMonoidHom.snd (ZMod p × ZMod p) (ZMod N)) D w
    rw [card_fibre_eq hψ hcardW] at h1
    have hp' : (0 : ℤ) < p := by exact_mod_cast hpP.pos
    have h2 : |cW D w| ≤ (p : ℤ) * p := by
      have h3 := h1
      push_cast at h3
      exact h3
    rw [← hΔ, abs_mul, abs_of_pos hp'] at h2
    exact le_of_mul_le_mul_left h2 hp'
  have hsumΔ : p * ∑ w, Δ w = ∑ x, (D x : ℤ) := by
    rw [Finset.mul_sum]
    simp only [hΔ]
    exact sum_contract' _ D
  have hsqΔ : ∑ w, Δ w * Δ w = Q := by
    have h := hD.contract_sq (AddMonoidHom.snd (ZMod p × ZMod p) (ZMod N))
    rw [card_fibre_eq hψ hcardW, Nat.cast_sub (Nat.one_le_iff_ne_zero.2
      (Nat.mul_ne_zero hpP.ne_zero hpP.ne_zero))] at h
    have e : ∑ w, cW D w * cW D w = (p : ℤ) * p * ∑ w, Δ w * Δ w := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← hΔ]; ring
    change ∑ w, cW D w * cW D w = _ at h
    rw [e] at h
    push_cast at h
    exact mul_left_cancel₀ (mul_ne_zero hp0 hp0) (by rw [h, hQ])
  have hauto (g : ZMod N) (hg : g ≠ 0) : ∑ w, Δ w * Δ (w + g) = lam := by
    have h := hD.contract_autocorr (AddMonoidHom.snd (ZMod p × ZMod p) (ZMod N)) g hg
    rw [card_fibre_eq hψ hcardW] at h
    have e : ∑ w, cW D w * cW D (w + g) = (p : ℤ) * p * ∑ w, Δ w * Δ (w + g) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← hΔ, ← hΔ]; ring
    change ∑ w, cW D w * cW D (w + g) = _ at h
    rw [e] at h
    push_cast at h
    exact mul_left_cancel₀ (mul_ne_zero hp0 hp0) (by rw [h]; ring)
  -- `Δ` is enumerated
  have hlsum : l.sum = (∑ x, (D x : ℤ)) / p := by
    rw [← hsumΔ, Int.mul_ediv_cancel_left _ hp0, hl, sum_zmodN]
  have hlsq : (l.map fun x => x * x).sum = Q := by
    rw [← hsqΔ, hl, List.map_map, sum_zmodN]
    rfl
  have hlmem : l ∈ vecs p N ((∑ x, (D x : ℤ)) / p) Q := by
    have := mem_vecs p l _ _ (fun x hx => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      exact hbd _) hlsum hlsq
    rwa [show l.length = N by simp [hl]] at this
  have hcase : vecCase p m N lam C (∑ x, (D x : ℤ)) l = true := by
    have hs2' : s * s = k + lam * ((p * p * Fintype.card (ZMod N) : ℕ) - 1) := by
      rw [ZMod.card]; exact hs2
    rcases sum_eq_or D hD hs2' with h | h
    · rw [h] at hlmem ⊢; exact cpos l hlmem
    · rw [h] at hlmem ⊢; exact cneg l hlmem
  have hautoOK : autoOK N l lam = true := by
    simp only [autoOK, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq]
    intro g hg
    by_cases hg0 : g = 0
    · exact Or.inl hg0
    right
    have hgz : (g : ZMod N) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun h => hg0 (Nat.eq_zero_of_dvd_of_lt h hg)
    rw [← hauto _ hgz, sum_zmodN]
    congr 1
    refine List.map_congr_left fun i hi => ?_
    have hi' := List.mem_range.1 hi
    rw [hlget hi', hlget (Nat.mod_lt _ hN), ZMod.natCast_mod]
    push_cast
    rfl
  simp only [vecCase, hautoOK, Bool.not_true, Bool.false_or, Bool.or_eq_true] at hcase
  -- the directions
  have hdir := fun j => dir_facts hD hn hm0 hpm hi hc hcert hscP Δ hΔ hC j
  choose ε bj hε hbj hzb hj hgain hcost using hdir
  have hsq := sq_dvd_sub D ε bj hbj hzb
  set f : ℕ → ℕ → ℤ × ℤ := fun j i => (lines D j (i : ZMod N) (hj j) - Δ (i : ZMod N),
    ∑ a, (lines D j (i : ZMod N) a - Δ (i : ZMod N)) * (lines D j (i : ZMod N) a -
      Δ (i : ZMod N))) with hf
  have hfT (j i : ℕ) (hi : i < N) : f j i ∈ types p (l.getD i 0) := by
    rw [hlget hi]
    exact mem_types (lines D j (i : ZMod N)) (Δ (i : ZMod N)) (abs_lines_le D j _) (hcong j _)
      (by rw [hΔ, cW_eq_sum D j]) (hj j)
  have hfnn (j i : ℕ) : 0 ≤ (f j i).2 := Finset.sum_nonneg fun a _ => mul_self_nonneg _
  have hfg (j : ℕ) :
      ((List.range N).map fun i => (f j i).1).sum = ε j * ((p : ℤ) - 1) * m := by
    rw [← hgain j, sum_zmodN]
  have hfc (j : ℕ) : ((List.range N).map fun i => (f j i).2).sum = C := by
    rw [← hcost j, sum_zmodN]
  rcases hcase with hs | hs
  · -- the knapsack over all cosets
    refine false_of_signsF hs ε hε (fun j => ?_) hsq
    have := mem_reachL C (f j) (fun i => types p (l.getD i 0)) (List.range N)
      (fun i hi => hfT j i (List.mem_range.1 hi)) (fun i _ => hfnn j i) (by rw [hfc])
    rwa [hfg, hfc] at this
  -- the joined columns of one coset
  obtain ⟨x0, hx0, hs⟩ := List.any_eq_true.1 hs
  have hx0N := List.mem_range.1 hx0
  set h0 : ZMod N := (x0 : ZMod N) with hh0
  have hd1' : l.getD x0 0 = Δ h0 := hlget hx0N
  have hR (j : ℕ) : (ε j * ((p : ℤ) - 1) * m - (f j x0).1, C - (f j x0).2) ∈
      reachL C ((others N x0).map fun i => types p (l.getD i 0)) := by
    have hsg := sum_range_split (fun i => (f j i).1) N x0 hx0N
    have hsc := sum_range_split (fun i => (f j i).2) N x0 hx0N
    rw [hfg] at hsg
    rw [hfc] at hsc
    have hmem : ∀ i ∈ others N x0, i < N := fun i hi => by
      simp only [others, List.mem_filter, List.mem_range] at hi
      exact hi.1
    have := mem_reachL C (f j) (fun i => types p (l.getD i 0)) (others N x0)
      (fun i hi => hfT j i (hmem i hi)) (fun i _ => hfnn j i) (by linarith [hfnn j x0])
    convert this using 2 <;> linarith
  set col : ℕ → List ℤ := fun j => colList (lines D j h0) with hcol
  set val : ℕ → ℕ → ℤ := fun j x => lines D j h0 (lineMap p j (gOf p x)) with hvaldef
  have hval (j x : ℕ) : (col j).getD (lineIdx p j x) 0 = val j x := by
    rw [hcol, getD_colList _ (lineIdx_lt hpP.pos j x), lineIdx_cast]
  have hcolsum (j : ℕ) : ∑ a, lines D j h0 a = p * l.getD x0 0 := by
    rw [← cW_eq_sum D j, ← hΔ, hd1']
  have hO (j : ℕ) : (ε j, col j) ∈ optsR p m C (l.getD x0 0)
      (reachL C ((others N x0).map fun i => types p (l.getD i 0))) := by
    simp only [optsR, List.mem_flatMap, List.mem_filterMap]
    refine ⟨col j, colList_mem_cols _ _ (abs_lines_le D j h0) (hcong j h0) (hcolsum j),
      ε j, by rcases hε j with h | h <;> simp [h], ?_⟩
    have hany : (List.range p).any (fun i => decide ((ε j * ((p : ℤ) - 1) * m -
        ((col j).getD i 0 - l.getD x0 0), C - cost (l.getD x0 0) (col j)) ∈
          reachL C ((others N x0).map fun i => types p (l.getD i 0)))) = true := by
      rw [List.any_eq_true]
      refine ⟨(hj j).val, List.mem_range.2 (ZMod.val_lt _), ?_⟩
      rw [decide_eq_true_eq, hcol, getD_colList _ (ZMod.val_lt _), ZMod.natCast_zmod_val, cost,
        sum_colList, hd1']
      exact hR j
    simp only [hany, ↓reduceIte]
  have hvb (j x : ℕ) : |val j x| ≤ p := abs_lines_le D j h0 _
  have hpts (x : ℕ) :
      ∑ l ∈ range (p + 1), val (0 + l) x = p * (D (gOf p x, h0) : ℤ) + p * l.getD x0 0 := by
    simp only [zero_add, hvaldef]
    have := sum_contract_lines (fun u => D (u, h0)) (gOf p x)
    simp only [contract_slice] at this
    rw [this, ← cW_eq_sum_slice, ← hΔ, hd1']
  have hfalse := jsearch_false (t := ∑ x, (D x : ℤ)) (d1 := l.getD x0 0) (m := m) val col ε hO
    hval hvb (p + 1) 0 (List.replicate (p * p) 0) 0 (by simp) (fun x hx => by
      rw [List.getD_eq_getElem _ _ (by simpa using hx), List.getElem_replicate, zero_add, hpts]
      generalize D (gOf p x, h0) = z
      cases z <;> simp)
    (by
      simp only [zero_add]
      exact Int.emod_eq_zero_of_dvd (by rwa [← sq]))
  unfold jointAt at hs
  rw [hfalse] at hs
  exact Bool.false_ne_true hs

end SignedDifferenceSets.RuleD

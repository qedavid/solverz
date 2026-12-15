module

public import SignedDifferenceSets.RuleQRam

/-!
# Rule Q with signs, the `(a, t)` relaxation (R88)

`RuleQSign`'s DP over `(a, b, t)` with the minus counts `b` dropped: each coset's options
`(a, b) ∈ allowed` become `(a, (a − b)²)` and a 2D bit DP (`dp2Run`) must miss `(A, n + m λ)`.
It reaches a superset of the 3D DP's sums, so a miss still kills the row, on about
`B + 1` times fewer bits. `RelaxRow` / `not_hasSDS_of_relaxRow`; with C73's group
(`RamList`) `RelaxRamRow` / `not_hasSDS_of_relaxRamRow`.
-/

@[expose] public section

namespace SignedDifferenceSets

namespace RuleQ

open Finset OrbitSearch IndexQ

/-! ### The 2D bit DP -/

/-- The bit of the pair `(a, t)`. -/
def enc2 (W a t : ℕ) : ℕ := a * W + t

theorem enc2_add (W a t a' t' : ℕ) : enc2 W (a + a') (t + t') = enc2 W a t + enc2 W a' t' := by
  unfold enc2; ring

/-- The bits of the pairs `≤ (A, T)`. -/
def box2 (A T W : ℕ) : ℕ := rep (2 ^ (T + 1) - 1) W (A + 1)

theorem testBit_box2 {A T W a t : ℕ} (ha : a ≤ A) (ht : t ≤ T) :
    (box2 A T W).testBit (enc2 W a t) = true := by
  have h1 : (2 ^ (T + 1) - 1).testBit t = true := by
    rw [Nat.testBit_two_pow_sub_one]
    simp only [decide_eq_true_eq]
    omega
  exact testBit_rep h1 (A + 1) a (by omega)

/-- The step of one option `(a, t)` taken `μ` times, if it stays in the box. -/
def optStep2 (A T W μ : ℕ) (S : ℕ) (at' : ℕ × ℕ) (acc : ℕ) : ℕ :=
  if μ * at'.1 ≤ A && μ * at'.2 ≤ T then acc ||| (S <<< enc2 W (μ * at'.1) (μ * at'.2))
  else acc

/-- One group of `μ` cosets with options `opts`, kept inside the box. -/
def dp2Step (A T W μ : ℕ) (opts : List (ℕ × ℕ)) (S : ℕ) : ℕ :=
  opts.foldr (optStep2 A T W μ S) 0 &&& box2 A T W

/-- The 2D DP over the groups `(μ, opts)`. -/
def dp2Run (A T W : ℕ) : List (ℕ × List (ℕ × ℕ)) → ℕ → ℕ
  | [], S => S
  | gr :: gs, S => dp2Run A T W gs (dp2Step A T W gr.1 gr.2 S)

theorem testBit_foldr_optStep2 {A T W μ S p : ℕ} (hS : S.testBit p = true) {at' : ℕ × ℕ}
    (hA : μ * at'.1 ≤ A) (hT : μ * at'.2 ≤ T) :
    ∀ opts : List (ℕ × ℕ), at' ∈ opts →
      (opts.foldr (optStep2 A T W μ S) 0).testBit (p + enc2 W (μ * at'.1) (μ * at'.2)) = true
  | [], h => absurd h List.not_mem_nil
  | x :: opts, h => by
    rw [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · simp only [optStep2, hA, hT, decide_true, Bool.and_self, ↓reduceIte, Nat.testBit_or,
        Nat.testBit_shiftLeft]
      simp [hS]
    · have ih := testBit_foldr_optStep2 (W := W) hS hA hT opts h
      rw [optStep2]
      split_ifs
      · rw [Nat.testBit_or, ih, Bool.true_or]
      · exact ih

theorem testBit_dp2Step {A T W μ S a t : ℕ} (hS : S.testBit (enc2 W a t) = true)
    {opts : List (ℕ × ℕ)} {at' : ℕ × ℕ} (hat : at' ∈ opts) (hA : a + μ * at'.1 ≤ A)
    (hT : t + μ * at'.2 ≤ T) :
    (dp2Step A T W μ opts S).testBit (enc2 W (a + μ * at'.1) (t + μ * at'.2)) = true := by
  rw [dp2Step, Nat.testBit_and, testBit_box2 hA hT, Bool.and_true, enc2_add]
  exact testBit_foldr_optStep2 hS (by omega) (by omega) opts hat

/-- Completeness of the 2D DP: a choice `ch o ∈ opts` per group reaching `(A, T)` sets its bit. -/
theorem testBit_dp2Run {α : Type*} {A T W : ℕ} (F : α → ℕ × List (ℕ × ℕ)) (ch : α → ℕ × ℕ) :
    ∀ os : List α, (∀ o ∈ os, ch o ∈ (F o).2) → ∀ S a t, S.testBit (enc2 W a t) = true →
      a + (os.map fun o => (F o).1 * (ch o).1).sum = A →
      t + (os.map fun o => (F o).1 * (ch o).2).sum = T →
      (dp2Run A T W (os.map F) S).testBit (enc2 W A T) = true
  | [], _, S, a, t, hS, ha, ht => by
    simp only [List.map_nil, List.sum_nil, add_zero] at ha ht
    subst ha ht
    exact hS
  | o :: os, hch, S, a, t, hS, ha, ht => by
    simp only [List.map_cons, List.sum_cons] at ha ht
    rw [List.map_cons, dp2Run]
    exact testBit_dp2Run F ch os (fun o' ho' => hch o' (List.mem_cons_of_mem _ ho')) _ _ _
      (testBit_dp2Step hS (hch o List.mem_cons_self) (by omega) (by omega)) (by omega) (by omega)

/-- The relaxed groups: the member count and the pairs `(a, (a − b)²)`. -/
def relaxGroups (os : List Orbit) : List (ℕ × List (ℕ × ℕ)) :=
  os.map fun o => (o.2.2.length, (allowed (o.2.1.map List.length)).map fun ab =>
    (ab.1, sqd ab.1 ab.2))

/-! ### Cosets -/

section Coset

variable {G : Type*} [AddCommGroup G] {k : ℕ} {lam : ℤ} {D : G → SignType}

/-- As `testBit_of_cert`, for the relaxed DP: the bit of `(A, T)` is set. -/
theorem testBit_relax_of_cert [Fintype G] (hD : IsSDS k lam D) {us : List ℕ}
    (hfix : ∀ u ∈ us, ∀ x, D (u • x) = D x)
    {e : ℕ → G} {g : G} {m : ℕ} (hm : m • g = 0) (hm0 : 0 < m)
    (hord : ∀ i, 0 < i → i < m → i • g ≠ 0) {os : List Orbit} (hc : Cert us e g m os) {s : ℤ}
    (hsum : ∑ x, (D x : ℤ) = s) {A B T W : ℕ} (hAB : (A : ℤ) + B = k) (hAB' : (A : ℤ) - B = s)
    (hT : (T : ℤ) = (k - lam) + m * lam) :
    (dp2Run A T W (relaxGroups os) 1).testBit (enc2 W A T) = true := by
  classical
  have hD1 (o) (ho : o ∈ os) : ∀ cl ∈ o.2.1, ∀ j ∈ cl,
      D (e o.1 + j • g) = D (e o.1 + cl.headD 0 • g) := fun cl hcl j hj => by
    obtain ⟨u, hu, h⟩ := hc.cls o ho cl hcl j hj
    rw [← h, hfix u hu]
  have hmemc (o) (ho : o ∈ os) (r) (hr : r ∈ o.2.2) (q : SignType) :
      signCount D g m (e r.1) q = signCount D g m (e o.1) q := by
    obtain ⟨hu, h1, h2, h3⟩ := hc.mem o ho r hr
    exact signCount_eq_of_member hm (hfix _ hu) h1 h2 h3 q
  set R := os.flatMap fun o => o.2.2.map fun r => e r.1 with hR
  have hcovR : ∀ x, ∃ c ∈ R, ∃ i ∈ List.range m, c + i • g = x := fun x => by
    obtain ⟨o, ho, r, hr, i, hi, h⟩ := hc.cov x
    exact ⟨e r.1, List.mem_flatMap.2 ⟨o, ho, List.mem_map.2 ⟨r, hr, rfl⟩⟩, i, hi, h⟩
  have hlenR : R.length * m = Fintype.card G := by
    rw [hR, List.length_flatMap, ← hc.len]
    simp only [List.length_map]
  have hcount (q : SignType) :
      ∑ x, (if D x = q then (1 : ℤ) else 0) =
        (os.map fun o => (o.2.2.length : ℤ) * signCount D g m (e o.1) q).sum := by
    rw [← sum_transversal hcovR hlenR, ← sum_members
      (fun c => (signCount D g m c q : ℤ)) fun o ho r hr => by rw [hmemc o ho r hr]]
    congr 1
    refine List.map_congr_left fun c _ => ?_
    rw [signCount, countP_cast]
    simp
  have hsq : ∑ x, (D x : ℤ) * cosetSum D g m x =
      (os.map fun o => (o.2.2.length : ℤ) *
        ((signCount D g m (e o.1) 1 : ℤ) - signCount D g m (e o.1) (-1)) ^ 2).sum := by
    rw [← sum_transversal hcovR hlenR, ← sum_members
      (fun c => ((signCount D g m c 1 : ℤ) - signCount D g m c (-1)) ^ 2)
      fun o ho r hr => by rw [hmemc o ho r hr, hmemc o ho r hr]]
    congr 1
    refine List.map_congr_left fun c _ => ?_
    simp only [cosetSum_add hm, ← List.sum_map_mul_right, ← sum_coset_eq, cosetSum_eq_list, sq]
  have hpm : ∑ x, (if D x = 1 then (1 : ℤ) else 0) +
      ∑ x, (if D x = -1 then (1 : ℤ) else 0) = k := by
    rw [← sum_add_distrib, ← sum_mul_self hD]
    refine sum_congr rfl fun x _ => ?_
    cases D x <;> simp
  have hmp : ∑ x, (if D x = 1 then (1 : ℤ) else 0) -
      ∑ x, (if D x = -1 then (1 : ℤ) else 0) = s := by
    rw [← sum_sub_distrib, ← hsum]
    refine sum_congr rfl fun x _ => ?_
    cases D x <;> simp
  have hQ1 := sum_mul_cosetSum hD hm0 hord
  rw [hsq] at hQ1
  rw [hcount 1, hcount (-1)] at hpm hmp
  have hA : (os.map fun o => o.2.2.length * signCount D g m (e o.1) 1).sum = A := by
    have : ((os.map fun o => o.2.2.length * signCount D g m (e o.1) 1).sum : ℤ) = A := by
      rw [Nat.cast_list_sum, List.map_map]
      simp only [Function.comp_def, Nat.cast_mul]
      linarith
    exact_mod_cast this
  have hT' : (os.map fun o => o.2.2.length *
      sqd (signCount D g m (e o.1) 1) (signCount D g m (e o.1) (-1))).sum = T := by
    have : ((os.map fun o => o.2.2.length *
        sqd (signCount D g m (e o.1) 1) (signCount D g m (e o.1) (-1))).sum : ℤ) = T := by
      rw [Nat.cast_list_sum, List.map_map]
      simp only [Function.comp_def, Nat.cast_mul, sqd_cast]
      linarith
    exact_mod_cast this
  exact testBit_dp2Run (fun o : Orbit => (o.2.2.length, (allowed (o.2.1.map List.length)).map
      fun ab => (ab.1, sqd ab.1 ab.2)))
    (fun o => (signCount D g m (e o.1) 1,
      sqd (signCount D g m (e o.1) 1) (signCount D g m (e o.1) (-1)))) os
    (fun o ho => List.mem_map_of_mem (f := fun ab : ℕ × ℕ => (ab.1, sqd ab.1 ab.2))
      (signCount_mem_allowed (hc.perm o ho) (hD1 o ho))) 1 0 0 (by simp [enc2])
    (by simpa using hA) (by simpa using hT')

/-- As `false_of_cert`, for the relaxed DP. -/
theorem false_of_relax_cert [Fintype G] (hD : IsSDS k lam D) {us : List ℕ}
    (hfix : ∀ u ∈ us, ∀ x, D (u • x) = D x)
    {e : ℕ → G} {g : G} {m : ℕ} (hm : m • g = 0) (hm0 : 0 < m)
    (hord : ∀ i, 0 < i → i < m → i • g ≠ 0) {os : List Orbit} (hc : Cert us e g m os) {s : ℤ}
    (hs : s * s = k + lam * ((Fintype.card G : ℤ) - 1)) {A B T W : ℕ}
    (hAB : (A : ℤ) + B = k) (hAB' : (A : ℤ) - B = s) (hT : (T : ℤ) = (k - lam) + m * lam)
    (hdp : (dp2Run A T W (relaxGroups os) 1).testBit (enc2 W A T) = false) : False := by
  classical
  have h2 := sum_sq_of_autocorr hD.autocorr
  have hss : (∑ x, (D x : ℤ)) ^ 2 = s ^ 2 := by rw [h2, sq, hs]; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hss with h | h
  · have := testBit_relax_of_cert hD hfix hm hm0 hord hc h hAB hAB' hT (W := W)
    rw [hdp] at this
    exact Bool.false_ne_true this
  · have hfix' : ∀ u ∈ us, ∀ x, -D (u • x) = -D x := fun u hu x => by rw [hfix u hu]
    have hneg : ∑ x, ((-D x : SignType) : ℤ) = s := by
      simp only [SignType.coe_neg, sum_neg_distrib, h, neg_neg]
    have := testBit_relax_of_cert (D := fun x => -D x) hD.neg hfix' hm hm0 hord hc hneg hAB
      hAB' hT (W := W)
    rw [hdp] at this
    exact Bool.false_ne_true this

end Coset

/-! ### The check on numbered elements -/

section Indexed

variable {G : Type*} [AddCommGroup G] [Indexed G]

/-- As `signCheck`, with the relaxed DP missing `(A, T)`. -/
def relaxCheck (v : ℕ) (add : ℕ → ℕ → ℕ) (k : ℕ) (lam : ℤ) (us : List ℕ) (g m : ℕ)
    (os : List Orbit) (s : ℤ) (A B T W : ℕ) : Bool :=
  g < v && 0 < m && mulIdx add g m m == 0 &&
    (List.range m).all (fun i => i == 0 || mulIdx add g i i != 0) &&
    certCheck v add us g m os &&
    decide (0 ≤ s ∧ s * s = k + lam * ((v : ℤ) - 1) ∧ (A : ℤ) + B = k ∧ (A : ℤ) - B = s ∧
      (T : ℤ) = (k - lam) + m * lam) &&
    !(dp2Run A T W (relaxGroups os) 1).testBit (enc2 W A T)

variable [Fintype G]

theorem false_of_relaxCheck {k : ℕ} {lam : ℤ} {us : List ℕ} {g m : ℕ}
    {os : List Orbit} {s : ℤ} {A B T W : ℕ}
    (h : relaxCheck (Indexed.size G) (Indexed.addIdx G) k lam us g m os s A B T W = true)
    {D : G → SignType} (hD : IsSDS k lam D) (hfix : ∀ u ∈ us, ∀ x, D (u • x) = D x) :
    False := by
  classical
  simp only [relaxCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨hgv, hm0⟩, hmg⟩, hordI⟩, hcert⟩, -, hs, hAB, hAB', hT⟩, hdp⟩ := h
  have hgidx (i : ℕ) : (Indexed.equiv (i • (toG g : G)) : ℕ) =
      mulIdx (Indexed.addIdx G) g i i := by
    rw [Indexed.equiv_nsmul _ i i le_rfl, idx_toG hgv]
  have hm : m • (toG g : G) = 0 := eq_of_idx (by rw [hgidx, hmg, Indexed.equiv_zero])
  have hord : ∀ i, 0 < i → i < m → i • (toG g : G) ≠ 0 := by
    intro i hi0 him h0
    rcases hordI i (List.mem_range.2 him) with h1 | h1
    · omega
    · exact h1 (by rw [← hgidx, h0, Indexed.equiv_zero])
  have hcard : (Fintype.card G : ℤ) = Indexed.size G := by
    rw [← Fintype.card_fin (Indexed.size G), Fintype.card_congr Indexed.equiv]
  exact false_of_relax_cert hD hfix hm hm0 hord (cert_of_certCheck hgv hcert)
    (by rw [hcard]; exact hs) hAB hAB' hT hdp

end Indexed

/-! ### Rows -/

/-- `relaxCheck` on the row `Grp ms` (every factor positive), else `false`. -/
def relaxRowCheck (ms : List ℕ) (k : ℕ) (lam : ℤ) (us : List ℕ) (g m : ℕ) (os : List Orbit)
    (s : ℤ) (A B T W : ℕ) : Bool :=
  if h : ∀ d ∈ ms, 0 < d then
    relaxCheck (@Indexed.size (Grp ms) _ (Grp.indexed ms h))
      (@Indexed.addIdx (Grp ms) _ (Grp.indexed ms h)) k lam us g m os s A B T W
  else false

/-- A row `Grp ms`, `k`, `λ` with C9's multipliers `us` whose relaxed count fails. -/
def RelaxRow (ms : List ℕ) (k : ℕ) (lam : ℤ) (us : List ℕ) (g m : ℕ) (os : List Orbit)
    (s : ℤ) (A B T W : ℕ) : Prop :=
  C9List ms k lam us ∧ relaxRowCheck ms k lam us g m os s A B T W = true

instance (ms : List ℕ) (k : ℕ) (lam : ℤ) (us : List ℕ) (g m : ℕ) (os : List Orbit) (s : ℤ)
    (A B T W : ℕ) : Decidable (RelaxRow ms k lam us g m os s A B T W) := by
  unfold RelaxRow; infer_instance

/-- Rule Q with signs, relaxed to `(a, t)`: a row meeting `RelaxRow` has no SDS. -/
theorem not_hasSDS_of_relaxRow {ms : List ℕ} {k : ℕ} {lam : ℤ} {us : List ℕ} {g m : ℕ}
    {os : List Orbit} {s : ℤ} {A B T W : ℕ} (h : RelaxRow ms k lam us g m os s A B T W)
    (inst : Fintype (Grp ms)) : ¬ @HasSDS (Grp ms) _ inst k lam := by
  classical
  rintro ⟨D, hD⟩
  obtain ⟨hc9, hq⟩ := h
  obtain ⟨a, hfix⟩ := exists_translate_fixed_list hc9 hD
  unfold relaxRowCheck at hq
  split_ifs at hq with hms
  let _ : Indexed (Grp ms) := Grp.indexed ms hms
  exact false_of_relaxCheck hq (hD.translate a) hfix

/-- As `RelaxRow`, with C73's multipliers (`RamList`). -/
def RelaxRamRow (ms : List ℕ) (p m' k : ℕ) (lam : ℤ) (us : List ℕ) (g m : ℕ) (os : List Orbit)
    (s : ℤ) (A B T W : ℕ) : Prop :=
  RamList ms p m' k lam s us ∧ relaxRowCheck ms k lam us g m os s A B T W = true

instance (ms : List ℕ) (p m' k : ℕ) (lam : ℤ) (us : List ℕ) (g m : ℕ) (os : List Orbit)
    (s : ℤ) (A B T W : ℕ) : Decidable (RelaxRamRow ms p m' k lam us g m os s A B T W) := by
  unfold RelaxRamRow; infer_instance

theorem not_hasSDS_of_relaxRamRow {ms : List ℕ} {p m' k : ℕ} {lam : ℤ} {us : List ℕ} {g m : ℕ}
    {os : List Orbit} {s : ℤ} {A B T W : ℕ}
    (h : RelaxRamRow ms p m' k lam us g m os s A B T W) (inst : Fintype (Grp ms)) :
    ¬ @HasSDS (Grp ms) _ inst k lam := by
  classical
  rintro ⟨D, hD⟩
  obtain ⟨D', hD', hfix⟩ := exists_fixed_of_ramList h.1 hD
  have hq := h.2
  unfold relaxRowCheck at hq
  split_ifs at hq with hms
  let _ : Indexed (Grp ms) := Grp.indexed ms hms
  exact false_of_relaxCheck hq hD' hfix

end RuleQ

end SignedDifferenceSets

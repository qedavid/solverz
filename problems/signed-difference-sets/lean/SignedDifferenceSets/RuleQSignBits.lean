module

public import SignedDifferenceSets.RuleQRelax

/-!
# Rule Q with signs, options as a bitset (C91, R88)

`RuleQSign`'s `allowed` dedups a list at every class, quadratic in its length: for large `|P|`
(61, 71, 151) the kernel ran out of memory. `allowedBits` folds the same pairs into a bitset
(`(a, b)` at bit `a W + b`) and `allowedB` reads them back over `(a, b) < (W, W)`, `W` one
more than the class sizes' sum; it contains `allowed` (`mem_allowedB_of_mem_allowed`). The
sign rows (`SignRowB`) and the `(a, t)` relaxation (`RelaxRowB`, `RelaxRamRowB`) then run the
same DPs on these options.
-/

@[expose] public section

namespace SignedDifferenceSets

namespace RuleQ

open Finset OrbitSearch IndexQ

/-! ### The options as a bitset -/

/-- The pairs `allowed ss` as bits `a W + b`. -/
def allowedBits (W : ℕ) : List ℕ → ℕ
  | [] => 1
  | s :: ss => allowedBits W ss ||| (allowedBits W ss <<< (s * W)) ||| (allowedBits W ss <<< s)

/-- The pairs `(a, b)` with `a, b < W` whose bit is set, `W = ∑ ss + 1`. -/
def allowedB (ss : List ℕ) : List (ℕ × ℕ) :=
  ((List.range ((ss.sum + 1) * (ss.sum + 1))).filter
    fun p => (allowedBits (ss.sum + 1) ss).testBit p).map
    fun p => (p / (ss.sum + 1), p % (ss.sum + 1))

theorem testBit_allowedBits (W : ℕ) : ∀ ss : List ℕ, ∀ ab ∈ allowed ss,
    (allowedBits W ss).testBit (ab.1 * W + ab.2) = true ∧ ab.1 + ab.2 ≤ ss.sum
  | [], ab, h => by
    simp only [allowed, List.mem_singleton] at h
    subst h
    simp [allowedBits]
  | s :: ss, ab, h => by
    simp only [allowed, List.mem_dedup, List.mem_append, List.mem_map] at h
    simp only [allowedBits, Nat.testBit_or, Nat.testBit_shiftLeft, List.sum_cons,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    rcases h with (h | ⟨ab', h, rfl⟩) | ⟨ab', h, rfl⟩
    · obtain ⟨h1, h2⟩ := testBit_allowedBits W ss ab h
      exact ⟨Or.inl (Or.inl h1), by omega⟩
    · obtain ⟨h1, h2⟩ := testBit_allowedBits W ss ab' h
      refine ⟨Or.inl (Or.inr ⟨by simp only [add_mul]; omega, ?_⟩), by simp only; omega⟩
      rw [show (ab'.1 + s) * W + ab'.2 - s * W = ab'.1 * W + ab'.2 by rw [add_mul]; omega]
      exact h1
    · obtain ⟨h1, h2⟩ := testBit_allowedBits W ss ab' h
      refine ⟨Or.inr ⟨by simp only; omega, ?_⟩, by simp only; omega⟩
      rw [show ab'.1 * W + (ab'.2 + s) - s = ab'.1 * W + ab'.2 by omega]
      exact h1

theorem mem_allowedB_of_mem_allowed {ss : List ℕ} {ab : ℕ × ℕ} (h : ab ∈ allowed ss) :
    ab ∈ allowedB ss := by
  obtain ⟨h1, h2⟩ := testBit_allowedBits (ss.sum + 1) ss ab h
  have hb : ab.2 < ss.sum + 1 := by omega
  have hlt : ab.1 * (ss.sum + 1) + ab.2 < (ss.sum + 1) * (ss.sum + 1) :=
    calc ab.1 * (ss.sum + 1) + ab.2 < (ab.1 + 1) * (ss.sum + 1) := by rw [add_mul]; omega
      _ ≤ (ss.sum + 1) * (ss.sum + 1) := Nat.mul_le_mul_right _ (by omega)
  refine List.mem_map.2 ⟨ab.1 * (ss.sum + 1) + ab.2,
    List.mem_filter.2 ⟨List.mem_range.2 hlt, h1⟩, ?_⟩
  have hd : (ab.1 * (ss.sum + 1) + ab.2) / (ss.sum + 1) = ab.1 := by
    rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hb, zero_add]
  have hm : (ab.1 * (ss.sum + 1) + ab.2) % (ss.sum + 1) = ab.2 := by
    rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
  rw [hd, hm]

/-- As `groups`, with the options `allowedB`. -/
def groupsB (os : List Orbit) : List (ℕ × List (ℕ × ℕ)) :=
  os.map fun o => (o.2.2.length, allowedB (o.2.1.map List.length))

/-- As `relaxGroups`, with the options `allowedB`. -/
def relaxGroupsB (os : List Orbit) : List (ℕ × List (ℕ × ℕ)) :=
  os.map fun o => (o.2.2.length, (allowedB (o.2.1.map List.length)).map fun ab =>
    (ab.1, sqd ab.1 ab.2))

/-! ### Cosets -/

section Coset

variable {G : Type*} [AddCommGroup G] {k : ℕ} {lam : ℤ} {D : G → SignType}

/-- The weighted sums of the representatives' counts are `A`, `B` and `T` (the first half of
`testBit_of_cert`). -/
theorem counts_of_cert [Fintype G] (hD : IsSDS k lam D) {us : List ℕ}
    (hfix : ∀ u ∈ us, ∀ x, D (u • x) = D x)
    {e : ℕ → G} {g : G} {m : ℕ} (hm : m • g = 0) (hm0 : 0 < m)
    (hord : ∀ i, 0 < i → i < m → i • g ≠ 0) {os : List Orbit} (hc : Cert us e g m os) {s : ℤ}
    (hsum : ∑ x, (D x : ℤ) = s) {A B T : ℕ} (hAB : (A : ℤ) + B = k) (hAB' : (A : ℤ) - B = s)
    (hT : (T : ℤ) = (k - lam) + m * lam) :
    (os.map fun o => o.2.2.length * signCount D g m (e o.1) 1).sum = A ∧
    (os.map fun o => o.2.2.length * signCount D g m (e o.1) (-1)).sum = B ∧
    (os.map fun o => o.2.2.length *
      sqd (signCount D g m (e o.1) 1) (signCount D g m (e o.1) (-1))).sum = T := by
  classical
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
  refine ⟨?_, ?_, ?_⟩
  · have : ((os.map fun o => o.2.2.length * signCount D g m (e o.1) 1).sum : ℤ) = A := by
      rw [Nat.cast_list_sum, List.map_map]
      simp only [Function.comp_def, Nat.cast_mul]
      linarith
    exact_mod_cast this
  · have : ((os.map fun o => o.2.2.length * signCount D g m (e o.1) (-1)).sum : ℤ) = B := by
      rw [Nat.cast_list_sum, List.map_map]
      simp only [Function.comp_def, Nat.cast_mul]
      linarith
    exact_mod_cast this
  · have : ((os.map fun o => o.2.2.length *
        sqd (signCount D g m (e o.1) 1) (signCount D g m (e o.1) (-1))).sum : ℤ) = T := by
      rw [Nat.cast_list_sum, List.map_map]
      simp only [Function.comp_def, Nat.cast_mul, sqd_cast]
      linarith
    exact_mod_cast this

/-- The representative's counts are among its options `allowedB`. -/
theorem signCount_mem_allowedB {us : List ℕ} (hfix : ∀ u ∈ us, ∀ x, D (u • x) = D x)
    {e : ℕ → G} {g : G} {m : ℕ} {os : List Orbit} [Fintype G] (hc : Cert us e g m os)
    {o : Orbit} (ho : o ∈ os) :
    (signCount D g m (e o.1) 1, signCount D g m (e o.1) (-1)) ∈
      allowedB (o.2.1.map List.length) := by
  refine mem_allowedB_of_mem_allowed (signCount_mem_allowed (hc.perm o ho) fun cl hcl j hj => ?_)
  obtain ⟨u, hu, h⟩ := hc.cls o ho cl hcl j hj
  rw [← h, hfix u hu]

/-- As `testBit_of_cert`, with the options `allowedB`. -/
theorem testBit_of_certB [Fintype G] (hD : IsSDS k lam D) {us : List ℕ}
    (hfix : ∀ u ∈ us, ∀ x, D (u • x) = D x)
    {e : ℕ → G} {g : G} {m : ℕ} (hm : m • g = 0) (hm0 : 0 < m)
    (hord : ∀ i, 0 < i → i < m → i • g ≠ 0) {os : List Orbit} (hc : Cert us e g m os) {s : ℤ}
    (hsum : ∑ x, (D x : ℤ) = s) {A B T Wb Wt : ℕ} (hAB : (A : ℤ) + B = k) (hAB' : (A : ℤ) - B = s)
    (hT : (T : ℤ) = (k - lam) + m * lam) :
    (dpRun A B T Wb Wt (groupsB os) 1).testBit (enc Wb Wt A B T) = true := by
  obtain ⟨hA, hB, hT'⟩ := counts_of_cert hD hfix hm hm0 hord hc hsum hAB hAB' hT
  exact testBit_dpRun (fun o : Orbit => (o.2.2.length, allowedB (o.2.1.map List.length)))
    (fun o => (signCount D g m (e o.1) 1, signCount D g m (e o.1) (-1))) os
    (fun o ho => signCount_mem_allowedB hfix hc ho) 1 0 0 0 (by simp [enc])
    (by simpa using hA) (by simpa using hB) (by simpa using hT')

/-- As `testBit_relax_of_cert`, with the options `allowedB`. -/
theorem testBit_relax_of_certB [Fintype G] (hD : IsSDS k lam D) {us : List ℕ}
    (hfix : ∀ u ∈ us, ∀ x, D (u • x) = D x)
    {e : ℕ → G} {g : G} {m : ℕ} (hm : m • g = 0) (hm0 : 0 < m)
    (hord : ∀ i, 0 < i → i < m → i • g ≠ 0) {os : List Orbit} (hc : Cert us e g m os) {s : ℤ}
    (hsum : ∑ x, (D x : ℤ) = s) {A B T W : ℕ} (hAB : (A : ℤ) + B = k) (hAB' : (A : ℤ) - B = s)
    (hT : (T : ℤ) = (k - lam) + m * lam) :
    (dp2Run A T W (relaxGroupsB os) 1).testBit (enc2 W A T) = true := by
  obtain ⟨hA, -, hT'⟩ := counts_of_cert hD hfix hm hm0 hord hc hsum hAB hAB' hT
  exact testBit_dp2Run (fun o : Orbit => (o.2.2.length, (allowedB (o.2.1.map List.length)).map
      fun ab => (ab.1, sqd ab.1 ab.2)))
    (fun o => (signCount D g m (e o.1) 1,
      sqd (signCount D g m (e o.1) 1) (signCount D g m (e o.1) (-1)))) os
    (fun o ho => List.mem_map_of_mem (f := fun ab : ℕ × ℕ => (ab.1, sqd ab.1 ab.2))
      (signCount_mem_allowedB hfix hc ho)) 1 0 0 (by simp [enc2])
    (by simpa using hA) (by simpa using hT')

/-- Either `D` or `−D` has sign sum `s ≥ 0`: a bit set for every such SDS is set for `D`. -/
theorem false_of_sign_split [Fintype G] (hD : IsSDS k lam D) {us : List ℕ}
    (hfix : ∀ u ∈ us, ∀ x, D (u • x) = D x) {s : ℤ}
    (hs : s * s = k + lam * ((Fintype.card G : ℤ) - 1))
    (P : (G → SignType) → Prop)
    (hP : ∀ D' : G → SignType, IsSDS k lam D' → (∀ u ∈ us, ∀ x, D' (u • x) = D' x) →
      ∑ x, (D' x : ℤ) = s → P D')
    (hno : ∀ D', ¬ P D') : False := by
  classical
  have h2 := sum_sq_of_autocorr hD.autocorr
  have hss : (∑ x, (D x : ℤ)) ^ 2 = s ^ 2 := by rw [h2, sq, hs]; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hss with h | h
  · exact hno D (hP D hD hfix h)
  · have hfix' : ∀ u ∈ us, ∀ x, -D (u • x) = -D x := fun u hu x => by rw [hfix u hu]
    have hneg : ∑ x, ((-D x : SignType) : ℤ) = s := by
      simp only [SignType.coe_neg, sum_neg_distrib, h, neg_neg]
    exact hno _ (hP (fun x => -D x) hD.neg hfix' hneg)

end Coset

/-! ### The checks on numbered elements -/

section Indexed

variable {G : Type*} [AddCommGroup G] [Indexed G]

/-- `g` has order `m`, the certificate holds and the numbers meet C1, `A ± B = k, s` and
`T = n + m λ` (the common part of `signCheck` and `relaxCheck`). -/
def baseCheck (v : ℕ) (add : ℕ → ℕ → ℕ) (k : ℕ) (lam : ℤ) (us : List ℕ) (g m : ℕ)
    (os : List Orbit) (s : ℤ) (A B T : ℕ) : Bool :=
  g < v && 0 < m && mulIdx add g m m == 0 &&
    (List.range m).all (fun i => i == 0 || mulIdx add g i i != 0) &&
    certCheck v add us g m os &&
    decide (0 ≤ s ∧ s * s = k + lam * ((v : ℤ) - 1) ∧ (A : ℤ) + B = k ∧ (A : ℤ) - B = s ∧
      (T : ℤ) = (k - lam) + m * lam)

/-- As `signCheck`, with the options `allowedB`. -/
def signCheckB (v : ℕ) (add : ℕ → ℕ → ℕ) (k : ℕ) (lam : ℤ) (us : List ℕ) (g m : ℕ)
    (os : List Orbit) (s : ℤ) (A B T Wb Wt : ℕ) : Bool :=
  baseCheck v add k lam us g m os s A B T &&
    !(dpRun A B T Wb Wt (groupsB os) 1).testBit (enc Wb Wt A B T)

/-- As `relaxCheck`, with the options `allowedB`. -/
def relaxCheckB (v : ℕ) (add : ℕ → ℕ → ℕ) (k : ℕ) (lam : ℤ) (us : List ℕ) (g m : ℕ)
    (os : List Orbit) (s : ℤ) (A B T W : ℕ) : Bool :=
  baseCheck v add k lam us g m os s A B T &&
    !(dp2Run A T W (relaxGroupsB os) 1).testBit (enc2 W A T)

variable [Fintype G]

/-- What `baseCheck` gives on `G`. -/
theorem facts_of_baseCheck {k : ℕ} {lam : ℤ} {us : List ℕ} {g m : ℕ}
    {os : List Orbit} {s : ℤ} {A B T : ℕ}
    (h : baseCheck (Indexed.size G) (Indexed.addIdx G) k lam us g m os s A B T = true) :
    m • (toG g : G) = 0 ∧ 0 < m ∧ (∀ i, 0 < i → i < m → i • (toG g : G) ≠ 0) ∧
      Cert us (toG : ℕ → G) (toG g) m os ∧
      s * s = k + lam * ((Fintype.card G : ℤ) - 1) ∧ (A : ℤ) + B = k ∧ (A : ℤ) - B = s ∧
      (T : ℤ) = (k - lam) + m * lam := by
  simp only [baseCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨hgv, hm0⟩, hmg⟩, hordI⟩, hcert⟩, -, hs, hAB, hAB', hT⟩ := h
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
  exact ⟨hm, hm0, hord, cert_of_certCheck hgv hcert, by rw [hcard]; exact hs, hAB, hAB', hT⟩

theorem false_of_signCheckB {k : ℕ} {lam : ℤ} {us : List ℕ} {g m : ℕ}
    {os : List Orbit} {s : ℤ} {A B T Wb Wt : ℕ}
    (h : signCheckB (Indexed.size G) (Indexed.addIdx G) k lam us g m os s A B T Wb Wt = true)
    {D : G → SignType} (hD : IsSDS k lam D) (hfix : ∀ u ∈ us, ∀ x, D (u • x) = D x) :
    False := by
  simp only [signCheckB, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨hm, hm0, hord, hc, hs, hAB, hAB', hT⟩ := facts_of_baseCheck h.1
  refine false_of_sign_split hD hfix hs
    (fun _ => (dpRun A B T Wb Wt (groupsB os) 1).testBit (enc Wb Wt A B T) = true)
    (fun _ hD' hfix' hsum => testBit_of_certB hD' hfix' hm hm0 hord hc hsum hAB hAB' hT)
    fun _ h' => by rw [h.2] at h'; exact Bool.false_ne_true h'

theorem false_of_relaxCheckB {k : ℕ} {lam : ℤ} {us : List ℕ} {g m : ℕ}
    {os : List Orbit} {s : ℤ} {A B T W : ℕ}
    (h : relaxCheckB (Indexed.size G) (Indexed.addIdx G) k lam us g m os s A B T W = true)
    {D : G → SignType} (hD : IsSDS k lam D) (hfix : ∀ u ∈ us, ∀ x, D (u • x) = D x) :
    False := by
  simp only [relaxCheckB, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨hm, hm0, hord, hc, hs, hAB, hAB', hT⟩ := facts_of_baseCheck h.1
  refine false_of_sign_split hD hfix hs
    (fun _ => (dp2Run A T W (relaxGroupsB os) 1).testBit (enc2 W A T) = true)
    (fun _ hD' hfix' hsum => testBit_relax_of_certB hD' hfix' hm hm0 hord hc hsum hAB hAB' hT)
    fun _ h' => by rw [h.2] at h'; exact Bool.false_ne_true h'

end Indexed

/-! ### Rows -/

/-- `signCheckB` on the row `Grp ms` (every factor positive), else `false`. -/
def signRowCheckB (ms : List ℕ) (k : ℕ) (lam : ℤ) (us : List ℕ) (g m : ℕ) (os : List Orbit)
    (s : ℤ) (A B T Wb Wt : ℕ) : Bool :=
  if h : ∀ d ∈ ms, 0 < d then
    signCheckB (@Indexed.size (Grp ms) _ (Grp.indexed ms h))
      (@Indexed.addIdx (Grp ms) _ (Grp.indexed ms h)) k lam us g m os s A B T Wb Wt
  else false

/-- `relaxCheckB` on the row `Grp ms` (every factor positive), else `false`. -/
def relaxRowCheckB (ms : List ℕ) (k : ℕ) (lam : ℤ) (us : List ℕ) (g m : ℕ) (os : List Orbit)
    (s : ℤ) (A B T W : ℕ) : Bool :=
  if h : ∀ d ∈ ms, 0 < d then
    relaxCheckB (@Indexed.size (Grp ms) _ (Grp.indexed ms h))
      (@Indexed.addIdx (Grp ms) _ (Grp.indexed ms h)) k lam us g m os s A B T W
  else false

/-- As `SignRow`, with the options `allowedB`. -/
def SignRowB (ms : List ℕ) (k : ℕ) (lam : ℤ) (us : List ℕ) (g m : ℕ) (os : List Orbit)
    (s : ℤ) (A B T Wb Wt : ℕ) : Prop :=
  C9List ms k lam us ∧ signRowCheckB ms k lam us g m os s A B T Wb Wt = true

instance (ms : List ℕ) (k : ℕ) (lam : ℤ) (us : List ℕ) (g m : ℕ) (os : List Orbit) (s : ℤ)
    (A B T Wb Wt : ℕ) : Decidable (SignRowB ms k lam us g m os s A B T Wb Wt) := by
  unfold SignRowB; infer_instance

theorem not_hasSDS_of_signRowB {ms : List ℕ} {k : ℕ} {lam : ℤ} {us : List ℕ} {g m : ℕ}
    {os : List Orbit} {s : ℤ} {A B T Wb Wt : ℕ} (h : SignRowB ms k lam us g m os s A B T Wb Wt)
    (inst : Fintype (Grp ms)) : ¬ @HasSDS (Grp ms) _ inst k lam := by
  classical
  rintro ⟨D, hD⟩
  obtain ⟨hc9, hq⟩ := h
  obtain ⟨a, hfix⟩ := exists_translate_fixed_list hc9 hD
  unfold signRowCheckB at hq
  split_ifs at hq with hms
  let _ : Indexed (Grp ms) := Grp.indexed ms hms
  exact false_of_signCheckB hq (hD.translate a) hfix

/-- As `RelaxRow`, with the options `allowedB`. -/
def RelaxRowB (ms : List ℕ) (k : ℕ) (lam : ℤ) (us : List ℕ) (g m : ℕ) (os : List Orbit)
    (s : ℤ) (A B T W : ℕ) : Prop :=
  C9List ms k lam us ∧ relaxRowCheckB ms k lam us g m os s A B T W = true

instance (ms : List ℕ) (k : ℕ) (lam : ℤ) (us : List ℕ) (g m : ℕ) (os : List Orbit) (s : ℤ)
    (A B T W : ℕ) : Decidable (RelaxRowB ms k lam us g m os s A B T W) := by
  unfold RelaxRowB; infer_instance

theorem not_hasSDS_of_relaxRowB {ms : List ℕ} {k : ℕ} {lam : ℤ} {us : List ℕ} {g m : ℕ}
    {os : List Orbit} {s : ℤ} {A B T W : ℕ} (h : RelaxRowB ms k lam us g m os s A B T W)
    (inst : Fintype (Grp ms)) : ¬ @HasSDS (Grp ms) _ inst k lam := by
  classical
  rintro ⟨D, hD⟩
  obtain ⟨hc9, hq⟩ := h
  obtain ⟨a, hfix⟩ := exists_translate_fixed_list hc9 hD
  unfold relaxRowCheckB at hq
  split_ifs at hq with hms
  let _ : Indexed (Grp ms) := Grp.indexed ms hms
  exact false_of_relaxCheckB hq (hD.translate a) hfix

/-- As `RelaxRamRow`, with the options `allowedB`. -/
def RelaxRamRowB (ms : List ℕ) (p m' k : ℕ) (lam : ℤ) (us : List ℕ) (g m : ℕ)
    (os : List Orbit) (s : ℤ) (A B T W : ℕ) : Prop :=
  RamList ms p m' k lam s us ∧ relaxRowCheckB ms k lam us g m os s A B T W = true

instance (ms : List ℕ) (p m' k : ℕ) (lam : ℤ) (us : List ℕ) (g m : ℕ) (os : List Orbit)
    (s : ℤ) (A B T W : ℕ) : Decidable (RelaxRamRowB ms p m' k lam us g m os s A B T W) := by
  unfold RelaxRamRowB; infer_instance

theorem not_hasSDS_of_relaxRamRowB {ms : List ℕ} {p m' k : ℕ} {lam : ℤ} {us : List ℕ}
    {g m : ℕ} {os : List Orbit} {s : ℤ} {A B T W : ℕ}
    (h : RelaxRamRowB ms p m' k lam us g m os s A B T W) (inst : Fintype (Grp ms)) :
    ¬ @HasSDS (Grp ms) _ inst k lam := by
  classical
  rintro ⟨D, hD⟩
  obtain ⟨D', hD', hfix⟩ := exists_fixed_of_ramList h.1 hD
  have hq := h.2
  unfold relaxRowCheckB at hq
  split_ifs at hq with hms
  let _ : Indexed (Grp ms) := Grp.indexed ms hms
  exact false_of_relaxCheckB hq hD' hfix

end RuleQ

end SignedDifferenceSets

module

public import SignedDifferenceSets.RuleQ

/-!
# Rule Q with signs, L1/L2 (round 4, review R88)

`D` an SDS on `G` fixed by the multipliers `us` (C9), with sign sum `s ≥ 0` (else `−D`),
`P = {i g : i < m}` of order `m`. For each coset `c + P` let `a, b` be its plus and minus counts.
Then `∑ a = A`, `∑ b = B` with `A + B = k`, `A − B = s`, and `∑ (a − b)² = n + m λ` (Q1).
The certificate (`Orbit`s) lists a transversal of the cosets, grouped: each group has a
representative `c₀` whose classes (positions `j` with `D (c₀ + j g)` equal to the class head's,
by some `u ∈ us`) bound `(a, b)` to `allowed` (`plus_minus_mem_allowed`), and members `c` with
`u c₀ = c + j g`, `u g = w g`, so `c`'s counts equal `c₀`'s (`countP_eq_of_member`). A bit DP
(`dpRun`, exact on the box `≤ (A, B, T)`) over the groups then must miss `(A, B, n + m λ)`.
`SignRow` checks a row by `decide +kernel`; `not_hasSDS_of_signRow`.
-/

@[expose] public section

namespace SignedDifferenceSets

namespace RuleQ

open Finset OrbitSearch IndexQ

/-! ### The pairs a coset's classes allow -/

/-- The pairs `(a, b)` of plus and minus counts on classes of sizes `ss`, one sign per class. -/
def allowed : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | s :: ss =>
    (allowed ss ++ (allowed ss).map (fun ab => (ab.1 + s, ab.2)) ++
      (allowed ss).map (fun ab => (ab.1, ab.2 + s))).dedup

theorem mem_allowed : ∀ l : List (ℕ × SignType),
    ((l.map fun p => if p.2 = 1 then p.1 else 0).sum,
      (l.map fun p => if p.2 = -1 then p.1 else 0).sum) ∈ allowed (l.map Prod.fst)
  | [] => by simp [allowed]
  | (s, σ) :: l => by
    have ih := mem_allowed l
    simp only [List.map_cons, List.sum_cons, allowed, List.mem_dedup, List.mem_append,
      List.mem_map]
    cases σ
    · left; left
      simpa (config := { decide := true }) using ih
    · right
      refine ⟨_, ih, ?_⟩
      simp (config := { decide := true }) [add_comm]
    · left; right
      refine ⟨_, ih, ?_⟩
      simp (config := { decide := true }) [add_comm]

/-! ### The bit DP -/

/-- The bit of the triple `(a, b, t)`. -/
def enc (Wb Wt a b t : ℕ) : ℕ := (a * Wb + b) * Wt + t

theorem enc_add (Wb Wt a b t a' b' t' : ℕ) :
    enc Wb Wt (a + a') (b + b') (t + t') = enc Wb Wt a b t + enc Wb Wt a' b' t' := by
  unfold enc; ring

/-- `(a − b)²` in `ℕ`. -/
def sqd (a b : ℕ) : ℕ := ((a : ℤ) - b).natAbs ^ 2

theorem sqd_cast (a b : ℕ) : (sqd a b : ℤ) = ((a : ℤ) - b) ^ 2 := by
  simp [sqd]

/-- `n` copies of `x`, shifted by `0, W, 2W, …`. -/
def rep (x W : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => x ||| (rep x W n <<< W)

theorem testBit_rep {x W j : ℕ} (hx : x.testBit j = true) :
    ∀ n i, i < n → (rep x W n).testBit (i * W + j) = true
  | 0, i, h => absurd h (Nat.not_lt_zero _)
  | n + 1, 0, _ => by simp [rep, Nat.testBit_or, hx]
  | n + 1, i + 1, h => by
    have ih := testBit_rep (W := W) hx n i (by omega)
    rw [rep, Nat.testBit_or, Nat.testBit_shiftLeft,
      show (i + 1) * W + j - W = i * W + j by rw [add_mul]; omega, ih]
    simp only [ge_iff_le, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq]
    right
    rw [add_mul]
    omega

/-- The bits of the triples `≤ (A, B, T)`. -/
def box (A B T Wb Wt : ℕ) : ℕ :=
  rep (rep (2 ^ (T + 1) - 1) Wt (B + 1)) (Wb * Wt) (A + 1)

theorem testBit_box {A B T Wb Wt a b t : ℕ} (ha : a ≤ A) (hb : b ≤ B) (ht : t ≤ T) :
    (box A B T Wb Wt).testBit (enc Wb Wt a b t) = true := by
  have h1 : (2 ^ (T + 1) - 1).testBit t = true := by
    rw [Nat.testBit_two_pow_sub_one]
    simp only [decide_eq_true_eq]
    omega
  have h3 := testBit_rep (W := Wb * Wt) (testBit_rep (W := Wt) h1 (B + 1) b (by omega)) (A + 1) a
    (by omega)
  rw [show enc Wb Wt a b t = a * (Wb * Wt) + (b * Wt + t) by unfold enc; ring]
  exact h3

/-- The step of one option `(a, b)` taken `μ` times, if it stays in the box. -/
def optStep (A B T Wb Wt μ : ℕ) (S : ℕ) (ab : ℕ × ℕ) (acc : ℕ) : ℕ :=
  if μ * ab.1 ≤ A && μ * ab.2 ≤ B && μ * sqd ab.1 ab.2 ≤ T then
    acc ||| (S <<< enc Wb Wt (μ * ab.1) (μ * ab.2) (μ * sqd ab.1 ab.2))
  else acc

/-- One group of `μ` cosets with options `opts`, kept inside the box. -/
def dpStep (A B T Wb Wt μ : ℕ) (opts : List (ℕ × ℕ)) (S : ℕ) : ℕ :=
  opts.foldr (optStep A B T Wb Wt μ S) 0 &&& box A B T Wb Wt

/-- The DP over the groups `(μ, opts)`. -/
def dpRun (A B T Wb Wt : ℕ) : List (ℕ × List (ℕ × ℕ)) → ℕ → ℕ
  | [], S => S
  | gr :: gs, S => dpRun A B T Wb Wt gs (dpStep A B T Wb Wt gr.1 gr.2 S)

theorem testBit_foldr_optStep {A B T Wb Wt μ S p : ℕ} (hS : S.testBit p = true) {ab : ℕ × ℕ}
    (hA : μ * ab.1 ≤ A) (hB : μ * ab.2 ≤ B) (hT : μ * sqd ab.1 ab.2 ≤ T) :
    ∀ opts : List (ℕ × ℕ), ab ∈ opts →
      (opts.foldr (optStep A B T Wb Wt μ S) 0).testBit
        (p + enc Wb Wt (μ * ab.1) (μ * ab.2) (μ * sqd ab.1 ab.2)) = true
  | [], h => absurd h List.not_mem_nil
  | x :: opts, h => by
    rw [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · simp only [optStep, hA, hB, hT, decide_true, Bool.and_self, ↓reduceIte, Nat.testBit_or,
        Nat.testBit_shiftLeft]
      simp [hS]
    · have ih := testBit_foldr_optStep (Wb := Wb) (Wt := Wt) hS hA hB hT opts h
      rw [optStep]
      split_ifs
      · rw [Nat.testBit_or, ih, Bool.true_or]
      · exact ih

theorem testBit_dpStep {A B T Wb Wt μ S a b t : ℕ} (hS : S.testBit (enc Wb Wt a b t) = true)
    {opts : List (ℕ × ℕ)} {ab : ℕ × ℕ} (hab : ab ∈ opts) (hA : a + μ * ab.1 ≤ A)
    (hB : b + μ * ab.2 ≤ B) (hT : t + μ * sqd ab.1 ab.2 ≤ T) :
    (dpStep A B T Wb Wt μ opts S).testBit
      (enc Wb Wt (a + μ * ab.1) (b + μ * ab.2) (t + μ * sqd ab.1 ab.2)) = true := by
  rw [dpStep, Nat.testBit_and, testBit_box hA hB hT, Bool.and_true, enc_add]
  exact testBit_foldr_optStep hS (by omega) (by omega) (by omega) opts hab

/-- Completeness of the DP: a choice `ch o ∈ opts` per group reaching `(A, B, T)` sets its bit. -/
theorem testBit_dpRun {α : Type*} {A B T Wb Wt : ℕ} (F : α → ℕ × List (ℕ × ℕ))
    (ch : α → ℕ × ℕ) :
    ∀ os : List α, (∀ o ∈ os, ch o ∈ (F o).2) → ∀ S a b t, S.testBit (enc Wb Wt a b t) = true →
      a + (os.map fun o => (F o).1 * (ch o).1).sum = A →
      b + (os.map fun o => (F o).1 * (ch o).2).sum = B →
      t + (os.map fun o => (F o).1 * sqd (ch o).1 (ch o).2).sum = T →
      (dpRun A B T Wb Wt (os.map F) S).testBit (enc Wb Wt A B T) = true
  | [], _, S, a, b, t, hS, ha, hb, ht => by
    simp only [List.map_nil, List.sum_nil, add_zero] at ha hb ht
    subst ha hb ht
    exact hS
  | o :: os, hch, S, a, b, t, hS, ha, hb, ht => by
    simp only [List.map_cons, List.sum_cons] at ha hb ht
    rw [List.map_cons, dpRun]
    exact testBit_dpRun F ch os (fun o' ho' => hch o' (List.mem_cons_of_mem _ ho')) _ _ _ _
      (testBit_dpStep hS (hch o List.mem_cons_self) (by omega) (by omega) (by omega))
      (by omega) (by omega) (by omega)

/-! ### Cosets -/

section Coset

variable {G : Type*} [AddCommGroup G] {k : ℕ} {lam : ℤ}
  {D : G → SignType}

/-- The number of `i < m` with `D (c + i g) = q`. -/
def signCount (D : G → SignType) (g : G) (m : ℕ) (c : G) (q : SignType) : ℕ :=
  (List.range m).countP fun i => D (c + i • g) = q

theorem countP_cast (p : ℕ → Bool) :
    ∀ l : List ℕ, (l.countP p : ℤ) = (l.map fun i => if p i then (1 : ℤ) else 0).sum
  | [] => by simp
  | a :: l => by
    rw [List.countP_cons, List.map_cons, List.sum_cons, Nat.cast_add, countP_cast p l]
    split_ifs <;> simp [add_comm]

theorem nsmul_mod {g : G} {m : ℕ} (hm : m • g = 0) (n : ℕ) : (n % m) • g = n • g := by
  conv_rhs => rw [← Nat.mod_add_div n m, add_nsmul, mul_nsmul, hm, nsmul_zero,
    add_zero]

/-- The counts of a class-split coset are allowed. -/
theorem signCount_mem_allowed {g : G} {m : ℕ} {c : G} {cls : List (List ℕ)}
    (hperm : cls.flatten.Perm (List.range m))
    (hcl : ∀ cl ∈ cls, ∀ j ∈ cl, D (c + j • g) = D (c + cl.headD 0 • g)) :
    (signCount D g m c 1, signCount D g m c (-1)) ∈ allowed (cls.map List.length) := by
  have key (q : SignType) : signCount D g m c q =
      (cls.map fun cl => if D (c + cl.headD 0 • g) = q then cl.length else 0).sum := by
    rw [signCount, ← hperm.countP_eq, List.countP_flatten]
    congr 1
    refine List.map_congr_left fun cl hcl' => ?_
    split_ifs with h
    · rw [List.countP_eq_length]
      intro j hj
      rw [hcl cl hcl' j hj, h]
      simp
    · rw [List.countP_eq_zero]
      intro j hj
      rw [hcl cl hcl' j hj]
      simpa using h
  have h := mem_allowed (cls.map fun cl => (cl.length, D (c + cl.headD 0 • g)))
  simp only [List.map_map, Function.comp_def] at h
  rw [key, key]
  exact h

/-- A member `c` with `u c₀ = c + j g`, `u g = w g`, `i ↦ (j + w i) % m` a permutation has
`c₀`'s counts. -/
theorem signCount_eq_of_member {g : G} {m : ℕ} (hm : m • g = 0) {c₀ c : G} {u j w : ℕ}
    (hu : ∀ x, D (u • x) = D x) (hc : u • c₀ = c + j • g) (hw : u • g = w • g)
    (hperm : ((List.range m).map fun i => (j + w * i) % m).Perm (List.range m)) (q : SignType) :
    signCount D g m c q = signCount D g m c₀ q := by
  rw [signCount, ← hperm.countP_eq, List.countP_map, signCount]
  refine List.countP_congr fun i _ => ?_
  have e : c + ((j + w * i) % m) • g = u • (c₀ + i • g) := by
    rw [nsmul_mod hm, nsmul_add, hc, add_nsmul, nsmul_left_comm, hw, ← mul_nsmul', mul_comm,
      add_assoc]
  simp only [Function.comp_apply, e, hu]

theorem list_sum_map_sub {α : Type*} (l : List α) (f g : α → ℤ) :
    (l.map fun i => f i - g i).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem list_sum_flatMap {α β : Type*} (l : List α) (f : α → List β) (F : β → ℤ) :
    ((l.flatMap f).map F).sum = (l.map fun a => ((f a).map F).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, ih,
      List.map_cons, List.sum_cons]

/-- `D` in terms of its sign counts on a coset. -/
theorem sum_coset_eq (g : G) (m : ℕ) (c : G) :
    ((List.range m).map fun i => (D (c + i • g) : ℤ)).sum =
      (signCount D g m c 1 : ℤ) - signCount D g m c (-1) := by
  rw [signCount, signCount, countP_cast, countP_cast, ← list_sum_map_sub]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  cases D (c + i • g) <;> simp

/-- A transversal `R` of the cosets of `P`: sums over `G` are sums over `R` and `P`. -/
theorem sum_transversal [Fintype G] {R : List G} {g : G} {m : ℕ}
    (hcov : ∀ x, ∃ c ∈ R, ∃ i ∈ List.range m, c + i • g = x)
    (hlen : R.length * m = Fintype.card G) (H : G → ℤ) :
    (R.map fun c => ((List.range m).map fun i => H (c + i • g)).sum).sum = ∑ x, H x := by
  classical
  set L := R.flatMap fun c => (List.range m).map fun i => c + i • g with hL
  have hmem (x : G) : x ∈ L := by
    obtain ⟨c, hc, i, hi, rfl⟩ := hcov x
    exact List.mem_flatMap.2 ⟨c, hc, List.mem_map.2 ⟨i, hi, rfl⟩⟩
  have hlenL : L.length = Fintype.card G := by
    rw [hL, List.length_flatMap, ← hlen]
    simp only [List.length_map, List.length_range]
    rw [List.map_const', List.sum_replicate, smul_eq_mul]
  have htof : L.toFinset = univ := eq_univ_of_forall fun x => List.mem_toFinset.2 (hmem x)
  have hnd : L.Nodup := by
    have := (List.dedup_sublist L).eq_of_length
      (by rw [← List.card_toFinset, htof, card_univ, hlenL])
    rw [← this]
    exact List.nodup_dedup L
  rw [← htof, List.sum_toFinset H hnd, hL, list_sum_flatMap]
  simp only [List.map_map, Function.comp_def]

theorem cosetSum_eq_list (D : G → SignType) (g : G) (m : ℕ) (c : G) :
    cosetSum D g m c = ((List.range m).map fun i => (D (c + i • g) : ℤ)).sum := by
  rw [cosetSum, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]

/-- A group of cosets: the representative's number, its classes (positions `j < m`, the head
first) and the members `(c, u, j, w)`. -/
abbrev Orbit := ℕ × List (List ℕ) × List (ℕ × ℕ × ℕ × ℕ)

/-- The DP's groups: the member count and the pairs the representative's classes allow. -/
def groups (os : List Orbit) : List (ℕ × List (ℕ × ℕ)) :=
  os.map fun o => (o.2.2.length, allowed (o.2.1.map List.length))

/-- The certificate's facts on `G`, numbers read through `e`. -/
structure Cert [Fintype G] (us : List ℕ) (e : ℕ → G) (g : G) (m : ℕ) (os : List Orbit) : Prop where
  cov : ∀ x : G, ∃ o ∈ os, ∃ r ∈ o.2.2, ∃ i ∈ List.range m, e r.1 + i • g = x
  len : (os.map fun o => o.2.2.length).sum * m = Fintype.card G
  perm : ∀ o ∈ os, o.2.1.flatten.Perm (List.range m)
  cls : ∀ o ∈ os, ∀ cl ∈ o.2.1, ∀ j ∈ cl, ∃ u ∈ us,
    u • (e o.1 + cl.headD 0 • g) = e o.1 + j • g
  mem : ∀ o ∈ os, ∀ r ∈ o.2.2, r.2.1 ∈ us ∧ r.2.1 • e o.1 = e r.1 + r.2.2.1 • g ∧
    r.2.1 • g = r.2.2.2 • g ∧
    ((List.range m).map fun i => (r.2.2.1 + r.2.2.2 * i) % m).Perm (List.range m)

omit [AddCommGroup G] in
theorem sum_members {e : ℕ → G} {os : List Orbit}
    (f : G → ℤ) (hf : ∀ o ∈ os, ∀ r ∈ o.2.2, f (e r.1) = f (e o.1)) :
    ((os.flatMap fun o => o.2.2.map fun r => e r.1).map f).sum =
      (os.map fun o => (o.2.2.length : ℤ) * f (e o.1)).sum := by
  rw [list_sum_flatMap]
  congr 1
  refine List.map_congr_left fun o ho => ?_
  rw [List.map_map]
  simp only [Function.comp_def]
  rw [List.map_congr_left (g := fun _ => f (e o.1)) fun r hr => hf o ho r hr, List.map_const',
    List.sum_replicate, nsmul_eq_mul]

/-- The DP misses the true counts: with `∑ D = s`, `A + B = k`, `A − B = s` and
`T = n + m λ`, the bit of `(A, B, T)` is set. -/
theorem testBit_of_cert [Fintype G] (hD : IsSDS k lam D) {us : List ℕ}
    (hfix : ∀ u ∈ us, ∀ x, D (u • x) = D x)
    {e : ℕ → G} {g : G} {m : ℕ} (hm : m • g = 0) (hm0 : 0 < m)
    (hord : ∀ i, 0 < i → i < m → i • g ≠ 0) {os : List Orbit} (hc : Cert us e g m os) {s : ℤ}
    (hsum : ∑ x, (D x : ℤ) = s) {A B T Wb Wt : ℕ} (hAB : (A : ℤ) + B = k) (hAB' : (A : ℤ) - B = s)
    (hT : (T : ℤ) = (k - lam) + m * lam) :
    (dpRun A B T Wb Wt (groups os) 1).testBit (enc Wb Wt A B T) = true := by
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
  have hB : (os.map fun o => o.2.2.length * signCount D g m (e o.1) (-1)).sum = B := by
    have : ((os.map fun o => o.2.2.length * signCount D g m (e o.1) (-1)).sum : ℤ) = B := by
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
  exact testBit_dpRun (fun o : Orbit => (o.2.2.length, allowed (o.2.1.map List.length)))
    (fun o => (signCount D g m (e o.1) 1, signCount D g m (e o.1) (-1))) os
    (fun o ho => signCount_mem_allowed (hc.perm o ho) (hD1 o ho)) 1 0 0 0 (by simp [enc])
    (by simpa using hA) (by simpa using hB) (by simpa using hT')

/-- The sign-aware count: if the DP misses `(A, B, n + m λ)` for `s ≥ 0`, `A ± B = k, s` and
`s² = k + λ (v − 1)`, no SDS on `G` is fixed by every `u ∈ us`. -/
theorem false_of_cert [Fintype G] (hD : IsSDS k lam D) {us : List ℕ}
    (hfix : ∀ u ∈ us, ∀ x, D (u • x) = D x)
    {e : ℕ → G} {g : G} {m : ℕ} (hm : m • g = 0) (hm0 : 0 < m)
    (hord : ∀ i, 0 < i → i < m → i • g ≠ 0) {os : List Orbit} (hc : Cert us e g m os) {s : ℤ}
    (hs : s * s = k + lam * ((Fintype.card G : ℤ) - 1)) {A B T Wb Wt : ℕ}
    (hAB : (A : ℤ) + B = k) (hAB' : (A : ℤ) - B = s) (hT : (T : ℤ) = (k - lam) + m * lam)
    (hdp : (dpRun A B T Wb Wt (groups os) 1).testBit (enc Wb Wt A B T) = false) : False := by
  classical
  have h2 := sum_sq_of_autocorr hD.autocorr
  have hss : (∑ x, (D x : ℤ)) ^ 2 = s ^ 2 := by rw [h2, sq, hs]; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hss with h | h
  · have := testBit_of_cert hD hfix hm hm0 hord hc h hAB hAB' hT (Wb := Wb) (Wt := Wt)
    rw [hdp] at this
    exact Bool.false_ne_true this
  · have hfix' : ∀ u ∈ us, ∀ x, -D (u • x) = -D x := fun u hu x => by rw [hfix u hu]
    have hneg : ∑ x, ((-D x : SignType) : ℤ) = s := by
      simp only [SignType.coe_neg, sum_neg_distrib, h, neg_neg]
    have := testBit_of_cert (D := fun x => -D x) hD.neg hfix' hm hm0 hord hc hneg hAB hAB' hT
      (Wb := Wb) (Wt := Wt)
    rw [hdp] at this
    exact Bool.false_ne_true this

end Coset

/-! ### The check on numbered elements -/

/-- The bits at the numbers in `L`. -/
def bitsOf (L : List ℕ) : ℕ := L.foldr (fun p acc => acc ||| 1 <<< p) 0

theorem mem_of_testBit_bitsOf {y : ℕ} : ∀ L : List ℕ, (bitsOf L).testBit y = true → y ∈ L
  | [], h => by simp [bitsOf] at h
  | p :: L, h => by
    rw [bitsOf, List.foldr_cons, Nat.testBit_or] at h
    rcases Bool.or_eq_true_iff.1 h with h | h
    · exact List.mem_cons_of_mem _ (mem_of_testBit_bitsOf L h)
    · rw [Nat.one_shiftLeft, Nat.testBit_two_pow] at h
      simp only [decide_eq_true_eq] at h
      exact h ▸ List.mem_cons_self

section Indexed

variable {G : Type*} [AddCommGroup G] [Indexed G]

/-- The element numbered `c` (`0` past the size). -/
def toG (c : ℕ) : G := if h : c < Indexed.size G then Indexed.equiv.symm ⟨c, h⟩ else 0

theorem idx_toG {c : ℕ} (h : c < Indexed.size G) : (Indexed.equiv (toG c : G) : ℕ) = c := by
  simp [toG, h]

theorem idx_add_nsmul (x g : G) (i : ℕ) : (Indexed.equiv (x + i • g) : ℕ) =
    Indexed.addIdx G (Indexed.equiv x) (mulIdx (Indexed.addIdx G) (Indexed.equiv g) i i) := by
  rw [Indexed.equiv_add, Indexed.equiv_nsmul g i i le_rfl]

theorem eq_of_idx {x y : G} (h : (Indexed.equiv x : ℕ) = Indexed.equiv y) : x = y :=
  Indexed.equiv.injective (Fin.ext h)

/-- The certificate's facts on the numbers (`add`, `mulIdx`), the cover by `bitsOf`. -/
def certCheck (v : ℕ) (add : ℕ → ℕ → ℕ) (us : List ℕ) (g m : ℕ) (os : List Orbit) : Bool :=
  let gi := fun i => mulIdx add g i i
  os.all (fun o => o.1 < v && o.2.1.flatten.isPerm (List.range m) &&
    o.2.1.all (fun cl => cl.all fun j =>
      us.any fun u => mulIdx add (add o.1 (gi (cl.headD 0))) u u == add o.1 (gi j)) &&
    o.2.2.all fun r => r.1 < v && us.contains r.2.1 &&
      mulIdx add o.1 r.2.1 r.2.1 == add r.1 (gi r.2.2.1) &&
      mulIdx add g r.2.1 r.2.1 == mulIdx add g r.2.2.2 r.2.2.2 &&
      ((List.range m).map fun i => (r.2.2.1 + r.2.2.2 * i) % m).isPerm (List.range m)) &&
  (os.map fun o => o.2.2.length).sum * m == v &&
  bitsOf (os.flatMap fun o => o.2.2.flatMap fun r => (List.range m).map fun i => add r.1 (gi i))
    == 2 ^ v - 1

variable [Fintype G]

theorem cert_of_certCheck {us : List ℕ} {g m : ℕ} {os : List Orbit} (hg : g < Indexed.size G)
    (h : certCheck (Indexed.size G) (Indexed.addIdx G) us g m os = true) :
    Cert us (toG : ℕ → G) (toG g) m os := by
  simp only [certCheck, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.any_eq_true, List.isPerm_iff, List.contains_iff_mem] at h
  obtain ⟨⟨hos, hlen⟩, hbits⟩ := h
  have hgi (x : G) (i : ℕ) : (Indexed.equiv (x + i • (toG g : G)) : ℕ) =
      Indexed.addIdx G (Indexed.equiv x) (mulIdx (Indexed.addIdx G) g i i) := by
    rw [idx_add_nsmul, idx_toG hg]
  refine ⟨fun x => ?_, ?_, fun o ho => (hos o ho).1.1.2, fun o ho cl hcl j hj => ?_,
    fun o ho r hr => ?_⟩
  · have hx : (Indexed.equiv x : ℕ) ∈ _ := mem_of_testBit_bitsOf _
      (by rw [hbits, Nat.testBit_two_pow_sub_one]; simp)
    simp only [List.mem_flatMap, List.mem_map] at hx
    obtain ⟨o, ho, r, hr, i, hi, hxi⟩ := hx
    refine ⟨o, ho, r, hr, i, hi, eq_of_idx ?_⟩
    rw [hgi, idx_toG ((hos o ho).2 r hr).1.1.1.1, hxi]
  · rw [hlen, Fintype.card_congr (Indexed.equiv (G := G)), Fintype.card_fin]
  · obtain ⟨u, hu, hj'⟩ := (hos o ho).1.2 cl hcl j hj
    refine ⟨u, hu, eq_of_idx ?_⟩
    rw [Indexed.equiv_nsmul _ u u le_rfl, hgi, hgi, idx_toG (hos o ho).1.1.1, hj']
  · obtain ⟨⟨⟨⟨hr1, hu⟩, h1⟩, h2⟩, h3⟩ := (hos o ho).2 r hr
    refine ⟨hu, eq_of_idx ?_, eq_of_idx ?_, h3⟩
    · rw [Indexed.equiv_nsmul _ _ _ le_rfl, hgi, idx_toG (hos o ho).1.1.1, idx_toG hr1, h1]
    · rw [Indexed.equiv_nsmul _ _ _ le_rfl, Indexed.equiv_nsmul _ _ _ le_rfl, idx_toG hg, h2]

/-- The kernel's check: `g` has order `m`, the certificate holds, the sign sum `s ≥ 0` meets
C1, `A ± B = k, s`, `T = n + m λ`, and the DP misses `(A, B, T)`. -/
def signCheck (v : ℕ) (add : ℕ → ℕ → ℕ) (k : ℕ) (lam : ℤ) (us : List ℕ) (g m : ℕ)
    (os : List Orbit) (s : ℤ) (A B T Wb Wt : ℕ) : Bool :=
  g < v && 0 < m && mulIdx add g m m == 0 &&
    (List.range m).all (fun i => i == 0 || mulIdx add g i i != 0) &&
    certCheck v add us g m os &&
    decide (0 ≤ s ∧ s * s = k + lam * ((v : ℤ) - 1) ∧ (A : ℤ) + B = k ∧ (A : ℤ) - B = s ∧
      (T : ℤ) = (k - lam) + m * lam) &&
    !(dpRun A B T Wb Wt (groups os) 1).testBit (enc Wb Wt A B T)

theorem false_of_signCheck {k : ℕ} {lam : ℤ} {us : List ℕ} {g m : ℕ}
    {os : List Orbit} {s : ℤ} {A B T Wb Wt : ℕ}
    (h : signCheck (Indexed.size G) (Indexed.addIdx G) k lam us g m os s A B T Wb Wt = true)
    {D : G → SignType} (hD : IsSDS k lam D) (hfix : ∀ u ∈ us, ∀ x, D (u • x) = D x) :
    False := by
  classical
  simp only [signCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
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
  exact false_of_cert hD hfix hm hm0 hord (cert_of_certCheck hgv hcert)
    (by rw [hcard]; exact hs) hAB hAB' hT hdp

end Indexed

/-! ### Rows -/

/-- `signCheck` on the row `Grp ms` (every factor positive), else `false`. -/
def signRowCheck (ms : List ℕ) (k : ℕ) (lam : ℤ) (us : List ℕ) (g m : ℕ) (os : List Orbit)
    (s : ℤ) (A B T Wb Wt : ℕ) : Bool :=
  if h : ∀ d ∈ ms, 0 < d then
    signCheck (@Indexed.size (Grp ms) _ (Grp.indexed ms h))
      (@Indexed.addIdx (Grp ms) _ (Grp.indexed ms h)) k lam us g m os s A B T Wb Wt
  else false

/-- A row `Grp ms`, `k`, `λ` with C9's multipliers `us` (`C9List`) whose sign-aware count
fails (`signCheck`). -/
def SignRow (ms : List ℕ) (k : ℕ) (lam : ℤ) (us : List ℕ) (g m : ℕ) (os : List Orbit)
    (s : ℤ) (A B T Wb Wt : ℕ) : Prop :=
  C9List ms k lam us ∧ signRowCheck ms k lam us g m os s A B T Wb Wt = true

instance (ms : List ℕ) (k : ℕ) (lam : ℤ) (us : List ℕ) (g m : ℕ) (os : List Orbit) (s : ℤ)
    (A B T Wb Wt : ℕ) : Decidable (SignRow ms k lam us g m os s A B T Wb Wt) := by
  unfold SignRow; infer_instance

/-- Rule Q with signs (L1/L2): a row meeting `SignRow` has no SDS. -/
theorem not_hasSDS_of_signRow {ms : List ℕ} {k : ℕ} {lam : ℤ} {us : List ℕ} {g m : ℕ}
    {os : List Orbit} {s : ℤ} {A B T Wb Wt : ℕ} (h : SignRow ms k lam us g m os s A B T Wb Wt)
    (inst : Fintype (Grp ms)) : ¬ @HasSDS (Grp ms) _ inst k lam := by
  classical
  rintro ⟨D, hD⟩
  obtain ⟨hc9, hq⟩ := h
  obtain ⟨a, hfix⟩ := exists_translate_fixed_list hc9 hD
  unfold signRowCheck at hq
  split_ifs at hq with hms
  let _ : Indexed (Grp ms) := Grp.indexed ms hms
  exact false_of_signCheck hq (hD.translate a) hfix

end RuleQ

end SignedDifferenceSets

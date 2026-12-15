module

public import SignedDifferenceSets.IndexQ

/-!
# The fixed-subgroup congruences (R75, L1 rules R1/R2), checked by the kernel

Let `D` be an SDS on `G` fixed by `x ↦ u x` for every `u ∈ us` (C9 gives such a translate),
`t ∈ us`, `F = {x : t x = x}` and `m` dividing the size of every `⟨t⟩`-orbit off `F`. A function
`φ` with `φ (t x) = φ x` has `∑_G φ ≡ ∑_F φ (mod m)` (`compl_eq`, from the labels of
`OrbitSearch.scan`: every class's count of non-fixed members is `≡ 0`). For `φ = D²`, `D` and
`x ↦ D x D (x + g)` with `g ∈ F` this gives, on `a = D|_F`: `∑ a² ≡ k`, `∑ a ≡ s` and
`∑_F a x a (x + g) ≡ λ (mod m)`. `a` is constant on the classes `cls` of `F` (each element is
`u · y` for an earlier `y` of its class).

The search runs over the classes (`cz`: head, size mod `m`, minus size mod `m`): first the
support (`suppGo`, weight `≡ k`), then the signs (`signGo`, sum `≡ s`); a leaf must miss `λ` at
some tested shift (`pgs`: the pairs `(rep x, rep (x + g))`, values from the masks `P`, `N`).
`suppFrom` fixes the support of the first `j` classes from the bits of a code, so the search
splits into chunks (`chunkOk`) checked in separate declarations. `not_hasSDS_of_fixedSubRow`:
C9's hypotheses (`C9List`), C1 and the checks rule out every SDS on the row `Grp ms`.
-/

@[expose] public section

namespace SignedDifferenceSets

namespace FixedSub

open OrbitSearch IndexQ

/-! ### The search -/

/-- A row's certificate. -/
structure Cert where
  /-- The modulus. -/
  m : ℕ
  /-- `k`, `s`, `λ` modulo `m`. -/
  kr : ℕ
  sr : ℕ
  lr : ℕ
  /-- The number of classes whose support the chunk code fixes. -/
  j : ℕ
  /-- The classes of `F`. -/
  cls : List (List ℕ)
  /-- Per class: head, size mod `m`, minus size mod `m`. -/
  cz : List (ℕ × ℕ × ℕ)
  /-- Per tested shift `g`: the pairs `(rep x, rep (x + g))` over `x ∈ F`. -/
  pgs : List (ℕ × List (ℕ × ℕ))

/-- The value `1`, `−1` (as `m − 1`) or `0` of the class with head `c`. -/
def val (m P N c : ℕ) : ℕ := if P.testBit c then 1 else if N.testBit c then m - 1 else 0

/-- The correlation over the pairs `pl`, mod `m`. -/
def corr (m P N : ℕ) (pl : List (ℕ × ℕ)) : ℕ :=
  (pl.foldl (fun acc p => acc + val m P N p.1 * val m P N p.2) 0) % m

/-- Some tested shift misses `λ`. -/
def killed (m lr : ℕ) (pgs : List (ℕ × List (ℕ × ℕ))) (P N : ℕ) : Bool :=
  pgs.any fun pl => corr m P N pl.2 != lr % m

/-- A leaf: the sum misses `s`, or some shift misses `λ`. -/
def leaf (m sr lr : ℕ) (pgs : List (ℕ × List (ℕ × ℕ))) (P N σ : ℕ) : Bool :=
  σ % m != sr % m || killed m lr pgs P N

/-- Every sign choice on the support `S` after the masks `P`, `N` and the sum `σ` is a leaf
that holds. -/
def signGo (m sr lr : ℕ) (pgs : List (ℕ × List (ℕ × ℕ))) :
    List (ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ → Bool
  | [], P, N, σ => leaf m sr lr pgs P N σ
  | [(c, a, b)], P, N, σ =>
    leaf m sr lr pgs (P ||| 1 <<< c) N (σ + a) && leaf m sr lr pgs P (N ||| 1 <<< c) (σ + b)
  | (c, a, b) :: S, P, N, σ =>
    signGo m sr lr pgs S (P ||| 1 <<< c) N ((σ + a) % m) &&
      signGo m sr lr pgs S P (N ||| 1 <<< c) ((σ + b) % m)

/-- Every support on the classes `cs` (added to `S`, weight `w`) misses `k` or fails the
sign search. -/
def suppGo (m kr sr lr : ℕ) (pgs : List (ℕ × List (ℕ × ℕ))) :
    List (ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ) → ℕ → Bool
  | [], S, w => w % m != kr % m || signGo m sr lr pgs S 0 0 0
  | (c, a, b) :: cs, S, w =>
    suppGo m kr sr lr pgs cs ((c, a, b) :: S) (w + a) && suppGo m kr sr lr pgs cs S w

/-- The support search with the first `j` classes' support read from the bits of `code`. -/
def suppFrom (c : Cert) : ℕ → List (ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ) → ℕ → ℕ → Bool
  | 0, cs, S, w, _ => suppGo c.m c.kr c.sr c.lr c.pgs cs S w
  | _ + 1, [], S, w, _ => suppGo c.m c.kr c.sr c.lr c.pgs [] S w
  | j + 1, p :: cs, S, w, code =>
    if code % 2 = 1 then suppFrom c j cs (p :: S) (w + p.2.1) (code / 2)
    else suppFrom c j cs S w (code / 2)

/-- `p i` for `lo ≤ i < lo + n`. -/
def allFrom (p : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => p lo && allFrom p (lo + 1) n

/-- The chunk of codes `lo, …, lo + n − 1`. -/
def chunkOk (c : Cert) (lo n : ℕ) : Bool := allFrom (fun code => suppFrom c c.j c.cz [] 0 code) lo n

/-! ### The checks on the numbers -/

/-- The indices fixed by `t`. -/
def fixL (v : ℕ) (add : ℕ → ℕ → ℕ) (t : ℕ) : List ℕ :=
  (List.range v).filter fun y => mulIdx add y t t == y

/-- Each `x` of `xs` is `u · y` for some `u ∈ us` and `y` in `pre` or earlier in `xs`. -/
def chainOk (add : ℕ → ℕ → ℕ) (us : List ℕ) : List ℕ → List ℕ → Bool
  | _, [] => true
  | pre, x :: xs => pre.any (fun y => us.any fun u => mulIdx add y u u == x) &&
      chainOk add us (x :: pre) xs

/-- A class: nonempty, each later element `u ·` an earlier one. -/
def classOk (add : ℕ → ℕ → ℕ) (us : List ℕ) : List ℕ → Bool
  | [] => false
  | h :: xs => chainOk add us [h] xs

/-- The head of the class holding `x`. -/
def rep (cls : List (List ℕ)) (x : ℕ) : ℕ :=
  ((cls.find? fun cl => cl.contains x).getD []).headD 0

/-- The certificate's classes, sizes and pairs. -/
def certOk (v : ℕ) (add : ℕ → ℕ → ℕ) (t : ℕ) (us : List ℕ) (c : Cert) : Bool :=
  c.cls.all (classOk add us) && c.cls.flatten.isPerm (fixL v add t) &&
    c.cz == c.cls.map (fun cl => (cl.headD 0, cl.length % c.m, (c.m - cl.length % c.m) % c.m)) &&
    decide (c.cz.map Prod.fst).Nodup &&
    c.pgs.all fun gp => (fixL v add t).contains gp.1 && gp.1 != 0 &&
      (fixL v add t).all (fun x => (fixL v add t).contains (add x gp.1)) &&
      gp.2 == (fixL v add t).map fun x => (rep c.cls x, rep c.cls (add x gp.1))

/-- Every class of `scan`'s labels for `t` has a count of non-fixed members divisible by `m`. -/
def complOk (v : ℕ) (add : ℕ → ℕ → ℕ) (t m : ℕ) : Bool :=
  let sc := fun y => mulIdx add y t t
  let b := Nat.log2 v + 1
  match scan v b sc v 0 (0, 0, 0) with
  | (_, L, Ds) =>
    labelsOK v sc (field b L) (field b Ds) &&
      (roots v (field b Ds)).all fun c =>
        countTo (fun y => field b L y == c && sc y != y) v % m == 0

/-- All checks but the search chunks. -/
def preCheck (v : ℕ) (add : ℕ → ℕ → ℕ) (k : ℕ) (lam : ℤ) (t : ℕ) (us : List ℕ) (s : ℤ)
    (c : Cert) : Bool :=
  decide (0 < c.m) && decide ((k : ℤ) % c.m = c.kr) && decide (s % c.m = c.sr) &&
    decide (lam % c.m = c.lr) && complOk v add t c.m && certOk v add t us c

/-! ### Soundness of the search -/

section Search

variable {m : ℕ}

/-- The value the masks give, as an integer. -/
def ival (P N c : ℕ) : ℤ := if P.testBit c then 1 else if N.testBit c then -1 else 0

theorem val_cast (hm : 0 < m) (P N c : ℕ) : (val m P N c : ZMod m) = (ival P N c : ZMod m) := by
  unfold val ival
  split_ifs <;> simp [Nat.cast_sub (show 1 ≤ m from hm)]

theorem foldl_add {α : Type*} (h : α → ℕ) : ∀ (l : List α) (a : ℕ),
    l.foldl (fun acc p => acc + h p) a = a + (l.map h).sum
  | [], a => by simp
  | x :: l, a => by
    rw [List.foldl_cons, foldl_add h l, List.map_cons, List.sum_cons]
    ring

theorem corr_cast (hm : 0 < m) (P N : ℕ) (pl : List (ℕ × ℕ)) :
    (corr m P N pl : ZMod m) = ((pl.map fun p => ival P N p.1 * ival P N p.2).sum : ℤ) := by
  rw [corr, ZMod.natCast_mod, foldl_add, zero_add, Nat.cast_list_sum, List.map_map,
    Int.cast_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  simp [val_cast hm]

theorem testBit_or_shift (P c c' : ℕ) :
    (P ||| 1 <<< c).testBit c' = (P.testBit c' || decide (c = c')) := by
  simp [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]

theorem ival_plus (P N c c' : ℕ) :
    ival (P ||| 1 <<< c) N c' = if c = c' then 1 else ival P N c' := by
  rw [ival, ival, testBit_or_shift]
  by_cases h : c = c' <;> simp [h]

theorem ival_minus {P N c : ℕ} (hP : P.testBit c = false) (c' : ℕ) :
    ival P (N ||| 1 <<< c) c' = if c = c' then -1 else ival P N c' := by
  rw [ival, ival, testBit_or_shift]
  by_cases h : c = c'
  · subst h
    simp [hP]
  · simp [h]

variable {sr lr : ℕ} {pgs : List (ℕ × List (ℕ × ℕ))} {f : ℕ → ℤ} {U : List ℕ}

/-- What a sign search gives: the sum misses `s`, or masks matching `f` on `U` are killed. -/
def SignOut (m sr lr : ℕ) (pgs : List (ℕ × List (ℕ × ℕ))) (f : ℕ → ℤ) (U : List ℕ)
    (σ : ZMod m) : Prop :=
  σ ≠ (sr : ZMod m) ∨ ∃ P N, (∀ c ∈ U, ival P N c = f c) ∧ killed m lr pgs P N = true

theorem leaf_sound {P N σ : ℕ} (h : leaf m sr lr pgs P N σ = true)
    (hU : ∀ c ∈ U, ival P N c = f c) : SignOut m sr lr pgs f U (σ : ZMod m) := by
  simp only [leaf, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  rcases h with h | h
  · left
    rwa [Ne, ZMod.natCast_eq_natCast_iff']
  · exact Or.inr ⟨P, N, hU, h⟩

/-- The invariant of the sign search on `S` with masks `P`, `N`. -/
def SignInv (f : ℕ → ℤ) (U : List ℕ) (S : List (ℕ × ℕ × ℕ)) (P N : ℕ) : Prop :=
  (S.map Prod.fst).Nodup ∧ (∀ p ∈ S, f p.1 = 1 ∨ f p.1 = -1) ∧
    (∀ p ∈ S, ((p.2.2 : ℕ) : ZMod m) = -(p.2.1 : ZMod m)) ∧
    (∀ p ∈ S, P.testBit p.1 = false ∧ N.testBit p.1 = false) ∧
    ∀ c ∈ U, c ∉ S.map Prod.fst → ival P N c = f c

/-- Assigning the head its value keeps the invariant on the tail. -/
theorem SignInv.step {c a b : ℕ} {S : List (ℕ × ℕ × ℕ)} {P N : ℕ}
    (h : SignInv (m := m) f U ((c, a, b) :: S) P N) :
    (f c = 1 → SignInv (m := m) f U S (P ||| 1 <<< c) N) ∧
      (f c = -1 → SignInv (m := m) f U S P (N ||| 1 <<< c)) := by
  obtain ⟨hnd, hpm, hab, hbits, hU⟩ := h
  simp only [List.map_cons, List.nodup_cons] at hnd
  have hne : ∀ p ∈ S, c ≠ p.1 := fun p hp he => hnd.1 (he ▸ List.mem_map_of_mem hp)
  have hb := hbits (c, a, b) List.mem_cons_self
  refine ⟨fun hc => ⟨hnd.2, fun p hp => hpm p (List.mem_cons_of_mem _ hp),
    fun p hp => hab p (List.mem_cons_of_mem _ hp), fun p hp => ?_, fun c' hc' hS => ?_⟩,
    fun hc => ⟨hnd.2, fun p hp => hpm p (List.mem_cons_of_mem _ hp),
    fun p hp => hab p (List.mem_cons_of_mem _ hp), fun p hp => ?_, fun c' hc' hS => ?_⟩⟩
  · rw [testBit_or_shift, (hbits p (List.mem_cons_of_mem _ hp)).1, (hbits p
      (List.mem_cons_of_mem _ hp)).2]
    simp [hne p hp]
  · rw [ival_plus]
    by_cases hcc : c = c'
    · simp only [hcc, ↓reduceIte]
      rw [← hcc, hc]
    · simp only [hcc, ↓reduceIte]
      exact hU c' hc' (by simp [hS, Ne.symm hcc])
  · rw [testBit_or_shift, (hbits p (List.mem_cons_of_mem _ hp)).1, (hbits p
      (List.mem_cons_of_mem _ hp)).2]
    simp [hne p hp]
  · rw [ival_minus hb.1]
    by_cases hcc : c = c'
    · simp only [hcc, ↓reduceIte]
      rw [← hcc, hc]
    · simp only [hcc, ↓reduceIte]
      exact hU c' hc' (by simp [hS, Ne.symm hcc])

/-- The sum over the support `S` of size times value. -/
def sgnSum (m : ℕ) (f : ℕ → ℤ) (S : List (ℕ × ℕ × ℕ)) : ZMod m :=
  (S.map fun p => (p.2.1 : ZMod m) * (f p.1 : ZMod m)).sum

theorem signGo_sound (hm : 0 < m) :
    ∀ (S : List (ℕ × ℕ × ℕ)) (P N σ : ℕ), signGo m sr lr pgs S P N σ = true →
      SignInv (m := m) f U S P N → SignOut m sr lr pgs f U ((σ : ZMod m) + sgnSum m f S)
  | [], P, N, σ, h, hI => by
    rw [sgnSum, List.map_nil, List.sum_nil, add_zero]
    exact leaf_sound h (fun c hc => hI.2.2.2.2 c hc (by simp))
  | [(c, a, b)], P, N, σ, h, hI => by
    simp only [signGo, Bool.and_eq_true] at h
    have hab := hI.2.2.1 (c, a, b) List.mem_cons_self
    rcases hI.2.1 (c, a, b) List.mem_cons_self with hc | hc
    · have h' := leaf_sound h.1 fun c' hc' => (hI.step.1 hc).2.2.2.2 c' hc' (by simp)
      simpa [sgnSum, hc] using h'
    · have h' := leaf_sound h.2 fun c' hc' => (hI.step.2 hc).2.2.2.2 c' hc' (by simp)
      simpa [sgnSum, hc, hab, sub_eq_add_neg] using h'
  | (c, a, b) :: (c', a', b') :: S, P, N, σ, h, hI => by
    simp only [signGo] at h
    rw [Bool.and_eq_true] at h
    have hab := hI.2.2.1 (c, a, b) List.mem_cons_self
    have e : sgnSum m f ((c, a, b) :: (c', a', b') :: S) =
        (a : ZMod m) * (f c : ZMod m) + sgnSum m f ((c', a', b') :: S) := by
      simp [sgnSum]
    rcases hI.2.1 (c, a, b) List.mem_cons_self with hc | hc
    · have h' := signGo_sound hm _ _ _ _ h.1 (hI.step.1 hc)
      rw [ZMod.natCast_mod, Nat.cast_add] at h'
      rw [e, hc]
      simpa [add_assoc] using h'
    · have h' := signGo_sound hm _ _ _ _ h.2 (hI.step.2 hc)
      rw [ZMod.natCast_mod, Nat.cast_add, hab] at h'
      rw [e, hc]
      simpa [add_assoc, sub_eq_add_neg] using h'

/-- What a support search gives. -/
def SuppOut (m kr sr lr : ℕ) (pgs : List (ℕ × List (ℕ × ℕ))) (f : ℕ → ℤ)
    (cs S : List (ℕ × ℕ × ℕ)) (w : ZMod m) : Prop :=
  w ≠ (kr : ZMod m) ∨ ∃ S', signGo m sr lr pgs S' 0 0 0 = true ∧ (S'.map Prod.fst).Nodup ∧
    (∀ p ∈ S', f p.1 = 1 ∨ f p.1 = -1) ∧ (∀ p ∈ S', p ∈ cs ∨ p ∈ S) ∧ (∀ p ∈ S, p ∈ S') ∧
    (∀ p ∈ cs, p.1 ∉ S'.map Prod.fst → f p.1 = 0) ∧ sgnSum m f S' = sgnSum m f cs + sgnSum m f S

/-- The weight over the classes `cs` of size times value squared. -/
def wtSum (m : ℕ) (f : ℕ → ℤ) (cs : List (ℕ × ℕ × ℕ)) : ZMod m :=
  (cs.map fun p => (p.2.1 : ZMod m) * (f p.1 * f p.1 : ℤ)).sum

theorem suppGo_sound {kr : ℕ} :
    ∀ (cs S : List (ℕ × ℕ × ℕ)) (w : ℕ), suppGo m kr sr lr pgs cs S w = true →
      (cs.map Prod.fst ++ S.map Prod.fst).Nodup → (∀ p ∈ cs, f p.1 = 1 ∨ f p.1 = -1 ∨ f p.1 = 0) →
      (∀ p ∈ S, f p.1 = 1 ∨ f p.1 = -1) →
      SuppOut m kr sr lr pgs f cs S ((w : ZMod m) + wtSum m f cs)
  | [], S, w, h, hnd, _, hS => by
    simp only [suppGo, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
    rcases h with h | h
    · left
      simpa [wtSum, ZMod.natCast_eq_natCast_iff'] using h
    · right
      refine ⟨S, h, by simpa using hnd, hS, fun p hp => Or.inr hp, fun p hp => hp,
        fun p hp => by simp at hp, by simp [sgnSum]⟩
  | (c, a, b) :: cs, S, w, h, hnd, hcs, hS => by
    simp only [suppGo, Bool.and_eq_true] at h
    have hnd' : (List.map Prod.fst cs ++ List.map Prod.fst S).Nodup := by
      simp only [List.map_cons, List.cons_append, List.nodup_cons] at hnd
      exact hnd.2
    have hcin : c ∉ List.map Prod.fst cs ++ List.map Prod.fst S := by
      simp only [List.map_cons, List.cons_append, List.nodup_cons] at hnd
      exact hnd.1
    have hcs' : ∀ p ∈ cs, f p.1 = 1 ∨ f p.1 = -1 ∨ f p.1 = 0 :=
      fun p hp => hcs p (List.mem_cons_of_mem _ hp)
    have ewt : wtSum m f ((c, a, b) :: cs) =
        (a : ZMod m) * ((f c * f c : ℤ) : ZMod m) + wtSum m f cs := by simp [wtSum]
    have esg : sgnSum m f ((c, a, b) :: cs) =
        (a : ZMod m) * (f c : ZMod m) + sgnSum m f cs := by simp [sgnSum]
    by_cases hc0 : f c = 0
    · have ih := suppGo_sound cs S w h.2 hnd' hcs' hS
      rw [ewt, hc0]
      simp only [mul_zero, Int.cast_zero, zero_add]
      rcases ih with ih | ⟨S', h1, h2, h3, h4, h5, h6, h7⟩
      · exact Or.inl ih
      · refine Or.inr ⟨S', h1, h2, h3, fun p hp => ?_, h5, fun p hp hpS => ?_, ?_⟩
        · rcases h4 p hp with h | h
          · exact Or.inl (List.mem_cons_of_mem _ h)
          · exact Or.inr h
        · rcases List.mem_cons.1 hp with rfl | hp
          · exact hc0
          · exact h6 p hp hpS
        · rw [h7, esg, hc0]
          simp
    · have hpm : f c = 1 ∨ f c = -1 := by
        rcases hcs (c, a, b) List.mem_cons_self with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd h hc0
      have hsq : f c * f c = 1 := by rcases hpm with h | h <;> rw [h] <;> norm_num
      have hnd2 : (List.map Prod.fst cs ++ List.map Prod.fst ((c, a, b) :: S)).Nodup := by
        have := List.nodup_middle.2 (List.nodup_cons.2 ⟨hcin, hnd'⟩)
        simpa using this
      have ih := suppGo_sound cs ((c, a, b) :: S) (w + a) h.1 hnd2 hcs'
        (fun p hp => by
          rcases List.mem_cons.1 hp with rfl | hp
          · exact hpm
          · exact hS p hp)
      rw [ewt, hsq]
      rcases ih with ih | ⟨S', h1, h2, h3, h4, h5, h6, h7⟩
      · left
        simpa [add_assoc] using ih
      · have hcS' : (c, a, b) ∈ S' := h5 _ List.mem_cons_self
        refine Or.inr ⟨S', h1, h2, h3, fun p hp => ?_, fun p hp => h5 p
          (List.mem_cons_of_mem _ hp), fun p hp hpS => ?_, ?_⟩
        · rcases h4 p hp with h | h
          · exact Or.inl (List.mem_cons_of_mem _ h)
          · rcases List.mem_cons.1 h with rfl | h
            · exact Or.inl List.mem_cons_self
            · exact Or.inr h
        · rcases List.mem_cons.1 hp with rfl | hp
          · exact absurd (List.mem_map_of_mem hcS') hpS
          · exact h6 p hp hpS
        · rw [h7, esg]
          simp [sgnSum]
          ring

/-- Joining the chunk codes gives the support search. -/
theorem suppGo_of_suppFrom (c : Cert) : ∀ (j : ℕ) (cs S : List (ℕ × ℕ × ℕ)) (w : ℕ),
    (∀ code < 2 ^ j, suppFrom c j cs S w code = true) →
      suppGo c.m c.kr c.sr c.lr c.pgs cs S w = true
  | 0, cs, S, w, h => h 0 (by norm_num)
  | _ + 1, [], S, w, h => h 0 (by positivity)
  | j + 1, (a, b, d) :: cs, S, w, h => by
    simp only [suppGo, Bool.and_eq_true]
    refine ⟨suppGo_of_suppFrom c j cs _ _ fun code hc => ?_,
      suppGo_of_suppFrom c j cs _ _ fun code hc => ?_⟩
    · have := h (2 * code + 1) (by rw [pow_succ]; omega)
      simp only [suppFrom] at this
      rwa [ite_eq_left (by omega), show (2 * code + 1) / 2 = code by omega] at this
    · have := h (2 * code) (by rw [pow_succ]; omega)
      simp only [suppFrom] at this
      rwa [ite_eq_right (by omega), show 2 * code / 2 = code by omega] at this

theorem allFrom_spec (p : ℕ → Bool) : ∀ (n lo : ℕ),
    allFrom p lo n = true ↔ ∀ i, lo ≤ i → i < lo + n → p i = true
  | 0, lo => by
    simp only [allFrom, true_iff]
    intro i h1 h2
    omega
  | n + 1, lo => by
    rw [allFrom, Bool.and_eq_true, allFrom_spec p n (lo + 1)]
    constructor
    · rintro ⟨h0, h⟩ i h1 h2
      rcases Nat.eq_or_lt_of_le h1 with rfl | h1
      · exact h0
      · exact h i h1 (by omega)
    · intro h
      exact ⟨h lo le_rfl (by omega), fun i h1 h2 => h i (by omega) (by omega)⟩

/-- Two adjacent chunks make one (all bounds given, so no arithmetic is left to unification). -/
theorem chunkOk_append {c : Cert} {lo a mid b n : ℕ} (h1 : chunkOk c lo a = true)
    (h2 : chunkOk c mid b = true) (hmid : lo + a = mid) (hn : a + b = n) :
    chunkOk c lo n = true := by
  subst hmid hn
  unfold chunkOk at *
  rw [allFrom_spec] at *
  intro i hi1 hi2
  by_cases h : i < lo + a
  · exact h1 i hi1 h
  · exact h2 i (by omega) (by omega)

theorem suppGo_of_chunk {c : Cert} {N : ℕ} (h : chunkOk c 0 N = true) (hN : 2 ^ c.j ≤ N) :
    suppGo c.m c.kr c.sr c.lr c.pgs c.cz [] 0 = true :=
  suppGo_of_suppFrom c c.j c.cz [] 0 fun code hc =>
    (allFrom_spec _ _ _).1 h code (Nat.zero_le _) (by omega)

end Search

/-! ### The classes -/

section Classes

variable {add : ℕ → ℕ → ℕ} {us : List ℕ} {f : ℕ → ℤ} {A : List ℕ}

theorem chainOk_const (hinv : ∀ u ∈ us, ∀ y ∈ A, f (mulIdx add y u u) = f y) {e : ℤ} :
    ∀ (pre xs : List ℕ), chainOk add us pre xs = true → (∀ y ∈ pre, y ∈ A ∧ f y = e) →
      (∀ x ∈ xs, x ∈ A) → ∀ x ∈ xs, f x = e
  | _, [], _, _, _ => by simp
  | pre, x :: xs, h, hpre, hxs => by
    simp only [chainOk, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
    obtain ⟨⟨y, hy, u, hu, hyx⟩, h⟩ := h
    have hx : f x = e := by rw [← hyx, hinv u hu y (hpre y hy).1, (hpre y hy).2]
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact hx
    · refine chainOk_const hinv _ xs h (fun y hy => ?_) (fun w hw => hxs w
        (List.mem_cons_of_mem _ hw)) z hz
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨hxs _ List.mem_cons_self, hx⟩
      · exact hpre y hy

theorem classOk_const (hinv : ∀ u ∈ us, ∀ y ∈ A, f (mulIdx add y u u) = f y) {cl : List ℕ}
    (h : classOk add us cl = true) (hA : ∀ x ∈ cl, x ∈ A) : ∀ x ∈ cl, f x = f (cl.headD 0) := by
  cases cl with
  | nil => simp [classOk] at h
  | cons hd xs =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · rfl
    · exact chainOk_const hinv [hd] xs h (by simpa using hA hd List.mem_cons_self)
        (fun w hw => hA w (List.mem_cons_of_mem _ hw)) x hx

theorem rep_spec {cls : List (List ℕ)} {x : ℕ} (hx : x ∈ cls.flatten) :
    ∃ cl ∈ cls, x ∈ cl ∧ rep cls x = cl.headD 0 := by
  obtain ⟨cl0, hcl0, hx0⟩ := List.mem_flatten.1 hx
  have hsome : (cls.find? fun cl => cl.contains x).isSome :=
    List.find?_isSome.2 ⟨cl0, hcl0, by simpa using hx0⟩
  obtain ⟨cl, hcl⟩ := Option.isSome_iff_exists.1 hsome
  refine ⟨cl, List.mem_of_find?_eq_some hcl, ?_, by unfold rep; rw [hcl]; rfl⟩
  simpa using List.find?_some hcl

end Classes

section Cert

variable {v : ℕ} {add : ℕ → ℕ → ℕ} {t : ℕ} {us : List ℕ} {c : Cert} {f : ℕ → ℤ}

theorem nodup_fixL : (fixL v add t).Nodup := List.nodup_range.filter _

/-- The search on a certified row is sound: no `f` on `F` with the congruences. -/
theorem search_false (hc : certOk v add t us c = true) (hm : 0 < c.m)
    (hs : suppGo c.m c.kr c.sr c.lr c.pgs c.cz [] 0 = true)
    (hf : ∀ y ∈ fixL v add t, f y = 1 ∨ f y = -1 ∨ f y = 0)
    (hinv : ∀ u ∈ us, ∀ y ∈ fixL v add t, f (mulIdx add y u u) = f y)
    (hw : (((fixL v add t).map fun y => f y * f y).sum : ZMod c.m) = (c.kr : ZMod c.m))
    (hsum : (((fixL v add t).map f).sum : ZMod c.m) = (c.sr : ZMod c.m))
    (hcor : ∀ g ∈ fixL v add t, g ≠ 0 →
      (((fixL v add t).map fun y => f y * f (add y g)).sum : ZMod c.m) = (c.lr : ZMod c.m)) :
    False := by
  set fl := fixL v add t with hfl
  simp only [certOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.isPerm_iff] at hc
  obtain ⟨⟨⟨⟨hcls, hperm⟩, hcz⟩, hnd⟩, hpgs⟩ := hc
  have hmemA : ∀ cl ∈ c.cls, ∀ x ∈ cl, x ∈ fl := fun cl hcl x hx =>
    hperm.subset (List.mem_flatten.2 ⟨cl, hcl, hx⟩)
  have hconst : ∀ cl ∈ c.cls, ∀ x ∈ cl, f x = f (cl.headD 0) := fun cl hcl =>
    classOk_const hinv (hcls cl hcl) (hmemA cl hcl)
  have hhead : ∀ cl ∈ c.cls, cl.headD 0 ∈ cl := fun cl hcl => by
    cases cl with
    | nil => exact absurd (hcls [] hcl) (by simp [classOk])
    | cons hd xs => simp
  -- heads
  have hU : ∀ cl ∈ c.cls, cl.headD 0 ∈ c.cz.map Prod.fst := fun cl hcl => by
    rw [hcz]
    simp only [List.map_map, Function.comp_def]
    exact List.mem_map_of_mem hcl
  have hrep : ∀ x ∈ fl, rep c.cls x ∈ c.cz.map Prod.fst ∧ f x = f (rep c.cls x) := by
    intro x hx
    obtain ⟨cl, hcl, hxcl, hr⟩ := rep_spec (hperm.symm.subset hx)
    rw [hr]
    exact ⟨hU cl hcl, hconst cl hcl x hxcl⟩
  -- regrouping
  have hgroup : ∀ g : ℤ → ZMod c.m, ((fl.map fun x => g (f x)).sum) =
      (c.cz.map fun p => (p.2.1 : ZMod c.m) * g (f p.1)).sum := by
    intro g
    rw [← (hperm.map _).sum_eq, List.map_flatten, List.sum_flatten, hcz, List.map_map,
      List.map_map]
    congr 1
    refine List.map_congr_left fun cl hcl => ?_
    simp only [Function.comp_apply, ZMod.natCast_mod]
    rw [List.map_congr_left (fun x hx => by rw [hconst cl hcl x hx]), List.map_const',
      List.sum_replicate, nsmul_eq_mul]
  have hab : ∀ p ∈ c.cz, ((p.2.2 : ℕ) : ZMod c.m) = -(p.2.1 : ZMod c.m) := by
    intro p hp
    rw [hcz] at hp
    obtain ⟨cl, -, rfl⟩ := List.mem_map.1 hp
    have hlt : cl.length % c.m ≤ c.m := (Nat.mod_lt _ hm).le
    simp only [ZMod.natCast_mod, Nat.cast_sub hlt, ZMod.natCast_self, zero_sub]
  have hfcz : ∀ p ∈ c.cz, f p.1 = 1 ∨ f p.1 = -1 ∨ f p.1 = 0 := by
    intro p hp
    rw [hcz] at hp
    obtain ⟨cl, hcl, rfl⟩ := List.mem_map.1 hp
    exact hf _ (hmemA cl hcl _ (hhead cl hcl))
  have hS := suppGo_sound (f := f) c.cz [] 0 hs (by simpa using hnd) hfcz (by simp)
  have hwt : ((0 : ℕ) : ZMod c.m) + wtSum c.m f c.cz = (c.kr : ZMod c.m) := by
    rw [Nat.cast_zero, zero_add, wtSum, ← hw, Int.cast_list_sum, List.map_map]
    have := hgroup fun z => ((z * z : ℤ) : ZMod c.m)
    simp only [Function.comp_def] at this ⊢
    rw [this]
  rcases hS with hS | ⟨S', h1, h2, h3, h4, -, h6, h7⟩
  · exact hS hwt
  have hI : SignInv (m := c.m) f (c.cz.map Prod.fst) S' 0 0 := by
    refine ⟨h2, h3, fun p hp => ?_, fun p _ => by simp, fun c' hc' hS' => ?_⟩
    · rcases h4 p hp with h | h
      · exact hab p h
      · simp at h
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hc'
      simp [ival, h6 p hp hS']
  have hO := signGo_sound hm S' 0 0 0 h1 hI
  rcases hO with hO | ⟨P, N, hPN, hk⟩
  · apply hO
    rw [Nat.cast_zero, zero_add, h7, ← hsum, Int.cast_list_sum, List.map_map]
    have := hgroup fun z => ((z : ℤ) : ZMod c.m)
    simp only [Function.comp_def] at this ⊢
    rw [this, sgnSum, sgnSum]
    simp
  · simp only [killed, List.any_eq_true, bne_iff_ne, ne_eq] at hk
    obtain ⟨gp, hgp, hne⟩ := hk
    have hg := hpgs gp hgp
    obtain ⟨⟨⟨hgF, hg0⟩, hcl⟩, hpl⟩ := hg
    simp only [List.contains_iff_mem, bne_iff_ne, ne_eq] at hgF hg0 hcl
    apply hne
    have e1 := hcor gp.1 hgF hg0
    have hmod : corr c.m P N gp.2 = corr c.m P N gp.2 % c.m := by simp only [corr, Nat.mod_mod]
    rw [hmod, ← ZMod.natCast_eq_natCast_iff', corr_cast hm, ← e1, hpl,
      List.map_map]
    congr 2
    refine List.map_congr_left fun x hx => ?_
    simp only [Function.comp_apply]
    have hx2 : add x gp.1 ∈ fl := by simpa using hcl x hx
    rw [hPN _ (hrep x hx).1, hPN _ (hrep _ hx2).1, ← (hrep x hx).2, ← (hrep _ hx2).2]

end Cert

/-! ### The complement congruence -/

theorem compl_eq {v : ℕ} {add : ℕ → ℕ → ℕ} {t m : ℕ} (h : complOk v add t m = true)
    (φ : ℕ → ℤ) (hinv : ∀ y < v, φ (mulIdx add y t t) = φ y) :
    ((∑ y ∈ Finset.range v, φ y : ℤ) : ZMod m) = ((((fixL v add t).map φ).sum : ℤ) : ZMod m) := by
  classical
  simp only [complOk] at h
  generalize scan _ _ _ _ _ _ = res at h
  obtain ⟨_, L, Ds⟩ := res
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨hl, hc⟩ := h
  set b := Nat.log2 v + 1
  set lab := field b L
  set sc := fun y => mulIdx add y t t
  have hlab := labelsOK_spec hl hinv
  have hroot : ∀ y < v, lab y ∈ roots v (field b Ds) := fun y hy => by
    simp only [roots, List.mem_filter, List.mem_range, beq_iff_eq]
    exact ⟨(hlab y hy).1, (hlab y hy).2.1⟩
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun y => sc y = y)]
  have hfix : ∑ y ∈ (Finset.range v).filter (fun y => sc y = y), φ y =
      ((fixL v add t).map φ).sum := by
    rw [← List.sum_toFinset _ nodup_fixL]
    congr 1
    ext y
    simp [fixL, sc]
  have hmaps : Set.MapsTo lab ↑((Finset.range v).filter fun y => ¬ sc y = y)
      ↑(roots v (field b Ds)).toFinset := fun y hy => by
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hy
    exact List.mem_toFinset.2 (hroot y hy.1)
  rw [hfix, Int.cast_add, ← Finset.sum_fiberwise_of_maps_to hmaps, Int.cast_sum]
  conv_rhs => rw [← add_zero ((((fixL v add t).map φ).sum : ℤ) : ZMod m)]
  congr 1
  refine Finset.sum_eq_zero fun c hcr => ?_
  have hcnt : ∑ y ∈ (Finset.range v).filter (fun y => ¬ sc y = y) with lab y = c, φ y =
      (((Finset.range v).filter fun y => (lab y == c && sc y != y) = true).card : ℤ) * φ c := by
    rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.filter_filter]
    refine Finset.sum_congr ?_ fun y hy => ?_
    · ext y
      simp only [Finset.mem_filter, Finset.mem_range, Bool.and_eq_true, beq_iff_eq,
        bne_iff_ne, ne_eq]
      tauto
    · simp only [Finset.mem_filter, Finset.mem_range, Bool.and_eq_true, beq_iff_eq] at hy
      rw [(hlab y hy.1).2.2, hy.2.1]
  rw [hcnt, Int.cast_mul, Int.cast_natCast]
  have h0 := hc c (List.mem_toFinset.1 hcr)
  rw [countTo_eq] at h0
  rw [(ZMod.natCast_eq_natCast_iff' _ 0 m).2 (by simpa using h0), Nat.cast_zero, zero_mul]

/-! ### Soundness on a group -/

section Group

variable {G : Type*} [AddCommGroup G] [Indexed G] [Fintype G]

/-- If the checks hold on `G`'s numbers, no SDS on `G` fixed by every `u ∈ us` and by `t` has
sign sum `s`. -/
theorem false_of_preCheck {k : ℕ} {lam : ℤ} {t : ℕ} {us : List ℕ} {s : ℤ} {c : Cert}
    (h : preCheck (Indexed.size G) (Indexed.addIdx G) k lam t us s c = true)
    {N : ℕ} (hch : chunkOk c 0 N = true) (hN : 2 ^ c.j ≤ N) {D : G → SignType} (hD : IsSDS k lam D)
    (ht : ∀ x, D (t • x) = D x) (hus : ∀ u ∈ us, ∀ x, D (u • x) = D x)
    (hs : ∑ x, (D x : ℤ) = s) : False := by
  classical
  simp only [preCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hm, hkr⟩, hsr⟩, hlr⟩, hco⟩, hce⟩ := h
  let f : ℕ → ℤ := fun y =>
    if hy : y < Indexed.size G then (D (Indexed.equiv.symm ⟨y, hy⟩) : ℤ) else 0
  have hfe (x : G) : f (Indexed.equiv x) = D x := by simp [f]
  have hsurj (y : ℕ) (hy : y < Indexed.size G) : ∃ x : G, (Indexed.equiv x : ℕ) = y :=
    ⟨Indexed.equiv.symm ⟨y, hy⟩, by simp⟩
  have hmul (u : ℕ) (hu : ∀ x, D (u • x) = D x) :
      ∀ y < Indexed.size G, f (mulIdx (Indexed.addIdx G) y u u) = f y := by
    intro y hy
    obtain ⟨x, rfl⟩ := hsurj y hy
    rw [← Indexed.equiv_nsmul x u u le_rfl, hfe, hfe, hu]
  have hfl : ∀ y ∈ fixL (Indexed.size G) (Indexed.addIdx G) t, y < Indexed.size G :=
    fun y hy => by
      simp only [fixL, List.mem_filter, List.mem_range] at hy
      exact hy.1
  have hcast (z : ℤ) (r : ℕ) (hr : z % c.m = r) : ((z : ZMod c.m)) = (r : ZMod c.m) := by
    rw [← ZMod.intCast_mod, hr, Int.cast_natCast]
  have hk : ∑ y ∈ Finset.range (Indexed.size G), f y * f y = k := by
    rw [← hD.1, ← sum_equiv (G := G) fun y => f y * f y, Finset.natCast_card_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hfe]
    cases D x <;> simp
  have hsG : ∑ y ∈ Finset.range (Indexed.size G), f y = s := by
    rw [← hs, ← sum_equiv (G := G) f]
    simp only [hfe]
  have hcorG : ∀ g, g < Indexed.size G → g ≠ 0 →
      ∑ y ∈ Finset.range (Indexed.size G), f y * f (Indexed.addIdx G y g) = lam := by
    intro g hg hg0
    obtain ⟨gG, rfl⟩ := hsurj g hg
    have hne : gG ≠ 0 := by
      rintro rfl
      rw [Indexed.equiv_zero] at hg0
      exact hg0 rfl
    rw [← hD.2 gG hne,
      ← sum_equiv (G := G) fun y => f y * f (Indexed.addIdx G y (Indexed.equiv gG))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Indexed.equiv_add, hfe, hfe]
  refine search_false (us := us) hce hm (suppGo_of_chunk hch hN) (f := f) (fun y hy => ?_)
    (fun u hu y hy => hmul u (hus u hu) y (hfl y hy)) ?_ ?_ ?_
  · obtain ⟨x, rfl⟩ := hsurj y (hfl y hy)
    rw [hfe]
    cases D x <;> simp
  · rw [← hcast k c.kr hkr, ← hk,
      compl_eq hco (fun y => f y * f y) fun y hy => by rw [hmul t ht y hy]]
  · rw [← hcast s c.sr hsr, ← hsG, compl_eq hco f fun y hy => hmul t ht y hy]
  · intro g hgF hg0
    have hgv := hfl g hgF
    obtain ⟨gG, rfl⟩ := hsurj g hgv
    have htg : t • gG = gG := by
      simp only [fixL, List.mem_filter, beq_iff_eq] at hgF
      apply Indexed.equiv.injective
      apply Fin.ext
      rw [Indexed.equiv_nsmul gG t t le_rfl]
      exact hgF.2
    rw [← hcast lam c.lr hlr, ← hcorG _ hgv hg0,
      compl_eq hco (fun y => f y * f (Indexed.addIdx G y (Indexed.equiv gG)))]
    intro y hy
    obtain ⟨x, rfl⟩ := hsurj y hy
    rw [← Indexed.equiv_nsmul x t t le_rfl, ← Indexed.equiv_add, ← Indexed.equiv_add, hfe, hfe,
      hfe, hfe]
    rw [show t • x + gG = t • (x + gG) by rw [smul_add, htg], ht, ht]

end Group

/-! ### Rows -/

/-- The checks on the row `Grp ms` (every factor positive), else `false`. -/
def fixedSubPre (ms : List ℕ) (k : ℕ) (lam : ℤ) (t : ℕ) (us : List ℕ) (s : ℤ) (c : Cert) :
    Bool :=
  if h : ∀ m ∈ ms, 0 < m then
    preCheck (@Indexed.size (Grp ms) _ (Grp.indexed ms h))
      (@Indexed.addIdx (Grp ms) _ (Grp.indexed ms h)) k lam t us s c
  else false

/-- A row `Grp ms`, `k`, `λ`: C9's hypotheses for the multipliers `us` (`C9List`), `t ∈ us`,
C1 (`s² = k + λ (v − 1)`) and the checks. For `decide +kernel`. -/
def FixedSubRow (ms : List ℕ) (k : ℕ) (lam : ℤ) (t : ℕ) (us : List ℕ) (s : ℤ) (c : Cert) :
    Prop :=
  C9List ms k lam us ∧ t ∈ us ∧ s * s = k + lam * ((ms.prod : ℤ) - 1) ∧
    fixedSubPre ms k lam t us s c = true

instance (ms : List ℕ) (k : ℕ) (lam : ℤ) (t : ℕ) (us : List ℕ) (s : ℤ) (c : Cert) :
    Decidable (FixedSubRow ms k lam t us s c) := by
  unfold FixedSubRow; infer_instance

/-- A row meeting `FixedSubRow` whose search chunks all hold has no SDS: C9 gives a translate
fixed by every `u ∈ us`, its sign sum is `±s` (C1), and the negation turns `−s` into `s`. -/
theorem not_hasSDS_of_fixedSubRow {ms : List ℕ} {k : ℕ} {lam : ℤ} {t : ℕ} {us : List ℕ} {s : ℤ}
    {c : Cert} {N : ℕ} (h : FixedSubRow ms k lam t us s c) (hch : chunkOk c 0 N = true)
    (hN : 2 ^ c.j ≤ N) (inst : Fintype (Grp ms)) : ¬ @HasSDS (Grp ms) _ inst k lam := by
  rintro ⟨D, hD⟩
  obtain ⟨hc9, htu, hs, hpre⟩ := h
  unfold fixedSubPre at hpre
  split_ifs at hpre with hms
  obtain ⟨a, ha⟩ := exists_translate_fixed_list hc9 hD
  have hD' := hD.translate a
  have hfix : ∀ u ∈ us, ∀ x, D (u • x + a) = D (x + a) := ha
  have hsum := hD'.sum_sq
  rw [Grp.card_eq] at hsum
  have hss : (∑ x, (D (x + a) : ℤ)) * (∑ x, (D (x + a) : ℤ)) = s * s := by
    rw [← sq, hsum, hs]
  rcases mul_self_eq_mul_self_iff.1 hss with h1 | h1
  · exact @false_of_preCheck _ _ (Grp.indexed ms hms) _ _ _ _ _ _ _ hpre _ hch hN _ hD'
      (hfix t htu) hfix h1
  · refine @false_of_preCheck _ _ (Grp.indexed ms hms) _ _ _ _ _ _ _ hpre _ hch hN _ hD'.neg
      (fun x => congrArg Neg.neg (hfix t htu x)) (fun u hu x => congrArg Neg.neg (hfix u hu x))
      ?_
    simp only [SignType.coe_neg, Finset.sum_neg_distrib, h1, neg_neg]

end FixedSub

end SignedDifferenceSets

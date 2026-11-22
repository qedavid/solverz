module

public import SignedDifferenceSets.ChannelMultiplier
public import SignedDifferenceSets.CosetOwnership
public import SignedDifferenceSets.VectorSearch
public import SignedDifferenceSets.OrbitSearch
public import SignedDifferenceSets.Iso

/-!
# Rule T: no channel semi-invariant under Tan's multiplier (G1e Angle 1, review R82)

`G = (ZMod p × ZMod p) × ZMod r`, `p ≠ r` primes, `k − λ = p² n'`, `r ∤ n'`. Direction `0` has
line sums `ℓ_w(a)` (`lines D 0`), `|ℓ| ≤ p`, autocorrelation `p² n' [·= 0] + λ p`. Tan 2018
Thm 3.4 (`IsSDS.exists_channel_shift`, C77) read through the CRT (`lines_shift`): for a unit `t`,
`t ≡ 1 (mod p)`, meeting Tan's hypothesis, `ℓ_(t w) − ℓ_(t w)(0) = ℓ_(w − g) − ℓ_(w − g)(0)`.
The centre: `t ≢ 1 (mod r)` makes `w ↦ t (w + g)` affine with a fixed point, so a translate is
invariant under `w ↦ t w` (`false_of_shift`). The divided deviations `y = (ℓ − ℓ(0))/q`
(`q ∣ ℓ − ℓ(0)`: `q = p` by Ma's step when `p` is self-conjugate, else `q = 1`) are then constant
on the orbits of `t`, lie in `[−B, B]` with spread `≤ B` (`q B = 2p`), have total weight
`Σ_w (p Σ y² − (Σ y)²) = (p − 1) M` (`q² M = p² n'`) and gaps `M [g = 0, t ≠ 0]`.
`ruleTSearch` runs through every assignment of the alphabet to the orbits with that weight
(`go`, pruned by the weight) and checks that each misses a gap (`leafKill`); `false_of_search`.
Rows: `not_hasSDS_sc`, `not_hasSDS_nsc`; the trial-division checks `LabOK`, `TanOK`.
-/

@[expose] public section

open Finset

namespace SignedDifferenceSets

namespace RuleT

open Tomography CosetOwnership

/-! ### The list checks -/

/-- All integer lists of length `m` with entries in `[−B, B]`. -/
def boxN (B : ℕ) : ℕ → List (List ℤ)
  | 0 => [[]]
  | m + 1 => (boxN B m).flatMap fun v =>
      (List.range (2 * B + 1)).map fun (i : ℕ) => ((i : ℤ) - B) :: v

theorem mem_boxN (B : ℕ) : ∀ (m : ℕ) (v : List ℤ), v.length = m →
    (∀ x ∈ v, -(B : ℤ) ≤ x ∧ x ≤ B) → v ∈ boxN B m
  | 0, v, hl, _ => by rw [List.length_eq_zero_iff.1 hl]; simp [boxN]
  | m + 1, [], hl, _ => by simp at hl
  | m + 1, x :: v, hl, hb => by
    have hx := hb x (by simp)
    refine List.mem_flatMap.2 ⟨v, mem_boxN B m v (by simpa using hl)
      (fun y hy => hb y (by simp [hy])), List.mem_map.2 ⟨(x + B).toNat,
        List.mem_range.2 (show (x + B).toNat < 2 * B + 1 by omega), ?_⟩⟩
    congr 1
    omega

/-- Every two entries of `v` differ by at most `B`. -/
def spreadOK (B : ℕ) (v : List ℤ) : Bool := v.all fun x => v.all fun z => decide (x - z ≤ B)

/-- The alphabet: `0 :: v`, `v ∈ [−B, B]^(p − 1)`, spread `≤ B`. -/
def alpha (p B : ℕ) : List (List ℤ) := ((boxN B (p - 1)).map (List.cons 0)).filter (spreadOK B)

/-- The weight `p Σ v² − (Σ v)²` (the trace form of a channel entry). -/
def wt (p : ℕ) (v : List ℤ) : ℤ := p * sqSum v - v.sum * v.sum

/-- An orbit of size `s` holding `c`. -/
def term (p s : ℕ) (c : List ℤ) : ℤ := s * wt p c

/-- The cross-correlation of two lists read on `ZMod p`. -/
def lcorr2 (p : ℕ) (v w : List ℤ) (t : ℕ) : ℤ :=
  sumTo (fun j => v.getD j 0 * w.getD ((j + t) % p) 0) p

/-- The gap of the assignment `Y` on `ZMod r` at the shift `(g, t)`. -/
def gapL (p r : ℕ) (Y : ℕ → List ℤ) (g t : ℕ) : ℤ :=
  sumTo (fun x => lcorr2 p (Y x) (Y ((x + g) % r)) t - lcorr2 p (Y x) (Y ((x + g) % r)) 0) r

/-- The number of `x < r` with labels `j` at `x` and `j'` at `x + g`. -/
def cntL (r : ℕ) (lab : List ℕ) (g j j' : ℕ) : ℕ :=
  OrbitSearch.countTo (fun x => lab.getD x 0 == j && lab.getD ((x + g) % r) 0 == j') r

/-- `gapL` by label pairs: `Σ_(j, j') cntL · (corr t − corr 0)` of the orbit values. -/
def gapW (p r : ℕ) (lab : List ℕ) (cs : List (List ℤ)) (g t : ℕ) : ℤ :=
  sumTo (fun j => sumTo (fun j' => (cntL r lab g j j' : ℤ) *
    (lcorr2 p (cs.getD j []) (cs.getD j' []) t - lcorr2 p (cs.getD j []) (cs.getD j' []) 0))
    cs.length) cs.length

/-- A natural-number sum `Σ_(i < n) f i`. -/
def sumN (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumN f n + f n

/-- A vector shifted by `B` into `ℕ` (the kernel computes with `ℕ` literals). -/
def shv (B : ℕ) (v : List ℤ) : List ℕ := v.map fun (x : ℤ) => (x + B).toNat

/-- The cross-correlation of two `ℕ` lists read on `ZMod p`. -/
def lcorrN (p : ℕ) (v w : List ℕ) (t : ℕ) : ℕ :=
  sumN (fun j => v.getD j 0 * w.getD ((j + t) % p) 0) p

/-- Entry `[g][j][j']` of a table of label-pair counts. -/
def tabGet (tab : List (List (List ℕ))) (g j j' : ℕ) : ℕ := ((tab.getD g []).getD j []).getD j' 0

/-- The table holds `cntL` for `g < r`, `j, j' < J` (checked once per row). -/
def CntOK (r : ℕ) (lab : List ℕ) (tab : List (List (List ℕ))) (J : ℕ) : Prop :=
  ∀ g ∈ List.range r, ∀ j ∈ List.range J, ∀ j' ∈ List.range J, tabGet tab g j j' = cntL r lab g j j'

instance (r : ℕ) (lab : List ℕ) (tab : List (List (List ℕ))) (J : ℕ) :
    Decidable (CntOK r lab tab J) := by
  unfold CntOK; infer_instance

/-- `gapW` in `ℕ` on the shifted values (counts from `tab`), before subtracting the shift `0`. -/
def gapN (p : ℕ) (tab : List (List (List ℕ))) (cs : List (List ℕ)) (g t : ℕ) : ℕ :=
  sumN (fun j => sumN (fun j' => tabGet tab g j j' * lcorrN p (cs.getD j []) (cs.getD j' []) t)
    cs.length) cs.length

/-- The leaf check: the values `cs` on the orbits (labels `lab`) miss a gap
(`gapW = gapN t − gapN 0` on the values shifted by `B`). -/
def leafKill (p r M B : ℕ) (tab : List (List (List ℕ))) (cs : List (List ℤ)) : Bool :=
  let csN := cs.map (shv B)
  !allTo (fun g => allTo (fun t => gapN p tab csN g t + (if g = 0 ∧ t ≠ 0 then M else 0) ==
    gapN p tab csN g 0) p) r

/-- The gcd of a list. -/
def gcdL (l : List ℕ) : ℕ := l.foldr Nat.gcd 0

/-- The alphabet `A` grouped by weight. -/
def buckets (p : ℕ) (A : List (List ℤ)) : List (ℤ × List (List ℤ)) :=
  ((A.map (wt p)).dedup).map fun w => (w, A.filter fun v => wt p v == w)

/-- The search: values from the buckets `Bk` on orbits of sizes `sizes` with total weight `rem`
(pruned by the weight and by `gcd(sizes) ∣ rem`), each completed assignment passing `leaf`. -/
def go (p : ℕ) (Bk : List (ℤ × List (List ℤ))) (leaf : List (List ℤ) → Bool) :
    List ℕ → ℤ → List (List ℤ) → Bool
  | [], rem, acc => rem != 0 || leaf acc.reverse
  | s :: ss, rem, acc => rem % (gcdL (s :: ss) : ℤ) != 0 || Bk.all fun b =>
      decide (rem < s * b.1) || b.2.all fun v => go p Bk leaf ss (rem - s * b.1) (v :: acc)

/-- The orbit labels: `lab` has length `r`, and each `x < r` is `t^i · reps[lab x]` mod `r`. -/
def LabOK (r t : ℕ) (reps lab : List ℕ) : Prop :=
  lab.length = r ∧ ∀ x ∈ List.range r, lab.getD x 0 < reps.length ∧
    ∃ i ∈ List.range r, (t ^ i * reps.getD (lab.getD x 0) 0) % r = x

instance (r t : ℕ) (reps lab : List ℕ) : Decidable (LabOK r t reps lab) := by
  unfold LabOK; infer_instance

/-- A hash of an assignment, to split the leaves between kernel checks. -/
def codeL (cs : List (List ℤ)) : ℕ :=
  cs.foldl (fun h v => v.foldl (fun h x => h * 31 + (x + 64).toNat) h) 0

/-- Part `i` of `k` of the row search: no assignment of the alphabet to the orbits passes. -/
def ruleTSearch (p r M B : ℕ) (reps lab : List ℕ) (tab : List (List (List ℕ))) (k i : ℕ) :
    Bool :=
  go p (buckets p (alpha p B)) (fun cs => codeL cs % k != i || leafKill p r M B tab cs)
    ((List.range reps.length).map fun j => OrbitSearch.countTo (fun x => lab.getD x 0 == j) r)
    ((p - 1) * M : ℕ) []

/-- The search, split into `k` kernel checks by `codeL` of the leaf modulo `k`. -/
def SearchOK (p r M B : ℕ) (reps lab : List ℕ) : Prop :=
  ∃ tab k, CntOK r lab tab reps.length ∧ 0 < k ∧
    ∀ i < k, ruleTSearch p r M B reps lab tab k i = true

/-! ### Soundness of the search -/

theorem sum_zipWith_nonneg {p : ℕ} : ∀ (ss : List ℕ) (cs : List (List ℤ)),
    (∀ c ∈ cs, 0 ≤ wt p c) → 0 ≤ (List.zipWith (term p) ss cs).sum
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | s :: ss, c :: cs, h => by
    simp only [List.zipWith_cons_cons, List.sum_cons, term]
    have h1 := h c (by simp)
    have h2 := sum_zipWith_nonneg ss cs fun x hx => h x (by simp [hx])
    have h3 : (0 : ℤ) ≤ s := by positivity
    nlinarith

theorem gcdL_dvd : ∀ (l : List ℕ), ∀ s ∈ l, gcdL l ∣ s
  | [], _, h => by simp at h
  | a :: l, s, h => by
    simp only [gcdL, List.foldr_cons] at h ⊢
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.gcd_dvd_left _ _
    · exact (Nat.gcd_dvd_right _ _).trans (gcdL_dvd l s h)

theorem dvd_sum_zipWith {p d : ℕ} : ∀ (ss : List ℕ) (cs : List (List ℤ)),
    (∀ s ∈ ss, d ∣ s) → (d : ℤ) ∣ (List.zipWith (term p) ss cs).sum
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | s :: ss, c :: cs, h => by
    simp only [List.zipWith_cons_cons, List.sum_cons, term]
    exact dvd_add (dvd_mul_of_dvd_left (by exact_mod_cast h s (by simp)) _)
      (dvd_sum_zipWith ss cs fun x hx => h x (by simp [hx]))

theorem mem_buckets {p : ℕ} {A : List (List ℤ)} {c : List ℤ} (hc : c ∈ A) :
    ∃ b ∈ buckets p A, b.1 = wt p c ∧ c ∈ b.2 :=
  ⟨(wt p c, A.filter fun v => wt p v == wt p c),
    List.mem_map.2 ⟨wt p c, List.mem_dedup.2 (List.mem_map.2 ⟨c, hc, rfl⟩), rfl⟩, rfl,
    List.mem_filter.2 ⟨hc, by simp⟩⟩

theorem go_sound {p : ℕ} {Bk : List (ℤ × List (List ℤ))} {leaf : List (List ℤ) → Bool} :
    ∀ (sizes : List ℕ) (rem : ℤ) (acc cs : List (List ℤ)),
    go p Bk leaf sizes rem acc = true → cs.length = sizes.length →
    (∀ c ∈ cs, ∃ b ∈ Bk, b.1 = wt p c ∧ c ∈ b.2) → (∀ c ∈ cs, 0 ≤ wt p c) →
    (List.zipWith (term p) sizes cs).sum = rem →
    leaf (acc.reverse ++ cs) = true
  | [], rem, acc, cs, h, hl, _, _, hs => by
    have hc : cs = [] := List.length_eq_zero_iff.1 (by simpa using hl)
    subst hc
    simp only [go, Bool.or_eq_true, bne_iff_ne] at h
    simp only [List.zipWith_nil_right, List.sum_nil] at hs
    rcases h with h | h
    · exact absurd hs.symm h
    · simpa using h
  | s :: ss, rem, acc, [], h, hl, _, _, _ => by simp at hl
  | s :: ss, rem, acc, c :: cs, h, hl, hA, hw, hs => by
    have hd : (gcdL (s :: ss) : ℤ) ∣ rem :=
      hs ▸ dvd_sum_zipWith (s :: ss) (c :: cs) (gcdL_dvd (s :: ss))
    simp only [go, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at h
    simp only [List.zipWith_cons_cons, List.sum_cons, term] at hs
    rcases h with h | h
    · exact absurd (Int.emod_eq_zero_of_dvd hd) h
    obtain ⟨b, hb, hb1, hcb⟩ := hA c (by simp)
    rcases h b hb with h1 | h1
    · exfalso
      rw [hb1] at h1
      have := sum_zipWith_nonneg ss cs fun x hx => hw x (by simp [hx])
      linarith
    · have h2 := h1 c hcb
      rw [hb1] at h2
      have := go_sound ss _ (c :: acc) cs h2 (by simpa using hl)
        (fun x hx => hA x (by simp [hx])) (fun x hx => hw x (by simp [hx])) (by linarith)
      simpa using this

theorem sum_zipWith_range' {p : ℕ} (sz : ℕ → ℕ) :
    ∀ (cs : List (List ℤ)) (s : ℕ),
    (List.zipWith (term p) ((List.range' s cs.length).map sz) cs).sum =
      ∑ i ∈ range cs.length, (sz (s + i) : ℤ) * wt p (cs.getD i [])
  | [], _ => by simp
  | c :: cs, s => by
    rw [List.length_cons, List.range'_succ, List.map_cons, List.zipWith_cons_cons, List.sum_cons,
      sum_zipWith_range' sz cs (s + 1), Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, add_zero, term]
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [show s + 1 + i = s + (i + 1) by ring]

theorem lcorr2_vecOf {p : ℕ} [hp : Fact p.Prime] (a b : ZMod p → ℤ) (t : ℕ) :
    lcorr2 p (vecOf p a) (vecOf p b) t = corr a b (t : ZMod p) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rw [lcorr2, sumTo_eq, corr, sum_zmod_eq_sum_range]
  refine sum_congr rfl fun j hj => ?_
  rw [vecOf_getD _ (mem_range.1 hj), vecOf_getD _ (Nat.mod_lt _ hp.out.pos), ZMod.natCast_mod]
  push_cast
  rfl

theorem sum_vecOf {p : ℕ} [hp : Fact p.Prime] (f : ZMod p → ℤ) :
    (vecOf p f).sum = ∑ a, f a := by
  rw [vecOf, List.sum_ofFn, sum_zmod_eq_sum_range, ← Fin.sum_univ_eq_sum_range]

theorem sqSum_vecOf {p : ℕ} [hp : Fact p.Prime] (f : ZMod p → ℤ) :
    sqSum (vecOf p f) = ∑ a, f a * f a := by
  rw [sqSum, vecOf, List.map_ofFn, List.sum_ofFn, sum_zmod_eq_sum_range,
    ← Fin.sum_univ_eq_sum_range (fun i => f i * f i)]
  rfl

/-- The weight of an entry is its total gap: `Σ_t (corr 0 − corr t)`. -/
theorem wt_vecOf {p : ℕ} [hp : Fact p.Prime] (f : ZMod p → ℤ) :
    wt p (vecOf p f) = ∑ t, (corr f f 0 - corr f f t) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rw [wt, sum_vecOf, sqSum_vecOf, sum_sub_distrib, sum_corr, sum_const, card_univ, ZMod.card,
    nsmul_eq_mul]
  simp [corr]

theorem wt_vecOf_nonneg {p : ℕ} [Fact p.Prime] (f : ZMod p → ℤ) : 0 ≤ wt p (vecOf p f) := by
  have h := sum_mul_sum_le (vecOf p f)
  rw [vecOf, List.length_ofFn] at h
  rw [wt, vecOf]
  linarith

theorem sum_zmod_range {r : ℕ} [NeZero r] {M : Type*} [AddCommMonoid M] (F : ZMod r → M) :
    ∑ t, F t = ∑ i ∈ range r, F (i : ZMod r) := by
  refine Finset.sum_bij' (fun t _ => t.val) (fun i _ => (i : ZMod r)) (fun t _ => ?_)
    (fun i _ => Finset.mem_univ _) (fun t _ => ZMod.natCast_zmod_val t)
    (fun i hi => ZMod.val_cast_of_lt (Finset.mem_range.1 hi)) (fun t _ => ?_)
  · exact Finset.mem_range.2 (ZMod.val_lt t)
  · rw [ZMod.natCast_zmod_val]

theorem sum_label_pairs (s : Finset ℕ) (J : ℕ) (a b : ℕ → ℕ) (ha : ∀ x ∈ s, a x < J)
    (hb : ∀ x ∈ s, b x < J) (F : ℕ → ℕ → ℤ) :
    ∑ j ∈ range J, ∑ j' ∈ range J,
      ((s.filter fun x => (a x == j && b x == j') = true).card : ℤ) * F j j' =
      ∑ x ∈ s, F (a x) (b x) := by
  rw [← sum_fiberwise_of_maps_to (g := a) (t := range J) fun x hx => mem_range.2 (ha x hx)]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_fiberwise_of_maps_to (s := s.filter fun x => a x = j) (g := b) (t := range J)
    fun x hx => mem_range.2 (hb x (mem_filter.1 hx).1)]
  refine sum_congr rfl fun j' _ => ?_
  rw [sum_congr rfl fun x hx => by rw [(mem_filter.1 (mem_filter.1 hx).1).2, (mem_filter.1 hx).2],
    sum_const, nsmul_eq_mul, filter_filter]
  congr 3

theorem gapW_eq {p r : ℕ} {lab : List ℕ} {cs : List (List ℤ)}
    (hl : ∀ x < r, lab.getD x 0 < cs.length) (hr : 0 < r) (g t : ℕ) :
    gapW p r lab cs g t = gapL p r (fun x => cs.getD (lab.getD x 0) []) g t := by
  unfold gapW gapL cntL
  simp only [sumTo_eq, OrbitSearch.countTo_eq]
  exact sum_label_pairs (range r) cs.length (fun x => lab.getD x 0)
    (fun x => lab.getD ((x + g) % r) 0) (fun x hx => hl x (mem_range.1 hx))
    (fun x _ => hl _ (Nat.mod_lt _ hr)) fun j j' =>
      lcorr2 p (cs.getD j []) (cs.getD j' []) t - lcorr2 p (cs.getD j []) (cs.getD j' []) 0

theorem sumN_cast (f : ℕ → ℕ) (n : ℕ) : (sumN f n : ℤ) = ∑ i ∈ range n, (f i : ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumN, Nat.cast_add, ih, Finset.sum_range_succ]

theorem shv_vecOf_getD {p B : ℕ} (a : ZMod p → ℤ) (ha : ∀ i, -(B : ℤ) ≤ a i) {j : ℕ}
    (hj : j < p) : (((shv B (vecOf p a)).getD j 0 : ℕ) : ℤ) = a j + B := by
  have e : shv B (vecOf p a) = List.ofFn fun i : Fin p => (a (i : ℕ) + B).toNat := by
    simp [shv, vecOf, List.map_ofFn, Function.comp_def]
  have h0 : 0 ≤ a (j : ZMod p) + B := by have := ha j; linarith
  rw [e]
  simp [List.getD_eq_getElem?_getD, hj, Int.toNat_of_nonneg h0]

theorem lcorrN_shv {p : ℕ} [hp : Fact p.Prime] {B : ℕ} (a b : ZMod p → ℤ)
    (ha : ∀ i, -(B : ℤ) ≤ a i) (hb : ∀ i, -(B : ℤ) ≤ b i) (t : ℕ) :
    (lcorrN p (shv B (vecOf p a)) (shv B (vecOf p b)) t : ℤ) =
      corr a b t + B * ∑ i, a i + B * ∑ i, b i + p * B * B := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rw [lcorrN, sumN_cast]
  have e : ∀ j ∈ range p, ((shv B (vecOf p a)).getD j 0 * (shv B (vecOf p b)).getD
      ((j + t) % p) 0 : ℕ) = ((a (j : ZMod p) + B) * (b ((j : ZMod p) + t) + B) : ℤ) := by
    intro j hj
    rw [Nat.cast_mul, shv_vecOf_getD a ha (mem_range.1 hj),
      shv_vecOf_getD b hb (Nat.mod_lt _ hp.out.pos), ZMod.natCast_mod]
    push_cast
    rfl
  rw [sum_congr rfl e, ← sum_zmod_eq_sum_range (fun x => (a x + B) * (b (x + t) + B)), corr]
  have h1 := sum_shift b (t : ZMod p)
  simp only [add_mul, mul_add, sum_add_distrib, ← sum_mul, ← mul_sum, h1, sum_const, card_univ,
    ZMod.card, nsmul_eq_mul]
  ring

theorem gapN_sub {p r B : ℕ} [Fact p.Prime] {lab : List ℕ} {tab : List (List (List ℕ))}
    {cs : List (List ℤ)}
    (hcs : ∀ j < cs.length, ∃ f : ZMod p → ℤ, (∀ i, -(B : ℤ) ≤ f i) ∧ cs.getD j [] = vecOf p f)
    (g t : ℕ) (htab : ∀ j < cs.length, ∀ j' < cs.length, tabGet tab g j j' = cntL r lab g j j') :
    (gapN p tab (cs.map (shv B)) g t : ℤ) - gapN p tab (cs.map (shv B)) g 0 =
      gapW p r lab cs g t := by
  have hm : ∀ j, (cs.map (shv B)).getD j [] = shv B (cs.getD j []) := fun j =>
    List.getD_map cs [] (shv B)
  unfold gapN gapW
  simp only [sumN_cast, sumTo_eq, List.length_map, ← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  refine sum_congr rfl fun j' hj' => ?_
  obtain ⟨f, hf, ef⟩ := hcs j (mem_range.1 hj)
  obtain ⟨f', hf', ef'⟩ := hcs j' (mem_range.1 hj')
  rw [hm, hm, ef, ef', htab j (mem_range.1 hj) j' (mem_range.1 hj'), Nat.cast_mul, Nat.cast_mul,
    lcorrN_shv f f' hf hf',
    lcorrN_shv f f' hf hf', lcorr2_vecOf, lcorr2_vecOf]
  push_cast
  ring

/-- **The search is sound.** No `y : ZMod r → ZMod p → ℤ` with `y w 0 = 0`, entries in
`[−B, B]`, spread `≤ B`, invariant under `w ↦ t w`, with gaps `M [g = 0, t ≠ 0]`, when the
search on the orbit labels holds. -/
theorem false_of_search {p r : ℕ} [hp : Fact p.Prime] [NeZero r] {M B t : ℕ}
    {reps lab : List ℕ} (y : ZMod r → ZMod p → ℤ) (hy0 : ∀ w, y w 0 = 0)
    (hyb : ∀ w a, |y w a| ≤ B) (hys : ∀ w a b, y w a - y w b ≤ B)
    (hinv : ∀ w, y ((t : ZMod r) * w) = y w)
    (hgap : ∀ g s, ∑ w, (corr (y w) (y (w + g)) s - corr (y w) (y (w + g)) 0) =
      if g = 0 ∧ s ≠ 0 then -(M : ℤ) else 0)
    (hlab : LabOK r t reps lab) (hs : SearchOK p r M B reps lab) : False := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨hlen, hlab⟩ := hlab
  set J := reps.length
  set cs : List (List ℤ) := reps.map fun (x : ℕ) => vecOf p (y (x : ZMod r)) with hcs
  have hcsJ : cs.length = J := by simp [hcs, J]
  have hcsget : ∀ j < J, cs.getD j [] = vecOf p (y ((reps.getD j 0 : ℕ) : ZMod r)) := by
    intro j hj
    have hj' : j < reps.length := hj
    simp [hcs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
  have hpow : ∀ (i : ℕ) (w : ZMod r), y ((t : ZMod r) ^ i * w) = y w := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => intro w; rw [pow_succ, mul_assoc, ih, hinv]
  -- every `x < r` carries the value of its orbit
  have hY : ∀ x < r, cs.getD (lab.getD x 0) [] = vecOf p (y (x : ZMod r)) := by
    intro x hx
    obtain ⟨hl, i, -, hi⟩ := hlab x (List.mem_range.2 hx)
    have hx' : ((x : ℕ) : ZMod r) =
        (t : ZMod r) ^ i * ((reps.getD (lab.getD x 0) 0 : ℕ) : ZMod r) := by
      have := congrArg (Nat.cast : ℕ → ZMod r) hi
      rw [ZMod.natCast_mod] at this
      push_cast at this
      exact this.symm
    rw [hcsget _ hl, hx', hpow]
  -- the alphabet holds every entry
  have hmem : ∀ c ∈ cs, c ∈ alpha p B := by
    intro c hc
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hc
    set f := y (x : ZMod r)
    have hent : ∀ z ∈ vecOf p f, ∃ a, f a = z := fun z hz => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hz
      exact ⟨_, rfl⟩
    have hlenv : (vecOf p f).length = p := by rw [vecOf, List.length_ofFn]
    obtain ⟨l, hl⟩ : ∃ l, vecOf p f = 0 :: l := by
      cases h : vecOf p f with
      | nil => rw [h] at hlenv; exact absurd hlenv.symm hp.out.ne_zero
      | cons a l =>
        refine ⟨l, ?_⟩
        have h0 := vecOf_getD f (i := 0) hp.out.pos
        rw [h] at h0
        simp only [List.getD_cons_zero, Nat.cast_zero] at h0
        rw [h0]
        exact congrArg (· :: l) (hy0 _)
    rw [alpha, List.mem_filter, hl]
    refine ⟨List.mem_map.2 ⟨l, mem_boxN B (p - 1) l ?_ fun z hz => ?_, rfl⟩, ?_⟩
    · rw [hl] at hlenv; simp at hlenv; omega
    · obtain ⟨a, rfl⟩ := hent z (by rw [hl]; exact List.mem_cons_of_mem _ hz)
      exact abs_le.1 (hyb _ _)
    · rw [← hl]
      simp only [spreadOK, List.all_eq_true, decide_eq_true_eq]
      intro a ha b hb
      obtain ⟨i, rfl⟩ := hent a ha
      obtain ⟨j, rfl⟩ := hent b hb
      exact hys _ _ _
  have hwt : ∀ c ∈ cs, 0 ≤ wt p c := by
    intro c hc
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hc
    exact wt_vecOf_nonneg _
  -- the total weight
  have htot : ∑ w, wt p (vecOf p (y w)) = ((p - 1) * M : ℕ) := by
    simp only [wt_vecOf]
    rw [sum_comm]
    have e : ∀ s : ZMod p, ∑ w, (corr (y w) (y w) 0 - corr (y w) (y w) s) =
        if s = 0 then 0 else (M : ℤ) := by
      intro s
      have h := hgap 0 s
      simp only [add_zero, true_and] at h
      rw [show ∑ w, (corr (y w) (y w) 0 - corr (y w) (y w) s) =
        -∑ w, (corr (y w) (y w) s - corr (y w) (y w) 0) by
          rw [← sum_neg_distrib]; congr 1; ext; ring, h]
      split_ifs <;> simp_all
    rw [sum_congr rfl fun s _ => e s, sum_ite, sum_const_zero, zero_add, sum_const,
      filter_ne' univ (0 : ZMod p), card_erase_of_mem (mem_univ _), card_univ, ZMod.card,
      nsmul_eq_mul]
    push_cast [Nat.cast_sub hp.out.one_le]
    ring
  have hsum : (List.zipWith (term p)
      ((List.range J).map fun j => OrbitSearch.countTo (fun x => lab.getD x 0 == j) r) cs).sum =
      ((p - 1) * M : ℕ) := by
    rw [← htot, List.range_eq_range', ← hcsJ, sum_zipWith_range', hcsJ, sum_zmod_range]
    simp only [zero_add, OrbitSearch.countTo_eq]
    rw [← sum_congr rfl fun x hx => congrArg (wt p) (hY x (mem_range.1 hx))]
    rw [← sum_fiberwise_of_maps_to (s := range r) (t := range J) (g := fun x => lab.getD x 0)
      (fun x hx => mem_range.2 (hlab x (List.mem_range.2 (mem_range.1 hx))).1)]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2], sum_const, nsmul_eq_mul]
    congr 2
  obtain ⟨tab, k, htab, hk, hs⟩ := hs
  have hleaf0 := go_sound _ _ [] cs (hs (codeL cs % k) (Nat.mod_lt _ hk)) (by simp [hcsJ, J])
    (fun c hc => mem_buckets (hmem c hc)) hwt hsum
  have hleaf : leafKill p r M B tab cs = true := by simpa using hleaf0
  simp only [leafKill, Bool.not_eq_true',
    Bool.eq_false_iff] at hleaf
  apply hleaf
  rw [allTo_iff]
  intro g hg
  rw [allTo_iff]
  intro s hs'
  have hcsf : ∀ j < cs.length, ∃ f : ZMod p → ℤ, (∀ i, -(B : ℤ) ≤ f i) ∧
      cs.getD j [] = vecOf p f := fun j hj =>
    ⟨_, fun i => (abs_le.1 (hyb _ i)).1, hcsget j (hcsJ ▸ hj)⟩
  have hgw := gapN_sub (r := r) (lab := lab) (tab := tab) hcsf g s fun j hj j' hj' =>
    htab g (List.mem_range.2 hg) j (List.mem_range.2 (show j < J from hcsJ ▸ hj)) j'
      (List.mem_range.2 (show j' < J from hcsJ ▸ hj'))
  rw [beq_iff_eq]
  suffices hW : gapW p r lab cs g s = if g = 0 ∧ s ≠ 0 then -(M : ℤ) else 0 by
    rw [hW] at hgw
    have h3 : ((gapN p tab (cs.map (shv B)) g s + (if g = 0 ∧ s ≠ 0 then M else 0) : ℕ) : ℤ) =
        gapN p tab (cs.map (shv B)) g 0 := by
      push_cast
      split_ifs at hgw ⊢ <;> linarith
    exact_mod_cast h3
  have hr0 : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  rw [gapW_eq (fun x hx => hcsJ ▸ (hlab x (List.mem_range.2 hx)).1) hr0, gapL,
    sumTo_eq]
  have e1 : ∀ x ∈ range r, lcorr2 p (cs.getD (lab.getD x 0) [])
      (cs.getD (lab.getD ((x + g) % r) 0) []) s - lcorr2 p (cs.getD (lab.getD x 0) [])
      (cs.getD (lab.getD ((x + g) % r) 0) []) 0 =
      corr (y (x : ZMod r)) (y ((x : ZMod r) + g)) s -
        corr (y (x : ZMod r)) (y ((x : ZMod r) + g)) 0 := by
    intro x hx
    rw [hY x (mem_range.1 hx), hY _ (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne r))),
      lcorr2_vecOf, lcorr2_vecOf, ZMod.natCast_mod, Nat.cast_add, Nat.cast_zero]
  rw [sum_congr rfl e1, ← sum_zmod_range (fun w => corr (y w) (y (w + g)) s -
    corr (y w) (y (w + g)) 0), hgap]
  have hg0 : ((g : ZMod r) = 0) ↔ g = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    constructor
    · intro h; exact Nat.eq_zero_of_dvd_of_lt h hg
    · rintro rfl; exact dvd_zero _
  have hs0 : ((s : ZMod p) = 0) ↔ s = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    constructor
    · intro h; exact Nat.eq_zero_of_dvd_of_lt h hs'
    · rintro rfl; exact dvd_zero _
  have hs1 : ((s : ZMod p) ≠ 0) ↔ s ≠ 0 := not_congr hs0
  by_cases h1 : g = 0
  · subst h1
    simp only [Nat.cast_zero, true_and]
    rw [if_congr hs1 rfl rfl]
  · have h2 : (g : ZMod r) ≠ 0 := fun h => h1 (hg0.1 h)
    simp [h1, h2]

/-! ### From line sums to the search -/

section Lines

variable {p r : ℕ} [hp : Fact p.Prime] [NeZero r]

theorem corr_affine_q (q c c' : ℤ) (y y' : ZMod p → ℤ) (t : ZMod p) :
    corr (fun j => c + q * y j) (fun j => c' + q * y' j) t =
      p * c * c' + q * c * ∑ j, y' j + q * c' * ∑ j, y j + q ^ 2 * corr y y' t := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have h1 := sum_shift y' t
  simp only [corr]
  have e : ∀ j, (c + q * y j) * (c' + q * y' (j + t)) =
      c * c' + c * q * y' (j + t) + c' * q * y j + q ^ 2 * (y j * y' (j + t)) := fun j => by ring
  simp only [e, sum_add_distrib, ← mul_sum, h1, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  ring

/-- The search on line sums `ℓ` invariant (up to constants per coset) under `w ↦ t w`: the
divided deviations `(ℓ − ℓ(0))/q` meet `false_of_search`'s hypotheses. -/
theorem false_of_lines {q M B t : ℕ} {N μ : ℤ} {reps lab : List ℕ}
    (ℓ : ZMod r → ZMod p → ℤ) (hq0 : 0 < q) (hqB : q * B = 2 * p) (hM : (q : ℤ) ^ 2 * M = N)
    (hb : ∀ w a, |ℓ w a| ≤ p) (hc : ∀ w a, (q : ℤ) ∣ ℓ w a - ℓ w 0)
    (hA : ∀ g s, ∑ w, corr (ℓ w) (ℓ (w + g)) s = (if g = 0 ∧ s = 0 then N else 0) + μ)
    (hinv : ∀ w a, ℓ ((t : ZMod r) * w) a - ℓ ((t : ZMod r) * w) 0 = ℓ w a - ℓ w 0)
    (hlab : LabOK r t reps lab) (hs : SearchOK p r M B reps lab) : False := by
  set y : ZMod r → ZMod p → ℤ := fun w a => (ℓ w a - ℓ w 0) / q with hy
  have hqy : ∀ w a, (q : ℤ) * y w a = ℓ w a - ℓ w 0 := fun w a => by
    simp only [hy]; rw [Int.mul_ediv_cancel' (hc w a)]
  have hℓ : ∀ w, ℓ w = fun a => ℓ w 0 + q * y w a := fun w => funext fun a => by
    rw [hqy]; ring
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq0
  have hB : (q : ℤ) * B = 2 * p := by exact_mod_cast hqB
  refine false_of_search (M := M) (B := B) (t := t) y (fun w => by simp [hy]) (fun w a => ?_)
    (fun w a b => ?_) (fun w => ?_) (fun g s => ?_) hlab hs
  · have h1 := abs_le.1 (hb w a)
    have h2 := abs_le.1 (hb w 0)
    have e := hqy w a
    rw [abs_le]
    constructor <;> nlinarith
  · have h1 := abs_le.1 (hb w a)
    have h2 := abs_le.1 (hb w b)
    have e1 := hqy w a
    have e2 := hqy w b
    nlinarith
  · funext a
    simp only [hy]
    rw [hinv]
  · have e : ∀ w, corr (ℓ w) (ℓ (w + g)) s - corr (ℓ w) (ℓ (w + g)) 0 =
        (q : ℤ) ^ 2 * (corr (y w) (y (w + g)) s - corr (y w) (y (w + g)) 0) := by
      intro w
      rw [hℓ w, hℓ (w + g), corr_affine_q, corr_affine_q]
      ring
    have h2 : (q : ℤ) ^ 2 * ∑ w, (corr (y w) (y (w + g)) s - corr (y w) (y (w + g)) 0) =
        (q : ℤ) ^ 2 * (if g = 0 ∧ s ≠ 0 then -(M : ℤ) else 0) := by
      rw [mul_sum, ← sum_congr rfl fun w _ => e w, sum_sub_distrib, hA, hA]
      by_cases hg : g = 0 <;> by_cases hs0 : s = 0 <;> simp [hg, hs0, ← hM]
    exact mul_left_cancel₀ (by positivity) h2

/-- The centre: `w ↦ t (w + g')` has a fixed point (`t ≢ 1`, `r` prime), so a translate of `ℓ`
is invariant under `w ↦ t w`. -/
theorem false_of_shift (hr : r.Prime) {q M B t : ℕ} {N μ : ℤ} {reps lab : List ℕ}
    (ℓ : ZMod r → ZMod p → ℤ) (hq0 : 0 < q) (hqB : q * B = 2 * p) (hM : (q : ℤ) ^ 2 * M = N)
    (hb : ∀ w a, |ℓ w a| ≤ p) (hc : ∀ w a, (q : ℤ) ∣ ℓ w a - ℓ w 0)
    (hA : ∀ g s, ∑ w, corr (ℓ w) (ℓ (w + g)) s = (if g = 0 ∧ s = 0 then N else 0) + μ)
    (ht1 : (t : ZMod r) ≠ 1) (g' : ZMod r)
    (hsh : ∀ w a, ℓ ((t : ZMod r) * w) a - ℓ ((t : ZMod r) * w) 0 =
      ℓ (w - g') a - ℓ (w - g') 0)
    (hlab : LabOK r t reps lab) (hs : SearchOK p r M B reps lab) : False := by
  have : Fact r.Prime := ⟨hr⟩
  set u : ZMod r := (t : ZMod r) with hu
  have hu1 : u - 1 ≠ 0 := sub_ne_zero.2 ht1
  set c : ZMod r := -(u * g') * (u - 1)⁻¹ with hcdef
  have hc' : (u - 1) * c = -(u * g') := by
    rw [hcdef, show (u - 1) * (-(u * g') * (u - 1)⁻¹) = -(u * g') * ((u - 1) * (u - 1)⁻¹) by
      ring, mul_inv_cancel₀ hu1, mul_one]
  refine false_of_lines (μ := μ) (fun w => ℓ (w + c)) hq0 hqB hM (fun w a => hb _ a)
    (fun w a => hc _ a)
    (fun g s => ?_) (fun w a => ?_) hlab hs
  · rw [← hA g s]
    exact Fintype.sum_equiv (Equiv.addRight c) _ _ fun w => by
      simp only [Equiv.coe_addRight, add_right_comm]
  · have h := hsh (w + c + g') a
    have e1 : u * (w + c + g') = u * w + c := by linear_combination hc'
    have e2 : w + c + g' - g' = w + c := by ring
    rw [e1, e2] at h
    exact h

end Lines

/-! ### Tan's multiplier on direction `0`, through the CRT -/

section Bridge

variable {p r : ℕ} [hp : Fact p.Prime] [NeZero r]

/-- Direction `0` read on `ZMod (p r)` through the CRT. -/
def psi (h : Nat.Coprime p r) : (ZMod p × ZMod p) × ZMod r →+ ZMod (p * r) :=
  (ZMod.chineseRemainder h).symm.toRingHom.toAddMonoidHom.comp (dir p (ZMod r) 0)

theorem contract_psi [NeZero (p * r)] (h : Nat.Coprime p r)
    (D : (ZMod p × ZMod p) × ZMod r → SignType) (x : ZMod (p * r)) :
    contract (psi h) D x =
      lines D 0 (ZMod.chineseRemainder h x).2 (ZMod.chineseRemainder h x).1 := by
  unfold lines contract
  congr 1
  ext y
  simp only [mem_filter, mem_univ, true_and, Prod.mk.eta]
  exact (ZMod.chineseRemainder h).symm_apply_eq

/-- **Tan's multiplier on the line sums.** For `t ≡ 1 (mod p)` meeting Tan's hypothesis, the
line sums of direction `0` satisfy `ℓ_(t w) − ℓ_(t w)(0) = ℓ_(w − g') − ℓ_(w − g')(0)`. -/
theorem lines_shift {k : ℕ} {lam : ℤ} {D : (ZMod p × ZMod p) × ZMod r → SignType}
    (hD : IsSDS k lam D) (hr : r.Prime) (hpr : p ≠ r) (hn : 0 < (k : ℤ) - lam)
    (hnr : ¬ (r : ℤ) ∣ (k : ℤ) - lam) (t : ℕ) (ht : Nat.Coprime t (p * r))
    (hT : (r : ZMod (p * r)) * t = r)
    (hq : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ (k : ℤ) - lam →
      ∃ a e : ℕ, q ^ a ∣ p * r ∧ t % (p * r) ≡ q ^ e [MOD (p * r) / q ^ a]) :
    ∃ g' : ZMod r, ∀ w a, lines D 0 ((t : ZMod r) * w) a - lines D 0 ((t : ZMod r) * w) 0 =
      lines D 0 (w - g') a - lines D 0 (w - g') 0 := by
  have hcop : Nat.Coprime p r := (Nat.coprime_primes hp.out hr).2 hpr
  have : NeZero (p * r) := ⟨Nat.mul_ne_zero hp.out.ne_zero hr.ne_zero⟩
  set e := ZMod.chineseRemainder hcop with hedef
  set T := ZMod.unitOfCoprime t ht
  have hTv : (T : ZMod (p * r)) = t := ZMod.coe_unitOfCoprime t ht
  have hsurj : Function.Surjective (psi hcop) := fun x => by
    obtain ⟨y, hy⟩ := dir_surjective (p := p) (W := ZMod r) 0 (e x)
    refine ⟨y, ?_⟩
    simp only [psi, AddMonoidHom.coe_comp, Function.comp_apply, hy]
    exact e.symm_apply_apply x
  have hcard : Fintype.card ((ZMod p × ZMod p) × ZMod r) = p * (p * r) := by
    simp only [Fintype.card_prod, ZMod.card]; ring
  obtain ⟨g, hg, C, hC, hsh⟩ := hD.exists_channel_shift (p := p) (r := r) (c := p)
    (m := p * r) rfl hr hpr (psi hcop) hsurj hcard hn hnr T (by rw [hTv]; exact hT)
    fun q hq' hqn => by
      obtain ⟨a, e', h1, h2⟩ := hq q hq' hqn
      exact ⟨a, e', h1, by rw [hTv, ZMod.val_natCast]; exact h2⟩
  have hdiff := ChannelMultiplier.sub_eq_of_shift (w := r) (by rw [hTv]; exact hT) hC hsh
  have hnat : ∀ n : ℕ, e (n : ZMod (p * r)) = ((n : ZMod p), (n : ZMod r)) := fun n => by
    rw [map_natCast]; rfl
  have her : e (r : ZMod (p * r)) = ((r : ZMod p), 0) := by rw [hnat, ZMod.natCast_self]
  have hr0 : (r : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact hpr ((Nat.prime_dvd_prime_iff_eq hp.out hr).1 h)
  have ht1 : (t : ZMod p) = 1 := by
    have := congrArg (fun z => (e z).1) hT
    simp only [map_mul, Prod.fst_mul, her, hnat] at this
    exact mul_left_cancel₀ hr0 (this.trans (mul_one _).symm)
  have hg1 : (e g).1 = 0 := by
    have := congrArg (fun z => (e z).1) hg
    simp only [map_mul, Prod.fst_mul, her, map_zero, Prod.fst_zero] at this
    exact (mul_eq_zero.1 this).resolve_left hr0
  refine ⟨(e g).2, fun w a => ?_⟩
  set i : ℕ := (a * (r : ZMod p)⁻¹).val
  have hi : (i : ZMod p) * r = a := by
    rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hr0, mul_one]
  set x := e.symm (0, w)
  have ex : e x = (0, w) := e.apply_symm_apply _
  have h := hdiff x i
  rw [contract_psi, contract_psi, contract_psi, contract_psi] at h
  have e1 : e ((T : ZMod (p * r)) * x + i * r) = (a, (t : ZMod r) * w) := by
    rw [map_add, map_mul, map_mul, hTv, hnat, hnat, ex, her]
    ext <;> simp [ht1, hi]
  have e2 : e ((T : ZMod (p * r)) * x) = (0, (t : ZMod r) * w) := by
    rw [map_mul, hTv, hnat, ex]
    ext <;> simp
  have e3 : e (x - g + i * r) = (a, w - (e g).2) := by
    rw [map_add, map_sub, map_mul, hnat, ex, her]
    ext <;> simp [hg1, hi]
  have e4 : e (x - g) = (0, w - (e g).2) := by
    rw [map_sub, ex]
    ext <;> simp [hg1]
  rw [e1, e2, e3, e4] at h
  exact h

end Bridge

/-! ### The rule -/

/-- Tan's hypothesis by trial division: every prime `q ∣ n` has `t ≡ q^e (mod m / q^a)` for
some `q^a ∣ m`. -/
def TanOK (m t n : ℕ) : Prop :=
  ∀ q ∈ List.range (n + 1), n % q = 0 → IsPrimeTD q →
    ∃ a ∈ List.range 3, ∃ e ∈ List.range m, q ^ a ∣ m ∧ t % m % (m / q ^ a) = q ^ e % (m / q ^ a)

instance (m t n : ℕ) : Decidable (TanOK m t n) := by unfold TanOK; infer_instance

theorem TanOK.spec {m t n : ℕ} (h : TanOK m t n) (hn : 0 < n) {q : ℕ} (hq : q.Prime)
    (hqn : q ∣ n) : ∃ a e : ℕ, q ^ a ∣ m ∧ t % m ≡ q ^ e [MOD m / q ^ a] := by
  obtain ⟨a, -, e, -, h1, h2⟩ := h q (List.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd hn hqn)))
    (Nat.mod_eq_zero_of_dvd hqn) (isPrimeTD_of_prime hq)
  exact ⟨a, e, h1, h2⟩

section Rule

variable {p r : ℕ} [hp : Fact p.Prime] [NeZero r]

/-- **Rule T.** On `(ZMod p × ZMod p) × ZMod r` with `k − λ = p² n'`, `r ∤ k − λ`, a unit `t`
with `r t ≡ r` (`t ≡ 1 mod p`), `t ≢ 1 (mod r)` and Tan's hypothesis (`TanOK`), and line sums of
direction `0` congruent mod `q` in each coset (`hcong`): no SDS when the search on the orbits of
`t` (`LabOK`) finds no channel. -/
theorem not_hasSDS_core {k n' q M B t : ℕ} {lam : ℤ} {reps lab : List ℕ} (hr : r.Prime)
    (hpr : p ≠ r) (hn : (k : ℤ) - lam = p ^ 2 * n') (hn' : 0 < n')
    (hnr : ¬ (r : ℤ) ∣ (k : ℤ) - lam) (ht : Nat.Coprime t (p * r))
    (hT : (r : ZMod (p * r)) * t = r) (htan : TanOK (p * r) t (p ^ 2 * n'))
    (ht1 : (t : ZMod r) ≠ 1) (hq0 : 0 < q) (hqB : q * B = 2 * p) (hM : q ^ 2 * M = p ^ 2 * n')
    (hcong : ∀ D : (ZMod p × ZMod p) × ZMod r → SignType, IsSDS k lam D →
      ∀ w a, (q : ℤ) ∣ lines D 0 w a - lines D 0 w 0)
    (hlab : LabOK r t reps lab) (hs : SearchOK p r M B reps lab) :
    ¬ HasSDS ((ZMod p × ZMod p) × ZMod r) k lam := by
  rintro ⟨D, hD⟩
  have hp0 : 0 < p := hp.out.pos
  have hnpos : 0 < (k : ℤ) - lam := by rw [hn]; positivity
  obtain ⟨g', hg'⟩ := lines_shift hD hr hpr hnpos hnr t ht hT fun q hq' hqn => by
    have hqn' : q ∣ p ^ 2 * n' := by
      rw [hn] at hqn
      exact_mod_cast hqn
    exact htan.spec (by positivity) hq' hqn'
  have hA : ∀ g s, ∑ w, corr (lines D 0 w) (lines D 0 (w + g)) s =
      (if g = 0 ∧ s = 0 then ((p : ℤ) ^ 2 * n') else 0) + lam * p := by
    intro g s
    have hsum : ∑ w, corr (lines D 0 w) (lines D 0 (w + g)) s = ∑ h : ZMod p × ZMod r,
        contract (dir p (ZMod r) 0) D h * contract (dir p (ZMod r) 0) D (h + (s, g)) := by
      rw [Fintype.sum_prod_type, sum_comm]
      rfl
    rw [hsum]
    by_cases h0 : g = 0 ∧ s = 0
    · obtain ⟨rfl, rfl⟩ := h0
      have := hD.contract_sq (dir p (ZMod r) 0)
      rw [card_fibre_dir] at this
      simp only [Prod.mk_zero_zero, add_zero, this, and_self, ↓reduceIte]
      rw [Nat.cast_sub hp.out.one_le]
      push_cast
      linear_combination hn
    · rw [hD.contract_autocorr _ _ (fun h => h0 ⟨congrArg Prod.snd h, congrArg Prod.fst h⟩),
        card_fibre_dir]
      simp only [h0, ↓reduceIte]
      ring
  exact false_of_shift hr (lines D 0) hq0 hqB (N := (p : ℤ) ^ 2 * n') (μ := lam * p)
    (by exact_mod_cast hM) (abs_lines_le D 0) (hcong D hD) hA ht1 g' hg' hlab hs

/-- Rule T, `p` self-conjugate on `ZMod r` (`p^i ≡ −1`): Ma's step gives `q = p`, `B = 2`. -/
theorem not_hasSDS_sc {k n' i M t : ℕ} {lam : ℤ} {reps lab : List ℕ} (hr : r.Prime)
    (hpr : p ≠ r) (hn : (k : ℤ) - lam = p ^ 2 * n') (hn' : 0 < n')
    (hnr : ¬ (r : ℤ) ∣ (k : ℤ) - lam) (ht : Nat.Coprime t (p * r))
    (hT : (r : ZMod (p * r)) * t = r) (htan : TanOK (p * r) t (p ^ 2 * n'))
    (ht1 : (t : ZMod r) ≠ 1) (hi : 0 < i) (hc : ∀ x : ZMod r, p ^ i • x = -x)
    (hcert : CycloFacts p 1) (hM : M = n') (hlab : LabOK r t reps lab)
    (hs : SearchOK p r M 2 reps lab) :
    ¬ HasSDS ((ZMod p × ZMod p) × ZMod r) k lam :=
  not_hasSDS_core hr hpr hn hn' hnr ht hT htan ht1 hp.out.pos (by ring) (by rw [hM])
    (fun D hD w a => lines_congr hD ⟨n', hn⟩ hi hc hcert 0 w a) hlab hs

/-- Rule T without Ma's step: `q = 1`, `B = 2p`. -/
theorem not_hasSDS_nsc {k n' M B t : ℕ} {lam : ℤ} {reps lab : List ℕ} (hr : r.Prime)
    (hpr : p ≠ r) (hn : (k : ℤ) - lam = p ^ 2 * n') (hn' : 0 < n')
    (hnr : ¬ (r : ℤ) ∣ (k : ℤ) - lam) (ht : Nat.Coprime t (p * r))
    (hT : (r : ZMod (p * r)) * t = r) (htan : TanOK (p * r) t (p ^ 2 * n'))
    (ht1 : (t : ZMod r) ≠ 1) (hB : B = 2 * p) (hM : M = p ^ 2 * n')
    (hlab : LabOK r t reps lab) (hs : SearchOK p r M B reps lab) :
    ¬ HasSDS ((ZMod p × ZMod p) × ZMod r) k lam :=
  not_hasSDS_core hr hpr hn hn' hnr ht hT htan ht1 one_pos (by rw [hB]; ring) (by rw [hM]; ring)
    (fun _ _ _ _ => one_dvd _) hlab hs

end Rule

end RuleT

end SignedDifferenceSets

module

public import SignedDifferenceSets.OrbitSearchWitt
public import SignedDifferenceSets.Complement

/-!
# The packing search on multiplier orbits (P2), checked by the kernel

`signSearch`'s sibling in complement form. With sign sum `s`, `X = 1 − D` is `0` on plus, `1` on
zero and `2` on minus points and `∑ₓ X x X (x + g) = μ = v − 2s + λ` for `g ≠ 0` (`Complement`), a
sum of terms `≥ 0`. On the classes of a C9 multiplier `t` (`OrbitSearch`'s labels) `X` takes one
value per class, and `corrN W xs` is its correlation at one shift from the class weights `W`.
`pass1` marks the minus classes (`2`), `pass2` then the zero classes (`1`) among the rest, both in
root order; a node dies when its count cannot be completed (subset sums of the free sizes,
`reachBits`) or when the current values (`0` on undecided classes, so below `X`) already exceed
`μ` at some shift (`corrN` is monotone, `overMu`); a full assignment dies when it misses `μ` at some
shift. `pack_sound`: if `pass1` holds, no such `X`. `PackRow` adds C9's and C1's hypotheses as
`OrbitRow'` does; rows are checked by `decide +kernel`.
-/

@[expose] public section

namespace SignedDifferenceSets

namespace PackSearch

open OrbitSearch

/-! ### The search -/

/-- `∑ᵢ xᵢ ∑ⱼ W i j xⱼ` on the naturals. -/
def corrN (W : List (List ℕ)) (xs : List ℕ) : ℕ :=
  (List.zipWith (fun (row : List ℕ) (a : ℕ) => a * (List.zipWith (· * ·) row xs).sum) W xs).sum

/-- The subset sums of the sizes marked `true`, as bits. -/
def reachBits : List (ℕ × Bool) → ℕ
  | [] => 1
  | (z, b) :: l => if b then reachBits l ||| (reachBits l <<< z) else reachBits l

/-- Some shift's correlation of `xs` exceeds `μ`. -/
def overMu (Ws : List (List (List ℕ))) (mu : ℕ) (xs : List ℕ) : Bool :=
  Ws.any fun W => decide (mu < corrN W xs)

/-- The minus value kept, `0` otherwise. -/
def mask (x : ℕ) : ℕ := if x = 2 then 2 else 0

/-- Pass 2 on `suf` (size, value after pass 1): mark zero classes among those with value `0`;
`pre` the decided values, reversed; `rem` zeros left. -/
def pass2 (Ws : List (List (List ℕ))) (mu : ℕ) : List ℕ → List (ℕ × ℕ) → ℕ → Bool
  | pre, [], rem => !(rem == 0) || Ws.any fun W => corrN W pre.reverse != mu
  | pre, (z, y) :: suf, rem =>
    !(reachBits (((z, y) :: suf).map fun p => (p.1, p.2 == 0))).testBit rem ||
      overMu Ws mu (pre.reverse ++ ((z, y) :: suf).map Prod.snd) ||
      ((!(y == 0 && decide (z ≤ rem)) || pass2 Ws mu (1 :: pre) suf (rem - z)) &&
        pass2 Ws mu (y :: pre) suf rem)

/-- Pass 1 on the sizes `suf`: mark minus classes; `pre` the decided values, reversed; `rem`
minus points left; then pass 2 on `sizes` with `Z` zeros. -/
def pass1 (Ws : List (List (List ℕ))) (mu Z : ℕ) (sizes : List ℕ) :
    List ℕ → List ℕ → ℕ → Bool
  | pre, [], rem => !(rem == 0) || pass2 Ws mu [] (sizes.zip pre.reverse) Z
  | pre, z :: suf, rem =>
    !(reachBits ((z :: suf).map fun z => (z, true))).testBit rem ||
      overMu Ws mu (pre.reverse ++ List.replicate (suf.length + 1) 0) ||
      ((!(decide (z ≤ rem)) || pass1 Ws mu Z sizes (2 :: pre) suf (rem - z)) &&
        pass1 Ws mu Z sizes (0 :: pre) suf rem)

/-! ### Soundness on lists -/

theorem inner_mono (row : List ℕ) {a b : List ℕ} (h : List.Forall₂ (· ≤ ·) a b) :
    (List.zipWith (· * ·) row a).sum ≤ (List.zipWith (· * ·) row b).sum := by
  induction h generalizing row with
  | nil => simp
  | cons hab _ ih =>
    cases row with
    | nil => simp
    | cons r row =>
      simp only [List.zipWith_cons_cons, List.sum_cons]
      exact Nat.add_le_add (Nat.mul_le_mul_left r hab) (ih row)

theorem outer_mono {F G : List ℕ → ℕ} (hFG : ∀ row, F row ≤ G row) (W : List (List ℕ))
    {a b : List ℕ} (h : List.Forall₂ (· ≤ ·) a b) :
    (List.zipWith (fun row x => x * F row) W a).sum ≤
      (List.zipWith (fun row x => x * G row) W b).sum := by
  induction h generalizing W with
  | nil => simp
  | cons hab _ ih =>
    cases W with
    | nil => simp
    | cons row W =>
      simp only [List.zipWith_cons_cons, List.sum_cons]
      exact Nat.add_le_add (Nat.mul_le_mul hab (hFG row)) (ih W)

/-- `corrN` is monotone in the values. -/
theorem corrN_mono (W : List (List ℕ)) {a b : List ℕ} (h : List.Forall₂ (· ≤ ·) a b) :
    corrN W a ≤ corrN W b := by
  unfold corrN
  exact outer_mono (fun row => inner_mono row h) W h

theorem forall₂_append {a b c d : List ℕ} (h1 : List.Forall₂ (· ≤ ·) a b)
    (h2 : List.Forall₂ (· ≤ ·) c d) : List.Forall₂ (· ≤ ·) (a ++ c) (b ++ d) := by
  induction h1 with
  | nil => exact h2
  | cons h _ ih => exact .cons h ih

theorem forall₂_refl : ∀ a : List ℕ, List.Forall₂ (· ≤ ·) a a
  | [] => .nil
  | _ :: a => .cons le_rfl (forall₂_refl a)

theorem mask_le (x : ℕ) : mask x ≤ x := by unfold mask; split_ifs <;> omega

theorem forall₂_mask : ∀ a : List ℕ, List.Forall₂ (· ≤ ·) (a.map mask) a
  | [] => .nil
  | x :: a => .cons (mask_le x) (forall₂_mask a)

theorem forall₂_replicate : ∀ a : List ℕ, List.Forall₂ (· ≤ ·) (List.replicate a.length 0) a
  | [] => .nil
  | _ :: a => .cons (Nat.zero_le _) (forall₂_replicate a)

/-- The zero classes' sizes form a subset sum of the free sizes. -/
theorem reach2 : ∀ (zs Xs : List ℕ), zs.length = Xs.length →
    (reachBits ((zs.zip (Xs.map mask)).map fun p => (p.1, p.2 == 0))).testBit
      ((zs.zip Xs).map fun p => if p.2 = 1 then p.1 else 0).sum = true
  | [], _, _ => by simp [reachBits]
  | _ :: _, [], h => by simp at h
  | z :: zs, x :: Xs, h => by
    have ih := reach2 zs Xs (by simpa using h)
    simp only [List.map_cons, List.zip_cons_cons, List.sum_cons, reachBits]
    by_cases h1 : x = 1
    · subst h1
      simp [mask, Nat.testBit_or, Nat.testBit_shiftLeft, ih]
    · simp only [h1, ↓reduceIte, zero_add]
      split_ifs <;> simp [Nat.testBit_or, ih]

/-- The minus classes' sizes form a subset sum of the sizes. -/
theorem reach1 : ∀ (zs Xs : List ℕ), zs.length = Xs.length →
    (reachBits (zs.map fun z => (z, true))).testBit
      ((zs.zip Xs).map fun p => if p.2 = 2 then p.1 else 0).sum = true
  | [], _, _ => by simp [reachBits]
  | _ :: _, [], h => by simp at h
  | z :: zs, x :: Xs, h => by
    have ih := reach1 zs Xs (by simpa using h)
    simp only [List.map_cons, List.zip_cons_cons, List.sum_cons, reachBits, ↓reduceIte]
    by_cases h2 : x = 2
    · simp [h2, Nat.testBit_or, Nat.testBit_shiftLeft, ih]
    · simp [h2, Nat.testBit_or, ih]

variable {Ws : List (List (List ℕ))} {mu : ℕ}

theorem pass2_sound : ∀ (zs Xs pre : List ℕ) (rem : ℕ), zs.length = Xs.length →
    (∀ x ∈ Xs, x ≤ 2) → (∀ W ∈ Ws, corrN W (pre.reverse ++ Xs) = mu) →
    rem = ((zs.zip Xs).map fun p => if p.2 = 1 then p.1 else 0).sum →
    pass2 Ws mu pre (zs.zip (Xs.map mask)) rem = true → False
  | [], Xs, pre, rem, hlen, _, hW, hrem, h => by
    obtain rfl : Xs = [] := List.length_eq_zero_iff.1 (by simpa using hlen.symm)
    simp only [List.zip_nil_left, List.map_nil, List.sum_nil] at hrem
    subst hrem
    simp only [List.map_nil, List.zip_nil_left, pass2, beq_self_eq_true, Bool.not_true,
      Bool.false_or, List.any_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨W, hWm, hne⟩ := h
    exact hne (by simpa using hW W hWm)
  | _ :: _, [], _, _, hlen, _, _, _, _ => by simp at hlen
  | z :: zs, x :: Xs, pre, rem, hlen, hx, hW, hrem, h => by
    have hlen' : zs.length = Xs.length := by simpa using hlen
    have hx2 : x ≤ 2 := hx x List.mem_cons_self
    have hXs : ∀ y ∈ Xs, y ≤ 2 := fun y hy => hx y (List.mem_cons_of_mem _ hy)
    have hreach := reach2 (z :: zs) (x :: Xs) hlen
    rw [← hrem] at hreach
    have hsnd : ((zs.zip (Xs.map mask)).map Prod.snd) = Xs.map mask :=
      List.map_snd_zip (by simp [hlen'])
    have hover : overMu Ws mu (pre.reverse ++ mask x :: (zs.zip (Xs.map mask)).map Prod.snd)
        = false := by
      simp only [overMu, List.any_eq_false, decide_eq_true_eq, not_lt]
      intro W hWm
      rw [hsnd, ← hW W hWm]
      exact corrN_mono W (forall₂_append (forall₂_refl _) (.cons (mask_le x) (forall₂_mask Xs)))
    simp only [List.map_cons, List.zip_cons_cons] at hreach
    simp only [List.map_cons, List.zip_cons_cons, pass2, hreach, hover, Bool.not_true,
      Bool.false_or, Bool.and_eq_true] at h
    simp only [List.zip_cons_cons, List.map_cons, List.sum_cons] at hrem
    by_cases h1 : x = 1
    · subst h1
      have hm : mask 1 = 0 := rfl
      rw [hm] at h
      simp only [beq_self_eq_true, Bool.true_and, ↓reduceIte] at h hrem
      have hz : z ≤ rem := by omega
      simp only [hz, decide_true, Bool.not_true, Bool.false_or] at h
      refine pass2_sound zs Xs (1 :: pre) (rem - z) hlen' hXs (fun W hWm => ?_) (by omega) h.1
      rw [← hW W hWm]
      simp
    · have hm : mask x = x := by unfold mask; split_ifs <;> omega
      rw [hm] at h
      simp only [h1, ↓reduceIte, zero_add] at hrem
      refine pass2_sound zs Xs (x :: pre) rem hlen' hXs (fun W hWm => ?_) hrem h.2
      rw [← hW W hWm]
      simp

theorem pass1_sound {Z : ℕ} {sizes X : List ℕ} (hsz : sizes.length = X.length)
    (hX : ∀ x ∈ X, x ≤ 2) (hW : ∀ W ∈ Ws, corrN W X = mu)
    (hZ : Z = ((sizes.zip X).map fun p => if p.2 = 1 then p.1 else 0).sum) :
    ∀ (zs Xs Xp pre : List ℕ) (rem : ℕ), Xp ++ Xs = X → pre.reverse = Xp.map mask →
      zs.length = Xs.length →
      rem = ((zs.zip Xs).map fun p => if p.2 = 2 then p.1 else 0).sum →
      pass1 Ws mu Z sizes pre zs rem = true → False
  | [], Xs, Xp, pre, rem, hX', hpre, hlen, hrem, h => by
    obtain rfl : Xs = [] := List.length_eq_zero_iff.1 (by simpa using hlen.symm)
    simp only [List.zip_nil_left, List.map_nil, List.sum_nil] at hrem
    subst hrem
    rw [List.append_nil] at hX'
    rw [hX'] at hpre
    simp only [pass1, beq_self_eq_true, Bool.not_true, Bool.false_or, hpre] at h
    exact pass2_sound sizes X [] Z hsz hX (fun W hWm => by simpa using hW W hWm) hZ h
  | _ :: _, [], _, _, _, _, _, hlen, _, _ => by simp at hlen
  | z :: zs, x :: Xs, Xp, pre, rem, hX', hpre, hlen, hrem, h => by
    have hlen' : zs.length = Xs.length := by simpa using hlen
    have hreach := reach1 (z :: zs) (x :: Xs) hlen
    rw [← hrem] at hreach
    have hover : overMu Ws mu (pre.reverse ++ List.replicate (zs.length + 1) 0) = false := by
      simp only [overMu, List.any_eq_false, decide_eq_true_eq, not_lt]
      intro W hWm
      rw [← hW W hWm, ← hX', hpre]
      refine corrN_mono W (forall₂_append (forall₂_mask Xp) ?_)
      have := forall₂_replicate (x :: Xs)
      simpa [hlen'] using this
    simp only [pass1, hreach, hover, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
    simp only [List.zip_cons_cons, List.map_cons, List.sum_cons] at hrem
    have hX'' : (Xp ++ [x]) ++ Xs = X := by rw [List.append_assoc]; exact hX'
    by_cases h2 : x = 2
    · subst h2
      simp only [↓reduceIte] at hrem
      have hz : z ≤ rem := by omega
      simp only [hz, decide_true, Bool.not_true, Bool.false_or] at h
      exact pass1_sound hsz hX hW hZ zs Xs (Xp ++ [2]) (2 :: pre) (rem - z) hX''
        (by simp [hpre, mask]) hlen' (by omega) h.1
    · simp only [h2, ↓reduceIte, zero_add] at hrem
      exact pass1_sound hsz hX hW hZ zs Xs (Xp ++ [x]) (0 :: pre) rem hX''
        (by simp [hpre, mask, h2]) hlen' hrem h.2

/-- If the search holds, no class values `X ≤ 2` with these counts and correlations exist. -/
theorem pack_sound {Z M : ℕ} {sizes X : List ℕ} (hsz : sizes.length = X.length)
    (hX : ∀ x ∈ X, x ≤ 2) (hW : ∀ W ∈ Ws, corrN W X = mu)
    (hM : M = ((sizes.zip X).map fun p => if p.2 = 2 then p.1 else 0).sum)
    (hZ : Z = ((sizes.zip X).map fun p => if p.2 = 1 then p.1 else 0).sum)
    (h : pass1 Ws mu Z sizes [] sizes M = true) : False :=
  pass1_sound hsz hX hW hZ sizes X [] [] M rfl rfl hsz hM h

/-! ### On the numbers -/

theorem inner_cast : ∀ (row xs : List ℕ),
    (((List.zipWith (· * ·) row xs).sum : ℕ) : ℤ) =
      (List.zipWith (fun (w : ℕ) (b : ℤ) => (w : ℤ) * b) row (xs.map (↑))).sum
  | [], _ => by simp
  | _ :: _, [] => by simp
  | r :: row, x :: xs => by
    simp only [List.zipWith_cons_cons, List.sum_cons, List.map_cons, Nat.cast_add, Nat.cast_mul]
    rw [inner_cast row xs]

theorem outer_cast {F : List ℕ → ℕ} {G : List ℕ → ℤ} (hFG : ∀ row, (F row : ℤ) = G row) :
    ∀ (W : List (List ℕ)) (ys : List ℕ),
      (((List.zipWith (fun row a => a * F row) W ys).sum : ℕ) : ℤ) =
        (List.zipWith (fun row (a : ℤ) => a * G row) W (ys.map (↑))).sum
  | [], _ => by simp
  | _ :: _, [] => by simp
  | row :: W, y :: ys => by
    simp only [List.zipWith_cons_cons, List.sum_cons, List.map_cons, Nat.cast_add, Nat.cast_mul]
    rw [outer_cast hFG W ys, hFG]

/-- `corrN` is `corrW` on the naturals. -/
theorem corrN_cast (W : List (List ℕ)) (xs : List ℕ) :
    (corrN W xs : ℤ) = corrW W (xs.map (↑)) :=
  outer_cast (fun row => inner_cast row xs) W xs

/-- The class sums of a value `e` of `f`, through the values `(1 − f c).toNat`. -/
theorem zipSum_eq_cnt (f : ℕ → ℤ) (sz : ℕ → ℕ) (e : ℤ) (e' : ℕ) :
    ∀ l : List ℕ, (∀ c ∈ l, ((1 - f c).toNat = e' ↔ f c = e)) →
      (((l.map sz).zip (l.map fun c => (1 - f c).toNat)).map
        fun p => if p.2 = e' then p.1 else 0).sum = cnt f e (l.map fun c => (c, sz c))
  | [], _ => rfl
  | c :: l, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.sum_cons, cnt]
    rw [zipSum_eq_cnt f sz e e' l fun c hc => h c (List.mem_cons_of_mem _ hc)]
    by_cases hc : f c = e
    · have h' := (h c List.mem_cons_self).2 hc
      rw [ite_eq_left_of_eq_true _ _ (eq_true h'), ite_eq_left_of_eq_true _ _ (eq_true hc)]
    · have h' : ¬ (1 - f c).toNat = e' := fun h' => hc ((h c List.mem_cons_self).1 h')
      rw [ite_eq_right_of_eq_false _ _ (eq_false h'), ite_eq_right_of_eq_false _ _ (eq_false hc)]

/-- `pass1` on the classes of the multiplier `t` (as `orbitCheck`), with `μ = v − 2s + λ`,
`(k − s)/2` minus and `v − k` zero points. -/
def packCheck (v : ℕ) (add : ℕ → ℕ → ℕ) (k : ℕ) (lam : ℤ) (t : ℕ) (s : ℤ) : Bool :=
  let sc := fun y => mulIdx add y t t
  let b := Nat.log2 v + 1
  match scan v b sc v 0 (0, 0, 0) with
  | (_, L, Ds) =>
    let rs := roots v (field b Ds)
    let sizes := (classes v (field b L) (field b Ds)).map Prod.snd
    labelsOK v sc (field b L) (field b Ds) &&
      pass1 ((rs.filter (· != 0)).map (weights v add (field b L) rs))
        ((v : ℤ) - 2 * s + lam).toNat (v - k) sizes [] sizes (((k : ℤ) - s) / 2).toNat

/-- `packCheck` holds only if no `f` on `0, …, v − 1` fixed by `t` has signs, `k` nonzero
values, sum `s`, correlation `λ` and complement correlation `v − 2s + λ` at every shift. -/
theorem packCheck_sound {v : ℕ} {add : ℕ → ℕ → ℕ} {k : ℕ} {lam : ℤ} {t : ℕ} {s : ℤ}
    (h : packCheck v add k lam t s = true) (f : ℕ → ℤ)
    (hf : ∀ y < v, f y = 1 ∨ f y = -1 ∨ f y = 0)
    (hinv : ∀ y < v, f (mulIdx add y t t) = f y)
    (hk : ((Finset.range v).filter fun y => f y ≠ 0).card = k)
    (hs : ∑ y ∈ Finset.range v, f y = s)
    (hadd : ∀ y g, y < v → g < v → add y g < v)
    (hX : ∀ g, 0 < g → g < v →
      ∑ y ∈ Finset.range v, (1 - f y) * (1 - f (add y g)) = v - 2 * s + lam) : False := by
  simp only [packCheck] at h
  generalize scan _ _ _ _ _ _ = res at h
  obtain ⟨_, L, Ds⟩ := res
  simp only [Bool.and_eq_true] at h
  obtain ⟨hl, hp⟩ := h
  generalize field (Nat.log2 v + 1) L = lab at hl hp
  generalize field (Nat.log2 v + 1) Ds = dist at hl hp
  have hlab := labelsOK_spec hl hinv
  have hroot : ∀ y < v, lab y ∈ roots v dist := fun y hy => by
    simp only [roots, List.mem_filter, List.mem_range, beq_iff_eq]
    exact ⟨(hlab y hy).1, (hlab y hy).2.1⟩
  have hnodup : (roots v dist).Nodup := List.nodup_range.filter _
  have hrv : ∀ c ∈ roots v dist, c < v := fun c hc => by
    simp only [roots, List.mem_filter, List.mem_range] at hc
    exact hc.1
  -- the class counts (as in `search_sound`)
  have hcnt (e : ℤ) :
      cnt f e (classes v lab dist) = ((Finset.range v).filter fun y => f y = e).card := by
    have hmaps : Set.MapsTo lab ↑((Finset.range v).filter fun y => f y = e)
        ↑(roots v dist).toFinset := fun y hy => by
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hy
      exact List.mem_toFinset.2 (hroot y hy.1)
    rw [classes, cnt_map, ← List.sum_toFinset _ hnodup, Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [countTo_eq, Finset.filter_filter]
    split_ifs with hce
    · congr 1
      ext y
      simp only [Finset.mem_filter, Finset.mem_range, beq_iff_eq]
      constructor
      · rintro ⟨hy, hyc⟩
        exact ⟨hy, by rw [(hlab y hy).2.2, hyc, hce], hyc⟩
      · rintro ⟨hy, -, hyc⟩
        exact ⟨hy, hyc⟩
    · symm
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro y hy ⟨hfe, hyc⟩
      apply hce
      rw [← hyc, ← (hlab y (Finset.mem_range.1 hy)).2.2]
      exact hfe
  -- the class values `X` and sizes
  set X := (roots v dist).map fun c => (1 - f c).toNat with hXdef
  have hsizes : (classes v lab dist).map Prod.snd =
      (roots v dist).map fun c => countTo (fun y => lab y == c) v := by
    simp [classes, List.map_map, Function.comp_def]
  have hcls : classes v lab dist =
      (roots v dist).map fun c => (c, countTo (fun y => lab y == c) v) := rfl
  rw [hsizes] at hp
  have hval : ∀ c ∈ roots v dist, ((1 - f c).toNat : ℤ) = 1 - f c := fun c hc => by
    rcases hf c (hrv c hc) with h | h | h <;> rw [h] <;> decide
  have hX2 : ∀ x ∈ X, x ≤ 2 := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
    rcases hf c (hrv c hc) with h | h | h <;> rw [h] <;> decide
  have hcorr : ∀ W ∈ ((roots v dist).filter (· != 0)).map (weights v add lab (roots v dist)),
      corrN W X = ((v : ℤ) - 2 * s + lam).toNat := by
    intro W hW
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hW
    simp only [List.mem_filter, bne_iff_ne, ne_eq] at hg
    have hgv : g < v := hrv g hg.1
    have h1 := corrN_cast (weights v add lab (roots v dist) g) X
    have hXmap : X.map (↑) = (roots v dist).map fun c => 1 - f c := by
      rw [hXdef, List.map_map]
      exact List.map_congr_left fun c hc => hval c hc
    rw [hXmap, corrW_weights hnodup hroot (fun y hy => hroot _ (hadd y g hy hgv))] at h1
    have h2 : ∑ y ∈ Finset.range v, (1 - f (lab y)) * (1 - f (lab (add y g))) =
        ∑ y ∈ Finset.range v, (1 - f y) * (1 - f (add y g)) :=
      Finset.sum_congr rfl fun y hy => by
        rw [Finset.mem_range] at hy
        rw [← (hlab y hy).2.2, ← (hlab _ (hadd y g hy hgv)).2.2]
    rw [h2, hX g (Nat.pos_of_ne_zero hg.2) hgv] at h1
    rw [← h1, Int.toNat_natCast]
  -- the counts
  have hterm : ∀ y ∈ Finset.range v,
      f y = (if f y = 1 then 1 else 0 : ℤ) - (if f y = -1 then 1 else 0) ∧
        (if f y ≠ 0 then 1 else 0 : ℤ) =
          (if f y = 1 then 1 else 0) + (if f y = -1 then 1 else 0) := by
    intro y hy
    rcases hf y (Finset.mem_range.1 hy) with h | h | h <;> simp [h]
  have hk' : (k : ℤ) = (((Finset.range v).filter fun y => f y = 1).card : ℤ) +
      (((Finset.range v).filter fun y => f y = -1).card : ℤ) := by
    rw [← hk, Finset.natCast_card_filter, Finset.natCast_card_filter, Finset.natCast_card_filter,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y hy => (hterm y hy).2
  have hs' : s = (((Finset.range v).filter fun y => f y = 1).card : ℤ) -
      (((Finset.range v).filter fun y => f y = -1).card : ℤ) := by
    rw [← hs, Finset.natCast_card_filter, Finset.natCast_card_filter, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y hy => (hterm y hy).1
  have hM : (((k : ℤ) - s) / 2).toNat = ((Finset.range v).filter fun y => f y = -1).card := by
    have : ((k : ℤ) - s) / 2 = (((Finset.range v).filter fun y => f y = -1).card : ℤ) := by
      rw [hk', hs']
      omega
    rw [this, Int.toNat_natCast]
  have hZ : v - k = ((Finset.range v).filter fun y => f y = 0).card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := Finset.range v)
      (fun y => f y ≠ 0)
    simp only [not_not, Finset.card_range, hk] at h1
    omega
  have hval2 : ∀ c ∈ roots v dist, ((1 - f c).toNat = 2 ↔ f c = -1) := fun c hc => by
    rcases hf c (hrv c hc) with h | h | h <;> rw [h] <;> decide
  have hval1 : ∀ c ∈ roots v dist, ((1 - f c).toNat = 1 ↔ f c = 0) := fun c hc => by
    rcases hf c (hrv c hc) with h | h | h <;> rw [h] <;> decide
  refine pack_sound (by simp [hXdef]) hX2 hcorr ?_ ?_ hp
  · rw [hXdef, zipSum_eq_cnt f _ (-1) 2 _ hval2, ← hcls, hcnt, hM]
  · rw [hXdef, zipSum_eq_cnt f _ 0 1 _ hval1, ← hcls, hcnt, hZ]

/-! ### On a group, and the rows -/

section Group

variable {G : Type*} [AddCommGroup G] [Indexed G] [Fintype G]

/-- If `packCheck` holds on `G`'s numbers, no SDS (|G|, k, λ) on `G` is fixed by `x ↦ t x`
with sign sum `s`. -/
theorem false_of_packCheck {k : ℕ} {lam : ℤ} {t : ℕ} {s : ℤ}
    (h : packCheck (Indexed.size G) (Indexed.addIdx G) k lam t s = true) {D : G → SignType}
    (hD : IsSDS k lam D) (ht : ∀ x, D (t • x) = D x) (hs : ∑ x, (D x : ℤ) = s) : False := by
  classical
  let f : ℕ → ℤ := fun y =>
    if hy : y < Indexed.size G then (D (Indexed.equiv.symm ⟨y, hy⟩) : ℤ) else 0
  have hfe (x : G) : f (Indexed.equiv x) = D x := by simp [f]
  have hsurj (y : ℕ) (hy : y < Indexed.size G) : ∃ x : G, (Indexed.equiv x : ℕ) = y :=
    ⟨Indexed.equiv.symm ⟨y, hy⟩, by simp⟩
  have hcast (a : SignType) : ((a : ℤ) ≠ 0) = (a ≠ 0) := by cases a <;> simp
  have hcard : Fintype.card G = Indexed.size G := by
    rw [Fintype.card_congr Indexed.equiv, Fintype.card_fin]
  refine packCheck_sound h f (fun y hy => ?_) (fun y hy => ?_) ?_ ?_ (fun y g hy hg => ?_)
    (fun g hg0 hg => ?_)
  · obtain ⟨x, rfl⟩ := hsurj y hy
    rw [hfe]
    cases D x <;> simp
  · obtain ⟨x, rfl⟩ := hsurj y hy
    rw [← Indexed.equiv_nsmul x t t le_rfl, hfe, hfe, ht]
  · rw [← hD.1]
    have h1 := sum_equiv (G := G) fun y => if f y ≠ 0 then (1 : ℤ) else 0
    simp only [hfe, hcast] at h1
    rw [← Finset.natCast_card_filter, ← Finset.natCast_card_filter] at h1
    exact_mod_cast h1.symm
  · rw [← hs, ← sum_equiv (G := G) f]
    simp only [hfe]
  · obtain ⟨x, rfl⟩ := hsurj y hy
    obtain ⟨x', rfl⟩ := hsurj g hg
    rw [← Indexed.equiv_add]
    exact (Indexed.equiv _).isLt
  · obtain ⟨gG, rfl⟩ := hsurj g hg
    have hne : gG ≠ 0 := by
      rintro rfl
      rw [Indexed.equiv_zero] at hg0
      omega
    have h1 := hD.pairCount_compl hne
    rw [hcard, hs] at h1
    rw [← h1, ← sum_equiv (G := G)
      fun y => (1 - f y) * (1 - f (Indexed.addIdx G y (Indexed.equiv gG)))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Indexed.equiv_add, hfe, hfe]
    rfl

end Group

/-- The packing search on the row `Grp ms` (every factor positive) with multiplier `t` and sign
sum `s`. -/
def packExhaust (ms : List ℕ) (k : ℕ) (lam : ℤ) (t : ℕ) (s : ℤ) : Bool :=
  if h : ∀ m ∈ ms, 0 < m then
    packCheck (@Indexed.size (Grp ms) _ (Grp.indexed ms h))
      (@Indexed.addIdx (Grp ms) _ (Grp.indexed ms h)) k lam t s
  else false

theorem packExhaust_sound {ms : List ℕ} {k : ℕ} {lam : ℤ} {t : ℕ} {s : ℤ}
    (h : packExhaust ms k lam t s = true) (inst : Fintype (Grp ms)) :
    ¬ ∃ D : Grp ms → SignType, IsSDS k lam D ∧ (∀ x, D (t • x) = D x) ∧
      ∑ x, (D x : ℤ) = s := by
  rintro ⟨D, hD, ht, hs⟩
  unfold packExhaust at h
  split_ifs at h with hms
  exact @false_of_packCheck _ _ (Grp.indexed ms hms) _ _ _ _ _ h _ hD ht hs

/-- `OrbitRow'` with the packing search: C9's hypotheses for every `n` (`n = k − λ` positive and
prime to `v`; `t` prime to `v` and `≡ p^f` on every factor for each prime `p ∣ n`), C1's
(`s² = k + λ (v − 1)`), and the search for `s`. All by trial division, for `decide +kernel`. -/
def PackRow (ms : List ℕ) (k : ℕ) (lam : ℤ) (t : ℕ) (s : ℤ) : Prop :=
  0 < (k : ℤ) - lam ∧
    Nat.Coprime ms.prod ((k : ℤ) - lam).toNat ∧ Nat.Coprime t ms.prod ∧
    (∀ p ∈ List.range (((k : ℤ) - lam).toNat + 1), ((k : ℤ) - lam).toNat % p = 0 →
      IsPrimeTD p → ∃ f ∈ List.range ms.prod, ∀ m ∈ ms, t % m = p ^ f % m) ∧
    s * s = k + lam * ((ms.prod : ℤ) - 1) ∧ packExhaust ms k lam t s = true

instance PackRow.instDecidable (ms : List ℕ) (k : ℕ) (lam : ℤ) (t : ℕ) (s : ℤ) :
    Decidable (PackRow ms k lam t s) := by
  unfold PackRow; infer_instance

/-- A row meeting `PackRow` has no SDS: C9 gives a translate fixed by `t`, its sign sum is `±s`
(C1), and the negation (C2) turns `−s` into `s`. -/
theorem not_hasSDS_of_packRow {ms : List ℕ} {k : ℕ} {lam : ℤ} {t : ℕ} {s : ℤ}
    (h : PackRow ms k lam t s) (inst : Fintype (Grp ms)) : ¬ @HasSDS (Grp ms) _ inst k lam := by
  rintro ⟨D, hD⟩
  obtain ⟨hn, hcop, htv, hpf, hs, hex⟩ := h
  have hnz : (k : ℤ) - lam = (((k : ℤ) - lam).toNat : ℤ) := (Int.toNat_of_nonneg hn.le).symm
  have hpos : 0 < ((k : ℤ) - lam).toNat := by omega
  have hcard : Fintype.card (Grp ms) = ms.prod := Grp.card_eq ms
  have hcopZ : IsCoprime (Fintype.card (Grp ms) : ℤ) ((k : ℤ) - lam) := by
    rw [hcard, hnz]
    exact Nat.isCoprime_iff_coprime.2 hcop
  obtain ⟨a, ha⟩ := hD.exists_translate_fixed' hn.ne' hcopZ
  have hfix := ha t (by rw [hcard]; exact htv) fun p hp hpn => by
    rw [hnz, Int.natCast_dvd_natCast] at hpn
    obtain ⟨f, -, hf⟩ := hpf p (List.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd hpos hpn)))
      (Nat.mod_eq_zero_of_dvd hpn) (isPrimeTD_of_prime hp)
    exact ⟨f, Grp.nsmul_eq_of_mod ms hf⟩
  have hD' := hD.translate a
  have hsum := hD'.sum_sq
  rw [hcard] at hsum
  have hss : (∑ x, (D (x + a) : ℤ)) * (∑ x, (D (x + a) : ℤ)) = s * s := by
    rw [← sq, hsum, hs]
  rcases mul_self_eq_mul_self_iff.1 hss with h1 | h1
  · exact packExhaust_sound hex inst ⟨_, hD', hfix, h1⟩
  · refine packExhaust_sound hex inst ⟨_, hD'.neg, fun x => congrArg Neg.neg (hfix x), ?_⟩
    simp only [SignType.coe_neg, Finset.sum_neg_distrib, h1, neg_neg]

end PackSearch

end SignedDifferenceSets

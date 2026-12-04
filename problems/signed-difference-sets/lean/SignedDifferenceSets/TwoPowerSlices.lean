module

public import SignedDifferenceSets.TwoPowerRing

/-!
# SC2's searches (R89, target 3): slice tables, profiles, budgets

Index-level half of SC2. A slice is a list of pairs `(P, Q)` (the coset sums at `j` and `j + L`
over the points of `Z₂^r`), `|P|, |Q| ≤ c`; its spectrum `W` (one value `0, ±E` per direction,
`E = 2^e`) determines `P − Q` through the sign table `S` (`S·W = R (P − Q)`, `R = 2^r`).
`sliceCheckP` runs over the spectra extending a prefix (`PrefOK`, joined by
`prefOK_split`), keeps those with `R ∣ S·W` and checks `T[mass][h] ≤ cost` against the least
cost per mass (`minTbl`, the options per point by `opts`):
mass `Σ (2c − P − Q)`, cost `Σ (−P)₊ + (−Q)₊`, `h` the active directions (`slice_le`).
The profile tree `lvl` holds every level vector of `D`'s contractions to `ℤ/2^l`: from `s`, each
level adds one difference `±E` at one position (`mem_lvl`). `rowCheck` asks, for every leaf, that
the masses `2Rc − g` are negative somewhere or that a Lagrangian bound (`lagOK`:
`G[m] + p h ≤ T[m][h]`) gives `Σ G[mⱼ] + p R > |N|` (`false_of_rowCheck`).
-/

@[expose] public section

open Finset

namespace SignedDifferenceSets

namespace TwoPowerSlices

/-- `∞` of the tables. -/
def INF : ℕ := 1000000

/-- `T[m][h]`, `∞` outside. -/
def tget (T : List (List ℕ)) (m h : ℕ) : ℕ := (T.getD m []).getD h INF

theorem lsumN (g : ℕ → ℕ) : ∀ n, ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i
  | 0 => rfl
  | n + 1 => by rw [List.range_succ, List.map_append, List.sum_append, lsumN g n,
      Finset.sum_range_succ]; simp

theorem lsumZ (g : ℕ → ℤ) : ∀ n, ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i
  | 0 => rfl
  | n + 1 => by rw [List.range_succ, List.map_append, List.sum_append, lsumZ g n,
      Finset.sum_range_succ]; simp

theorem getD_map_range {α : Type*} (g : ℕ → α) {n i : ℕ} (d : α) (hi : i < n) :
    ((List.range n).map g).getD i d = g i := by
  simp [List.getD_eq_getElem?_getD, hi]

/-! ### One active slice -/

theorem one_active {L e : ℕ} {x : ℕ → ℤ} (hd : ∀ j < L, (2 : ℤ) ^ e ∣ x j)
    (hs : ∑ j ∈ range L, x j * x j = 4 ^ e) :
    ((range L).filter fun j => x j ≠ 0).card = 1 ∧
      ∀ j < L, x j = 0 ∨ x j = 2 ^ e ∨ x j = -2 ^ e := by
  set y : ℕ → ℤ := fun j => x j / 2 ^ e with hydef
  have hy : ∀ j < L, x j = 2 ^ e * y j := fun j hj =>
    (Int.mul_ediv_cancel' (hd j hj)).symm
  have h4 : (4 : ℤ) ^ e = 2 ^ e * 2 ^ e := by rw [← mul_pow]; norm_num
  have hsum : ∑ j ∈ range L, y j * y j = 1 := by
    have hx : ∑ j ∈ range L, x j * x j = 4 ^ e * ∑ j ∈ range L, y j * y j := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [hy j (mem_range.1 hj), h4]; ring
    have : (4 : ℤ) ^ e * ∑ j ∈ range L, y j * y j = 4 ^ e * 1 := by rw [← hx, hs, mul_one]
    exact mul_left_cancel₀ (by positivity) this
  have hle : ∀ j ∈ range L, y j * y j ≤ 1 := fun j hj =>
    hsum ▸ single_le_sum (f := fun i => y i * y i) (fun i _ => mul_self_nonneg (y i)) hj
  have hpos : (0 : ℤ) < 2 ^ e := by positivity
  have hxy : ∀ j < L, (x j ≠ 0 ↔ y j ≠ 0) := fun j hj => by
    rw [hy j hj]; exact ⟨fun h h0 => h (by rw [h0, mul_zero]), fun h => mul_ne_zero hpos.ne' h⟩
  have hfilt : (range L).filter (fun j => x j ≠ 0) = (range L).filter (fun j => y j ≠ 0) :=
    filter_congr fun j hj => hxy j (mem_range.1 hj)
  refine ⟨?_, fun j hj => ?_⟩
  · rw [hfilt]
    have hc1 : (((range L).filter fun j => y j ≠ 0).card : ℤ) ≤ 1 := by
      calc (((range L).filter fun j => y j ≠ 0).card : ℤ)
          = ∑ j ∈ (range L).filter (fun j => y j ≠ 0), (1 : ℤ) := by simp
        _ ≤ ∑ j ∈ (range L).filter (fun j => y j ≠ 0), y j * y j :=
          sum_le_sum fun j hj => by
            have := Int.lt_iff_add_one_le.1 (mul_self_pos.2 (mem_filter.1 hj).2); linarith
        _ ≤ ∑ j ∈ range L, y j * y j :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => mul_self_nonneg _
        _ = 1 := hsum
    have hc0 : ((range L).filter fun j => y j ≠ 0).card ≠ 0 := by
      intro h0
      rw [card_eq_zero, filter_eq_empty_iff] at h0
      have : ∑ j ∈ range L, y j * y j = 0 :=
        sum_eq_zero fun j hj => by rw [not_not.1 (h0 hj), mul_zero]
      rw [hsum] at this; exact one_ne_zero this
    omega
  · have h1 := hle j (mem_range.2 hj)
    have : -1 ≤ y j ∧ y j ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    rw [hy j hj]
    rcases (by omega : y j = -1 ∨ y j = 0 ∨ y j = 1) with h | h | h <;> rw [h] <;> simp

/-! ### The profile tree -/

/-- The difference `±E` at `j₀` and `∓E` at `j₀ + K`. -/
def dd (E : ℤ) (K j0 : ℕ) (sg : ℤ) (i : ℕ) : ℤ :=
  if i = j0 then sg * E else if i = j0 + K then -(sg * E) else 0

/-- The level above `p` (length `K`) with difference `dd`. -/
def child (E : ℤ) (K : ℕ) (p : List ℤ) (j0 : ℕ) (sg : ℤ) : List ℤ :=
  (List.range (2 * K)).map fun i => (p.getD (i % K) 0 + dd E K j0 sg i) / 2

/-- All level-`l` vectors from the sum `s`. -/
def lvl (E s : ℤ) : ℕ → List (List ℤ)
  | 0 => [[s]]
  | l + 1 => (lvl E s l).flatMap fun p =>
      (List.range (2 ^ l)).flatMap fun j0 => [child E (2 ^ l) p j0 1, child E (2 ^ l) p j0 (-1)]

/-- Level `l + 1` over level `l`: sums over `t, t + 2^l`, one difference `±E`. -/
def LevelStep (E : ℤ) (g : ℕ → ℕ → ℤ) (l : ℕ) : Prop :=
  (∀ t < 2 ^ l, g l t = g (l + 1) t + g (l + 1) (t + 2 ^ l)) ∧
    ∃ j0 < 2 ^ l, ∃ sg : ℤ, (sg = 1 ∨ sg = -1) ∧
      ∀ t < 2 ^ l, g (l + 1) t - g (l + 1) (t + 2 ^ l) = if t = j0 then sg * E else 0

theorem child_eq {E : ℤ} {g : ℕ → ℕ → ℤ} {l : ℕ} {j0 : ℕ} {sg : ℤ}
    (hrel : ∀ t < 2 ^ l, g l t = g (l + 1) t + g (l + 1) (t + 2 ^ l)) (hj0 : j0 < 2 ^ l)
    (hd : ∀ t < 2 ^ l, g (l + 1) t - g (l + 1) (t + 2 ^ l) = if t = j0 then sg * E else 0) :
    (List.range (2 ^ (l + 1))).map (g (l + 1)) =
      child E (2 ^ l) ((List.range (2 ^ l)).map (g l)) j0 sg := by
  unfold child
  rw [show 2 ^ (l + 1) = 2 * 2 ^ l by ring]
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.1 hi
  have hK : 0 < 2 ^ l := by positivity
  rw [getD_map_range _ _ (Nat.mod_lt _ hK)]
  have key : g l (i % 2 ^ l) + dd E (2 ^ l) j0 sg i = 2 * g (l + 1) i := by
    by_cases h : i < 2 ^ l
    · rw [Nat.mod_eq_of_lt h, hrel i h]
      have := hd i h
      unfold dd
      by_cases h1 : i = j0
      · simp only [h1, ↓reduceIte] at this ⊢; linarith
      · simp only [h1, ↓reduceIte, show i ≠ j0 + 2 ^ l by omega] at this ⊢; linarith
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 2 ^ l := ⟨i - 2 ^ l, by omega⟩
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), hrel i' (by omega)]
      have := hd i' (by omega)
      unfold dd
      simp only [show i' + 2 ^ l ≠ j0 by omega, ↓reduceIte]
      by_cases h1 : i' = j0
      · simp only [h1, ↓reduceIte] at this ⊢; linarith
      · simp only [h1, ↓reduceIte, show i' + 2 ^ l ≠ j0 + 2 ^ l by omega] at this ⊢; linarith
  rw [key, Int.mul_ediv_cancel_left _ two_ne_zero]

theorem mem_lvl {E s : ℤ} {g : ℕ → ℕ → ℤ} (h0 : g 0 0 = s) :
    ∀ l, (∀ l' < l, LevelStep E g l') → (List.range (2 ^ l)).map (g l) ∈ lvl E s l
  | 0, _ => by simp [lvl, h0]
  | l + 1, hs => by
    have hp := mem_lvl h0 l fun l' hl' => hs l' (by omega)
    obtain ⟨hrel, j0, hj0, sg, hsg, hd⟩ := hs l (by omega)
    rw [child_eq hrel hj0 hd]
    simp only [lvl, List.mem_flatMap]
    refine ⟨_, hp, j0, List.mem_range.2 hj0, ?_⟩
    rcases hsg with rfl | rfl <;> simp

/-! ### Slice tables -/

/-- The spectra: lists of length `n` over `0, E, −E`. -/
def spectra (E : ℤ) : ℕ → List (List ℤ)
  | 0 => [[]]
  | n + 1 => (spectra E n).flatMap fun w => [0 :: w, E :: w, -E :: w]

theorem mem_spectra {E : ℤ} :
    ∀ w : List ℤ, (∀ x ∈ w, x = 0 ∨ x = E ∨ x = -E) → w ∈ spectra E w.length
  | [], _ => by simp [spectra]
  | x :: w, h => by
    simp only [spectra, List.length_cons, List.mem_flatMap]
    refine ⟨w, mem_spectra w fun y hy => h y (List.mem_cons_of_mem _ hy), ?_⟩
    rcases h x List.mem_cons_self with rfl | rfl | rfl <;> simp

/-- A point's mass `2c − P − Q` and cost `(−P)₊ + (−Q)₊`. -/
def pairOf (c : ℕ) (pq : ℤ × ℤ) : ℕ × ℕ :=
  ((2 * c - pq.1 - pq.2).toNat, (max (-pq.1) 0 + max (-pq.2) 0).toNat)

/-- The points with `P − Q = δ`, `|P|, |Q| ≤ c`. -/
def opts (c : ℕ) (δ : ℤ) : List (ℕ × ℕ) :=
  (List.range (2 * c + 1)).filterMap fun (p : ℕ) =>
    if -(c : ℤ) ≤ (p : ℤ) - c - δ ∧ (p : ℤ) - c - δ ≤ c then
      some (pairOf c ((p : ℤ) - c, (p : ℤ) - c - δ)) else none

theorem mem_opts {c : ℕ} {pq : ℤ × ℤ} (hP : |pq.1| ≤ c) (hQ : |pq.2| ≤ c) :
    pairOf c pq ∈ opts c (pq.1 - pq.2) := by
  rw [abs_le] at hP hQ
  simp only [opts, List.mem_filterMap]
  refine ⟨(pq.1 + c).toNat, List.mem_range.2 (show (pq.1 + c).toNat < 2 * c + 1 by omega), ?_⟩
  have e : (((pq.1 + c).toNat : ℕ) : ℤ) - c = pq.1 := by omega
  have h1 : -(c : ℤ) ≤ pq.2 := by linarith
  have h2 : pq.2 ≤ c := by linarith
  rw [e, sub_sub_cancel]
  simp only [h1, h2, and_self, ↓reduceIte, Prod.mk.eta]

/-- One more point: the least cost per mass. -/
def stepMin (Wd : ℕ) (os : List (ℕ × ℕ)) (tbl : List ℕ) : List ℕ :=
  (List.range Wd).map fun m =>
    os.foldr (fun o acc => if o.1 ≤ m then min acc (tbl.getD (m - o.1) INF + o.2) else acc) INF

/-- The least cost per mass `< Wd` of the points with differences `δs`. -/
def minTbl (Wd c : ℕ) : List ℤ → List ℕ
  | [] => (List.range Wd).map fun m => if m = 0 then 0 else INF
  | δ :: δs => stepMin Wd (opts c δ) (minTbl Wd c δs)

theorem foldr_step_le (tbl : List ℕ) (m : ℕ) :
    ∀ (os : List (ℕ × ℕ)) {o : ℕ × ℕ}, o ∈ os → o.1 ≤ m →
      os.foldr (fun o acc => if o.1 ≤ m then min acc (tbl.getD (m - o.1) INF + o.2) else acc)
        INF ≤ tbl.getD (m - o.1) INF + o.2
  | [], _, ho, _ => absurd ho List.not_mem_nil
  | o' :: os, o, ho, hm => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 ho with rfl | ho
    · simp only [hm, ↓reduceIte]; exact min_le_right _ _
    · have := foldr_step_le tbl m os ho hm
      split_ifs
      · exact (min_le_left _ _).trans this
      · exact this

theorem minTbl_le {Wd c : ℕ} :
    ∀ (pqs : List (ℤ × ℤ)), (∀ pq ∈ pqs, |pq.1| ≤ c ∧ |pq.2| ≤ c) →
      ((pqs.map (pairOf c)).map Prod.fst).sum < Wd →
      (minTbl Wd c (pqs.map fun pq => pq.1 - pq.2)).getD
        ((pqs.map (pairOf c)).map Prod.fst).sum INF ≤ ((pqs.map (pairOf c)).map Prod.snd).sum
  | [], _, h => by
    simp only [List.map_nil, List.sum_nil] at h ⊢
    rw [minTbl, getD_map_range _ _ h]; simp
  | pq :: pqs, hb, h => by
    simp only [List.map_cons, List.sum_cons] at h ⊢
    rw [minTbl, stepMin, getD_map_range _ _ h]
    have hb0 := hb pq List.mem_cons_self
    refine (foldr_step_le _ _ _ (mem_opts hb0.1 hb0.2) (Nat.le_add_right _ _)).trans ?_
    rw [Nat.add_sub_cancel_left, add_comm _ (pairOf c pq).2]
    exact Nat.add_le_add_left
      (minTbl_le (Wd := Wd) pqs (fun x hx => hb x (List.mem_cons_of_mem _ hx)) (by omega)) _

/-- `Σ col · W`. -/
def colSum (col W : List ℤ) : ℤ := (List.zipWith (· * ·) col W).sum

/-- `xs ≤ ys` entrywise (`ys` at least as long). -/
def allLe : List ℕ → List ℕ → Bool
  | [], _ => true
  | a :: as, b :: bs => decide (a ≤ b) && allLe as bs
  | _ :: _, [] => false

theorem allLe_get : ∀ (xs ys : List ℕ), allLe xs ys = true → ∀ i < xs.length,
    xs.getD i 0 ≤ ys.getD i INF
  | [], _, _, i, hi => absurd hi (by simp)
  | a :: as, [], h, _, _ => by simp [allLe] at h
  | a :: as, b :: bs, h, i, hi => by
    simp only [allLe, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases i with _ | i
    · simpa using h.1
    · simpa using allLe_get as bs h.2 i (by simpa using hi)

/-- One spectrum `W`: unless `R ∤ S·W`, `T[m][h] ≤` the least cost of mass `m`. -/
def sliceBody (R c : ℕ) (S : List (List ℤ)) (T : List (List ℕ)) (W : List ℤ) : Bool :=
  !((S.map (colSum · W)).all fun x => x % (R : ℤ) == 0 && decide (|x| ≤ 2 * c * R)) ||
    allLe ((List.range (4 * c * R + 1)).map fun m => tget T m (W.countP (· != 0)))
      (minTbl (4 * c * R + 1) c ((S.map (colSum · W)).map (· / (R : ℤ))))

/-- `sliceBody` on every spectrum extending `pre`. -/
def sliceCheckP (R c : ℕ) (E : ℤ) (S : List (List ℤ)) (T : List (List ℕ)) (pre : List ℤ) :
    Bool :=
  (spectra E (R - pre.length)).all fun w => sliceBody R c S T (pre ++ w)

/-- `sliceBody` holds on every spectrum extending `pre`. -/
def PrefOK (R c : ℕ) (E : ℤ) (S : List (List ℤ)) (T : List (List ℕ)) (pre : List ℤ) : Prop :=
  ∀ w : List ℤ, w.length = R - pre.length → (∀ x ∈ w, x = 0 ∨ x = E ∨ x = -E) →
    sliceBody R c S T (pre ++ w) = true

theorem prefOK_of_check {R c : ℕ} {E : ℤ} {S : List (List ℤ)} {T : List (List ℕ)}
    {pre : List ℤ} (h : sliceCheckP R c E S T pre = true) : PrefOK R c E S T pre :=
  fun w hl hw => List.all_eq_true.1 h w (hl ▸ mem_spectra w hw)

theorem prefOK_split {R c : ℕ} {E : ℤ} {S : List (List ℤ)} {T : List (List ℕ)}
    {pre : List ℤ} (hlt : pre.length < R) (h0 : PrefOK R c E S T (pre ++ [0]))
    (h1 : PrefOK R c E S T (pre ++ [E])) (h2 : PrefOK R c E S T (pre ++ [-E])) :
    PrefOK R c E S T pre := by
  intro w hl hw
  rcases w with _ | ⟨x, w⟩
  · simp at hl; omega
  have hl' : w.length = R - (pre ++ [x]).length := by simp at hl ⊢; omega
  have hw' : ∀ y ∈ w, y = 0 ∨ y = E ∨ y = -E := fun y hy => hw y (List.mem_cons_of_mem _ hy)
  rw [show pre ++ x :: w = (pre ++ [x]) ++ w by simp]
  rcases hw x List.mem_cons_self with rfl | rfl | rfl
  · exact h0 w hl' hw'
  · exact h1 w hl' hw'
  · exact h2 w hl' hw'

theorem pairOf_fst_le {c : ℕ} {pq : ℤ × ℤ} (h : |pq.1| ≤ c ∧ |pq.2| ≤ c) :
    (pairOf c pq).1 ≤ 4 * c := by
  rw [abs_le, abs_le] at h; simp only [pairOf]; omega

theorem sum_fst_le {c : ℕ} :
    ∀ (pqs : List (ℤ × ℤ)), (∀ pq ∈ pqs, |pq.1| ≤ c ∧ |pq.2| ≤ c) →
      ((pqs.map (pairOf c)).map Prod.fst).sum ≤ 4 * c * pqs.length
  | [], _ => by simp
  | pq :: pqs, hb => by
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := pairOf_fst_le (hb pq List.mem_cons_self)
    have := sum_fst_le pqs fun x hx => hb x (List.mem_cons_of_mem _ hx)
    rw [mul_add]; omega

/-- A slice with spectrum `W` (values `0, ±E`) and `S·W = R (P − Q)`: `T[mass][h] ≤ cost`. -/
theorem slice_le {R c : ℕ} (hR : 0 < R) {E : ℤ} {S : List (List ℤ)} {T : List (List ℕ)}
    (hchk : PrefOK R c E S T []) {W : List ℤ} (hW : ∀ x ∈ W, x = 0 ∨ x = E ∨ x = -E)
    (hWl : W.length = R) {pqs : List (ℤ × ℤ)} (hl : pqs.length = R)
    (hb : ∀ pq ∈ pqs, |pq.1| ≤ c ∧ |pq.2| ≤ c)
    (hinv : S.map (colSum · W) = pqs.map fun pq => (R : ℤ) * (pq.1 - pq.2)) :
    tget T ((pqs.map (pairOf c)).map Prod.fst).sum (W.countP (· != 0)) ≤
      ((pqs.map (pairOf c)).map Prod.snd).sum := by
  have h1 := hchk W (by simpa using hWl) hW
  rw [List.nil_append, sliceBody, hinv] at h1
  have hdiv : ((pqs.map fun pq => (R : ℤ) * (pq.1 - pq.2)).all fun x =>
      x % (R : ℤ) == 0 && decide (|x| ≤ 2 * c * R)) = true := by
    simp only [List.all_eq_true, List.mem_map, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    rintro x ⟨pq, hpq, rfl⟩
    refine ⟨Int.mul_emod_right _ _, ?_⟩
    have h := hb pq hpq
    rw [abs_le, abs_le] at h
    have hR0 : (0 : ℤ) ≤ R := by positivity
    rw [abs_le]
    constructor <;> nlinarith [h.1.1, h.1.2, h.2.1, h.2.2]
  rw [hdiv, Bool.not_true, Bool.false_or] at h1
  have hlt : ((pqs.map (pairOf c)).map Prod.fst).sum < 4 * c * R + 1 := by
    have := sum_fst_le pqs hb; rw [hl] at this; omega
  have h2 := allLe_get _ _ h1 _ (by rw [List.length_map, List.length_range]; exact hlt)
  rw [getD_map_range _ _ hlt] at h2
  have hq : ((pqs.map fun pq => (R : ℤ) * (pq.1 - pq.2)).map (· / (R : ℤ))) =
      pqs.map fun pq => pq.1 - pq.2 := by
    rw [List.map_map]
    refine List.map_congr_left fun pq _ => ?_
    exact Int.mul_ediv_cancel_left _ (by exact_mod_cast hR.ne')
  rw [hq] at h2
  exact h2.trans (minTbl_le pqs hb hlt)

/-! ### Rows -/

/-- A Lagrangian bound: `G[m] + p h ≤ T[m][h]` for every mass `m` and `h ≤ R`. -/
def lagOK (T : List (List ℕ)) (R : ℕ) (p : ℤ) (G : List ℤ) : Bool :=
  decide (0 ≤ p) && decide (p * R ≤ INF) && decide (G.length ≤ T.length) &&
    (List.range T.length).all fun m => (List.range (R + 1)).all fun h =>
      decide (G.getD m 0 + p * h ≤ tget T m h)

theorem lag_le {T : List (List ℕ)} {R : ℕ} {p : ℤ} {G : List ℤ} (h : lagOK T R p G = true)
    (m : ℕ) {k : ℕ} (hk : k ≤ R) : G.getD m 0 + p * k ≤ tget T m k := by
  simp only [lagOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨hp, hpR⟩, hGT⟩, hall⟩ := h
  by_cases hm : m < T.length
  · exact hall m hm k (by omega)
  · have h1 : tget T m k = INF := by
      simp [tget, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : T.length ≤ m)]
    have h2 : G.getD m 0 = 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : G.length ≤ m)]
    rw [h1, h2, zero_add]
    have : p * k ≤ p * R := mul_le_mul_of_nonneg_left (by exact_mod_cast hk) hp
    linarith

/-- `lagOK`, and every leaf has a negative mass or `Σ G[mⱼ] + p R > NN`. -/
def rowCheck (T : List (List ℕ)) (R c : ℕ) (E s : ℤ) (B NN : ℕ) (p : ℤ) (G : List ℤ) : Bool :=
  lagOK T R p G && (lvl E s B).all fun g =>
    !((g.map fun x => (2 * R * c : ℤ) - x).all (0 ≤ ·)) ||
      decide ((NN : ℤ) < ((g.map fun x => G.getD ((2 * R * c : ℤ) - x).toNat 0).sum + p * R))

theorem false_of_rowCheck {T : List (List ℕ)} {R c : ℕ} {E s : ℤ} {B NN : ℕ} {p : ℤ}
    {G : List ℤ} (hchk : rowCheck T R c E s B NN p G = true) {g : ℕ → ℕ → ℤ} (h0 : g 0 0 = s)
    (hstep : ∀ l < B, LevelStep E g l) {hh cost : ℕ → ℕ}
    (hM : ∀ j < 2 ^ B, 0 ≤ 2 * R * c - g B j)
    (hT : ∀ j < 2 ^ B, tget T (2 * R * c - g B j).toNat (hh j) ≤ cost j)
    (hsumh : ∑ j ∈ range (2 ^ B), hh j = R) (hcost : ∑ j ∈ range (2 ^ B), cost j ≤ NN) :
    False := by
  rw [rowCheck, Bool.and_eq_true] at hchk
  obtain ⟨hlag, hchk⟩ := hchk
  have h1 := List.all_eq_true.1 hchk _ (mem_lvl h0 B hstep)
  have hpos : (((List.range (2 ^ B)).map (g B)).map fun x => (2 * R * c : ℤ) - x).all (0 ≤ ·) =
      true := by
    simp only [List.all_eq_true, List.mem_map, List.mem_range, decide_eq_true_eq]
    rintro x ⟨y, ⟨j, hj, rfl⟩, rfl⟩
    exact hM j hj
  rw [hpos, Bool.not_true, Bool.false_or, decide_eq_true_eq, List.map_map] at h1
  have hsumZ : ((List.range (2 ^ B)).map ((fun x => G.getD ((2 * R * c : ℤ) - x).toNat 0) ∘
      g B)).sum = ∑ j ∈ range (2 ^ B), G.getD ((2 * R * c : ℤ) - g B j).toNat 0 := by
    rw [lsumZ]; rfl
  rw [hsumZ] at h1
  have hle : ∀ j ∈ range (2 ^ B), G.getD ((2 * R * c : ℤ) - g B j).toNat 0 + p * hh j ≤
      cost j := fun j hj => by
    have hk : hh j ≤ R := hsumh ▸ single_le_sum (f := hh) (fun _ _ => Nat.zero_le _) hj
    exact (lag_le hlag _ hk).trans (by exact_mod_cast hT j (mem_range.1 hj))
  have hs := sum_le_sum hle
  rw [sum_add_distrib, ← Finset.mul_sum] at hs
  have hR : ((∑ j ∈ range (2 ^ B), hh j : ℕ) : ℤ) = R := by exact_mod_cast hsumh
  push_cast at hR hs
  rw [hR] at hs
  have hc : ((∑ j ∈ range (2 ^ B), cost j : ℕ) : ℤ) ≤ NN := by exact_mod_cast hcost
  push_cast at hc
  linarith

end TwoPowerSlices

end SignedDifferenceSets

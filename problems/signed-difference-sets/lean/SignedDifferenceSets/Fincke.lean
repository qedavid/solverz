module

public import SignedDifferenceSets.Loops

/-!
# A verified Fincke–Pohst enumeration

`fpOK K W s S B fails` is `true` only if every integer `x` with
`Q(x) = ‖x B‖² + W² (Σ x B − s)² = S` has `fails (x B) = true` (`fpOK_sound`), where
`x B = Σᵢ xᵢ Bᵢ`. The kernel computes an LDLᵀ of the Gram matrix of the rows `(Bᵢ, W Σ Bᵢ)` in
`ℚ` and checks it (`ldlOK`), so `Q(x) = Σ_l D_l (x_l + Σ_{i>l} μ_{il} x_i − c_l)² + R₀`. Level `l`,
scaled by the common denominator `a_l` of its `μ_{il}` and `c_l`, is an integer `w_l`, its cost
`⌊K D_l w_l² / a_l²⌋`. The search runs over `x_{n−1}, …, x_0`, each level an interval scanned
outwards from its centre; a leaf with less than `n` left of `⌊K (S − R₀)⌋` is tested.
-/

@[expose] public section

namespace SignedDifferenceSets.Fincke

open Finset

/-! ### Lists as vectors -/

/-- `Σᵢ aᵢ bᵢ` over the shorter list. -/
def dotL : List ℤ → List ℤ → ℤ
  | a :: as, b :: bs => a * b + dotL as bs
  | _, _ => 0

theorem dotL_eq_sum : ∀ (a b : List ℤ),
    dotL a b = ∑ i ∈ range (min a.length b.length), a.getD i 0 * b.getD i 0
  | [], _ => by simp [dotL]
  | _ :: _, [] => by simp [dotL]
  | a :: as, b :: bs => by
    rw [dotL, dotL_eq_sum as bs, List.length_cons, List.length_cons, Nat.succ_min_succ,
      sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring

/-- `x b + y`, the shorter list padded with zeros. -/
def axpyL (x : ℤ) : List ℤ → List ℤ → List ℤ
  | b :: bs, y :: ys => (x * b + y) :: axpyL x bs ys
  | b :: bs, [] => (x * b) :: axpyL x bs []
  | [], ys => ys

theorem getD_axpyL (x : ℤ) : ∀ (b y : List ℤ) (k : ℕ),
    (axpyL x b y).getD k 0 = x * b.getD k 0 + y.getD k 0
  | b :: bs, y :: ys, 0 => by simp [axpyL]
  | b :: bs, y :: ys, k + 1 => by
    simp only [axpyL, List.getD_cons_succ]
    exact getD_axpyL x bs ys k
  | b :: bs, [], 0 => by simp [axpyL]
  | b :: bs, [], k + 1 => by
    simp only [axpyL, List.getD_cons_succ]
    rw [getD_axpyL x bs [] k]
    simp
  | [], ys, k => by simp [axpyL]

theorem length_axpyL (x : ℤ) : ∀ (b y : List ℤ), (axpyL x b y).length = max b.length y.length
  | b :: bs, y :: ys => by simp [axpyL, length_axpyL x bs ys, Nat.succ_max_succ]
  | b :: bs, [] => by simp [axpyL, length_axpyL x bs []]
  | [], ys => by simp [axpyL]

/-- `Σᵢ xᵢ Bᵢ`. -/
def comb : List ℤ → List (List ℤ) → List ℤ
  | x :: xs, b :: bs => axpyL x b (comb xs bs)
  | _, _ => []

theorem getD_comb : ∀ (xs : List ℤ) (B : List (List ℤ)) (k : ℕ),
    (comb xs B).getD k 0 =
      ∑ i ∈ range (min xs.length B.length), xs.getD i 0 * (B.getD i []).getD k 0
  | [], _, k => by simp [comb]
  | _ :: _, [], k => by simp [comb]
  | x :: xs, b :: bs, k => by
    rw [comb, getD_axpyL, getD_comb xs bs k, List.length_cons, List.length_cons,
      Nat.succ_min_succ, sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring

theorem length_comb {h : ℕ} : ∀ (xs : List ℤ) (B : List (List ℤ)), (∀ b ∈ B, b.length = h) →
    0 < min xs.length B.length → (comb xs B).length = h
  | [], _, _, h0 => by simp at h0
  | _ :: _, [], _, h0 => by simp at h0
  | x :: xs, b :: bs, hB, _ => by
    rw [comb, length_axpyL, hB b List.mem_cons_self]
    rcases Nat.eq_zero_or_pos (min xs.length bs.length) with h0 | h0
    · rcases xs with _ | ⟨x', xs⟩ <;> rcases bs with _ | ⟨b', bs⟩ <;> simp_all [comb]
    · rw [length_comb xs bs (fun b' hb' => hB b' (List.mem_cons_of_mem _ hb')) h0]
      simp

theorem sum_eq_range (l : List ℤ) : l.sum = ∑ k ∈ range l.length, l.getD k 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons, ih, List.length_cons, sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring

/-! ### The quadratic form -/

/-- The Gram matrix of the rows `(Bᵢ, W Σ Bᵢ)`. -/
def gram (W : ℤ) (B : List (List ℤ)) (i j : ℕ) : ℤ :=
  dotL (B.getD i []) (B.getD j []) + W * W * (B.getD i []).sum * (B.getD j []).sum

/-- `Q(x) = ‖x B‖² + W² (Σ x B − s)²` in terms of the Gram matrix. -/
theorem quad_eq_gram {h n : ℕ} {B : List (List ℤ)} (hB : ∀ b ∈ B, b.length = h)
    (hn : B.length = n) (W s : ℤ) (x : ℕ → ℤ) :
    (∑ k ∈ range h, (∑ i ∈ range n, x i * (B.getD i []).getD k 0) ^ 2) +
        W * W * (∑ k ∈ range h, ∑ i ∈ range n, x i * (B.getD i []).getD k 0 - s) ^ 2 =
      ∑ i ∈ range n, ∑ j ∈ range n, x i * x j * gram W B i j -
        2 * ∑ i ∈ range n, x i * (W * W * s * (B.getD i []).sum) + W * W * s * s := by
  have hlen : ∀ i ∈ range n, (B.getD i []).length = h := by
    intro i hi
    rw [List.getD_eq_getElem _ _ (by rw [hn]; exact mem_range.1 hi)]
    exact hB _ (List.getElem_mem _)
  obtain ⟨Bk, hBk⟩ : ∃ Bk : ℕ → ℕ → ℤ, ∀ i k, (B.getD i []).getD k 0 = Bk i k :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℤ, ∀ i, ∑ k ∈ range h, Bk i k = S i := ⟨_, fun _ => rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℕ → ℤ, ∀ i j, ∑ k ∈ range h, Bk i k * Bk j k = A i j :=
    ⟨_, fun _ _ => rfl⟩
  have hsum : ∀ i ∈ range n, (B.getD i []).sum = S i := by
    intro i hi
    rw [sum_eq_range, hlen i hi, ← hS]
    simp only [hBk]
  have hG : ∀ i ∈ range n, ∀ j ∈ range n, gram W B i j = A i j + W * W * S i * S j := by
    intro i hi j hj
    rw [gram, dotL_eq_sum, hlen i hi, hlen j hj, min_self, hsum i hi, hsum j hj, ← hA]
    simp only [hBk]
  have eG : ∑ i ∈ range n, ∑ j ∈ range n, x i * x j * gram W B i j =
      ∑ i ∈ range n, ∑ j ∈ range n, (x i * x j * A i j + W * W * (x i * S i) * (x j * S j)) :=
    sum_congr rfl fun i hi => sum_congr rfl fun j hj => by rw [hG i hi j hj]; ring
  have eu : ∑ i ∈ range n, x i * (W * W * s * (B.getD i []).sum) =
      W * W * s * ∑ i ∈ range n, x i * S i := by
    rw [mul_sum]
    exact sum_congr rfl fun i hi => by rw [hsum i hi]; ring
  have e1 : ∑ k ∈ range h, (∑ i ∈ range n, x i * (B.getD i []).getD k 0) ^ 2 =
      ∑ i ∈ range n, ∑ j ∈ range n, x i * x j * A i j := by
    simp only [hBk]
    have e : ∀ k ∈ range h, (∑ i ∈ range n, x i * Bk i k) ^ 2 =
        ∑ i ∈ range n, ∑ j ∈ range n, x i * x j * (Bk i k * Bk j k) := by
      intro k _
      rw [sq, sum_mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    rw [sum_congr rfl e, sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← hA, mul_sum]
  have e2 : ∑ k ∈ range h, ∑ i ∈ range n, x i * (B.getD i []).getD k 0 =
      ∑ i ∈ range n, x i * S i := by
    simp only [hBk]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by rw [← hS, mul_sum]
  have e3 : ∑ i ∈ range n, ∑ j ∈ range n, (x i * x j * A i j + W * W * (x i * S i) * (x j * S j)) =
      ∑ i ∈ range n, ∑ j ∈ range n, x i * x j * A i j +
        W * W * ((∑ i ∈ range n, x i * S i) * ∑ j ∈ range n, x j * S j) := by
    rw [sum_mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [e1, e2, eG, eu, e3]
  ring

/-! ### The LDLᵀ data -/

/-- Row `i`: `μ_{i0}, …, μ_{i,i−1}`, `D_i`, `c_i`. -/
abbrev LRow := List ℚ × ℚ × ℚ

/-- The empty row, for `getD`. -/
def LRow.dflt : LRow := ([], 1, 0)

/-- `Σ_l a_l b_l d_l` over the shortest list. -/
def dot3 : List ℚ → List ℚ → List ℚ → ℚ
  | a :: as, b :: bs, d :: ds => a * b * d + dot3 as bs ds
  | _, _, _ => 0

theorem dot3_eq_sum : ∀ (a b d : List ℚ), b.length ≤ a.length → b.length ≤ d.length →
    dot3 a b d = ∑ l ∈ range b.length, a.getD l 0 * b.getD l 0 * d.getD l 0
  | _, [], _, _, _ => by simp [dot3]
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, _ :: _, [], _, h => by simp at h
  | a :: as, b :: bs, d :: ds, h1, h2 => by
    rw [dot3, dot3_eq_sum as bs ds (by simpa using h1) (by simpa using h2), List.length_cons,
      sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring

/-- Candidate row `i` by the recurrences (checked afterwards by `ldlOK`). -/
def ldlRow (G : ℕ → ℕ → ℚ) (u : ℕ → ℚ) (rows : List LRow) (i : ℕ) : LRow :=
  let Ds := rows.map (·.2.1)
  let mu := rows.foldl (fun (acc : List ℚ) (r : LRow) =>
    acc ++ [(G i acc.length - dot3 acc r.1 Ds) / r.2.1]) []
  let D := G i i - dot3 mu mu Ds
  (mu, D, (u i - dot3 mu (rows.map (·.2.2)) Ds) / D)

/-- Candidate rows `0, …, n − 1`. -/
def ldlRows (n : ℕ) (G : ℕ → ℕ → ℚ) (u : ℕ → ℚ) : List LRow :=
  (List.range n).foldl (fun rows i => rows ++ [ldlRow G u rows i]) []

/-- The rows give `G_{ij} = Σ_{l ≤ j} D_l μ_{il} μ_{jl}` for `j ≤ i`,
`u_i = Σ_{l ≤ i} D_l μ_{il} c_l` and `D_i > 0` (`μ_{ii} = 1`). -/
def ldlOK (n : ℕ) (G : ℕ → ℕ → ℚ) (u : ℕ → ℚ) (R : List LRow) : Bool :=
  R.length == n &&
  (List.range n).all fun i =>
    let ri := R.getD i LRow.dflt
    let Ds := (R.take i).map (·.2.1)
    ri.1.length == i && decide (0 < ri.2.1) &&
    (List.range i).all (fun j => let rj := R.getD j LRow.dflt
        (rj.1.length == j && G i j == dot3 ri.1 rj.1 Ds + ri.1.getD j 0 * rj.2.1)) &&
    G i i == dot3 ri.1 ri.1 Ds + ri.2.1 &&
    u i == dot3 ri.1 ((R.take i).map (·.2.2)) Ds + ri.2.1 * ri.2.2

/-- `μ_{il}` as a function: `1` on the diagonal, `0` above it. -/
def muF (R : List LRow) (i l : ℕ) : ℚ :=
  if l < i then (R.getD i LRow.dflt).1.getD l 0 else if l = i then 1 else 0

/-- `D_l`. -/
def DF (R : List LRow) (l : ℕ) : ℚ := (R.getD l LRow.dflt).2.1

/-- `c_l`. -/
def cF (R : List LRow) (l : ℕ) : ℚ := (R.getD l LRow.dflt).2.2

theorem getD_map_take {f : LRow → ℚ} {R : List LRow} {i l : ℕ} (hl : l < i) (hi : i ≤ R.length) :
    ((R.take i).map f).getD l 0 = f (R.getD l LRow.dflt) := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_take,
    List.getD_eq_getElem _ _ (by omega)]

theorem sum_muF_split {R : List LRow} {n j : ℕ} (hj : j < n) (f : ℕ → ℚ) :
    ∑ l ∈ range n, f l * muF R j l =
      ∑ l ∈ range j, f l * (R.getD j LRow.dflt).1.getD l 0 + f j := by
  have : ∀ l ∈ range n, f l * muF R j l =
      (if l < j then f l * (R.getD j LRow.dflt).1.getD l 0 else 0) + if l = j then f l else 0 := by
    intro l _
    unfold muF
    by_cases h1 : l < j
    · simp [h1, show l ≠ j by omega]
    · by_cases h2 : l = j
      · simp [h2]
      · simp [h1, h2]
  rw [sum_congr rfl this, sum_add_distrib, sum_ite_eq', ite_eq_left (mem_range.2 hj), ← sum_filter]
  congr 1
  refine sum_congr ?_ fun _ _ => rfl
  ext l; simp only [mem_filter, mem_range]; omega

/-- What `ldlOK` gives, as functions. -/
theorem ldlOK_spec {n : ℕ} {G : ℕ → ℕ → ℚ} {u : ℕ → ℚ} {R : List LRow}
    (h : ldlOK n G u R = true) :
    R.length = n ∧ (∀ l < n, 0 < DF R l) ∧
      (∀ i < n, ∀ j ≤ i, G i j = ∑ l ∈ range n, DF R l * muF R i l * muF R j l) ∧
      ∀ i < n, u i = ∑ l ∈ range n, DF R l * muF R i l * cF R l := by
  simp only [ldlOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  obtain ⟨hlen, hrows⟩ := h
  have hrow (i : ℕ) (hi : i < n) := hrows i hi
  refine ⟨hlen, fun l hl => (hrow l hl).1.1.1.2, fun i hi j hj => ?_, fun i hi => ?_⟩
  · obtain ⟨⟨⟨⟨hli, -⟩, hoff⟩, hdiag⟩, -⟩ := hrow i hi
    have hswap : ∀ l ∈ range n, DF R l * muF R i l * muF R j l =
        (DF R l * muF R i l) * muF R j l := fun _ _ => rfl
    rw [sum_congr rfl hswap, sum_muF_split (by omega)]
    rcases Nat.lt_or_ge j i with hji | hji
    · obtain ⟨hlj, hG⟩ := hoff j hji
      rw [hG, dot3_eq_sum _ _ _ (by rw [hlj, hli]; omega)
        (by rw [List.length_map, List.length_take, hlj]; omega), hlj]
      have e1 : ∀ l ∈ range j, (R.getD i LRow.dflt).1.getD l 0 *
          (R.getD j LRow.dflt).1.getD l 0 * ((R.take i).map (·.2.1)).getD l 0 =
          DF R l * muF R i l * (R.getD j LRow.dflt).1.getD l 0 := by
        intro l hl
        rw [mem_range] at hl
        rw [getD_map_take (by omega) (by omega)]
        simp only [DF, muF, ite_eq_left (show l < i by omega)]
        ring
      rw [sum_congr rfl e1]
      simp only [DF, muF, ite_eq_left hji]
      ring
    · have hji' : j = i := by omega
      subst hji'
      rw [hdiag, dot3_eq_sum _ _ _ le_rfl (by rw [List.length_map, List.length_take, hli]; omega),
        hli]
      have e1 : ∀ l ∈ range j, (R.getD j LRow.dflt).1.getD l 0 *
          (R.getD j LRow.dflt).1.getD l 0 * ((R.take j).map (·.2.1)).getD l 0 =
          DF R l * muF R j l * (R.getD j LRow.dflt).1.getD l 0 := by
        intro l hl
        rw [mem_range] at hl
        rw [getD_map_take hl (by omega)]
        simp only [DF, muF, ite_eq_left hl]
        ring
      rw [sum_congr rfl e1]
      simp [DF, muF]
  · obtain ⟨⟨⟨⟨hli, -⟩, -⟩, -⟩, hu⟩ := hrow i hi
    rw [hu, dot3_eq_sum _ _ _ (by rw [List.length_map, List.length_take, hli]; omega)
      (Nat.le_of_eq (by simp))]
    have hswap : ∀ l ∈ range n, DF R l * muF R i l * cF R l =
        (DF R l * cF R l) * muF R i l := fun _ _ => by ring
    rw [sum_congr rfl hswap, sum_muF_split hi]
    simp only [List.length_map, List.length_take, hlen, min_eq_left hi.le]
    have e1 : ∀ l ∈ range i, (R.getD i LRow.dflt).1.getD l 0 *
        ((R.take i).map (·.2.2)).getD l 0 * ((R.take i).map (·.2.1)).getD l 0 =
        DF R l * cF R l * (R.getD i LRow.dflt).1.getD l 0 := by
      intro l hl
      rw [mem_range] at hl
      rw [getD_map_take hl (by omega), getD_map_take hl (by omega)]
      simp only [DF, cF]
      ring
    rw [sum_congr rfl e1]
    simp only [DF, cF]

/-- Completing the squares: the identity behind every Fincke–Pohst bound. -/
theorem quad_identity {n : ℕ} {G : ℕ → ℕ → ℚ} {u : ℕ → ℚ} {D c : ℕ → ℚ} {μ : ℕ → ℕ → ℚ}
    (hG : ∀ i < n, ∀ j < n, G i j = ∑ l ∈ range n, D l * μ i l * μ j l)
    (hu : ∀ i < n, u i = ∑ l ∈ range n, D l * μ i l * c l) (tt : ℚ) (x : ℕ → ℚ) :
    ∑ i ∈ range n, ∑ j ∈ range n, x i * x j * G i j - 2 * ∑ i ∈ range n, x i * u i + tt =
      ∑ l ∈ range n, D l * (∑ i ∈ range n, μ i l * x i - c l) ^ 2 +
        (tt - ∑ l ∈ range n, D l * c l ^ 2) := by
  have e1 : ∑ i ∈ range n, ∑ j ∈ range n, x i * x j * G i j =
      ∑ l ∈ range n, D l * (∑ i ∈ range n, μ i l * x i) ^ 2 := by
    rw [sum_congr rfl fun i hi => sum_congr rfl fun j hj => by
      rw [hG i (mem_range.1 hi) j (mem_range.1 hj)]]
    have e : ∀ l ∈ range n, D l * (∑ i ∈ range n, μ i l * x i) ^ 2 =
        ∑ i ∈ range n, ∑ j ∈ range n, x i * x j * (D l * μ i l * μ j l) := by
      intro l _
      rw [sq, sum_mul_sum, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    rw [sum_congr rfl e]
    symm
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
  have e2 : ∑ i ∈ range n, x i * u i =
      ∑ l ∈ range n, D l * (∑ i ∈ range n, μ i l * x i) * c l := by
    rw [sum_congr rfl fun i hi => by rw [hu i (mem_range.1 hi)]]
    have e : ∀ l ∈ range n, D l * (∑ i ∈ range n, μ i l * x i) * c l =
        ∑ i ∈ range n, x i * (D l * μ i l * c l) := by
      intro l _
      rw [mul_sum, sum_mul]
      exact sum_congr rfl fun i _ => by ring
    rw [sum_congr rfl e, sum_comm]
    exact sum_congr rfl fun i _ => by rw [mul_sum]
  rw [e1, e2]
  have e3 : ∀ l ∈ range n, D l * (∑ i ∈ range n, μ i l * x i - c l) ^ 2 =
      D l * (∑ i ∈ range n, μ i l * x i) ^ 2 - 2 * (D l * (∑ i ∈ range n, μ i l * x i) * c l) +
        D l * c l ^ 2 := fun _ _ => by ring
  rw [sum_congr rfl e3, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  ring

/-! ### Integer levels -/

/-- Level `l`: `w = a x_l + Σ tailₜ x_{l+1+t} − g` costs `⌊num w² / den⌋`. -/
structure Level where
  a : ℤ
  tail : List ℤ
  g : ℤ
  num : ℤ
  den : ℤ
  deriving DecidableEq

/-- A level that `getD` falls back to. -/
def Level.dflt : Level := ⟨1, [], 0, 0, 1⟩

/-- `μ_{l+1+t, l}` for `t < n − l − 1`. -/
def colOf (n : ℕ) (R : List LRow) (l : ℕ) : List ℚ :=
  (List.range (n - l - 1)).map fun t => (R.getD (l + 1 + t) LRow.dflt).1.getD l 0

/-- Level `l` scaled by the common denominator of its `μ` and `c`, costs times `K`. -/
def levelOf (K n : ℕ) (R : List LRow) (l : ℕ) : Level :=
  let col := colOf n R l
  let a : ℤ := (col.foldl (fun (acc : ℕ) (m : ℚ) => Nat.lcm acc m.den) (cF R l).den : ℕ)
  let om : ℚ := DF R l / ((a : ℚ) * a)
  ⟨a, col.map fun (m : ℚ) => (m * a).num, (cF R l * a).num, K * om.num, om.den⟩

/-- The scaling is exact. -/
def levelOK (n : ℕ) (R : List LRow) (l : ℕ) (L : Level) : Bool :=
  decide (0 < L.a) && (colOf n R l).all (fun m => (m * L.a).den == 1) &&
    (cF R l * L.a).den == 1

/-- `⌊num w² / den⌋`. -/
def cost (L : Level) (w : ℤ) : ℤ := (L.num * (w * w)) / L.den

theorem cost_nonneg {L : Level} (h1 : 0 ≤ L.num) (h2 : 0 < L.den) (w : ℤ) : 0 ≤ cost L w :=
  Int.ediv_nonneg (mul_nonneg h1 (mul_self_nonneg w)) h2.le

theorem cost_mono {L : Level} (h1 : 0 ≤ L.num) (h2 : 0 < L.den) {w w' : ℤ}
    (h : w * w ≤ w' * w') : cost L w ≤ cost L w' :=
  Int.ediv_le_ediv h2 (mul_le_mul_of_nonneg_left h h1)

/-! ### The search -/

/-- Scan `v, v + 1, …` until the cost exceeds `bud`; `child` on each. -/
def scanUp (child : ℤ → Bool) (cst : ℤ → ℤ) (bud : ℤ) : ℕ → ℤ → Bool
  | 0, _ => false
  | fuel + 1, v => if bud < cst v then true else child v && scanUp child cst bud fuel (v + 1)

/-- Scan `v, v − 1, …` until the cost exceeds `bud`; `child` on each. -/
def scanDown (child : ℤ → Bool) (cst : ℤ → ℤ) (bud : ℤ) : ℕ → ℤ → Bool
  | 0, _ => false
  | fuel + 1, v => if bud < cst v then true else child v && scanDown child cst bud fuel (v - 1)

theorem scanUp_sound {child : ℤ → Bool} {cst : ℤ → ℤ} {bud : ℤ} :
    ∀ (fuel : ℕ) (v0 : ℤ), scanUp child cst bud fuel v0 = true →
      (∀ v w, v0 ≤ v → v ≤ w → cst v ≤ cst w) → ∀ v, v0 ≤ v → cst v ≤ bud → child v = true
  | 0, _, h, _, _, _, _ => by simp [scanUp] at h
  | fuel + 1, v0, h, hm, v, hv, hb => by
    simp only [scanUp] at h
    split_ifs at h with hc
    · exact absurd (hm v0 v le_rfl hv) (by omega)
    · simp only [Bool.and_eq_true] at h
      rcases eq_or_lt_of_le hv with rfl | hv'
      · exact h.1
      · exact scanUp_sound fuel (v0 + 1) h.2 (fun a b ha hab => hm a b (by omega) hab) v
          (by omega) hb

theorem scanDown_sound {child : ℤ → Bool} {cst : ℤ → ℤ} {bud : ℤ} :
    ∀ (fuel : ℕ) (v0 : ℤ), scanDown child cst bud fuel v0 = true →
      (∀ v w, v ≤ w → w ≤ v0 → cst w ≤ cst v) → ∀ v, v ≤ v0 → cst v ≤ bud → child v = true
  | 0, _, h, _, _, _, _ => by simp [scanDown] at h
  | fuel + 1, v0, h, hm, v, hv, hb => by
    simp only [scanDown] at h
    split_ifs at h with hc
    · exact absurd (hm v v0 hv le_rfl) (by omega)
    · simp only [Bool.and_eq_true] at h
      rcases eq_or_lt_of_le hv with rfl | hv'
      · exact h.1
      · exact scanDown_sound fuel (v0 - 1) h.2 (fun a b hab hb' => hm a b hab (by omega)) v
          (by omega) hb

/-- The scans stop for good: a generous constant (running out only makes the check fail). -/
def fuel : ℕ := 1000000

/-- The search below level `l`: `xs = [x_l, …, x_{n−1}]` chosen, `bud` left; level `l' < l`
picks `x_{l'}` with `cost ≤ bud`, scanning up from the centre `−⌊base / a⌋` and down from below
it. At the bottom, `leaf [x_0, …, x_{n−1}] bud`. -/
def fpGo (leaf : List ℤ → ℤ → Bool) (lv : List Level) : ℕ → List ℤ → ℤ → Bool
  | 0, xs, bud => leaf xs bud
  | l + 1, xs, bud =>
    let L := lv.getD l Level.dflt
    let base := dotL L.tail xs - L.g
    let x0 := -(base / L.a)
    let cst := fun v => cost L (L.a * v + base)
    let child := fun v => fpGo leaf lv l (v :: xs) (bud - cst v)
    scanUp child cst bud fuel x0 && scanDown child cst bud fuel (x0 - 1)

/-- `[x_l, …, x_{n−1}]`. -/
def sfx (x : ℕ → ℤ) (n l : ℕ) : List ℤ := (List.range (n - l)).map fun t => x (l + t)

theorem sfx_succ (x : ℕ → ℤ) {n l : ℕ} (hl : l < n) : x l :: sfx x n (l + 1) = sfx x n l := by
  apply List.ext_getElem
  · simp only [sfx, List.length_cons, List.length_map, List.length_range]
    omega
  · intro i h1 h2
    cases i with
    | zero => simp only [sfx, List.getElem_cons_zero, List.getElem_map, List.getElem_range,
        Nat.add_zero]
    | succ i =>
      simp only [sfx, List.getElem_cons_succ, List.getElem_map, List.getElem_range]
      congr 1
      omega

/-- Level `l'`'s integer `w` at `x`. -/
def wOf (lv : List Level) (n : ℕ) (x : ℕ → ℤ) (l : ℕ) : ℤ :=
  (lv.getD l Level.dflt).a * x l + dotL (lv.getD l Level.dflt).tail (sfx x n (l + 1)) -
    (lv.getD l Level.dflt).g

theorem fpGo_sound {leaf : List ℤ → ℤ → Bool} {lv : List Level} {n : ℕ}
    (hlv : ∀ l < n, 0 < (lv.getD l Level.dflt).a ∧ 0 ≤ (lv.getD l Level.dflt).num ∧
      0 < (lv.getD l Level.dflt).den) (x : ℕ → ℤ) :
    ∀ l ≤ n, ∀ bud : ℤ, fpGo leaf lv l (sfx x n l) bud = true →
      ∑ l' ∈ range l, cost (lv.getD l' Level.dflt) (wOf lv n x l') ≤ bud →
      leaf (sfx x n 0) (bud - ∑ l' ∈ range l, cost (lv.getD l' Level.dflt) (wOf lv n x l')) = true
  | 0, _, bud, h, _ => by simpa [fpGo] using h
  | l + 1, hl, bud, h, hb => by
    obtain ⟨ha, hnum, hden⟩ := hlv l (by omega)
    set L := lv.getD l Level.dflt with hL
    set base := dotL L.tail (sfx x n (l + 1)) - L.g with hbase
    have hcost0 : ∀ l' ∈ range l, 0 ≤ cost (lv.getD l' Level.dflt) (wOf lv n x l') := by
      intro l' hl'
      obtain ⟨-, h1, h2⟩ := hlv l' (by rw [mem_range] at hl'; omega)
      exact cost_nonneg h1 h2 _
    rw [sum_range_succ] at hb ⊢
    have hw : wOf lv n x l = L.a * x l + base := by simp only [wOf, hL, hbase]; ring
    have hrest := sum_nonneg hcost0
    have hcl : cost L (L.a * x l + base) ≤ bud := by rw [← hw]; linarith
    simp only [fpGo, ← hL, ← hbase, Bool.and_eq_true] at h
    set x0 := -(base / L.a)
    have hx0 : 0 ≤ L.a * x0 + base ∧ L.a * x0 + base < L.a := by
      have h1 := Int.emod_nonneg base ha.ne'
      have h2 := Int.emod_lt_of_pos base ha
      have h3 := Int.emod_def base L.a
      constructor <;> simp only [x0] <;> nlinarith
    have hchild : fpGo leaf lv l (x l :: sfx x n (l + 1)) (bud - cost L (L.a * x l + base)) =
        true := by
      rcases le_or_gt x0 (x l) with hxl | hxl
      · refine scanUp_sound fuel x0 h.1 (fun v w hv hvw => cost_mono hnum hden ?_) (x l) hxl hcl
        have h1 := mul_le_mul_of_nonneg_left hv ha.le
        have h2 := mul_le_mul_of_nonneg_left hvw ha.le
        exact mul_self_le_mul_self (by linarith [hx0.1]) (by linarith)
      · refine scanDown_sound fuel (x0 - 1) h.2 (fun v w hvw hw0 => cost_mono hnum hden ?_) (x l)
          (by omega) hcl
        have h1 := mul_le_mul_of_nonneg_left hw0 ha.le
        have h2 := mul_le_mul_of_nonneg_left hvw ha.le
        have h3 : L.a * w + base < 0 := by nlinarith [hx0.2]
        have h4 := mul_self_le_mul_self (neg_nonneg.2 h3.le) (neg_le_neg (by linarith : L.a * v +
          base ≤ L.a * w + base))
        simpa only [neg_mul_neg] using h4
    rw [sfx_succ x (by omega)] at hchild
    have := fpGo_sound hlv x l (by omega) _ hchild (by rw [← hw]; linarith)
    rw [← hw] at this
    rwa [show bud - cost L (wOf lv n x l) -
        ∑ l' ∈ range l, cost (lv.getD l' Level.dflt) (wOf lv n x l') =
        bud - (∑ l' ∈ range l, cost (lv.getD l' Level.dflt) (wOf lv n x l') +
          cost L (wOf lv n x l)) by ring] at this

/-! ### The check and its soundness -/

/-- `u_i = W² s Σ Bᵢ`. -/
def uOf (W s : ℤ) (B : List (List ℤ)) (i : ℕ) : ℤ := W * W * s * (B.getD i []).sum

/-- The Gram matrix in `ℚ`. -/
def gramQ (W : ℤ) (B : List (List ℤ)) (i j : ℕ) : ℚ := gram W B i j

/-- `u` in `ℚ`. -/
def uQ (W s : ℤ) (B : List (List ℤ)) (i : ℕ) : ℚ := uOf W s B i

/-- The levels `0, …, n − 1`. -/
def levels (K n : ℕ) (R : List LRow) : List Level := (List.range n).map (levelOf K n R)

/-- `R₀ = W² s² − Σ_l D_l c_l²`. -/
def rzero (W s : ℤ) (n : ℕ) (R : List LRow) : ℚ :=
  W * W * s * s - ((List.range n).map fun l => DF R l * cF R l * cF R l).sum

/-- `⌊K (S − R₀)⌋`. -/
def budget (K : ℕ) (W s S : ℤ) (n : ℕ) (R : List LRow) : ℤ :=
  let v : ℚ := K * (S - rzero W s n R)
  v.num / v.den

/-- A leaf with less than `n` left is tested. -/
def leafOf (n : ℕ) (B : List (List ℤ)) (fails : List ℤ → Bool) (xs : List ℤ) (bud : ℤ) : Bool :=
  decide ((n : ℤ) ≤ bud) || fails (comb xs B)

/-- Every row of `B` has `h` entries, the LDLᵀ checks, the levels are exact and the search
passes. -/
def fpOK (K : ℕ) (W s S : ℤ) (h : ℕ) (B : List (List ℤ)) (fails : List ℤ → Bool) : Bool :=
  let n := B.length
  let R := ldlRows n (gramQ W B) (uQ W s B)
  let lv := levels K n R
  B.all (·.length == h) && decide (0 < n) && ldlOK n (gramQ W B) (uQ W s B) R &&
    (List.range n).all (fun l => levelOK n R l (lv.getD l Level.dflt)) &&
    fpGo (leafOf n B fails) lv n [] (budget K W s S n R)

theorem dotL_comm : ∀ a b : List ℤ, dotL a b = dotL b a
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by rw [dotL, dotL, dotL_comm as bs, mul_comm]

theorem gram_comm (W : ℤ) (B : List (List ℤ)) (i j : ℕ) : gram W B i j = gram W B j i := by
  unfold gram; rw [dotL_comm]; ring

theorem sfx_self (x : ℕ → ℤ) (n : ℕ) : sfx x n n = [] := by simp [sfx]

theorem length_sfx (x : ℕ → ℤ) (n l : ℕ) : (sfx x n l).length = n - l := by simp [sfx]

theorem getD_sfx (x : ℕ → ℤ) {n l j : ℕ} (hj : j < n - l) :
    (sfx x n l).getD j 0 = x (l + j) := by
  rw [List.getD_eq_getElem _ _ (by rw [length_sfx]; exact hj)]
  simp [sfx]

/-- `z_l = x_l + Σ_{i>l} μ_{il} x_i`. -/
theorem sum_muF_col (R : List LRow) {n l : ℕ} (hl : l < n) (x : ℕ → ℚ) :
    ∑ i ∈ range n, muF R i l * x i =
      x l + ∑ j ∈ range (n - l - 1),
        (R.getD (l + 1 + j) LRow.dflt).1.getD l 0 * x (l + 1 + j) := by
  rw [show n = (l + 1) + (n - l - 1) by omega, sum_range_add, sum_range_succ]
  have h0 : ∑ i ∈ range l, muF R i l * x i = 0 :=
    sum_eq_zero fun i hi => by
      rw [mem_range] at hi
      simp [muF, show ¬ l < i by omega, show l ≠ i by omega]
  rw [h0, show l + 1 + (n - l - 1) - l - 1 = n - l - 1 by omega, zero_add]
  have hll : muF R l l = 1 := by simp [muF]
  rw [hll, one_mul]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [muF, ite_eq_left (by omega)]

theorem den_eq_one_cast {m : ℚ} (h : m.den = 1) : ((m.num : ℤ) : ℚ) = m :=
  Rat.coe_int_num_of_den_eq_one h

/-- Level `l`'s integer is `a_l (z_l − c_l)`. -/
theorem wOf_eq {K n : ℕ} {R : List LRow} {l : ℕ} (hl : l < n)
    (hok : levelOK n R l (levelOf K n R l) = true) (x : ℕ → ℤ) :
    (wOf (levels K n R) n x l : ℚ) =
      (levelOf K n R l).a * (∑ i ∈ range n, muF R i l * x i - cF R l) := by
  have hget : (levels K n R).getD l Level.dflt = levelOf K n R l := by
    rw [levels, List.getD_eq_getElem _ _ (by simpa using hl)]
    simp
  simp only [levelOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨_, hcol⟩, hc⟩ := hok
  rw [wOf, hget, sum_muF_col R hl]
  set L := levelOf K n R l
  have htl : L.tail.length = n - l - 1 := by simp [L, levelOf, colOf]
  rw [dotL_eq_sum, htl, length_sfx, show n - (l + 1) = n - l - 1 by omega, min_self]
  push_cast
  have hg : (L.g : ℚ) = cF R l * L.a := by
    simp only [L, levelOf]
    exact den_eq_one_cast hc
  rw [hg]
  have ht : ∀ j ∈ range (n - l - 1),
      ((L.tail.getD j 0 : ℤ) : ℚ) * ((sfx x n (l + 1)).getD j 0 : ℤ) =
      L.a * ((R.getD (l + 1 + j) LRow.dflt).1.getD l 0 * x (l + 1 + j)) := by
    intro j hj
    rw [mem_range] at hj
    have hjc : j < (colOf n R l).length := by simp [colOf]; omega
    have hm : (colOf n R l).getD j 0 = (R.getD (l + 1 + j) LRow.dflt).1.getD l 0 := by
      rw [List.getD_eq_getElem _ _ hjc]; simp [colOf]
    have htj : L.tail.getD j 0 = ((colOf n R l).getD j 0 * L.a).num := by
      simp only [L, levelOf]
      rw [List.getD_eq_getElem _ _ (by simpa using hjc), List.getD_eq_getElem _ _ hjc]
      simp
    have hden := hcol _ (List.getElem_mem hjc)
    rw [← List.getD_eq_getElem _ 0 hjc] at hden
    rw [htj, den_eq_one_cast hden, hm, getD_sfx x (by omega)]
    ring
  rw [sum_congr rfl ht, ← mul_sum]
  ring

/-- The cost of a level against its exact value. -/
theorem cost_bounds {K n : ℕ} {R : List LRow} {l : ℕ} (w : ℤ) (z : ℚ)
    (hw : (w : ℚ) = (levelOf K n R l).a * z) (ha : 0 < (levelOf K n R l).a) :
    (cost (levelOf K n R l) w : ℚ) ≤ K * DF R l * z ^ 2 ∧
      K * DF R l * z ^ 2 < cost (levelOf K n R l) w + 1 := by
  set L := levelOf K n R l
  set a : ℤ := ↑((colOf n R l).foldl (fun (acc : ℕ) (m : ℚ) => Nat.lcm acc m.den) (cF R l).den)
  have hLa : L.a = a := rfl
  set om : ℚ := DF R l / ((a : ℚ) * a)
  have hnum : L.num = K * om.num := rfl
  have hden : L.den = om.den := rfl
  have ha' : (0 : ℚ) < a := by rw [hLa] at ha; exact_mod_cast ha
  have hdpos : (0 : ℤ) < L.den := by rw [hden]; exact_mod_cast om.den_pos
  have hkey : ((L.num * (w * w) : ℤ) : ℚ) / L.den = K * DF R l * z ^ 2 := by
    rw [hnum, hden]
    push_cast
    rw [show (K : ℚ) * om.num * (w * w) / om.den = K * (om.num / om.den) * (w * w) by ring,
      Rat.num_div_den, hw, hLa]
    simp only [om]
    have ha0 : (a : ℚ) ≠ 0 := ha'.ne'
    field_simp
  have h1 := Int.ediv_mul_le (L.num * (w * w)) hdpos.ne'
  have h2 := Int.lt_ediv_add_one_mul_self (L.num * (w * w)) hdpos
  have hd' : (0 : ℚ) < L.den := by exact_mod_cast hdpos
  rw [← hkey]
  constructor
  · rw [le_div_iff₀ hd']
    unfold cost
    exact_mod_cast h1
  · rw [div_lt_iff₀ hd']
    unfold cost
    exact_mod_cast h2

theorem listSum_range (f : ℕ → ℚ) (n : ℕ) : ((List.range n).map f).sum = ∑ l ∈ range n, f l := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]
    simp

theorem floor_eq (v : ℚ) : v.num / (v.den : ℤ) = ⌊v⌋ := by
  rw [Rat.floor_def']

theorem fpOK_sound {K : ℕ} {W s S : ℤ} {h : ℕ} {B : List (List ℤ)} {fails : List ℤ → Bool}
    (hok : fpOK K W s S h B fails = true) (x : ℕ → ℤ)
    (hQ : (∑ k ∈ range h, (∑ i ∈ range B.length, x i * (B.getD i []).getD k 0) ^ 2) +
        W * W * (∑ k ∈ range h, ∑ i ∈ range B.length, x i * (B.getD i []).getD k 0 - s) ^ 2 =
          S) :
    fails (comb (sfx x B.length 0) B) = true := by
  simp only [fpOK, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.mem_range] at hok
  obtain ⟨⟨⟨⟨hB, hn0⟩, hldl⟩, hlev⟩, hgo⟩ := hok
  generalize hn : B.length = n at *
  generalize hR : ldlRows n (gramQ W B) (uQ W s B) = R at *
  obtain ⟨hRlen, hDpos, hG, hu⟩ := ldlOK_spec hldl
  have hget : ∀ l < n, (levels K n R).getD l Level.dflt = levelOf K n R l := by
    intro l hl
    rw [List.getD_eq_getElem _ _ (by simpa [levels] using hl)]
    simp [levels]
  have hlevl : ∀ l < n, levelOK n R l (levelOf K n R l) = true := fun l hl => by
    rw [← hget l hl]; exact hlev l hl
  have hapos : ∀ l < n, 0 < (levelOf K n R l).a := fun l hl => by
    have := hlevl l hl
    simp only [levelOK, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1.1
  -- the identity
  have hG' : ∀ i < n, ∀ j < n, gramQ W B i j = ∑ l ∈ range n, DF R l * muF R i l * muF R j l := by
    intro i hi j hj
    rcases le_total j i with hji | hij
    · exact hG i hi j hji
    · rw [show gramQ W B i j = gramQ W B j i by simp only [gramQ]; rw [gram_comm], hG j hj i hij]
      exact sum_congr rfl fun l _ => by ring
  have hid := quad_identity hG' hu ((W : ℚ) * W * s * s) (fun i => (x i : ℚ))
  have hq := quad_eq_gram (h := h) (n := n) hB hn W s x
  rw [hQ] at hq
  have hq' : (S : ℚ) = ∑ i ∈ range n, ∑ j ∈ range n, (x i : ℚ) * x j * gramQ W B i j -
      2 * ∑ i ∈ range n, (x i : ℚ) * uQ W s B i + (W : ℚ) * W * s * s := by
    rw [hq]
    simp only [gramQ, uQ, uOf]
    push_cast
    ring
  have hSq : (S : ℚ) = ∑ l ∈ range n, DF R l * (∑ i ∈ range n, muF R i l * x i - cF R l) ^ 2 +
      rzero W s n R := by
    rw [hq', hid, rzero, listSum_range]
    congr 2
    exact sum_congr rfl fun l _ => by ring
  -- costs
  have hcb : ∀ l ∈ range n, (cost ((levels K n R).getD l Level.dflt) (wOf (levels K n R) n x l) : ℚ)
      ≤ K * DF R l * (∑ i ∈ range n, muF R i l * x i - cF R l) ^ 2 ∧
      K * DF R l * (∑ i ∈ range n, muF R i l * x i - cF R l) ^ 2 <
        cost ((levels K n R).getD l Level.dflt) (wOf (levels K n R) n x l) + 1 := by
    intro l hl
    rw [mem_range] at hl
    rw [hget l hl]
    exact cost_bounds _ _ (wOf_eq hl (hlevl l hl) x) (hapos l hl)
  have hsumz : ∑ l ∈ range n, K * DF R l * (∑ i ∈ range n, muF R i l * x i - cF R l) ^ 2 =
      K * (S - rzero W s n R) := by
    rw [hSq, add_sub_cancel_right, mul_sum]
    exact sum_congr rfl fun l _ => by ring
  have hC1 : ((∑ l ∈ range n, cost ((levels K n R).getD l Level.dflt)
      (wOf (levels K n R) n x l) : ℤ) : ℚ) ≤ K * (S - rzero W s n R) := by
    rw [← hsumz]
    push_cast
    exact sum_le_sum fun l hl => (hcb l hl).1
  have hC2 : K * (S - rzero W s n R) < ((∑ l ∈ range n, cost ((levels K n R).getD l Level.dflt)
      (wOf (levels K n R) n x l) : ℤ) : ℚ) + n := by
    rw [← hsumz]
    have := sum_lt_sum_of_nonempty (nonempty_range_iff.2 (by omega)) fun l hl => (hcb l hl).2
    rw [sum_add_distrib, sum_const, card_range] at this
    push_cast
    simpa using this
  have hbud : budget K W s S n R = ⌊(K : ℚ) * (S - rzero W s n R)⌋ := Rat.floor_def'.symm
  have hCb : ∑ l ∈ range n, cost ((levels K n R).getD l Level.dflt) (wOf (levels K n R) n x l) ≤
      budget K W s S n R := by
    rw [hbud]
    exact Int.le_floor.2 hC1
  have hlvc : ∀ l < n, 0 < ((levels K n R).getD l Level.dflt).a ∧
      0 ≤ ((levels K n R).getD l Level.dflt).num ∧ 0 < ((levels K n R).getD l Level.dflt).den := by
    intro l hl
    rw [hget l hl]
    refine ⟨hapos l hl, ?_, ?_⟩
    · simp only [levelOf]
      exact mul_nonneg (by positivity) (Rat.num_nonneg.2 (div_nonneg (hDpos l hl).le
        (by positivity)))
    · simp only [levelOf]
      exact_mod_cast Rat.den_pos _
  have hleaf := fpGo_sound hlvc x n le_rfl _ (by rw [sfx_self]; exact hgo) hCb
  simp only [leafOf, Bool.or_eq_true, decide_eq_true_eq] at hleaf
  rcases hleaf with hl | hl
  · exfalso
    have hfl := Int.floor_le ((K : ℚ) * (S - rzero W s n R))
    rw [← hbud] at hfl
    have h1 : ((budget K W s S n R - ∑ l ∈ range n, cost ((levels K n R).getD l Level.dflt)
        (wOf (levels K n R) n x l) : ℤ) : ℚ) < n := by
      push_cast at hC2 ⊢
      linarith
    have h2 : budget K W s S n R - ∑ l ∈ range n, cost ((levels K n R).getD l Level.dflt)
        (wOf (levels K n R) n x l) < n := by exact_mod_cast h1
    omega
  · exact hl

/-! ### Splitting the search over declarations

The kernel keeps a declaration's reductions in memory, so a large search is split: `fpPrep`
checks the LDLᵀ once and fixes the levels `lv` and the budget as data; `fpTop` runs the top `d`
levels and leaves each node `d` levels down, prefix `xs`, to `P`; each prefix is searched in its
own declaration from the budget `pathCost` leaves it (`fpOK_of_split`). -/

/-- The cost above a prefix `xs = [x_l, …, x_{n−1}]`, as `fpGo` subtracts it. -/
def pathCost (lv : List Level) (n : ℕ) : List ℤ → ℤ
  | [] => 0
  | v :: xs =>
    cost (lv.getD (n - (xs.length + 1)) Level.dflt)
        ((lv.getD (n - (xs.length + 1)) Level.dflt).a * v +
          (dotL (lv.getD (n - (xs.length + 1)) Level.dflt).tail xs -
            (lv.getD (n - (xs.length + 1)) Level.dflt).g)) + pathCost lv n xs

/-- `fpGo`'s top `d` levels; a node `d` levels down must be in `P`. -/
def fpTop (leaf : List ℤ → ℤ → Bool) (lv : List Level) (P : List (List ℤ)) :
    ℕ → ℕ → List ℤ → ℤ → Bool
  | 0, _, xs, _ => P.contains xs
  | _ + 1, 0, xs, bud => leaf xs bud
  | d + 1, l + 1, xs, bud =>
    let L := lv.getD l Level.dflt
    let base := dotL L.tail xs - L.g
    let x0 := -(base / L.a)
    let cst := fun v => cost L (L.a * v + base)
    let child := fun v => fpTop leaf lv P d l (v :: xs) (bud - cst v)
    scanUp child cst bud fuel x0 && scanDown child cst bud fuel (x0 - 1)

theorem scanUp_mono {c1 c2 : ℤ → Bool} {cst : ℤ → ℤ} {bud : ℤ}
    (h : ∀ v, c1 v = true → c2 v = true) :
    ∀ (fuel : ℕ) (v : ℤ), scanUp c1 cst bud fuel v = true → scanUp c2 cst bud fuel v = true
  | 0, _, h0 => by simp [scanUp] at h0
  | fuel + 1, v, h0 => by
    simp only [scanUp] at h0 ⊢
    split_ifs at h0 ⊢ with hc
    · rfl
    · simp only [Bool.and_eq_true] at h0 ⊢
      exact ⟨h v h0.1, scanUp_mono h fuel (v + 1) h0.2⟩

theorem scanDown_mono {c1 c2 : ℤ → Bool} {cst : ℤ → ℤ} {bud : ℤ}
    (h : ∀ v, c1 v = true → c2 v = true) :
    ∀ (fuel : ℕ) (v : ℤ), scanDown c1 cst bud fuel v = true → scanDown c2 cst bud fuel v = true
  | 0, _, h0 => by simp [scanDown] at h0
  | fuel + 1, v, h0 => by
    simp only [scanDown] at h0 ⊢
    split_ifs at h0 ⊢ with hc
    · rfl
    · simp only [Bool.and_eq_true] at h0 ⊢
      exact ⟨h v h0.1, scanDown_mono h fuel (v - 1) h0.2⟩

/-- The top levels and the checks of the prefixes they leave give the whole search. -/
theorem fpGo_of_top {leaf : List ℤ → ℤ → Bool} {lv : List Level} {P : List (List ℤ)} {n : ℕ}
    {bud0 : ℤ}
    (hP : ∀ p ∈ P, fpGo leaf lv (n - p.length) p (bud0 - pathCost lv n p) = true) :
    ∀ (d l : ℕ) (xs : List ℤ) (bud : ℤ), l + xs.length = n → bud = bud0 - pathCost lv n xs →
      fpTop leaf lv P d l xs bud = true → fpGo leaf lv l xs bud = true
  | 0, l, xs, bud, hl, hb, h => by
    simp only [fpTop, List.contains_iff_mem] at h
    have := hP xs h
    rwa [show n - xs.length = l by omega, ← hb] at this
  | _ + 1, 0, xs, bud, _, _, h => by simpa [fpTop, fpGo] using h
  | d + 1, l + 1, xs, bud, hl, hb, h => by
    simp only [fpTop, fpGo, Bool.and_eq_true] at h ⊢
    have hc : ∀ v, fpTop leaf lv P d l (v :: xs) (bud - cost (lv.getD l Level.dflt)
        ((lv.getD l Level.dflt).a * v + (dotL (lv.getD l Level.dflt).tail xs -
          (lv.getD l Level.dflt).g))) = true →
        fpGo leaf lv l (v :: xs) (bud - cost (lv.getD l Level.dflt)
          ((lv.getD l Level.dflt).a * v + (dotL (lv.getD l Level.dflt).tail xs -
            (lv.getD l Level.dflt).g))) = true := by
      intro v hv
      refine fpGo_of_top hP d l (v :: xs) _ (by simp only [List.length_cons]; omega) ?_ hv
      rw [hb]
      simp only [pathCost]
      rw [show n - (xs.length + 1) = l by omega]
      ring
    exact ⟨scanUp_mono hc fuel _ h.1, scanDown_mono hc fuel _ h.2⟩

/-- The LDLᵀ checks, its levels are `lv` and its budget is `bud`. -/
def fpPrep (K : ℕ) (W s S : ℤ) (h : ℕ) (B : List (List ℤ)) (lv : List Level) (bud : ℤ) : Bool :=
  let n := B.length
  let R := ldlRows n (gramQ W B) (uQ W s B)
  B.all (·.length == h) && decide (0 < n) && ldlOK n (gramQ W B) (uQ W s B) R &&
    (List.range n).all (fun l => levelOK n R l (lv.getD l Level.dflt)) &&
    decide (levels K n R = lv) && decide (budget K W s S n R = bud)

/-- `fpOK` from its parts: the preparation, the top levels and every prefix left. -/
theorem fpOK_of_split {K : ℕ} {W s S : ℤ} {h : ℕ} {B : List (List ℤ)} {fails : List ℤ → Bool}
    {lv : List Level} {bud : ℤ} {P : List (List ℤ)} {d : ℕ}
    (hprep : fpPrep K W s S h B lv bud = true)
    (htop : fpTop (leafOf B.length B fails) lv P d B.length [] bud = true)
    (hP : ∀ p ∈ P, fpGo (leafOf B.length B fails) lv (B.length - p.length) p
      (bud - pathCost lv B.length p) = true) :
    fpOK K W s S h B fails = true := by
  simp only [fpPrep, Bool.and_eq_true, decide_eq_true_eq] at hprep
  obtain ⟨⟨⟨⟨⟨hB, hn⟩, hldl⟩, hlev⟩, hlv⟩, hbud⟩ := hprep
  simp only [fpOK, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨hB, hn⟩, hldl⟩, ?_⟩, ?_⟩
  · rw [hlv]; exact hlev
  · rw [hlv, hbud]
    exact fpGo_of_top hP d B.length [] bud (by simp) (by simp [pathCost]) htop

end SignedDifferenceSets.Fincke

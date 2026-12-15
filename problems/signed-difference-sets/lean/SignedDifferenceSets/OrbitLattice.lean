module

public import SignedDifferenceSets.QuotSplit

/-!
# H136: C9's orbit vector, the mod-`q` split and packed lattice closing

For `G = ZMod v`, `gcd(v, n) = 1` and a prime `q ∣ n` with `t = q` a C9 multiplier, a `t`-fixed
translate `E` of an SDS is a vector `y` on the orbits of `x ↦ t x` (`ModQSplit.RowOK`: labels,
representatives) with `|y| ≤ 1`, `Σ w y² = k`, `Σ w y = s` (`w` the orbit sizes, `wts`) and its
correlations (`okRow`). Per pair of character classes C24 gives one of two rows mod `q`
(`pairs_dvd`, through ModQSplit's constant periods); the tree `TC` branches on the pairs
(`tc_cons`, `tc_same` for a pair whose rows agree) and may close at any node (`tc_close`).

A node closes by `branchOK`: the echelon form of its rows mod `q` (`QuotSplit.rref`) gives
generators `Γ` of its lattice; `Γ = C B` is checked packed (`pk`: rows as `Σ eᵢ Xⁱ`, `X = 2^m`,
with entry bounds, `eq_of_pk`); the identity `Δ (Σ w y² + W² (Σ w y − s)²) = Σ_l Ω_l w_l² + E0` for
`y = x B` is checked as one equality of 2D packings (`colPk`, `rhsPk`, `eq_of_pk2`,
`quad_of_gram`); the search `go` lists every `x` with `Σ_l Ω_l w_l² = Δ k − E0` (exact integer
costs) and tests each against the leaf test (`bc_of_branchOK`). `not_hasSDS_of_orbLat` gives the
row. All checks run in the kernel (`decide +kernel`); certificates from `solver/orblatrows.py`.
-/

@[expose] public section

namespace SignedDifferenceSets.OrbitLattice

open Finset

/-! ### Packed vectors -/

/-- `Σᵢ lᵢ Xⁱ`. -/
def pk (X : ℤ) : List ℤ → ℤ
  | [] => 0
  | a :: as => a + X * pk X as

theorem pk_eq_sum (X : ℤ) : ∀ l : List ℤ, pk X l = ∑ i ∈ range l.length, l.getD i 0 * X ^ i
  | [] => by simp [pk]
  | a :: as => by
    rw [pk, pk_eq_sum X as, List.length_cons, sum_range_succ', mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one]
    rw [add_comm]
    congr 1
    exact sum_congr rfl fun i _ => by ring

/-- `pk X (l ++ [e])`. -/
def pke (X : ℤ) : List ℤ → ℤ → ℤ
  | [], e => e
  | a :: as, e => a + X * pke X as e

theorem pke_eq (X : ℤ) (e : ℤ) : ∀ l : List ℤ, pke X l e = pk X (l ++ [e])
  | [] => by simp [pke, pk]
  | a :: as => by simp [pke, pk, pke_eq X e as]

theorem pk_replicate_append (X : ℤ) (l : List ℤ) :
    ∀ m : ℕ, pk X (List.replicate m 0 ++ l) = X ^ m * pk X l
  | 0 => by simp
  | m + 1 => by
    rw [List.replicate_succ, List.cons_append, pk, pk_replicate_append X l m, pow_succ]
    ring

theorem abs_sum_pow_lt {X : ℤ} (hX : 0 < X) :
    ∀ (m : ℕ) (d : ℕ → ℤ), (∀ t < m, |d t| < X) → |∑ t ∈ range m, d t * X ^ t| < X ^ m
  | 0, _, _ => by simp
  | m + 1, d, h => by
    have ih := abs_sum_pow_lt hX m (fun t => d (t + 1)) fun t ht => h (t + 1) (by omega)
    have h0 := h 0 (by omega)
    have e : ∑ t ∈ range (m + 1), d t * X ^ t =
        X * ∑ t ∈ range m, d (t + 1) * X ^ t + d 0 := by
      rw [sum_range_succ', mul_sum]
      simp only [pow_zero, mul_one]
      congr 1
      exact sum_congr rfl fun t _ => by ring
    rw [e]
    set S := ∑ t ∈ range m, d (t + 1) * X ^ t
    have h2 : |S| ≤ X ^ m - 1 := Int.le_sub_one_of_lt ih
    have h3 : X * |S| ≤ X * (X ^ m - 1) := mul_le_mul_of_nonneg_left h2 hX.le
    have h4 : |d 0| ≤ X - 1 := Int.le_sub_one_of_lt h0
    calc |X * S + d 0| ≤ |X * S| + |d 0| := abs_add_le _ _
      _ = X * |S| + |d 0| := by rw [abs_mul, abs_of_pos hX]
      _ ≤ X * (X ^ m - 1) + (X - 1) := add_le_add h3 h4
      _ = X ^ (m + 1) - 1 := by ring
      _ < X ^ (m + 1) := by linarith

theorem eq_zero_of_sum_pow {X : ℤ} (hX : 0 < X) :
    ∀ (m : ℕ) (d : ℕ → ℤ), (∀ t < m, |d t| < X) → ∑ t ∈ range m, d t * X ^ t = 0 →
      ∀ t < m, d t = 0
  | 0, _, _, _, t, ht => absurd ht (by omega)
  | m + 1, d, h, hs, t, ht => by
    have e : ∑ t ∈ range (m + 1), d t * X ^ t =
        X * ∑ t ∈ range m, d (t + 1) * X ^ t + d 0 := by
      rw [sum_range_succ', mul_sum]
      simp only [pow_zero, mul_one]
      congr 1
      exact sum_congr rfl fun t _ => by ring
    rw [e] at hs
    have hd0 : d 0 = 0 :=
      Int.eq_zero_of_abs_lt_dvd ⟨-(∑ t ∈ range m, d (t + 1) * X ^ t), by linarith⟩ (h 0 (by omega))
    have hS : ∑ t ∈ range m, d (t + 1) * X ^ t = 0 := by
      rw [hd0, add_zero] at hs
      exact (mul_eq_zero.1 hs).resolve_left hX.ne'
    rcases t with _ | t
    · exact hd0
    · exact eq_zero_of_sum_pow hX m (fun t => d (t + 1)) (fun t ht => h _ (by omega)) hS t
        (by omega)

/-- Two square arrays with entries below `X / 2` packed at `X^j (X^N)^i` are equal if their
packings are. -/
theorem eq_of_pk2 {X : ℤ} (hX : 0 < X) {N : ℕ} {a b : ℕ → ℕ → ℤ}
    (ha : ∀ i < N, ∀ j < N, 2 * |a i j| < X) (hb : ∀ i < N, ∀ j < N, 2 * |b i j| < X)
    (h : ∑ i ∈ range N, ∑ j ∈ range N, a i j * X ^ j * (X ^ N) ^ i =
      ∑ i ∈ range N, ∑ j ∈ range N, b i j * X ^ j * (X ^ N) ^ i) :
    ∀ i < N, ∀ j < N, a i j = b i j := by
  have hd : ∀ i < N, ∀ j < N, |a i j - b i j| < X := by
    intro i hi j hj
    have h1 := ha i hi j hj
    have h2 := hb i hi j hj
    calc |a i j - b i j| ≤ |a i j| + |b i j| := abs_sub _ _
      _ < X := by linarith
  have hrow : ∀ i < N, |∑ j ∈ range N, (a i j - b i j) * X ^ j| < X ^ N := fun i hi =>
    abs_sum_pow_lt hX N _ fun j hj => hd i hi j hj
  have h0 : ∑ i ∈ range N, (∑ j ∈ range N, (a i j - b i j) * X ^ j) * (X ^ N) ^ i = 0 := by
    have : ∑ i ∈ range N, (∑ j ∈ range N, (a i j - b i j) * X ^ j) * (X ^ N) ^ i =
        ∑ i ∈ range N, ∑ j ∈ range N, a i j * X ^ j * (X ^ N) ^ i -
          ∑ i ∈ range N, ∑ j ∈ range N, b i j * X ^ j * (X ^ N) ^ i := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_sub_distrib, sum_mul]
      exact sum_congr rfl fun j _ => by ring
    rw [this, h, sub_self]
  have hr0 := eq_zero_of_sum_pow (pow_pos hX N) N _ hrow h0
  intro i hi j hj
  have := eq_zero_of_sum_pow hX N (fun j => a i j - b i j) (fun j hj => hd i hi j hj)
    (hr0 i hi) j hj
  linarith

/-- Lists of length `m` with entries below `X / 2` and equal packings are equal entrywise. -/
theorem eq_of_pk {X : ℤ} (hX : 0 < X) {m : ℕ} {l1 l2 : List ℤ} (h1 : l1.length = m)
    (h2 : l2.length = m) (hb1 : ∀ i < m, 2 * |l1.getD i 0| < X)
    (hb2 : ∀ i < m, 2 * |l2.getD i 0| < X) (h : pk X l1 = pk X l2) :
    ∀ i < m, l1.getD i 0 = l2.getD i 0 := by
  rw [pk_eq_sum, pk_eq_sum, h1, h2] at h
  have h0 : ∑ i ∈ range m, (l1.getD i 0 - l2.getD i 0) * X ^ i = 0 := by
    simp only [sub_mul, sum_sub_distrib, h, sub_self]
  intro i hi
  have := eq_zero_of_sum_pow hX m (fun i => l1.getD i 0 - l2.getD i 0) (fun i hi => by
    have a1 := hb1 i hi
    have a2 := hb2 i hi
    calc |l1.getD i 0 - l2.getD i 0| ≤ |l1.getD i 0| + |l2.getD i 0| := abs_sub _ _
      _ < X := by linarith) h0 i hi
  linarith

/-! ### List helpers -/

/-- `max |a|` over a list (as a natural number). -/
def mabs : List ℤ → ℕ
  | [] => 0
  | a :: as => max a.natAbs (mabs as)

theorem natAbs_le_mabs : ∀ {l : List ℤ} {a : ℤ}, a ∈ l → a.natAbs ≤ mabs l
  | b :: bs, a, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (natAbs_le_mabs h).trans (le_max_right _ _)

/-- `max |a|` over a list of lists. -/
def mabsRows : List (List ℤ) → ℕ
  | [] => 0
  | r :: rs => max (mabs r) (mabsRows rs)

theorem natAbs_le_mabsRows : ∀ {rs : List (List ℤ)} {r : List ℤ} {a : ℤ}, r ∈ rs → a ∈ r →
    a.natAbs ≤ mabsRows rs
  | s :: ss, r, a, hr, ha => by
    rcases List.mem_cons.1 hr with rfl | hr
    · exact (natAbs_le_mabs ha).trans (le_max_left _ _)
    · exact (natAbs_le_mabsRows hr ha).trans (le_max_right _ _)

theorem abs_getD_le {l : List ℤ} {M : ℕ} (h : ∀ a ∈ l, a.natAbs ≤ M) (i : ℕ) :
    |l.getD i 0| ≤ M := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : l[i]? with
  | none => simp
  | some a =>
    simp only [Option.getD_some]
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h a (List.mem_of_getElem? hi)

theorem getD_zipWith {α β γ : Type*} (f : α → β → γ) {l1 : List α} {l2 : List β} {i : ℕ}
    (d1 : α) (d2 : β) (d : γ) (h1 : i < l1.length) (h2 : i < l2.length) :
    (List.zipWith f l1 l2).getD i d = f (l1.getD i d1) (l2.getD i d2) := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_zipWith,
    List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2]

/-- `Σ |aᵢ|`. -/
def l1 : List ℤ → ℤ
  | [] => 0
  | a :: as => (a.natAbs : ℤ) + l1 as

theorem l1_nonneg : ∀ l : List ℤ, 0 ≤ l1 l
  | [] => le_rfl
  | a :: as => by have := l1_nonneg as; simp only [l1]; positivity

theorem abs_comb_le {M : ℕ} : ∀ (xs : List ℤ) (B : List (List ℤ)),
    (∀ b ∈ B, ∀ a ∈ b, a.natAbs ≤ M) → ∀ k, |(Fincke.comb xs B).getD k 0| ≤ l1 xs * M
  | [], B, _, k => by simp [Fincke.comb, l1]
  | x :: xs, [], _, k => by
    simp only [Fincke.comb, List.getD_nil, abs_zero]
    exact mul_nonneg (l1_nonneg _) (by positivity)
  | x :: xs, b :: bs, hB, k => by
    rw [Fincke.comb, Fincke.getD_axpyL, l1]
    have ih := abs_comb_le xs bs (fun b' hb' => hB b' (List.mem_cons_of_mem _ hb')) k
    have hb := abs_getD_le (hB b List.mem_cons_self) k
    calc |x * b.getD k 0 + (Fincke.comb xs bs).getD k 0|
        ≤ |x| * |b.getD k 0| + |(Fincke.comb xs bs).getD k 0| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ |x| * M + l1 xs * M := add_le_add (mul_le_mul_of_nonneg_left hb (abs_nonneg x)) ih
      _ = ((x.natAbs : ℤ) + l1 xs) * M := by rw [Int.abs_eq_natAbs]; ring

theorem pk_axpyL (X x : ℤ) : ∀ b y : List ℤ, pk X (Fincke.axpyL x b y) = x * pk X b + pk X y
  | b :: bs, y :: ys => by simp only [Fincke.axpyL, pk, pk_axpyL X x bs ys]; ring
  | b :: bs, [] => by simp only [Fincke.axpyL, pk, pk_axpyL X x bs []]; ring
  | [], ys => by simp [Fincke.axpyL, pk]

theorem pk_comb (X : ℤ) : ∀ (xs : List ℤ) (B : List (List ℤ)),
    pk X (Fincke.comb xs B) = Fincke.dotL xs (B.map (pk X))
  | [], B => by simp [Fincke.comb, Fincke.dotL, pk]
  | x :: xs, [] => by simp [Fincke.comb, Fincke.dotL, pk]
  | x :: xs, b :: bs => by
    rw [Fincke.comb, pk_axpyL, pk_comb X xs bs, List.map_cons, Fincke.dotL]

/-! ### The search with exact integer costs -/

/-- A level: `w = a x_l + Σₜ tailₜ x_{l+1+t} − g`, cost `om w²`. -/
structure Lvl where
  a : ℤ
  tail : List ℤ
  g : ℤ
  om : ℤ
  deriving DecidableEq

/-- The search, levels top first (the level of `L :: lv` is `lv.length`): `xs` the values chosen
above, `bud` the cost left. A leaf with nothing left is tested by `fails`; one with a positive
rest is off the sphere. -/
def go (fails : List ℤ → Bool) : List Lvl → List ℤ → ℤ → Bool
  | [], xs, bud => bud != 0 || fails xs
  | L :: lv, xs, bud =>
    let base := Fincke.dotL L.tail xs - L.g
    let x0 := -(base / L.a)
    let cst := fun v => L.om * ((L.a * v + base) * (L.a * v + base))
    let child := fun v => go fails lv (v :: xs) (bud - cst v)
    Fincke.scanUp child cst bud Fincke.fuel x0 &&
      Fincke.scanDown child cst bud Fincke.fuel (x0 - 1)

/-- Level `L`'s value at `x`, its level being `l`. -/
def Lvl.val (L : Lvl) (x : ℕ → ℤ) (n l : ℕ) : ℤ :=
  L.a * x l + (Fincke.dotL L.tail (Fincke.sfx x n (l + 1)) - L.g)

/-- The costs along `x`. -/
def pathCostX (x : ℕ → ℤ) (n : ℕ) : List Lvl → ℤ
  | [] => 0
  | L :: lv => L.om * (L.val x n lv.length * L.val x n lv.length) + pathCostX x n lv

theorem pathCostX_nonneg (x : ℕ → ℤ) (n : ℕ) :
    ∀ lv : List Lvl, (∀ L ∈ lv, 0 ≤ L.om) → 0 ≤ pathCostX x n lv
  | [], _ => le_rfl
  | L :: lv, h => by
    have := pathCostX_nonneg x n lv fun L' hL' => h L' (List.mem_cons_of_mem _ hL')
    have h0 := h L List.mem_cons_self
    simp only [pathCostX]
    have := mul_nonneg h0 (mul_self_nonneg (L.val x n lv.length))
    linarith

theorem go_sound {fails : List ℤ → Bool} {n : ℕ} (x : ℕ → ℤ) :
    ∀ (lv : List Lvl), (∀ L ∈ lv, 0 < L.a ∧ 0 ≤ L.om) → lv.length ≤ n →
      ∀ bud, go fails lv (Fincke.sfx x n lv.length) bud = true → pathCostX x n lv = bud →
        fails (Fincke.sfx x n 0) = true
  | [], _, _, bud, h, hb => by
    simp only [go, Bool.or_eq_true, bne_iff_ne, ne_eq, List.length_nil] at h
    simp only [pathCostX] at hb
    rcases h with h | h
    · exact absurd hb.symm h
    · exact h
  | L :: lv, hL, hlen, bud, h, hb => by
    obtain ⟨ha, hom⟩ := hL L List.mem_cons_self
    simp only [List.length_cons] at h hlen
    set l := lv.length with hl
    set base := Fincke.dotL L.tail (Fincke.sfx x n (l + 1)) - L.g with hbase
    have hrest := pathCostX_nonneg x n lv fun L' hL' => (hL L' (List.mem_cons_of_mem _ hL')).2
    have hb' : L.om * ((L.a * x l + base) * (L.a * x l + base)) + pathCostX x n lv = bud := hb
    simp only [go, ← hbase, Bool.and_eq_true] at h
    set x0 := -(base / L.a)
    have hx0 : 0 ≤ L.a * x0 + base ∧ L.a * x0 + base < L.a := by
      have h1 := Int.emod_nonneg base ha.ne'
      have h2 := Int.emod_lt_of_pos base ha
      have h3 := Int.emod_def base L.a
      constructor <;> simp only [x0] <;> nlinarith
    have hcl : L.om * ((L.a * x l + base) * (L.a * x l + base)) ≤ bud := by linarith
    have hmono : ∀ v w : ℤ,
        (L.a * v + base) * (L.a * v + base) ≤ (L.a * w + base) * (L.a * w + base) →
        L.om * ((L.a * v + base) * (L.a * v + base)) ≤
          L.om * ((L.a * w + base) * (L.a * w + base)) :=
      fun v w hvw => mul_le_mul_of_nonneg_left hvw hom
    have hchild : go fails lv (x l :: Fincke.sfx x n (l + 1))
        (bud - L.om * ((L.a * x l + base) * (L.a * x l + base))) = true := by
      rcases le_or_gt x0 (x l) with hxl | hxl
      · refine Fincke.scanUp_sound Fincke.fuel x0 h.1 (fun v w hv hvw => hmono v w ?_) (x l)
          hxl hcl
        have h1 := mul_le_mul_of_nonneg_left hv ha.le
        have h2 := mul_le_mul_of_nonneg_left hvw ha.le
        exact mul_self_le_mul_self (by linarith [hx0.1]) (by linarith)
      · refine Fincke.scanDown_sound Fincke.fuel (x0 - 1) h.2 (fun v w hvw hw0 => hmono w v ?_)
          (x l) (by omega) hcl
        have h1 := mul_le_mul_of_nonneg_left hw0 ha.le
        have h2 := mul_le_mul_of_nonneg_left hvw ha.le
        have h3 : L.a * w + base < 0 := by nlinarith [hx0.2]
        have h4 := mul_self_le_mul_self (neg_nonneg.2 h3.le) (neg_le_neg (by linarith :
          L.a * v + base ≤ L.a * w + base))
        simpa only [neg_mul_neg] using h4
    rw [Fincke.sfx_succ x (by omega)] at hchild
    exact go_sound x lv (fun L' hL' => hL L' (List.mem_cons_of_mem _ hL')) (by omega) _ hchild
      (by linarith)

/-! ### The tree of pairs -/

/-- No vector with `ok` meets the rows `acc` mod `q` and one row of every pair. -/
def TC (q : ℕ) (ok : List ℤ → Prop) (prs : List (List ℤ × List ℤ)) (acc : List (List ℤ)) :
    Prop :=
  ∀ y : List ℤ, ok y → (∀ r ∈ acc, (q : ℤ) ∣ ModQSplit.dotZ r (fun i => y.getD i 0)) →
    (∀ p ∈ prs, (q : ℤ) ∣ ModQSplit.dotZ p.1 (fun i => y.getD i 0) ∨
      (q : ℤ) ∣ ModQSplit.dotZ p.2 (fun i => y.getD i 0)) → False

theorem tc_cons {q : ℕ} {ok : List ℤ → Prop} {a b : List ℤ} {prs : List (List ℤ × List ℤ)}
    {acc : List (List ℤ)} (h1 : TC q ok prs (a :: acc)) (h2 : TC q ok prs (b :: acc)) :
    TC q ok ((a, b) :: prs) acc := by
  intro y hy hacc hprs
  have hrest : ∀ p ∈ prs, (q : ℤ) ∣ ModQSplit.dotZ p.1 (fun i => y.getD i 0) ∨
      (q : ℤ) ∣ ModQSplit.dotZ p.2 (fun i => y.getD i 0) :=
    fun p hp => hprs p (List.mem_cons_of_mem _ hp)
  rcases hprs (a, b) List.mem_cons_self with ha | hb
  · exact h1 y hy (fun r hr => (List.mem_cons.1 hr).elim (fun h => h ▸ ha) (hacc r)) hrest
  · exact h2 y hy (fun r hr => (List.mem_cons.1 hr).elim (fun h => h ▸ hb) (hacc r)) hrest

theorem tc_same {q : ℕ} {ok : List ℤ → Prop} {a : List ℤ} {prs : List (List ℤ × List ℤ)}
    {acc : List (List ℤ)} (h : TC q ok prs (a :: acc)) : TC q ok ((a, a) :: prs) acc :=
  tc_cons h h

theorem tc_close {q : ℕ} {ok : List ℤ → Prop} {prs : List (List ℤ × List ℤ)}
    {acc : List (List ℤ)} (h : TC q ok [] acc) : TC q ok prs acc :=
  fun y hy hacc _ => h y hy hacc (by simp)

/-! ### Γ = C B, packed -/

/-- `[p, p X, …, p X^{m−1}]`. -/
def pows (X : ℤ) : ℕ → ℤ → List ℤ
  | 0, _ => []
  | m + 1, p => p :: pows X m (p * X)

theorem length_pows (X : ℤ) : ∀ (m : ℕ) (p : ℤ), (pows X m p).length = m
  | 0, _ => rfl
  | m + 1, p => by simp [pows, length_pows X m]

theorem getD_pows (X : ℤ) : ∀ (m : ℕ) (p : ℤ) (i : ℕ), i < m → (pows X m p).getD i 0 = p * X ^ i
  | 0, _, _, h => absurd h (by omega)
  | m + 1, p, 0, _ => by simp [pows]
  | m + 1, p, i + 1, h => by
    simp only [pows, List.getD_cons_succ]
    rw [getD_pows X m (p * X) i (by omega), pow_succ]
    ring

/-- One pivot row's step: entry `i` loses `rowᵢ Xᵖ`. -/
def gamStep (X : ℤ) (acc : List ℤ) (pr : ℕ × List ℤ) : List ℤ :=
  List.zipWith (fun a e => a - e * X ^ pr.1) acc pr.2

/-- `Γᵢ` packed for every `i < h`: `Xⁱ (1 + q [i a pivot]) − Σ_{(p, row) ∈ E} rowᵢ Xᵖ`. -/
def gamPk (q : ℕ) (X : ℤ) (h : ℕ) (E : List (ℕ × List ℤ)) : List ℤ :=
  E.foldl (gamStep X) (List.zipWith (fun p i => p * (1 + if E.any (·.1 == i) then (q : ℤ) else 0))
    (pows X h 1) (List.range h))

theorem gamFold_spec (X : ℤ) {h : ℕ} : ∀ (E : List (ℕ × List ℤ)) (acc : List ℤ),
    acc.length = h → (∀ pr ∈ E, pr.2.length = h) →
    (E.foldl (gamStep X) acc).length = h ∧ ∀ i < h, (E.foldl (gamStep X) acc).getD i 0 =
      acc.getD i 0 - (E.map fun pr => pr.2.getD i 0 * X ^ pr.1).sum
  | [], acc, ha, _ => by simp [ha]
  | pr :: E, acc, ha, hE => by
    have hpr := hE pr List.mem_cons_self
    have hlen : (gamStep X acc pr).length = h := by simp [gamStep, ha, hpr]
    obtain ⟨ih1, ih2⟩ := gamFold_spec X E (gamStep X acc pr) hlen
      fun p hp => hE p (List.mem_cons_of_mem _ hp)
    refine ⟨ih1, fun i hi => ?_⟩
    rw [List.foldl_cons, ih2 i hi, gamStep, getD_zipWith _ 0 0 0 (by omega) (by omega),
      List.map_cons, List.sum_cons]
    ring

theorem sum_ite_mem_nodup (c : ℤ) : ∀ (L : List ℕ) (i : ℕ), L.Nodup →
    (L.map fun p => if p = i then c else 0).sum = if i ∈ L then c else 0
  | [], _, _ => by simp
  | p :: L, i, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.sum_cons, sum_ite_mem_nodup c L i hnd.2]
    by_cases hp : p = i
    · subst hp; simp [hnd.1]
    · simp [hp, Ne.symm hp]

theorem rowAt_cons (pr : ℕ × List ℤ) (E : List (ℕ × List ℤ)) (k : ℕ) :
    QuotSplit.rowAt (pr :: E) k = if pr.1 = k then some pr.2 else QuotSplit.rowAt E k := by
  by_cases h : pr.1 = k <;> simp [QuotSplit.rowAt, h]

theorem rowAt_none {E : List (ℕ × List ℤ)} {k : ℕ} (h : k ∉ E.map (·.1)) :
    QuotSplit.rowAt E k = none := by
  simp only [QuotSplit.rowAt, Option.map_eq_none_iff, List.find?_eq_none, beq_iff_eq]
  intro x hx hxk
  exact h (List.mem_map.2 ⟨x, hx, hxk⟩)

theorem isSome_rowAt {E : List (ℕ × List ℤ)} {k : ℕ} :
    (QuotSplit.rowAt E k).isSome = E.any (·.1 == k) := by
  simp only [QuotSplit.rowAt, Option.isSome_map]
  rw [Bool.eq_iff_iff, List.find?_isSome, List.any_eq_true]

/-- A sum over the pivots `k < h` is a sum over the rows. -/
theorem sum_rowAt {h : ℕ} (F : ℕ → List ℤ → ℤ) : ∀ (E : List (ℕ × List ℤ)),
    (E.map (·.1)).Nodup → (∀ pr ∈ E, pr.1 < h) →
    ∑ k ∈ range h, (if (QuotSplit.rowAt E k).isSome then F k ((QuotSplit.rowAt E k).getD [])
      else 0) = (E.map fun pr => F pr.1 pr.2).sum
  | [], _, _ => by simp [QuotSplit.rowAt]
  | pr :: E, hnd, hlt => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have hnone := rowAt_none hnd.1
    have e : ∀ k ∈ range h, (if (QuotSplit.rowAt (pr :: E) k).isSome then
        F k ((QuotSplit.rowAt (pr :: E) k).getD []) else 0) =
        (if k = pr.1 then F pr.1 pr.2 else 0) +
          (if (QuotSplit.rowAt E k).isSome then F k ((QuotSplit.rowAt E k).getD []) else 0) := by
      intro k _
      rw [rowAt_cons]
      by_cases hk : pr.1 = k
      · subst hk; simp [hnone]
      · simp [hk, Ne.symm hk]
    rw [sum_congr rfl e, sum_add_distrib, sum_ite_eq', ite_eq_left (mem_range.2 (hlt pr
      List.mem_cons_self)), sum_rowAt F E hnd.2 fun p hp => hlt p (List.mem_cons_of_mem _ hp),
      List.map_cons, List.sum_cons]

theorem pk_gammaRow {q h : ℕ} {E : List (ℕ × List ℤ)} (hE : QuotSplit.echelonOK h E = true)
    (X : ℤ) {i : ℕ} (hi : i < h) :
    pk X (QuotSplit.gammaRow q h E i) = (gamPk q X h E).getD i 0 := by
  have hE' := hE
  simp only [QuotSplit.echelonOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    beq_iff_eq, Bool.or_eq_true] at hE'
  obtain ⟨hnd, hrows⟩ := hE'
  have hlenE : ∀ pr ∈ E, pr.2.length = h := fun pr hp => (hrows pr hp).1.1.2
  have hltE : ∀ pr ∈ E, pr.1 < h := fun pr hp => (hrows pr hp).1.1.1
  have hinit : (List.zipWith (fun p i => p * (1 + if E.any (·.1 == i) then (q : ℤ) else 0))
      (pows X h 1) (List.range h)).length = h := by simp [length_pows]
  rw [gamPk, (gamFold_spec X E _ hinit hlenE).2 i hi, getD_zipWith _ 0 0 0
    (by rw [length_pows]; exact hi) (by simpa using hi), getD_pows X h 1 i hi,
    List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_range, one_mul,
    pk_eq_sum, QuotSplit.gammaRow, List.length_map, List.length_range]
  have hg : ∀ k ∈ range h, ((List.range h).map fun k =>
      if (QuotSplit.rowAt E i).isSome then (if k = i then (q : ℤ) else 0)
      else if k = i then 1
      else if (QuotSplit.rowAt E k).isSome then
        -(((QuotSplit.rowAt E k).getD []).getD i 0) else 0).getD k 0 =
      if (QuotSplit.rowAt E i).isSome then (if k = i then (q : ℤ) else 0)
      else if k = i then 1
      else if (QuotSplit.rowAt E k).isSome then
        -(((QuotSplit.rowAt E k).getD []).getD i 0) else 0 :=
    fun k hk => ModQSplit.getD_map_range _ _ (mem_range.1 hk)
  rw [sum_congr rfl fun k hk => by rw [hg k hk]]
  rw [← isSome_rowAt]
  by_cases hpiv : (QuotSplit.rowAt E i).isSome = true
  · obtain ⟨ri, hri⟩ := Option.isSome_iff_exists.1 hpiv
    have hmem := QuotSplit.rowAt_some hri
    simp only [hpiv, ↓reduceIte, ite_mul, zero_mul]
    rw [sum_ite_eq', ite_eq_left (mem_range.2 hi)]
    -- the rows' entries at the pivot `i`
    have hcol : (E.map fun pr => pr.2.getD i 0 * X ^ pr.1) =
        (E.map (·.1)).map fun p => if p = i then X ^ i else 0 := by
      rw [List.map_map]
      refine List.map_congr_left fun pr hpr => ?_
      obtain ⟨⟨⟨-, -⟩, hone⟩, hzero⟩ := hrows pr hpr
      simp only [Function.comp]
      by_cases hp : pr.1 = i
      · rw [ite_eq_left hp, ← hp, hone, one_mul]
      · rw [ite_eq_right hp]
        have := (hzero (i, ri) hmem).resolve_left (fun h => hp h.symm)
        simp only at this
        rw [this, zero_mul]
    rw [hcol, sum_ite_mem_nodup _ _ _ hnd, ite_eq_left (List.mem_map.2 ⟨(i, ri), hmem, rfl⟩)]
    ring
  · have hnone : (QuotSplit.rowAt E i).isSome = false := by simpa using hpiv
    simp only [hnone, Bool.false_eq_true, ↓reduceIte, add_zero, mul_one]
    have e : ∀ k ∈ range h, (if k = i then (1 : ℤ) else if (QuotSplit.rowAt E k).isSome then
        -(((QuotSplit.rowAt E k).getD []).getD i 0) else 0) * X ^ k =
        (if k = i then X ^ i else 0) - (if (QuotSplit.rowAt E k).isSome then
          (fun k (r : List ℤ) => r.getD i 0 * X ^ k) k ((QuotSplit.rowAt E k).getD []) else 0) := by
      intro k _
      by_cases hk : k = i
      · subst hk; simp [hnone]
      · by_cases hs : (QuotSplit.rowAt E k).isSome = true <;> simp [hk, hs]
    rw [sum_congr rfl e, sum_sub_distrib, sum_ite_eq', ite_eq_left (mem_range.2 hi),
      sum_rowAt (fun k (r : List ℤ) => r.getD i 0 * X ^ k) E hnd hltE]

theorem abs_gammaRow_le {q h : ℕ} {E : List (ℕ × List ℤ)} (i k : ℕ) :
    |(QuotSplit.gammaRow q h E i).getD k 0| ≤ max q (max 1 (mabsRows (E.map (·.2)))) := by
  rw [QuotSplit.gammaRow, List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_ge k h with hk | hk
  · rw [List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.getD_some]
    have h1 : (1 : ℤ) ≤ (max q (max 1 (mabsRows (E.map (·.2)))) : ℕ) := by
      exact_mod_cast (le_max_left 1 _).trans (le_max_right _ _)
    have hq : (q : ℤ) ≤ (max q (max 1 (mabsRows (E.map (·.2)))) : ℕ) := by
      exact_mod_cast le_max_left _ _
    split_ifs with h1' h2 h3 h4
    · simp
    · simp
    · simp
    · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 h4
      have hm := QuotSplit.rowAt_some hr
      rw [hr, Option.getD_some, abs_neg]
      refine (abs_getD_le (M := mabsRows (E.map (·.2))) (fun a ha => natAbs_le_mabsRows
        (List.mem_map.2 ⟨_, hm, rfl⟩) ha) i).trans ?_
      exact_mod_cast (le_max_right 1 _).trans (le_max_right _ _)
    · simp
  · rw [List.getElem?_eq_none (by simpa using hk)]
    simp

/-! ### The quadratic identity, packed -/

/-- A level that `getD` falls back to. -/
def Lvl.dflt : Lvl := ⟨1, [], 0, 0⟩

/-- The rows `(Bᵢ, W Σ_c w_c B_ic)` and `(0, −W s)`. -/
def augB (W s : ℤ) (w : List ℤ) (B : List (List ℤ)) : List (List ℤ) :=
  B.map (fun b => b ++ [W * Fincke.dotL w b]) ++ [w.map (fun _ => 0) ++ [-(W * s)]]

/-- Columns packed at bases `X` and `Y`: entry `c` gains `Σᵢ rowsᵢ[c] (pX Xⁱ, pY Yⁱ)`. -/
def colPk (X Y : ℤ) : List (List ℤ) → ℤ → ℤ → List (ℤ × ℤ) → List (ℤ × ℤ)
  | [], _, _, acc => acc
  | b :: bs, pX, pY, acc =>
    colPk X Y bs (pX * X) (pY * Y) (List.zipWith (fun p e => (p.1 + e * pX, p.2 + e * pY)) acc b)

theorem colPk_spec (X Y : ℤ) {R : ℕ} : ∀ (rows : List (List ℤ)) (pX pY : ℤ)
    (acc : List (ℤ × ℤ)), acc.length = R → (∀ b ∈ rows, b.length = R) →
    (colPk X Y rows pX pY acc).length = R ∧ ∀ c < R,
      (colPk X Y rows pX pY acc).getD c (0, 0) =
        ((acc.getD c (0, 0)).1 + ∑ i ∈ range rows.length, (rows.getD i []).getD c 0 * (pX * X ^ i),
         (acc.getD c (0, 0)).2 + ∑ i ∈ range rows.length, (rows.getD i []).getD c 0 * (pY * Y ^ i))
  | [], pX, pY, acc, ha, _ => by simp [colPk, ha]
  | b :: bs, pX, pY, acc, ha, hb => by
    have hbl := hb b List.mem_cons_self
    have hl : (List.zipWith (fun p e => (p.1 + e * pX, p.2 + e * pY)) acc b).length = R := by
      simp [ha, hbl]
    obtain ⟨ih1, ih2⟩ := colPk_spec X Y bs (pX * X) (pY * Y) _ hl
      fun b' hb' => hb b' (List.mem_cons_of_mem _ hb')
    refine ⟨ih1, fun c hc => ?_⟩
    rw [colPk, ih2 c hc, getD_zipWith _ (0, 0) 0 (0, 0) (by omega) (by omega), List.length_cons,
      sum_range_succ', sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one]
    have key : ∀ (p Z : ℤ), ∑ i ∈ range bs.length, (bs.getD i []).getD c 0 * (p * Z * Z ^ i) =
        ∑ i ∈ range bs.length, (bs.getD i []).getD c 0 * (p * Z ^ (i + 1)) :=
      fun p Z => sum_congr rfl fun i _ => by ring
    rw [key pX X, key pY Y, Prod.mk.injEq]
    constructor <;> ring

/-- `Σ_c D w_c P_c Q_c`. -/
def lhsPk (D : ℤ) : List ℤ → List (ℤ × ℤ) → ℤ
  | wc :: ws, p :: ps => D * wc * p.1 * p.2 + lhsPk D ws ps
  | _, _ => 0

theorem lhsPk_eq (D : ℤ) : ∀ (ws : List ℤ) (ps : List (ℤ × ℤ)), ws.length = ps.length →
    lhsPk D ws ps = ∑ c ∈ range ws.length,
      D * ws.getD c 0 * (ps.getD c (0, 0)).1 * (ps.getD c (0, 0)).2
  | [], [], _ => by simp [lhsPk]
  | wc :: ws, p :: ps, h => by
    rw [lhsPk, lhsPk_eq D ws ps (by simpa using h), List.length_cons, sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- A level's term: `om · pk_X(a, tail, −g) · pk_Y(a, tail, −g)`. -/
def lvTerm (X Y : ℤ) (L : Lvl) : ℤ :=
  L.om * pke X (L.a :: L.tail) (-L.g) * pke Y (L.a :: L.tail) (-L.g)

/-- `Σ_l lvTerm(level l) (XY)^l`, levels top first (Horner). -/
def rhsPk (X Y : ℤ) : ℤ → List Lvl → ℤ
  | acc, [] => acc
  | acc, L :: lv => rhsPk X Y (acc * (X * Y) + lvTerm X Y L) lv

theorem getD_reverse_cons {α : Type*} (L : α) (lv : List α) (d : α) {l : ℕ}
    (hl : l < lv.length + 1) :
    (L :: lv).reverse.getD l d = if l < lv.length then lv.reverse.getD l d else L := by
  rw [List.reverse_cons]
  split_ifs with h
  · rw [List.getD_append _ _ _ _ (by simpa using h)]
  · rw [List.getD_append_right _ _ _ _ (by simp; omega)]
    simp [show l - lv.length = 0 by omega]

theorem sum_reverse_cons {α : Type*} (L : α) (lv : List α) (d : α) (f : ℕ → α → ℤ) :
    ∑ l ∈ range (lv.length + 1), f l ((L :: lv).reverse.getD l d) =
      ∑ l ∈ range lv.length, f l (lv.reverse.getD l d) + f lv.length L := by
  rw [sum_range_succ, getD_reverse_cons L lv d (by omega), ite_eq_right (lt_irrefl _)]
  congr 1
  exact sum_congr rfl fun l hl => by
    rw [getD_reverse_cons L lv d (by simp at hl; omega), ite_eq_left (mem_range.1 hl)]

theorem rhsPk_eq (X Y : ℤ) : ∀ (lv : List Lvl) (acc : ℤ),
    rhsPk X Y acc lv = acc * (X * Y) ^ lv.length +
      ∑ l ∈ range lv.length, lvTerm X Y (lv.reverse.getD l Lvl.dflt) * (X * Y) ^ l
  | [], acc => by simp [rhsPk]
  | L :: lv, acc => by
    rw [rhsPk, rhsPk_eq X Y lv, List.length_cons,
      sum_reverse_cons L lv Lvl.dflt (fun l L' => lvTerm X Y L' * (X * Y) ^ l), pow_succ]
    ring

theorem pathCostX_eq (x : ℕ → ℤ) (n : ℕ) : ∀ lv : List Lvl,
    pathCostX x n lv = ∑ l ∈ range lv.length, (lv.reverse.getD l Lvl.dflt).om *
      ((lv.reverse.getD l Lvl.dflt).val x n l * (lv.reverse.getD l Lvl.dflt).val x n l)
  | [] => by simp [pathCostX]
  | L :: lv => by
    rw [pathCostX, pathCostX_eq x n lv, List.length_cons,
      sum_reverse_cons L lv Lvl.dflt (fun l L' => L'.om * (L'.val x n l * L'.val x n l))]
    ring

/-- The tails' lengths: `p, p + 1, …` from the top. -/
def shapeOK : ℕ → List Lvl → Bool
  | _, [] => true
  | p, L :: lv => L.tail.length == p && shapeOK (p + 1) lv

theorem shape_spec : ∀ (p : ℕ) (lv : List Lvl), shapeOK p lv = true →
    ∀ l < lv.length, (lv.reverse.getD l Lvl.dflt).tail.length = p + lv.length - 1 - l
  | _, [], _, l, hl => by simp at hl
  | p, L :: lv, h, l, hl => by
    simp only [shapeOK, Bool.and_eq_true, beq_iff_eq] at h
    rw [getD_reverse_cons L lv Lvl.dflt (by simpa using hl)]
    split_ifs with hl'
    · rw [shape_spec (p + 1) lv h.2 l hl', List.length_cons]; omega
    · simp only [List.length_cons] at hl ⊢; rw [h.1]; omega

/-- `max |entry|` over the levels. -/
def mabsLv : List Lvl → ℕ
  | [] => 0
  | L :: lv => max (max L.a.natAbs (max L.g.natAbs (mabs L.tail))) (mabsLv lv)

/-- Level `L`'s row at level `l`: `l` zeros, `a`, the tail, `−g`. -/
def trow (L : Lvl) (l : ℕ) : List ℤ := List.replicate l 0 ++ ((L.a :: L.tail) ++ [-L.g])

theorem natAbs_le_mabsLv : ∀ {lv : List Lvl} {L : Lvl}, L ∈ lv → ∀ (l : ℕ), ∀ e ∈ trow L l,
    e.natAbs ≤ mabsLv lv
  | L' :: lv, L, hL, l, e, he => by
    rcases List.mem_cons.1 hL with rfl | hL
    · simp only [mabsLv]
      refine le_trans ?_ (le_max_left _ _)
      simp only [trow, List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
        or_false] at he
      rcases he with ⟨-, rfl⟩ | (rfl | he) | rfl
      · simp
      · exact le_max_left _ _
      · exact (natAbs_le_mabs he).trans ((le_max_right _ _).trans (le_max_right _ _))
      · rw [Int.natAbs_neg]; exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (natAbs_le_mabsLv hL l e he).trans (le_max_right _ _)

theorem length_trow (L : Lvl) (l : ℕ) : (trow L l).length = l + L.tail.length + 2 := by
  simp [trow]; omega

theorem lvTerm_eq (X Y : ℤ) (L : Lvl) (l : ℕ) :
    lvTerm X Y L * (X * Y) ^ l = L.om * pk X (trow L l) * pk Y (trow L l) := by
  rw [lvTerm, trow, pk_replicate_append, pk_replicate_append, pke_eq, pke_eq, mul_pow]
  simp only [List.cons_append]
  ring

/-! ### Sums of products -/

theorem sum_outer {N m : ℕ} (u : ℕ → ℤ) (f : ℕ → ℕ → ℤ) (X Y : ℤ) :
    ∑ c ∈ range m, u c * (∑ j ∈ range N, f c j * X ^ j) * (∑ i ∈ range N, f c i * Y ^ i) =
      ∑ i ∈ range N, ∑ j ∈ range N, (∑ c ∈ range m, u c * f c i * f c j) * X ^ j * Y ^ i := by
  have e1 : ∀ c, u c * (∑ j ∈ range N, f c j * X ^ j) * (∑ i ∈ range N, f c i * Y ^ i) =
      ∑ i ∈ range N, ∑ j ∈ range N, u c * f c i * f c j * X ^ j * Y ^ i := by
    intro c
    rw [mul_assoc, sum_mul_sum, mul_sum, sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [sum_congr rfl fun c _ => e1 c, sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_mul, sum_mul]

theorem sum_sq_expand {N m : ℕ} (u : ℕ → ℤ) (f : ℕ → ℕ → ℤ) (x : ℕ → ℤ) :
    ∑ c ∈ range m, u c * (∑ i ∈ range N, x i * f c i) ^ 2 =
      ∑ i ∈ range N, ∑ j ∈ range N, x i * x j * ∑ c ∈ range m, u c * f c i * f c j := by
  have e1 : ∀ c, u c * (∑ i ∈ range N, x i * f c i) ^ 2 =
      ∑ i ∈ range N, ∑ j ∈ range N, x i * x j * (u c * f c i * f c j) := by
    intro c
    rw [sq, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [sum_congr rfl fun c _ => e1 c, sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]

theorem abs_sum3_le {m : ℕ} (u : ℕ → ℤ) (f g : ℕ → ℤ) {M : ℤ} (hu : ∀ c < m, 0 ≤ u c)
    (hf : ∀ c < m, |f c| ≤ M) (hg : ∀ c < m, |g c| ≤ M) :
    |∑ c ∈ range m, u c * f c * g c| ≤ (∑ c ∈ range m, u c) * (M * M) := by
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c hc => ?_)
  have hc' := mem_range.1 hc
  rw [abs_mul, abs_mul, abs_of_nonneg (hu c hc'), mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hf c hc') (hg c hc') (abs_nonneg _)
    ((abs_nonneg _).trans (hf c hc'))) (hu c hc')

theorem sum_map_getD {α : Type*} (f : α → ℤ) (d : α) :
    ∀ l : List α, (l.map f).sum = ∑ i ∈ range l.length, f (l.getD i d)
  | [] => by simp
  | a :: as => by
    rw [List.map_cons, List.sum_cons, sum_map_getD f d as, List.length_cons, sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring

/-- `dotZ (A ++ B)` splits. -/
theorem dotZ_append : ∀ (A B : List ℤ) (b : ℕ → ℤ),
    ModQSplit.dotZ (A ++ B) b = ModQSplit.dotZ A b + ModQSplit.dotZ B (fun j => b (A.length + j))
  | [], B, b => by simp [ModQSplit.dotZ]
  | a :: as, B, b => by
    simp only [List.cons_append, ModQSplit.dotZ, List.length_cons]
    rw [dotZ_append as B]
    have : (fun j => b (as.length + 1 + j)) = fun j => b (as.length + j + 1) := by
      funext j; congr 1; omega
    rw [this]
    ring

theorem dotZ_replicate_zero' : ∀ (m : ℕ) (b : ℕ → ℤ), ModQSplit.dotZ (List.replicate m 0) b = 0
  | 0, _ => by simp [ModQSplit.dotZ]
  | m + 1, b => by simp [List.replicate_succ, ModQSplit.dotZ, dotZ_replicate_zero' m]

theorem dotL_eq_dotZ : ∀ (a xs : List ℤ), a.length ≤ xs.length →
    Fincke.dotL a xs = ModQSplit.dotZ a (fun j => xs.getD j 0)
  | [], _, _ => by simp [Fincke.dotL, ModQSplit.dotZ]
  | a :: as, [], h => by simp at h
  | a :: as, x :: xs, h => by
    simp only [Fincke.dotL, ModQSplit.dotZ, List.getD_cons_zero, List.getD_cons_succ]
    rw [dotL_eq_dotZ as xs (by simpa using h)]

/-- A level's row against `(x, 1)` is its value. -/
theorem dotZ_replicate_append : ∀ (l : ℕ) (R : List ℤ) (b : ℕ → ℤ),
    ModQSplit.dotZ (List.replicate l 0 ++ R) b = ModQSplit.dotZ R (fun j => b (l + j))
  | 0, R, b => by simp
  | l + 1, R, b => by
    rw [List.replicate_succ, List.cons_append, ModQSplit.dotZ, dotZ_replicate_append l R,
      zero_mul, zero_add]
    congr 1
    funext j
    congr 1
    omega

theorem dotZ_append_single : ∀ (tl : List ℤ) (e : ℤ) (f : ℕ → ℤ),
    ModQSplit.dotZ (tl ++ [e]) f = ModQSplit.dotZ tl f + e * f tl.length
  | [], e, f => by simp [ModQSplit.dotZ]
  | a :: as, e, f => by
    rw [List.cons_append, ModQSplit.dotZ, ModQSplit.dotZ, dotZ_append_single as e]
    simp only [List.length_cons]
    ring

/-- A level's row against `(x, 1)` is its value. -/
theorem dotZ_trow (x : ℕ → ℤ) {n l : ℕ} (L : Lvl) (hl : l < n)
    (ht : L.tail.length = n - 1 - l) :
    ModQSplit.dotZ (trow L l) (fun i => if i < n then x i else 1) = L.val x n l := by
  rw [trow, dotZ_replicate_append, List.cons_append, ModQSplit.dotZ, dotZ_append_single]
  show L.a * (if l + 0 < n then x (l + 0) else 1) +
    (ModQSplit.dotZ L.tail (fun j => if l + (j + 1) < n then x (l + (j + 1)) else 1) +
      -L.g * (if l + (L.tail.length + 1) < n then x (l + (L.tail.length + 1)) else 1)) = _
  have e1 : (if l + 0 < n then x (l + 0) else 1) = x l := by simp [hl]
  have e3 : (if l + (L.tail.length + 1) < n then x (l + (L.tail.length + 1)) else 1) = 1 :=
    ite_eq_right (by omega)
  have e2 : ModQSplit.dotZ L.tail (fun j => if l + (j + 1) < n then x (l + (j + 1)) else 1) =
      Fincke.dotL L.tail (Fincke.sfx x n (l + 1)) := by
    rw [dotL_eq_dotZ _ _ (by rw [Fincke.length_sfx]; omega), ModQSplit.dotZ_eq_sum,
      ModQSplit.dotZ_eq_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [ite_eq_left (by omega), Fincke.getD_sfx x (by omega)]
    congr 2
    omega
  rw [e1, e2, e3, Lvl.val]
  ring


theorem abs_getD_getD_le (rows : List (List ℤ)) (i c : ℕ) :
    |(rows.getD i []).getD c 0| ≤ (mabsRows rows : ℤ) := by
  rcases Nat.lt_or_ge i rows.length with h1 | h1
  · rw [List.getD_eq_getElem _ _ h1]
    exact abs_getD_le (fun a ha => natAbs_le_mabsRows (List.getElem_mem h1) ha) c
  · rw [List.getD_eq_default _ _ h1]
    simp

theorem getD_augB_lt {W s : ℤ} {w : List ℤ} {B : List (List ℤ)} {h : ℕ}
    (hB : ∀ b ∈ B, b.length = h) {i c : ℕ} (hi : i < B.length) :
    ((augB W s w B).getD i []).getD c 0 =
      if c < h then (B.getD i []).getD c 0 else if c = h then W * Fincke.dotL w (B.getD i [])
      else 0 := by
  have hBi : B.getD i [] = B[i] := List.getD_eq_getElem _ _ hi
  have hl := hB _ (List.getElem_mem hi)
  have h1 : (augB W s w B).getD i [] = B[i] ++ [W * Fincke.dotL w B[i]] := by
    rw [augB, List.getD_eq_getElem _ _ (by simp; omega),
      List.getElem_append_left (by simpa using hi), List.getElem_map]
  rw [h1, hBi]
  split_ifs with h2 h3
  · exact List.getD_append _ _ _ _ (by omega)
  · subst h3
    rw [List.getD_append_right _ _ _ _ (by omega), hl, Nat.sub_self]
    simp
  · rw [List.getD_eq_default _ _ (by simp; omega)]

theorem getD_augB_n {W s : ℤ} {w : List ℤ} {B : List (List ℤ)} {h : ℕ} (hw : w.length = h)
    (c : ℕ) : ((augB W s w B).getD B.length []).getD c 0 =
      if c < h then 0 else if c = h then -(W * s) else 0 := by
  rw [augB, List.getD_append_right _ _ _ _ (by simp), List.length_map, Nat.sub_self]
  simp only [List.getD_cons_zero]
  split_ifs with h1 h2
  · rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
    simp
  · subst h2
    rw [List.getD_append_right _ _ _ _ (by simp; omega)]
    simp [hw]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
    simp

theorem getD_wt {w : List ℤ} {h : ℕ} (hw : w.length = h) (c : ℕ) :
    (w ++ [1]).getD c 0 = if c < h then w.getD c 0 else if c = h then 1 else 0 := by
  split_ifs with h1 h2
  · exact List.getD_append _ _ _ _ (by omega)
  · subst h2; rw [List.getD_append_right _ _ _ _ (by omega), hw, Nat.sub_self]; simp
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; simp

theorem sum_corner (n : ℕ) (E0 X Y : ℤ) :
    ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
      (if i = n then (if j = n then E0 else 0) else 0) * X ^ j * Y ^ i = E0 * X ^ n * Y ^ n := by
  rw [sum_range_succ, sum_range_succ, sum_eq_zero fun i hi => sum_eq_zero fun j _ => by
    rw [ite_eq_right (show ¬ i = n by simp at hi; omega)]; ring]
  rw [sum_eq_zero fun j hj => by
    rw [ite_eq_left rfl, ite_eq_right (show ¬ j = n by simp at hj; omega)]; ring]
  rw [ite_eq_left rfl, ite_eq_left rfl]
  ring

/-- The quadratic identity from the packed check. -/
theorem quad_of_gram {h : ℕ} {X D W s E0 : ℤ} {w : List ℤ} {B : List (List ℤ)}
    {lv : List Lvl} (hX : 0 < X) (hD : 0 ≤ D) (hwlen : w.length = h) (hw : ∀ a ∈ w, 0 ≤ a)
    (hB : ∀ b ∈ B, b.length = h) (hlv : lv.length = B.length) (hsh : shapeOK 0 lv = true)
    (hom : ∀ L ∈ lv, 0 ≤ L.om)
    (hb1 : 2 * (D * ((w.sum + 1) * ((mabsRows (augB W s w B) : ℤ) *
      (mabsRows (augB W s w B) : ℤ)))) < X)
    (hb2 : 2 * ((lv.map (·.om)).sum * ((mabsLv lv : ℤ) * (mabsLv lv : ℤ)) + E0.natAbs) < X)
    (heq : lhsPk D (w ++ [1]) (colPk X (X ^ (B.length + 1)) (augB W s w B) 1 1
      ((w ++ [1]).map fun _ => (0, 0))) =
      rhsPk X (X ^ (B.length + 1)) 0 lv + E0 * X ^ B.length * (X ^ (B.length + 1)) ^ B.length)
    (x : ℕ → ℤ) :
    D * (∑ c ∈ range h, w.getD c 0 * (∑ l ∈ range B.length, x l * (B.getD l []).getD c 0) ^ 2 +
      (W * ∑ c ∈ range h, w.getD c 0 * (∑ l ∈ range B.length, x l * (B.getD l []).getD c 0) -
        W * s) ^ 2) = pathCostX x B.length lv + E0 := by
  set n := B.length with hn
  set N := n + 1
  set Y := X ^ N with hY
  set Bt := augB W s w B with hBt
  set wt := w ++ [1] with hwt
  set MB : ℤ := (mabsRows Bt : ℤ)
  set MT : ℤ := (mabsLv lv : ℤ)
  set lvb := lv.reverse
  have hBtlen : Bt.length = N := by simp [hBt, augB, hn, N]
  have hBtrows : ∀ b ∈ Bt, b.length = h + 1 := by
    intro b hb
    simp only [hBt, augB, List.mem_append, List.mem_map, List.mem_singleton] at hb
    rcases hb with ⟨b', hb', rfl⟩ | rfl
    · simp [hB b' hb']
    · simp [hwlen]
  have hwtlen : wt.length = h + 1 := by simp [hwt, hwlen]
  set bt : ℕ → ℕ → ℤ := fun i c => (Bt.getD i []).getD c 0 with hbt
  set T : ℕ → ℕ → ℤ := fun l i => (trow (lvb.getD l Lvl.dflt) l).getD i 0 with hT
  set Om : ℕ → ℤ := fun l => (lvb.getD l Lvl.dflt).om with hOm
  have hshape := shape_spec 0 lv hsh
  have htl : ∀ l < n, (lvb.getD l Lvl.dflt).tail.length = n - 1 - l := by
    intro l hl; rw [hshape l (by omega), hlv]; omega
  have hmem : ∀ l < n, lvb.getD l Lvl.dflt ∈ lv := by
    intro l hl
    have hl' : l < lvb.length := by simp only [lvb, List.length_reverse]; omega
    rw [List.getD_eq_getElem _ _ hl']
    exact List.mem_reverse.1 (List.getElem_mem _)
  -- the packed sides as two-dimensional sums
  obtain ⟨hcl, hcols⟩ := colPk_spec X Y Bt 1 1 (wt.map fun _ => ((0 : ℤ), (0 : ℤ)))
    (by simp [hwtlen]) hBtrows
  set M1 : ℕ → ℕ → ℤ := fun i j => ∑ c ∈ range (h + 1), D * wt.getD c 0 * bt i c * bt j c
  set M2 : ℕ → ℕ → ℤ := fun i j => ∑ l ∈ range n, Om l * T l i * T l j +
    if i = n then (if j = n then E0 else 0) else 0
  have hL : lhsPk D wt (colPk X Y Bt 1 1 (wt.map fun _ => ((0 : ℤ), (0 : ℤ)))) =
      ∑ i ∈ range N, ∑ j ∈ range N, M1 i j * X ^ j * (X ^ N) ^ i := by
    rw [lhsPk_eq D wt _ (by rw [hcl, hwtlen]), hwtlen]
    have e : ∀ c ∈ range (h + 1), D * wt.getD c 0 *
        ((colPk X Y Bt 1 1 (wt.map fun _ => ((0 : ℤ), (0 : ℤ)))).getD c (0, 0)).1 *
        ((colPk X Y Bt 1 1 (wt.map fun _ => ((0 : ℤ), (0 : ℤ)))).getD c (0, 0)).2 =
        (D * wt.getD c 0) * (∑ j ∈ range N, bt j c * X ^ j) *
          (∑ i ∈ range N, bt i c * Y ^ i) := by
      intro c hc
      rw [hcols c (mem_range.1 hc), hBtlen]
      have h0 : (wt.map fun _ => ((0 : ℤ), (0 : ℤ))).getD c (0, 0) = (0, 0) := by
        rw [List.getD_eq_getElem?_getD]; simp
      simp only [h0, zero_add, one_mul, hbt]
    rw [sum_congr rfl e, sum_outer (fun c => D * wt.getD c 0) (fun c j => bt j c) X Y]
  have hTrowlen : ∀ l < n, (trow (lvb.getD l Lvl.dflt) l).length = N := by
    intro l hl; rw [length_trow, htl l hl]; omega
  have hR : rhsPk X Y 0 lv + E0 * X ^ n * Y ^ n =
      ∑ i ∈ range N, ∑ j ∈ range N, M2 i j * X ^ j * (X ^ N) ^ i := by
    rw [rhsPk_eq, zero_mul, zero_add, hlv]
    have e : ∀ l ∈ range n, lvTerm X Y (lvb.getD l Lvl.dflt) * (X * Y) ^ l =
        Om l * (∑ j ∈ range N, T l j * X ^ j) * (∑ i ∈ range N, T l i * Y ^ i) := by
      intro l hl
      rw [lvTerm_eq, pk_eq_sum, pk_eq_sum, hTrowlen l (mem_range.1 hl)]
    rw [sum_congr rfl e, sum_outer Om T X Y, ← sum_corner n E0 X Y, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [M2]
    ring
  have hM : ∀ i < N, ∀ j < N, M1 i j = M2 i j := by
    refine eq_of_pk2 hX (fun i _ j _ => ?_) (fun i _ j _ => ?_) (by rw [← hL, ← hR]; exact heq)
    · -- bound on M1
      have hu : ∀ c < h + 1, 0 ≤ D * wt.getD c 0 := by
        intro c _
        refine mul_nonneg hD ?_
        rw [getD_wt hwlen]
        split_ifs with h1 h2
        · rw [List.getD_eq_getElem _ _ (by omega)]; exact hw _ (List.getElem_mem _)
        · norm_num
        · exact le_rfl
      have hsum : ∑ c ∈ range (h + 1), D * wt.getD c 0 = D * (w.sum + 1) := by
        rw [← mul_sum, ← hwtlen, ← Fincke.sum_eq_range, hwt, List.sum_append]
        simp
      have := abs_sum3_le (fun c => D * wt.getD c 0) (fun c => bt i c) (fun c => bt j c) hu
        (fun c _ => abs_getD_getD_le Bt i c) (fun c _ => abs_getD_getD_le Bt j c)
      simp only [hsum] at this
      have h3 : |M1 i j| ≤ D * (w.sum + 1) * (MB * MB) := by
        simpa [M1, mul_assoc] using this
      nlinarith [abs_nonneg (M1 i j)]
    · -- bound on M2
      have hu : ∀ l < n, 0 ≤ Om l := fun l hl => hom _ (hmem l hl)
      have hTb : ∀ l < n, ∀ i, |T l i| ≤ MT := fun l hl i =>
        abs_getD_le (fun e he => natAbs_le_mabsLv (hmem l hl) l e he) i
      have h1 := abs_sum3_le Om (fun l => T l i) (fun l => T l j) hu (fun l hl => hTb l hl i)
        (fun l hl => hTb l hl j)
      have hsum : ∑ l ∈ range n, Om l = (lv.map (·.om)).sum := by
        rw [← List.sum_reverse, ← List.map_reverse, sum_map_getD (·.om) Lvl.dflt lvb,
          List.length_reverse, hlv]
      rw [hsum] at h1
      have h2 : |(if i = n then (if j = n then E0 else 0) else 0)| ≤ (E0.natAbs : ℤ) := by
        split_ifs <;> simp only [abs_zero, Nat.cast_nonneg, Int.abs_eq_natAbs, le_refl]
      have h3 : |M2 i j| ≤ (lv.map (·.om)).sum * (MT * MT) + E0.natAbs :=
        (abs_add_le _ _).trans (add_le_add h1 h2)
      nlinarith [abs_nonneg (M2 i j)]
  -- the quadratic forms
  set xt : ℕ → ℤ := fun i => if i < n then x i else 1 with hxt
  have hcolsum : ∀ c < h + 1, ∑ i ∈ range N, xt i * bt i c =
      if c < h then ∑ l ∈ range n, x l * (B.getD l []).getD c 0
      else W * ∑ c' ∈ range h, w.getD c' 0 * (∑ l ∈ range n, x l * (B.getD l []).getD c' 0) -
        W * s := by
    intro c hc
    rw [sum_range_succ]
    have hlast : xt n * bt n c = if c < h then 0 else -(W * s) := by
      simp only [hxt, lt_irrefl, ↓reduceIte, one_mul, hbt]
      rw [getD_augB_n hwlen]
      split_ifs <;> first | rfl | omega
    rw [hlast]
    have hbody : ∀ i ∈ range n, xt i * bt i c = x i * (if c < h then (B.getD i []).getD c 0
        else W * Fincke.dotL w (B.getD i [])) := by
      intro i hi
      have hi' := mem_range.1 hi
      simp only [hxt, hbt, ite_eq_left hi']
      rw [getD_augB_lt hB hi']
      split_ifs <;> first | rfl | omega
    rw [sum_congr rfl hbody]
    split_ifs with h1
    · simp
    · have hdot : ∀ i ∈ range n, x i * (W * Fincke.dotL w (B.getD i [])) =
          W * ∑ c' ∈ range h, w.getD c' 0 * (x i * (B.getD i []).getD c' 0) := by
        intro i hi
        have hli : (B.getD i []).length = h := by
          rw [List.getD_eq_getElem _ _ (mem_range.1 hi)]; exact hB _ (List.getElem_mem _)
        rw [Fincke.dotL_eq_sum, hwlen, hli, min_self]
        simp only [mul_sum]
        exact sum_congr rfl fun c' _ => by ring
      rw [sum_congr rfl hdot, ← mul_sum, sum_comm]
      simp only [mul_sum]
      ring
  have hlhs : D * (∑ c ∈ range h, w.getD c 0 * (∑ l ∈ range n, x l * (B.getD l []).getD c 0) ^ 2 +
      (W * ∑ c ∈ range h, w.getD c 0 * (∑ l ∈ range n, x l * (B.getD l []).getD c 0) - W * s) ^ 2)
      = ∑ c ∈ range (h + 1), D * wt.getD c 0 * (∑ i ∈ range N, xt i * bt i c) ^ 2 := by
    rw [sum_range_succ, hcolsum h (by omega), ite_eq_right (lt_irrefl h), getD_wt hwlen,
      ite_eq_right (lt_irrefl h), ite_eq_left rfl, mul_add, mul_sum]
    congr 1
    · refine sum_congr rfl fun c hc => ?_
      have hc' := mem_range.1 hc
      rw [hcolsum c (by omega), ite_eq_left hc', getD_wt hwlen, ite_eq_left hc']
      ring
    · ring
  have hrhs : ∑ i ∈ range N, ∑ j ∈ range N, xt i * xt j * M2 i j =
      pathCostX x n lv + E0 := by
    have e : ∀ i ∈ range N, ∑ j ∈ range N, xt i * xt j * M2 i j =
        ∑ j ∈ range N, xt i * xt j * (∑ l ∈ range n, Om l * T l i * T l j) +
          (if i = n then E0 else 0) := by
      intro i _
      simp only [M2, mul_add, sum_add_distrib]
      congr 1
      by_cases hi : i = n
      · subst hi
        simp only [ite_true, mul_ite, mul_zero]
        rw [sum_ite_eq', ite_eq_left (mem_range.2 (by omega))]
        simp [hxt]
      · simp [hi]
    rw [sum_congr rfl e, sum_add_distrib, ← sum_sq_expand Om T xt, sum_ite_eq',
      ite_eq_left (mem_range.2 (by omega)), pathCostX_eq, hlv]
    congr 1
    refine sum_congr rfl fun l hl => ?_
    have hl' := mem_range.1 hl
    have hdot := dotZ_trow x (lvb.getD l Lvl.dflt) hl' (htl l hl')
    rw [ModQSplit.dotZ_eq_sum, hTrowlen l hl'] at hdot
    have hd2 : ∑ i ∈ range N, xt i * T l i = (lvb.getD l Lvl.dflt).val x n l := by
      rw [← hdot]; exact sum_congr rfl fun i _ => mul_comm _ _
    rw [hd2, sq]
  rw [hlhs, ← hrhs, sum_sq_expand (fun c => D * wt.getD c 0) (fun c i => bt i c) xt]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [← hM i (mem_range.1 hi) j (mem_range.1 hj)]


/-! ### The branch check -/

/-- Valid vectors: `Σ w y² = k`, `Σ w y = s` and `okB`. -/
def okFull (w : List ℤ) (k s : ℤ) (okB : List ℤ → Bool) (y : List ℤ) : Bool :=
  Fincke.dotL w (y.map fun a => a * a) == k && Fincke.dotL w y == s && okB y

/-- One branch: the echelon form of `acc` mod `q`, `Γ = C B` and the quadratic identity, both
packed at base `X`, and the search with exact costs. -/
def branchOK (q h : ℕ) (X D W s k E0 : ℤ) (w : List ℤ) (okB : List ℤ → Bool)
    (acc B C : List (List ℤ)) (lv : List Lvl) : Bool :=
  let n := B.length
  let Y := X ^ (n + 1)
  let E := QuotSplit.rref q h acc
  let Bt := augB W s w B
  let MB : ℤ := mabsRows Bt
  let MT : ℤ := mabsLv lv
  let PB := B.map (pk X)
  QuotSplit.echelonOK h E && decide (0 < X) && decide (0 ≤ D) && w.length == h &&
    w.all (fun a => decide (0 ≤ a)) && B.all (·.length == h) && decide (0 < n) &&
    lv.length == n && shapeOK 0 lv && lv.all (fun L => decide (0 < L.a) && decide (0 ≤ L.om)) &&
    decide (2 * ((max q (max 1 (mabsRows (E.map (·.2)))) : ℕ) : ℤ) < X) && C.length == h &&
    (List.zip (gamPk q X h E) C).all (fun gc => gc.2.length == n &&
      decide (2 * (l1 gc.2 * MB) < X) && gc.1 == Fincke.dotL gc.2 PB) &&
    decide (2 * (D * ((w.sum + 1) * (MB * MB))) < X) &&
    decide (2 * ((lv.map (·.om)).sum * (MT * MT) + E0.natAbs) < X) &&
    lhsPk D (w ++ [1]) (colPk X Y Bt 1 1 ((w ++ [1]).map fun _ => (0, 0))) ==
      rhsPk X Y 0 lv + E0 * X ^ n * Y ^ n &&
    go (fun xs => !okFull w k s okB (Fincke.comb xs B)) lv [] (D * k - E0)

theorem dotL_sq_eq_sum {h : ℕ} {w y : List ℤ} (hw : w.length = h) (hy : y.length = h) :
    Fincke.dotL w (y.map fun a => a * a) = ∑ c ∈ range h, w.getD c 0 * (y.getD c 0) ^ 2 := by
  rw [Fincke.dotL_eq_sum, hw, List.length_map, hy, min_self]
  refine sum_congr rfl fun c hc => ?_
  have hc' : c < y.length := by rw [hy]; exact mem_range.1 hc
  rw [List.getD_eq_getElem (y.map fun a => a * a) 0 (by simpa using hc'), List.getElem_map,
    List.getD_eq_getElem _ _ hc', sq]

/-- A branch that checks has no valid vector meeting its rows. -/
theorem bc_of_branchOK {q h : ℕ} {X D W s k E0 : ℤ} {w : List ℤ} {okB : List ℤ → Bool}
    {acc B C : List (List ℤ)} {lv : List Lvl}
    (hok : branchOK q h X D W s k E0 w okB acc B C lv = true) :
    TC q (fun y => y.length = h ∧ okFull w k s okB y = true) [] acc := by
  rintro y ⟨hylen, hy⟩ hacc -
  simp only [branchOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hE, hX⟩, hD⟩, hwlen⟩, hw⟩, hB⟩, hn⟩, hlv⟩, hsh⟩, hL⟩, hME⟩, hClen⟩,
    hG⟩, hb1⟩, hb2⟩, heq⟩, hgo⟩ := hok
  set n := B.length with hndef
  set E := QuotSplit.rref q h acc with hEdef
  have hE' := hE
  simp only [QuotSplit.echelonOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    beq_iff_eq] at hE'
  have hElen : ∀ pr ∈ E, pr.2.length = h := fun pr hp => (hE'.2 pr hp).1.1.2
  have hGlen : (gamPk q X h E).length = h :=
    (gamFold_spec X E _ (by simp [length_pows]) hElen).1
  -- every `B` entry is bounded by `MB`
  have hBM : ∀ b ∈ B, ∀ a ∈ b, a.natAbs ≤ mabsRows (augB W s w B) := by
    intro b hb a ha
    refine natAbs_le_mabsRows (r := b ++ [W * Fincke.dotL w b]) ?_ (List.mem_append_left _ ha)
    simp only [augB, List.mem_append, List.mem_map]
    exact Or.inl ⟨b, hb, rfl⟩
  -- the generators are combinations of the basis
  have hrow : ∀ i < h, ∀ c < h, (QuotSplit.gammaRow q h E i).getD c 0 =
      ∑ l ∈ range n, (C.getD i []).getD l 0 * (B.getD l []).getD c 0 := by
    intro i hi c hc
    have hmem : ((gamPk q X h E).getD i 0, C.getD i []) ∈ List.zip (gamPk q X h E) C := by
      rw [List.mem_iff_getElem]
      refine ⟨i, by simp [hGlen, hClen, hi], ?_⟩
      rw [List.getElem_zip, List.getD_eq_getElem _ _ (by rw [hGlen]; exact hi),
        List.getD_eq_getElem _ _ (by rw [hClen]; exact hi)]
    obtain ⟨⟨hCl, hbd⟩, hval⟩ := hG _ hmem
    simp only at hCl hbd hval
    have hpk : pk X (QuotSplit.gammaRow q h E i) = pk X (Fincke.comb (C.getD i []) B) := by
      rw [pk_gammaRow hE X hi, hval, pk_comb]
    have hcl : (Fincke.comb (C.getD i []) B).length = h :=
      Fincke.length_comb _ _ hB (by rw [hCl]; omega)
    have hgl : (QuotSplit.gammaRow q h E i).length = h := by simp [QuotSplit.gammaRow]
    have := eq_of_pk hX hgl hcl (fun k _ => by
        have := abs_gammaRow_le (q := q) (h := h) (E := E) i k
        have h2 : (2 : ℤ) * |(QuotSplit.gammaRow q h E i).getD k 0| ≤
            2 * ((max q (max 1 (mabsRows (E.map (·.2)))) : ℕ) : ℤ) := by linarith
        linarith)
      (fun k _ => by
        have := abs_comb_le (C.getD i []) B hBM k
        have h2 : (2 : ℤ) * |(Fincke.comb (C.getD i []) B).getD k 0| ≤
            2 * (l1 (C.getD i []) * (mabsRows (augB W s w B) : ℤ)) := by linarith
        linarith) hpk c hc
    rw [this, Fincke.getD_comb, hCl, min_self]
  -- the vector in the basis
  obtain ⟨z, hz⟩ := QuotSplit.gamma_param hE (QuotSplit.rref_sound hacc)
  set x : ℕ → ℤ := fun l => ∑ i ∈ range h, z i * (C.getD i []).getD l 0 with hx
  have hyx : ∀ c < h, y.getD c 0 = ∑ l ∈ range n, x l * (B.getD l []).getD c 0 := by
    intro c hc
    rw [hz c hc]
    simp only [hx]
    rw [sum_congr rfl fun i hi => by rw [hrow i (mem_range.1 hi) c hc, mul_sum]]
    rw [sum_comm]
    exact sum_congr rfl fun l _ => by rw [sum_mul]; exact sum_congr rfl fun i _ => by ring
  have hcomb : Fincke.comb (Fincke.sfx x n 0) B = y := by
    refine List.ext_getElem ?_ fun c h1 h2 => ?_
    · rw [Fincke.length_comb _ _ hB (by rw [Fincke.length_sfx]; omega), hylen]
    · rw [← List.getD_eq_getElem _ 0 h1, ← List.getD_eq_getElem _ 0 h2, Fincke.getD_comb,
        Fincke.length_sfx, Nat.sub_zero, min_self, hyx c (by rw [← hylen]; exact h2)]
      exact sum_congr rfl fun l hl => by rw [Fincke.getD_sfx x (by simpa using hl), zero_add]
  -- the cost of `x` is the budget
  have hy' := hy
  simp only [okFull, Bool.and_eq_true, beq_iff_eq] at hy'
  obtain ⟨⟨hsq, hsum⟩, -⟩ := hy'
  rw [dotL_sq_eq_sum hwlen hylen] at hsq
  rw [Fincke.dotL_eq_sum, hwlen, hylen, min_self] at hsum
  have hQ := quad_of_gram hX hD hwlen hw hB hlv hsh (fun L hL' => (hL L hL').2) hb1 hb2 heq x
  have e1 : ∑ c ∈ range h, w.getD c 0 * (∑ l ∈ range n, x l * (B.getD l []).getD c 0) ^ 2 = k := by
    rw [← hsq]
    exact sum_congr rfl fun c hc => by rw [hyx c (mem_range.1 hc)]
  have e2 : ∑ c ∈ range h, w.getD c 0 * (∑ l ∈ range n, x l * (B.getD l []).getD c 0) = s := by
    rw [← hsum]
    exact sum_congr rfl fun c hc => by rw [hyx c (mem_range.1 hc)]
  rw [e1, e2, sub_self, sq, mul_zero, add_zero] at hQ
  have hcost : pathCostX x n lv = D * k - E0 := by linarith
  have hgo' : go (fun xs => !okFull w k s okB (Fincke.comb xs B)) lv (Fincke.sfx x n lv.length)
      (D * k - E0) = true := by
    rw [hlv, Fincke.sfx_self]; exact hgo
  have := go_sound x lv hL (by omega) _ hgo' hcost
  rw [hcomb, hy] at this
  exact absurd this (by decide)

/-! ### Rows: the orbit vector of C9's fixed translate on `ZMod v` -/

/-- `acc` with `1` added at entry `c`. -/
def incAt : ℕ → List ℤ → List ℤ
  | _, [] => []
  | 0, a :: as => (a + 1) :: as
  | c + 1, a :: as => a :: incAt c as

/-- The orbit sizes: entry `c` counts the `y` with `labs y = c`. -/
def wts (r : ℕ) (labs : List ℕ) : List ℤ :=
  labs.foldl (fun acc c => incAt c acc) (List.replicate r 0)

theorem length_incAt : ∀ (c : ℕ) (acc : List ℤ), (incAt c acc).length = acc.length
  | _, [] => by simp [incAt]
  | 0, _ :: _ => rfl
  | c + 1, _ :: as => by simp [incAt, length_incAt c as]

theorem getD_incAt : ∀ (c : ℕ) (acc : List ℤ), c < acc.length → ∀ i,
    (incAt c acc).getD i 0 = acc.getD i 0 + if i = c then 1 else 0
  | _, [], h, _ => by simp at h
  | 0, a :: as, _, i => by cases i <;> simp [incAt]
  | c + 1, a :: as, h, i => by
    cases i with
    | zero => simp [incAt]
    | succ i =>
      simp only [incAt, List.getD_cons_succ]
      rw [getD_incAt c as (by simpa using h) i]
      simp

theorem wts_spec {r : ℕ} (f : ℕ → ℤ) : ∀ (labs : List ℕ) (acc : List ℤ), acc.length = r →
    (∀ c ∈ labs, c < r) →
    (labs.foldl (fun acc c => incAt c acc) acc).length = r ∧
    ∑ c ∈ range r, (labs.foldl (fun acc c => incAt c acc) acc).getD c 0 * f c =
      ∑ c ∈ range r, acc.getD c 0 * f c + ∑ i ∈ range labs.length, f (labs.getD i 0)
  | [], acc, ha, _ => by simp [ha]
  | c0 :: labs, acc, ha, hl => by
    have hc0 := hl c0 List.mem_cons_self
    obtain ⟨ih1, ih2⟩ := wts_spec f labs (incAt c0 acc) (by rw [length_incAt, ha])
      fun c hc => hl c (List.mem_cons_of_mem _ hc)
    refine ⟨by rw [List.foldl_cons]; exact ih1, ?_⟩
    rw [List.foldl_cons, ih2, List.length_cons, sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [sum_congr rfl fun c _ => by rw [getD_incAt c0 acc (by omega) c]]
    simp only [add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul]
    rw [sum_ite_eq', ite_eq_left (mem_range.2 hc0)]
    ring

/-- Box and correlations at the shifts `gs`: with `D = y ∘ labs`, `Σₓ D x D (x + g) = λ`. -/
def okRow (v : ℕ) (lam : ℤ) (labs gs : List ℕ) (y : List ℤ) : Bool :=
  y.all (fun a => decide (-1 ≤ a) && decide (a ≤ 1)) &&
    gs.all fun g => decide (g = 0) || decide (v ≤ g) ||
      Fincke.dotL (labs.map fun c => y.getD c 0)
        ((labs.map fun c => y.getD c 0).drop g ++ (labs.map fun c => y.getD c 0).take g) == lam

theorem dotZ_congr : ∀ (u : List ℤ) {f g : ℕ → ℤ}, (∀ i < u.length, f i = g i) →
    ModQSplit.dotZ u f = ModQSplit.dotZ u g
  | u, f, g, h => by
    rw [ModQSplit.dotZ_eq_sum, ModQSplit.dotZ_eq_sum]
    exact sum_congr rfl fun i hi => by rw [h i (mem_range.1 hi)]

theorem getD_rotate {D : List ℤ} {v g x : ℕ} (hD : D.length = v) (hg : g < v) (hx : x < v) :
    (D.drop g ++ D.take g).getD x 0 = D.getD ((x + g) % v) 0 := by
  rcases Nat.lt_or_ge x (v - g) with h1 | h1
  · rw [List.getD_append _ _ _ _ (by simp [hD]; omega), List.getD_eq_getElem?_getD,
      List.getElem?_drop, Nat.mod_eq_of_lt (by omega), add_comm, ← List.getD_eq_getElem?_getD]
  · rw [List.getD_append_right _ _ _ _ (by simp [hD]; omega), List.length_drop, hD,
      List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left (by omega),
      ← List.getD_eq_getElem?_getD]
    congr 1
    rw [show x + g = (x - (v - g)) + v by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem card_support_eq_sum_sq {G : Type*} [Fintype G] (E : G → SignType) :
    (((Finset.univ.filter fun x => E x ≠ 0).card : ℕ) : ℤ) = ∑ x, (E x : ℤ) * (E x : ℤ) := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  exact Finset.sum_congr rfl fun x _ => by cases E x <;> simp

theorem sum_zmod_int {v : ℕ} [NeZero v] (g : ℕ → ℤ) :
    ∑ x : ZMod v, g x.val = ∑ i ∈ range v, g i := by
  have := Equiv.sum_comp (Indexed.equiv (G := ZMod v)) (fun i : Fin (Indexed.size (ZMod v)) =>
    g (i : ℕ))
  rw [Fin.sum_univ_eq_sum_range] at this
  exact this

section RowSoundness

variable {v k : ℕ} [NeZero v] {lam : ℤ} {t q : ℕ} {labs exps reps : List ℕ}

/-- The orbit vector of a `t`-fixed SDS passes the leaf tests. -/
theorem okFull_orbit {E : ZMod v → SignType} (hE : IsSDS k lam E) (hEfix : ∀ x, E (t • x) = E x)
    (hlab : ModQSplit.labelOK v t reps 0 labs exps = true) (hlen : labs.length = v)
    {s : ℤ} (hs : ∑ x, (E x : ℤ) = s) (gs : List ℕ) :
    let y := (List.range reps.length).map fun c => (E ((reps.getD c 0 : ℕ) : ZMod v) : ℤ)
    y.length = reps.length ∧ okFull (wts reps.length labs) k s (okRow v lam labs gs) y = true := by
  intro y
  set r := reps.length
  have hylen : y.length = r := by simp [y, r]
  have hlabr : ∀ i < v, labs.getD i 0 < r := fun i hi =>
    (ModQSplit.labelOK_spec 0 labs exps hlab i (hlen ▸ hi)).1
  have hlabr' : ∀ c ∈ labs, c < r := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    have := hlabr i (hlen ▸ hi)
    rwa [List.getD_eq_getElem _ _ hi] at this
  have hyc : ∀ c < r, y.getD c 0 = (E ((reps.getD c 0 : ℕ) : ZMod v) : ℤ) := by
    intro c hc
    simp [y, List.getD_eq_getElem?_getD, List.getElem?_range (show c < reps.length from hc)]
  have hyx : ∀ i < v, y.getD (labs.getD i 0) 0 = (E (i : ZMod v) : ℤ) := by
    intro i hi
    rw [hyc _ (hlabr i hi), ← ModQSplit.eq_rep_of_labelOK hlab hEfix (hlen ▸ hi)]
  have hwl : (wts r labs).length = r :=
    (wts_spec (r := r) (fun _ => 0) labs (List.replicate r 0) (by simp) hlabr').1
  have hwsum : ∀ f : ℕ → ℤ, ∑ c ∈ range r, (wts r labs).getD c 0 * f c =
      ∑ i ∈ range v, f (labs.getD i 0) := by
    intro f
    rw [wts, (wts_spec f labs (List.replicate r 0) (by simp) hlabr').2, hlen]
    simp
  have hsumE : ∀ f : ℤ → ℤ, ∑ i ∈ range v, f (E (i : ZMod v) : ℤ) = ∑ x : ZMod v, f (E x) := by
    intro f
    rw [← sum_zmod_int (fun i => f (E (i : ZMod v) : ℤ))]
    exact sum_congr rfl fun x _ => by rw [ZMod.natCast_zmod_val]
  refine ⟨hylen, ?_⟩
  simp only [okFull, Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [dotL_sq_eq_sum hwl hylen, hwsum (fun c => (y.getD c 0) ^ 2)]
    have hs2 : ∑ i ∈ range v, (E (i : ZMod v) : ℤ) ^ 2 = ∑ x : ZMod v, (E x : ℤ) ^ 2 :=
      hsumE (fun a => a ^ 2)
    rw [sum_congr rfl fun i hi => by rw [hyx i (mem_range.1 hi)], hs2]
    rw [← hE.1, card_support_eq_sum_sq]
    exact sum_congr rfl fun x _ => sq _
  · rw [Fincke.dotL_eq_sum, hwl, hylen, min_self, hwsum (fun c => y.getD c 0)]
    have hs1 : ∑ i ∈ range v, (E (i : ZMod v) : ℤ) = ∑ x : ZMod v, (E x : ℤ) := hsumE (fun a => a)
    rw [sum_congr rfl fun i hi => by rw [hyx i (mem_range.1 hi)], hs1]
    exact hs
  · simp only [okRow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq,
      Bool.or_eq_true]
    refine ⟨fun a ha => ?_, fun g _ => ?_⟩
    · obtain ⟨c, -, rfl⟩ := List.mem_map.1 ha
      cases E ((reps.getD c 0 : ℕ) : ZMod v) <;> simp
    · rcases Nat.eq_zero_or_pos g with hg0 | hg0
      · exact Or.inl (Or.inl hg0)
      rcases Nat.lt_or_ge g v with hgv | hgv
      · refine Or.inr ?_
        set Dl := labs.map fun c => y.getD c 0 with hDl
        have hDlen : Dl.length = v := by simp [hDl, hlen]
        have hDx : ∀ i < v, Dl.getD i 0 = (E (i : ZMod v) : ℤ) := by
          intro i hi
          have hil : i < labs.length := by rw [hlen]; exact hi
          simp only [hDl]
          rw [List.getD_eq_getElem _ _ (by simpa using hil), List.getElem_map,
            ← List.getD_eq_getElem labs 0 hil, hyx i hi]
        have hrl : (Dl.drop g ++ Dl.take g).length = v := by simp [hDlen]; omega
        rw [Fincke.dotL_eq_sum, hDlen, hrl, min_self]
        rw [sum_congr rfl fun i hi => by
          rw [getD_rotate hDlen hgv (mem_range.1 hi), hDx i (mem_range.1 hi),
            hDx _ (Nat.mod_lt _ (by omega))]]
        have hg' : (g : ZMod v) ≠ 0 := by
          intro h0
          rw [ZMod.natCast_eq_zero_iff] at h0
          exact absurd (Nat.le_of_dvd hg0 h0) (by omega)
        rw [← hE.2 (g : ZMod v) hg', ← sum_zmod_int
          (fun i => (E (i : ZMod v) : ℤ) * (E (((i + g) % v : ℕ) : ZMod v) : ℤ))]
        refine sum_congr rfl fun x _ => ?_
        rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val]
      · exact Or.inl (Or.inr hgv)

/-- C24 per pair for a `t`-fixed SDS, as in `ModQSplit.not_hasSDS_of_modQ`. -/
theorem pairs_dvd [hq : Fact q.Prime] {fls rhos : List (List ℕ)}
    (hqnZ : (q : ℤ) ∣ (k : ℤ) - lam) (hlab : ModQSplit.labelOK v t reps 0 labs exps = true)
    (hlen : labs.length = v) (hfr : fls.length = rhos.length)
    (hpairs : (fls.zip rhos).all (fun fr => ModQSplit.pairOK q reps.length labs fr.1 fr.2) = true)
    (hreps : ∀ rep ∈ reps, rep < v) {E : ZMod v → SignType} (hE : IsSDS k lam E)
    (hEfix : ∀ x, E (t • x) = E x) :
    ∀ p ∈ ModQSplit.pairsOf v labs reps rhos, p.1.length = reps.length ∧
      ((q : ℤ) ∣ ModQSplit.dotZ (p.1.map (↑))
          (fun c => (E ((reps.getD c 0 : ℕ) : ZMod v) : ℤ)) ∨
        (q : ℤ) ∣ ModQSplit.dotZ (p.2.map (↑))
          (fun c => (E ((reps.getD c 0 : ℕ) : ZMod v) : ℤ))) := by
  have hEneg : ∀ x, (fun y => E (-y)) (t • x) = (fun y => E (-y)) x := by
    intro x
    change E (-(t • x)) = E (-x)
    rw [← smul_neg, hEfix]
  set r := reps.length with hrdef
  have hq0 : 0 < q := hq.out.pos
  have hlabr' : ∀ i < v, labs.getD i 0 < r := fun i hi =>
    (ModQSplit.labelOK_spec 0 labs exps hlab i (hlen ▸ hi)).1
  have hlabr : ∀ c ∈ labs, c < r := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    have := hlabr' i (hlen ▸ hi)
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at this
  set b : ℕ → ℤ := fun c => (E ((reps.getD c 0 : ℕ) : ZMod v) : ℤ)
  intro p hp
  obtain ⟨rho, hrho, rfl⟩ := List.mem_map.1 hp
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hrho
  have hi' : i < fls.length := hfr ▸ hi
  have hfl : (fls[i], rhos[i]) ∈ fls.zip rhos := by
    rw [List.mem_iff_getElem]; exact ⟨i, by simp; omega, by simp⟩
  have hok := List.all_eq_true.1 hpairs _ hfl
  obtain ⟨ζ, hζf⟩ := ModQSplit.exists_root_fl (K := AlgebraicClosure (ZMod q))
    (ModQSplit.pos_of_pairOK hok)
  obtain ⟨hζv, hrl, hqs, hper⟩ := ModQSplit.periods_of_pairOK hq0 hok hlabr hζf
  rw [hlen] at hζv hper
  refine ⟨hrl, ?_⟩
  have hψ : ∑ x : ZMod v, ModQSplit.zchar v ζ hζv (Multiplicative.ofAdd x) = 0 := by
    simp only [ModQSplit.zchar, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
    rw [ModQSplit.sum_zmod v (fun i => ζ ^ i)]
    have : ∀ i ∈ Finset.range v, ζ ^ i =
        ∑ c ∈ Finset.range r, if labs.getD i 0 = c then ζ ^ i else 0 := by
      intro i hi
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 (hlabr' i (Finset.mem_range.1 hi)))]
    rw [Finset.sum_congr rfl this, Finset.sum_comm,
      Finset.sum_congr rfl fun c hc => hper c (Finset.mem_range.1 hc), ← Nat.cast_sum,
      ← hrl, ModQSplit.sum_getD]
    exact (CharP.cast_eq_zero_iff _ q _).2 hqs
  rcases hE.charSum_eq_zero_or q hqnZ (ModQSplit.zchar v ζ hζv) hψ with h0 | h0
  · left
    rw [ModQSplit.charSum_of_fixed hlab hlen rfl hζv hper hEfix] at h0
    refine (CharP.intCast_eq_zero_iff (AlgebraicClosure (ZMod q)) q _).1 ?_
    rw [ModQSplit.dotZ_cast_eq_sum hrl, Int.cast_sum, ← h0]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [b]
    push_cast; ring
  · right
    rw [ModQSplit.charSum_of_fixed hlab hlen rfl hζv hper hEneg] at h0
    have hn' : ∀ c < r, (ModQSplit.nidxOf v labs reps).getD c 0 < r := by
      intro c hc
      simp only [ModQSplit.nidxOf, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hc, Option.map_some, Option.getD_some]
      exact hlabr' _ (Nat.mod_lt _ (by have := NeZero.pos v; omega))
    refine (CharP.intCast_eq_zero_iff (AlgebraicClosure (ZMod q)) q _).1 ?_
    rw [ModQSplit.dotZ_negRow hn', Int.cast_sum, ← h0]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hc' := Finset.mem_range.1 hc
    have hrep : reps.getD c 0 < v := by
      apply hreps
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc', Option.getD_some]
      exact List.getElem_mem hc'
    have hnc : (ModQSplit.nidxOf v labs reps).getD c 0 =
        labs.getD ((v - reps.getD c 0) % v) 0 := by
      simp only [ModQSplit.nidxOf, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hc', Option.map_some, Option.getD_some]
    have hE' : E (-((reps.getD c 0 : ℕ) : ZMod v)) =
        E ((reps.getD ((ModQSplit.nidxOf v labs reps).getD c 0) 0 : ℕ) : ZMod v) := by
      rw [ModQSplit.neg_natCast_zmod hrep, hnc, ModQSplit.eq_rep_of_labelOK hlab hEfix
        (hlen ▸ Nat.mod_lt _ (by have := NeZero.pos v; omega))]
    simp only [b, hE']
    push_cast; ring

end RowSoundness

/-- A row: `RowOK` (C9's `t`, the orbits, every pair's periods) and the tree below pair 0's
`E` side close, for the sum `s` (`s² = k + λ (v − 1)`); then `ZMod v` has no SDS. -/
theorem not_hasSDS_of_orbLat {v k : ℕ} [NeZero v] {lam : ℤ} {t q : ℕ} [hq : Fact q.Prime]
    {labs exps reps : List ℕ} {fls rhos : List (List ℕ)} {p0 : List ℕ × List ℕ}
    {prs : List (List ℕ × List ℕ)}
    (h : ModQSplit.RowOK v k lam t q labs exps reps fls rhos (p0 :: prs)) {s : ℤ}
    (hs : s * s = k + lam * ((v : ℤ) - 1)) {w : List ℤ} (hw : wts reps.length labs = w)
    {gs : List ℕ}
    (hT : TC q (fun y => y.length = reps.length ∧ okFull w k s (okRow v lam labs gs) y = true)
      (prs.map fun p => (p.1.map (↑), p.2.map (↑))) [p0.1.map (↑)]) :
    ¬ HasSDS (ZMod v) k lam := by
  obtain ⟨hk0, hkv, hn, hcop, hqn, htv, hpf, hlen, hlab, hreps, hfr, hpairs, hprs⟩ := h
  rintro ⟨D, hD⟩
  have hnz : (k : ℤ) - lam = (((k : ℤ) - lam).toNat : ℤ) := (Int.toNat_of_nonneg hn.le).symm
  have hpos : 0 < ((k : ℤ) - lam).toNat := by omega
  have hcard : Fintype.card (ZMod v) = v := ZMod.card v
  have hcopZ : IsCoprime (Fintype.card (ZMod v) : ℤ) ((k : ℤ) - lam) := by
    rw [hcard, hnz]; exact Nat.isCoprime_iff_coprime.2 hcop
  obtain ⟨a, ha⟩ := hD.exists_translate_fixed' hn.ne' hcopZ
  have hfix := ha t (by rw [hcard]; exact htv) fun p hp hpn => by
    rw [hnz, Int.natCast_dvd_natCast] at hpn
    obtain ⟨f, -, hf⟩ := hpf p (List.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd hpos hpn)))
      (Nat.mod_eq_zero_of_dvd hpn) (isPrimeTD_of_prime hp)
    exact ⟨f, fun x => zmod_nsmul_eq_of_mod hf x⟩
  have hqnZ : (q : ℤ) ∣ (k : ℤ) - lam := by
    rw [hnz]; exact Int.natCast_dvd_natCast.2 (Nat.dvd_of_mod_eq_zero hqn)
  have hpd : ∀ E : ZMod v → SignType, IsSDS k lam E → (∀ x, E (t • x) = E x) →
      ∀ p ∈ p0 :: prs, p.1.length = reps.length ∧
        ((q : ℤ) ∣ ModQSplit.dotZ (p.1.map (↑))
            (fun c => (E ((reps.getD c 0 : ℕ) : ZMod v) : ℤ)) ∨
          (q : ℤ) ∣ ModQSplit.dotZ (p.2.map (↑))
            (fun c => (E ((reps.getD c 0 : ℕ) : ZMod v) : ℤ))) := by
    intro E hE hEfix
    rw [← hprs]
    exact pairs_dvd hqnZ hlab hlen hfr hpairs hreps hE hEfix
  have hp2 : ∀ p ∈ p0 :: prs, p.2.length = reps.length := by
    intro p hp
    rw [← hprs] at hp
    obtain ⟨rho, -, rfl⟩ := List.mem_map.1 hp
    simp [ModQSplit.negRow]
  -- the tree for a fixed SDS with sum `s` on pair 0's `E` side
  have key : ∀ E : ZMod v → SignType, IsSDS k lam E → (∀ x, E (t • x) = E x) →
      ∑ x, (E x : ℤ) = s → (q : ℤ) ∣ ModQSplit.dotZ (p0.1.map (↑))
        (fun c => (E ((reps.getD c 0 : ℕ) : ZMod v) : ℤ)) → False := by
    intro E hE hEfix hEs h0
    obtain ⟨hyl, hyok⟩ := okFull_orbit hE hEfix hlab hlen hEs gs
    have hyc : ∀ c < reps.length, ((List.range reps.length).map fun c =>
        (E ((reps.getD c 0 : ℕ) : ZMod v) : ℤ)).getD c 0 =
          (E ((reps.getD c 0 : ℕ) : ZMod v) : ℤ) := by
      intro c hc
      simp [List.getD_eq_getElem?_getD, hc]
    refine hT _ ⟨hyl, hw ▸ hyok⟩ (fun row hr => ?_) (fun p hp => ?_)
    · rw [List.mem_singleton] at hr
      subst hr
      obtain ⟨hl0, -⟩ := hpd E hE hEfix p0 List.mem_cons_self
      rw [dotZ_congr _ fun i hi => hyc i (by simpa [hl0] using hi)]
      exact h0
    · obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
      obtain ⟨hl1, hd⟩ := hpd E hE hEfix p' (List.mem_cons_of_mem _ hp')
      have hl2 := hp2 p' (List.mem_cons_of_mem _ hp')
      simp only
      rw [dotZ_congr (p'.1.map (↑)) fun i hi => hyc i (by simpa [hl1] using hi),
        dotZ_congr (p'.2.map (↑)) fun i hi => hyc i (by simpa [hl2] using hi)]
      exact hd
  -- the fixed translate, its sign and pair 0's side
  set E0 : ZMod v → SignType := fun x => D (x + a) with hE0def
  have hE0 : IsSDS k lam E0 := hD.translate a
  have hE0fix : ∀ x, E0 (t • x) = E0 x := hfix
  clear_value E0
  have hsq : (∑ x, (E0 x : ℤ)) * (∑ x, (E0 x : ℤ)) = s * s := by
    rw [← sq, hE0.sum_sq, hcard, hs]
  obtain ⟨E1, hE1, hE1fix, hE1s⟩ : ∃ E1 : ZMod v → SignType, IsSDS k lam E1 ∧
      (∀ x, E1 (t • x) = E1 x) ∧ ∑ x, (E1 x : ℤ) = s := by
    rcases mul_self_eq_mul_self_iff.1 hsq with h1 | h1
    · exact ⟨E0, hE0, hE0fix, h1⟩
    · refine ⟨fun x => -E0 x, hE0.neg, fun x => by simp only [hE0fix], ?_⟩
      simp only [SignType.coe_neg, Finset.sum_neg_distrib, h1, neg_neg]
  obtain ⟨-, h0 | h0⟩ := hpd E1 hE1 hE1fix p0 List.mem_cons_self
  · exact key E1 hE1 hE1fix hE1s h0
  · -- `E1 ∘ neg` puts pair 0 on its `E` side
    have hneg : IsSDS k lam (fun x => E1 (-x)) := by
      refine ⟨?_, fun g hg => ?_⟩
      · rw [← hE1.1]
        exact Finset.card_bij (fun x _ => -x) (by simp) (by simp) fun y hy =>
          ⟨-y, by simpa using hy, by simp⟩
      · rw [← hE1.2 (-g) (neg_ne_zero.2 hg)]
        exact Fintype.sum_equiv (Equiv.neg (ZMod v)) _ _ fun x => by
          simp only [Equiv.neg_apply, neg_add_rev]
          rw [add_comm (-g) (-x)]
    have hnegfix : ∀ x, (fun y => E1 (-y)) (t • x) = (fun y => E1 (-y)) x := by
      intro x
      change E1 (-(t • x)) = E1 (-x)
      rw [← smul_neg, hE1fix]
    have hnegs : ∑ x, (E1 (-x) : ℤ) = s := by
      rw [← hE1s]; exact Fintype.sum_equiv (Equiv.neg (ZMod v)) _ _ fun _ => rfl
    refine key _ hneg hnegfix hnegs ?_
    -- pair 0's second row on `E1` is its first row on `E1 ∘ neg`
    have hp0 : p0 ∈ ModQSplit.pairsOf v labs reps rhos := by rw [hprs]; exact List.mem_cons_self
    obtain ⟨rho, -, hrho⟩ := List.mem_map.1 hp0
    rw [← hrho] at h0 ⊢
    set r := reps.length
    have hlabr' : ∀ i < v, labs.getD i 0 < r := fun i hi =>
      (ModQSplit.labelOK_spec 0 labs exps hlab i (hlen ▸ hi)).1
    have hn' : ∀ c < r, (ModQSplit.nidxOf v labs reps).getD c 0 < r := by
      intro c hc
      simp only [ModQSplit.nidxOf, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hc, Option.map_some, Option.getD_some]
      exact hlabr' _ (Nat.mod_lt _ (by have := NeZero.pos v; omega))
    have hrl : rho.length = r := by
      have := (hpd E1 hE1 hE1fix p0 List.mem_cons_self).1
      rwa [← hrho] at this
    rw [ModQSplit.dotZ_negRow hn'] at h0
    rw [ModQSplit.dotZ_cast_eq_sum hrl]
    convert h0 using 2 with c hc
    have hc' := Finset.mem_range.1 hc
    have hrep : reps.getD c 0 < v := by
      apply hreps
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc', Option.getD_some]
      exact List.getElem_mem hc'
    have hnc : (ModQSplit.nidxOf v labs reps).getD c 0 =
        labs.getD ((v - reps.getD c 0) % v) 0 := by
      simp only [ModQSplit.nidxOf, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hc', Option.map_some, Option.getD_some]
    rw [ModQSplit.neg_natCast_zmod hrep, hnc, ModQSplit.eq_rep_of_labelOK hlab hE1fix
      (hlen ▸ Nat.mod_lt _ (by have := NeZero.pos v; omega))]

end SignedDifferenceSets.OrbitLattice

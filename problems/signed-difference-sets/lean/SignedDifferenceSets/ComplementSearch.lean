module

public import SignedDifferenceSets.OrbitSearch

/-!
# The complement orbit exhaust with monotone pruning (R89's RM kills)

For an SDS `D` fixed by `x ↦ t x`, the complement `X = 1 − D` takes values `0, 1, 2`, is
constant on the cycles of `t` and has `Σ_y X(y) X(y + g) = v − 2s + λ + n·[g = 0]`. `go`
assigns `2, 1, 0` to the classes in order and keeps, for each class root `g`, the correlation
of `X` restricted to the classes assigned so far (`pcorr`, updated by `step`); every term is
`≥ 0`, so a partial value above the full one prunes (`pcorr_mono`). The counts of `1`s
(`v − k`) and `2`s (`(k − s)/2`) prune through OrbitSearch's `reachMask`. `go_sound`: if a
valid `X` exists, its branch is never cut and its leaf passes, so `go` is `false`.
`cplCheck` builds the classes and weights as `orbitCheck` does (`cplCheck_sound`);
`cplExhaust` is the check on a row `Grp ms` (`cplExhaust_sound`).
-/

@[expose] public section

namespace SignedDifferenceSets

namespace CplSearch

open OrbitSearch

/-! ### The search

The partial correlations at all shifts are packed into one number, `b` bits per shift
(`pkL`), so each node costs a few big-number operations. -/

/-- Entry `W[a][b]`. -/
def ent (W : List (List ℕ)) (a b : ℕ) : ℕ := (W.getD a []).getD b 0

/-- `Σ_j row_j wl_j` over the shorter list. -/
def dot (row wl : List ℕ) : ℕ := (List.zipWith (· * ·) row wl).sum

/-- The values of a list packed in fields of `b` bits. -/
def pkL (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: l => x + 2 ^ b * pkL b l

/-- Every packed field is at most its cap. -/
def fits (b : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | c :: cs, A => decide (A % 2 ^ b ≤ c) && fits b cs (A / 2 ^ b)

/-- Level `i`'s data: the reach mask of the classes from `i` on, the packed `W[i][i]` and the
packed `W[i][j] + W[j][i]` for `j = i − 1, …, 0`. -/
def lvData (sh : List (List (List ℕ) × ℕ)) (b B : ℕ) (cls : List (ℕ × ℕ)) (i : ℕ) :
    ℕ × ℕ × List ℕ :=
  (reachMask B (cls.drop i), pkL b (sh.map fun p => ent p.1 i i),
    (List.range i).reverse.map fun j => pkL b (sh.map fun p => ent p.1 i j + ent p.1 j i))

/-- The packed partial correlations after one more class value `x`. -/
def nxt (x A d : ℕ) (rows wl : List ℕ) : ℕ := A + x * (x * d + dot rows wl)

/-- No completion of the values `wl` (newest first; packed partial correlations `A`, `z` ones
and `m` twos so far) by `2`, `1` or `0` on the classes `cls` keeps every field below `caps`
and ends at `CAP` with `Z` ones and `M` twos. -/
def go (b : ℕ) (caps : List ℕ) (CAP Z M B : ℕ) :
    List (ℕ × ℕ × List ℕ) → List (ℕ × ℕ) → List ℕ → ℕ → ℕ → ℕ → Bool
  | _, [], _, A, z, m => !(z == Z && m == M && A == CAP)
  | [], _ :: _, _, _, _, _ => false
  | (mk, d, rows) :: lvs, (_, sz) :: cls, wl, A, z, m =>
    !(decide (z ≤ Z) && decide (m ≤ M) && mk.testBit ((M - m) * B + (Z - z))) ||
      ((!fits b caps (nxt 2 A d rows wl) ||
          go b caps CAP Z M B lvs cls (2 :: wl) (nxt 2 A d rows wl) z (m + sz)) &&
        (!fits b caps (nxt 1 A d rows wl) ||
          go b caps CAP Z M B lvs cls (1 :: wl) (nxt 1 A d rows wl) (z + sz) m) &&
        go b caps CAP Z M B lvs cls (0 :: wl) A z m)

/-! ### Soundness on the numbers -/

/-- The correlation of the first `i` class values. -/
def pcorr (W : List (List ℕ)) (val : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∑ a ∈ Finset.range i, ∑ b ∈ Finset.range i, val a * (ent W a b * val b)

theorem pcorr_succ (W : List (List ℕ)) (val : ℕ → ℕ) (i : ℕ) :
    pcorr W val (i + 1) = pcorr W val i +
      val i * (val i * ent W i i + ∑ j ∈ Finset.range i, (ent W i j + ent W j i) * val j) := by
  have h : val i * ∑ j ∈ Finset.range i, (ent W i j + ent W j i) * val j =
      ∑ a ∈ Finset.range i, val a * (ent W a i * val i) +
        ∑ b ∈ Finset.range i, val i * (ent W i b * val b) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [pcorr, Finset.sum_range_succ, Finset.sum_add_distrib]
  rw [mul_add, h]
  ring

theorem pcorr_mono (W : List (List ℕ)) (val : ℕ → ℕ) {i r : ℕ} (hir : i ≤ r) :
    pcorr W val i ≤ pcorr W val r := by
  have hsub : Finset.range i ⊆ Finset.range r := Finset.range_subset_range.2 hir
  calc pcorr W val i ≤ ∑ a ∈ Finset.range i, ∑ b ∈ Finset.range r, val a * (ent W a b * val b) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum_of_subset hsub
    _ ≤ pcorr W val r := Finset.sum_le_sum_of_subset hsub

theorem pkL_add {α : Type*} (b : ℕ) (F G : α → ℕ) : ∀ l : List α,
    pkL b (l.map F) + pkL b (l.map G) = pkL b (l.map fun p => F p + G p)
  | [] => rfl
  | p :: l => by
    simp only [List.map_cons, pkL, ← pkL_add b F G l]
    ring

theorem pkL_mul {α : Type*} (b c : ℕ) (F : α → ℕ) : ∀ l : List α,
    c * pkL b (l.map F) = pkL b (l.map fun p => c * F p)
  | [] => by simp [pkL]
  | p :: l => by
    simp only [List.map_cons, pkL, ← pkL_mul b c F l]
    ring

theorem pkL_zero {α : Type*} (b : ℕ) : ∀ l : List α, pkL b (l.map fun _ => 0) = 0
  | [] => rfl
  | _ :: l => by simp only [List.map_cons, pkL, pkL_zero b l, mul_zero, add_zero]

theorem fits_pkL {α : Type*} (b : ℕ) (F C : α → ℕ) : ∀ l : List α,
    (∀ p ∈ l, F p ≤ C p ∧ F p < 2 ^ b) → fits b (l.map C) (pkL b (l.map F)) = true
  | [] => fun _ => rfl
  | p :: l => fun h => by
    have hp := h p List.mem_cons_self
    have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
    have e1 : (F p + 2 ^ b * pkL b (l.map F)) % 2 ^ b = F p := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.2]
    have e2 : (F p + 2 ^ b * pkL b (l.map F)) / 2 ^ b = pkL b (l.map F) := by
      rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hp.2, zero_add]
    simp only [List.map_cons, pkL, fits, e1, e2, hp.1, decide_true, Bool.true_and]
    exact fits_pkL b F C l fun q hq => h q (List.mem_cons_of_mem _ hq)

theorem dot_map (R w : ℕ → ℕ) : ∀ js : List ℕ,
    dot (js.map R) (js.map w) = (js.map fun j => R j * w j).sum
  | [] => rfl
  | j :: js => by
    have ih := dot_map R w js
    simp only [dot, List.map_cons, List.zipWith_cons_cons, List.sum_cons] at ih ⊢
    rw [ih]

theorem sum_pkL {α : Type*} (b : ℕ) (H : ℕ → α → ℕ) (w : ℕ → ℕ) (l : List α) :
    ∀ js : List ℕ, (js.map fun j => pkL b (l.map (H j)) * w j).sum =
      pkL b (l.map fun p => (js.map fun j => H j p * w j).sum)
  | [] => by simp only [List.map_nil, List.sum_nil]; exact (pkL_zero b l).symm
  | j :: js => by
    rw [List.map_cons, List.sum_cons, sum_pkL b H w l js, mul_comm, pkL_mul, pkL_add]
    simp only [List.map_cons, List.sum_cons, mul_comm]

theorem sum_range_list (g : ℕ → ℕ) (i : ℕ) :
    ((List.range i).reverse.map g).sum = ∑ j ∈ Finset.range i, g j := by
  rw [List.map_reverse, List.sum_reverse]
  induction i with
  | zero => simp
  | succ i ih => rw [List.range_succ, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]; simp

/-- The packed step is `pcorr`'s step. -/
theorem nxt_pcorr {α : Type*} (b : ℕ) (W : α → List (List ℕ)) (val : ℕ → ℕ) (i : ℕ)
    (l : List α) :
    nxt (val i) (pkL b (l.map fun p => pcorr (W p) val i)) (pkL b (l.map fun p => ent (W p) i i))
        ((List.range i).reverse.map fun j => pkL b (l.map fun p => ent (W p) i j + ent (W p) j i))
        ((List.range i).reverse.map val) =
      pkL b (l.map fun p => pcorr (W p) val (i + 1)) := by
  rw [nxt, dot_map (fun j => pkL b (l.map fun p => ent (W p) i j + ent (W p) j i)) val,
    sum_pkL b (fun j p => ent (W p) i j + ent (W p) j i) val l, pkL_mul, pkL_add, pkL_mul,
    pkL_add]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  rw [pcorr_succ, sum_range_list]

/-- `2 ↦ 1`, `1 ↦ −1`, else `0`: the code `reachMask` counts. -/
def enc (τ : ℕ → ℤ) (c : ℕ) : ℤ := if τ c = 2 then 1 else if τ c = 1 then -1 else 0

theorem go_sound {sh : List (List (List ℕ) × ℕ)} {b r Z M B : ℕ} {CLS : List (ℕ × ℕ)}
    (hr : CLS.length = r) {τ : ℕ → ℤ}
    (hτ : ∀ a < r, τ (CLS.getD a (0, 0)).1 = 0 ∨ τ (CLS.getD a (0, 0)).1 = 1 ∨
      τ (CLS.getD a (0, 0)).1 = 2)
    (hcap : ∀ p ∈ sh, p.2 < 2 ^ b)
    (hfull : ∀ p ∈ sh, pcorr p.1 (fun a => (τ (CLS.getD a (0, 0)).1).toNat) r = p.2) :
    ∀ (cls : List (ℕ × ℕ)) (i : ℕ) (lvs : List (ℕ × ℕ × List ℕ)) (A : ℕ) (z m : ℕ),
      i ≤ r → cls = CLS.drop i → lvs = ((List.range r).map (lvData sh b B CLS)).drop i →
      A = pkL b (sh.map fun p => pcorr p.1 (fun a => (τ (CLS.getD a (0, 0)).1).toNat) i) →
      m + cnt (enc τ) 1 cls = M → z + cnt (enc τ) (-1) cls = Z →
      go b (sh.map Prod.snd) (pkL b (sh.map Prod.snd)) Z M B lvs cls
        ((List.range i).reverse.map fun a => (τ (CLS.getD a (0, 0)).1).toNat) A z m =
          false := by
  set val : ℕ → ℕ := fun a => (τ (CLS.getD a (0, 0)).1).toNat with hval
  have hfits (i : ℕ) (hi : i ≤ r) :
      fits b (sh.map Prod.snd) (pkL b (sh.map fun p => pcorr p.1 val i)) = true :=
    fits_pkL b _ _ sh fun p hp =>
      ⟨(hfull p hp) ▸ pcorr_mono p.1 val hi,
        lt_of_le_of_lt ((hfull p hp) ▸ pcorr_mono p.1 val hi) (hcap p hp)⟩
  intro cls
  induction cls with
  | nil =>
    intro i lvs A z m hi hcls _ hA hm hz
    have hir : i = r := by
      have := congrArg List.length hcls
      rw [List.length_drop, List.length_nil] at this
      omega
    subst hir
    simp only [cnt, add_zero] at hm hz
    have hAeq : A = pkL b (sh.map Prod.snd) := by
      rw [hA]
      exact congrArg (pkL b) (List.map_congr_left fun p hp => hfull p hp)
    simp [go, hz, hm, hAeq]
  | cons cz cls ih =>
    intro i lvs A z m hi hcls hlvs hA hm hz
    obtain ⟨c, sz⟩ := cz
    have hlen : i < r := by
      by_contra h
      rw [List.drop_eq_nil_of_le (by omega)] at hcls
      exact List.cons_ne_nil _ _ hcls
    have hcls0 := hcls
    rw [List.drop_eq_getElem_cons (show i < CLS.length by omega)] at hcls
    obtain ⟨hci, hcls'⟩ := List.cons.inj hcls
    rw [List.drop_eq_getElem_cons (show i < ((List.range r).map (lvData sh b B CLS)).length by
      simp; omega)] at hlvs
    simp only [List.getElem_map, List.getElem_range] at hlvs
    rw [hlvs]
    have hci' : (CLS.getD i (0, 0)).1 = c := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < CLS.length by omega),
        Option.getD_some, ← hci]
    have hvi : val i = (τ c).toNat := by simp only [hval, hci']
    -- the reach test passes
    have hM' : M - m = cnt (enc τ) 1 ((c, sz) :: cls) := by omega
    have hZ' : Z - z = cnt (enc τ) (-1) ((c, sz) :: cls) := by omega
    have hbit := testBit_reachMask B (enc τ) ((c, sz) :: cls)
    rw [← hM', ← hZ', hcls0] at hbit
    have hrange (x : ℕ) (hx : val i = x) :
        x :: (List.range i).reverse.map val = (List.range (i + 1)).reverse.map val := by
      rw [List.range_succ, List.reverse_append, List.map_append, ← hx]
      rfl
    have hnxt (x : ℕ) (hx : val i = x) :
        nxt x A (pkL b (sh.map fun p => ent p.1 i i))
          ((List.range i).reverse.map fun j => pkL b (sh.map fun p => ent p.1 i j + ent p.1 j i))
          ((List.range i).reverse.map val) = pkL b (sh.map fun p => pcorr p.1 val (i + 1)) := by
      rw [hA, ← hx]
      exact nxt_pcorr b Prod.fst val i sh
    simp only [cnt] at hm hz
    simp only [lvData, go, show z ≤ Z by omega, show m ≤ M by omega, decide_true, hbit,
      Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_false_iff]
    rcases hτ i hlen with h | h | h
    · rw [hci'] at h
      right
      have he : enc τ c = 0 := by simp [enc, h]
      rw [he] at hm hz
      simp only [show ¬ (0 : ℤ) = 1 by norm_num, show ¬ (0 : ℤ) = -1 by norm_num,
        ite_false, zero_add] at hm hz
      have hv0 : val i = 0 := by rw [hvi, h]; rfl
      rw [hrange 0 hv0]
      refine ih (i + 1) _ A z m (by omega) hcls' rfl ?_ hm hz
      rw [hA]
      refine congrArg (pkL b) (List.map_congr_left fun p _ => ?_)
      rw [pcorr_succ, hv0, zero_mul, add_zero]
    · rw [hci'] at h
      left; right
      have he : enc τ c = -1 := by simp [enc, h]
      rw [he] at hm hz
      simp only [show ¬ (-1 : ℤ) = 1 by norm_num, ite_false, ite_true, zero_add] at hm hz
      have hv1 : val i = 1 := by rw [hvi, h]; rfl
      rw [hnxt 1 hv1, hfits (i + 1) (by omega), Bool.not_true, Bool.false_or, hrange 1 hv1]
      exact ih (i + 1) _ _ (z + sz) m (by omega) hcls' rfl rfl hm (by omega)
    · rw [hci'] at h
      left; left
      have he : enc τ c = 1 := by simp [enc, h]
      rw [he] at hm hz
      simp only [show ¬ (1 : ℤ) = -1 by norm_num, ite_false, ite_true, zero_add] at hm hz
      have hv2 : val i = 2 := by rw [hvi, h]; rfl
      rw [hnxt 2 hv2, hfits (i + 1) (by omega), Bool.not_true, Bool.false_or, hrange 2 hv2]
      exact ih (i + 1) _ _ z (m + sz) (by omega) hcls' rfl rfl (by omega) hz

/-! ### Splitting the search over its first levels -/

/-- `go` at the node reached by the class values `p` (oldest first); `true` when the walk is cut
on the way. -/
def goAt (b : ℕ) (caps : List ℕ) (CAP Z M B : ℕ) :
    List ℕ → List (ℕ × ℕ × List ℕ) → List (ℕ × ℕ) → List ℕ → ℕ → ℕ → ℕ → Bool
  | [], lvs, cls, wl, A, z, m => go b caps CAP Z M B lvs cls wl A z m
  | _ :: _, lvs, [], wl, A, z, m => go b caps CAP Z M B lvs [] wl A z m
  | _ :: _, [], _ :: _, _, _, _, _ => false
  | x :: p, (mk, d, rows) :: lvs, (_, sz) :: cls, wl, A, z, m =>
    !(decide (z ≤ Z) && decide (m ≤ M) && mk.testBit ((M - m) * B + (Z - z))) ||
      if x = 2 then
        !fits b caps (nxt 2 A d rows wl) ||
          goAt b caps CAP Z M B p lvs cls (2 :: wl) (nxt 2 A d rows wl) z (m + sz)
      else if x = 1 then
        !fits b caps (nxt 1 A d rows wl) ||
          goAt b caps CAP Z M B p lvs cls (1 :: wl) (nxt 1 A d rows wl) (z + sz) m
      else goAt b caps CAP Z M B p lvs cls (0 :: wl) A z m

/-- All value lists of length `d` over `2, 1, 0`. -/
def paths : ℕ → List (List ℕ)
  | 0 => [[]]
  | d + 1 => [2, 1, 0].flatMap fun x => (paths d).map (x :: ·)

theorem paths_ne_nil : ∀ d, ∃ p, p ∈ paths d
  | 0 => ⟨[], by simp [paths]⟩
  | d + 1 => by
    obtain ⟨p, hp⟩ := paths_ne_nil d
    exact ⟨2 :: p, by simp [paths, hp]⟩

theorem mem_paths {d : ℕ} {x : ℕ} {p : List ℕ} (hx : x = 2 ∨ x = 1 ∨ x = 0) (hp : p ∈ paths d) :
    x :: p ∈ paths (d + 1) := by
  simp only [paths, List.mem_flatMap, List.mem_cons, List.mem_map]
  exact ⟨x, by omega, p, hp, rfl⟩

/-- If `goAt` holds on every path of length `d`, `go` holds. -/
theorem go_of_goAt {b : ℕ} {caps : List ℕ} {CAP Z M B : ℕ} : ∀ (d : ℕ)
    (lvs : List (ℕ × ℕ × List ℕ)) (cls : List (ℕ × ℕ)) (wl : List ℕ) (A z m : ℕ),
    (∀ p ∈ paths d, goAt b caps CAP Z M B p lvs cls wl A z m = true) →
      go b caps CAP Z M B lvs cls wl A z m = true
  | 0, lvs, cls, wl, A, z, m, h => h [] (by simp [paths])
  | d + 1, lvs, [], wl, A, z, m, h => by
    obtain ⟨p, hp⟩ := paths_ne_nil d
    have := h (2 :: p) (mem_paths (by omega) hp)
    simpa [goAt] using this
  | d + 1, [], c :: cls, wl, A, z, m, h => by
    obtain ⟨p, hp⟩ := paths_ne_nil d
    have := h (2 :: p) (mem_paths (by omega) hp)
    simp [goAt] at this
  | d + 1, (mk, dd, rows) :: lvs, (c, sz) :: cls, wl, A, z, m, h => by
    have h2 := fun p hp => h (2 :: p) (mem_paths (by omega) hp)
    have h1 := fun p hp => h (1 :: p) (mem_paths (by omega) hp)
    have h0 := fun p hp => h (0 :: p) (mem_paths (by omega) hp)
    simp only [goAt, ↓reduceIte, show (1 : ℕ) ≠ 2 by omega, show (0 : ℕ) ≠ 2 by omega,
      show (0 : ℕ) ≠ 1 by omega] at h2 h1 h0
    simp only [go]
    by_cases hr : (decide (z ≤ Z) && decide (m ≤ M) &&
        mk.testBit ((M - m) * B + (Z - z))) = true
    · simp only [hr, Bool.not_true, Bool.false_or] at h2 h1 h0 ⊢
      simp only [Bool.and_eq_true]
      refine ⟨⟨?_, ?_⟩, go_of_goAt d _ _ _ _ _ _ h0⟩
      · by_cases hf : fits b caps (nxt 2 A dd rows wl) = true
        · simp only [hf, Bool.not_true, Bool.false_or] at h2 ⊢
          exact go_of_goAt d _ _ _ _ _ _ h2
        · simp [hf]
      · by_cases hf : fits b caps (nxt 1 A dd rows wl) = true
        · simp only [hf, Bool.not_true, Bool.false_or] at h1 ⊢
          exact go_of_goAt d _ _ _ _ _ _ h1
        · simp [hf]
    · simp [hr]

/-- A split tree: its leaves are the paths at which the search is resumed. -/
inductive STree where
  | leaf : STree
  | node : STree → STree → STree → STree

/-- The paths to the leaves, children in the order `2, 1, 0`. -/
def STree.leaves : STree → List (List ℕ)
  | .leaf => [[]]
  | .node a b c => a.leaves.map (2 :: ·) ++ b.leaves.map (1 :: ·) ++ c.leaves.map (0 :: ·)

theorem STree.leaves_ne_nil : ∀ t : STree, ∃ p, p ∈ t.leaves
  | .leaf => ⟨[], by simp [STree.leaves]⟩
  | .node a _ _ => by
    obtain ⟨p, hp⟩ := STree.leaves_ne_nil a
    exact ⟨2 :: p, by simp [STree.leaves, hp]⟩

/-- If `goAt` holds at every leaf of `t`, `go` holds. -/
theorem go_of_leaves {b : ℕ} {caps : List ℕ} {CAP Z M B : ℕ} : ∀ (t : STree)
    (lvs : List (ℕ × ℕ × List ℕ)) (cls : List (ℕ × ℕ)) (wl : List ℕ) (A z m : ℕ),
    (∀ p ∈ t.leaves, goAt b caps CAP Z M B p lvs cls wl A z m = true) →
      go b caps CAP Z M B lvs cls wl A z m = true
  | .leaf, lvs, cls, wl, A, z, m, h => h [] (by simp [STree.leaves])
  | .node t2 _ _, lvs, [], wl, A, z, m, h => by
    obtain ⟨p, hp⟩ := STree.leaves_ne_nil t2
    have := h (2 :: p) (by simp [STree.leaves, hp])
    simpa [goAt] using this
  | .node t2 _ _, [], c :: cls, wl, A, z, m, h => by
    obtain ⟨p, hp⟩ := STree.leaves_ne_nil t2
    have := h (2 :: p) (by simp [STree.leaves, hp])
    simp [goAt] at this
  | .node t2 t1 t0, (mk, dd, rows) :: lvs, (c, sz) :: cls, wl, A, z, m, h => by
    have h2 := fun p (hp : p ∈ t2.leaves) => h (2 :: p) (by simp [STree.leaves, hp])
    have h1 := fun p (hp : p ∈ t1.leaves) => h (1 :: p) (by simp [STree.leaves, hp])
    have h0 := fun p (hp : p ∈ t0.leaves) => h (0 :: p) (by simp [STree.leaves, hp])
    simp only [goAt, ↓reduceIte, show (1 : ℕ) ≠ 2 by omega, show (0 : ℕ) ≠ 2 by omega,
      show (0 : ℕ) ≠ 1 by omega] at h2 h1 h0
    simp only [go]
    by_cases hr : (decide (z ≤ Z) && decide (m ≤ M) &&
        mk.testBit ((M - m) * B + (Z - z))) = true
    · simp only [hr, Bool.not_true, Bool.false_or] at h2 h1 h0 ⊢
      simp only [Bool.and_eq_true]
      refine ⟨⟨?_, ?_⟩, go_of_leaves t0 _ _ _ _ _ _ h0⟩
      · by_cases hf : fits b caps (nxt 2 A dd rows wl) = true
        · simp only [hf, Bool.not_true, Bool.false_or] at h2 ⊢
          exact go_of_leaves t2 _ _ _ _ _ _ h2
        · simp [hf]
      · by_cases hf : fits b caps (nxt 1 A dd rows wl) = true
        · simp only [hf, Bool.not_true, Bool.false_or] at h1 ⊢
          exact go_of_leaves t1 _ _ _ _ _ _ h1
        · simp [hf]
    · simp [hr]

/-- `L.all P` from its first `n` and the rest, slice by slice. -/
def Covers {α : Type*} (P : α → Bool) : List α → List ℕ → Prop
  | L, [] => L.all P = true
  | L, n :: ns => (L.take n).all P = true ∧ Covers P (L.drop n) ns

theorem all_of_covers {α : Type*} {P : α → Bool} : ∀ (L : List α) (ns : List ℕ),
    Covers P L ns → L.all P = true
  | _, [], h => h
  | L, n :: ns, h => by
    have h2 := all_of_covers (L.drop n) ns h.2
    rw [← List.take_append_drop n L, List.all_append, h.1, h2, Bool.and_self]

/-- `(L.drop a).all P` slice by slice, offsets absolute. -/
def CoversFrom {α : Type*} (P : α → Bool) (L : List α) : ℕ → List ℕ → Prop
  | a, [] => (L.drop a).all P = true
  | a, n :: ns => ((L.drop a).take n).all P = true ∧ CoversFrom P L (a + n) ns

theorem all_of_coversFrom {α : Type*} {P : α → Bool} {L : List α} : ∀ (a : ℕ) (ns : List ℕ),
    CoversFrom P L a ns → (L.drop a).all P = true
  | _, [], h => h
  | a, n :: ns, h => by
    have h2 := all_of_coversFrom (a + n) ns h.2
    rw [← List.take_append_drop n (L.drop a), List.all_append, h.1, List.drop_drop, h2,
      Bool.and_self]

/-! ### The check on `0, …, v − 1` -/

/-! ### Pair counts by packed histograms

`posTab` packs the place of `lab y` in `ord` for every `y`; `histo` adds `2^(w (a r + b))` for
every `y` whose classes sit at places `a`, `b` at `y`, `y + g`, so field `a r + b` counts them
(`ent_wts`); `pcorr_histo` turns them into the correlation at `g`. -/

/-- Field `c` (of `w` bits) of `X`. -/
def getF (w X c : ℕ) : ℕ := X / 2 ^ (w * c) % 2 ^ w

/-- The place of `lab y` in `ord`, packed for `y < v`. -/
def posTab (v w2 : ℕ) (lab : ℕ → ℕ) (ord : List ℕ) : ℕ :=
  pkL w2 ((List.range v).map fun y => ord.idxOf (lab y))

/-- The packed pair counts at the shift `g`. -/
def histo (v w w2 r P : ℕ) (add : ℕ → ℕ → ℕ) (g : ℕ) : ℕ :=
  ((List.range v).map fun y => 2 ^ (w * (getF w2 P y * r + getF w2 P (add y g)))).sum

/-- The count matrix read from a histogram. -/
def wts (w r H : ℕ) : List (List ℕ) :=
  (List.range r).map fun a => (List.range r).map fun b => getF w H (a * r + b)

/-- Per class root `g` (in the order `ord`): the pair counts at `g` and the target
`n·[g = 0] + v − 2s + λ`. -/
def shiftsH (v : ℕ) (add : ℕ → ℕ → ℕ) (lab : ℕ → ℕ) (ord : List ℕ) (k : ℕ) (lam s : ℤ) :
    List (List (List ℕ) × ℕ) :=
  ord.map fun g => (wts (Nat.log2 v + 1) ord.length (histo v (Nat.log2 v + 1)
      (Nat.log2 ord.length + 1) ord.length (posTab v (Nat.log2 ord.length + 1) lab ord) add g),
    ((if g = 0 then (k : ℤ) - lam else 0) + ((v : ℤ) - 2 * s + lam)).toNat)

theorem pkL_eq_sum (w : ℕ) : ∀ l : List ℕ,
    pkL w l = ∑ c ∈ Finset.range l.length, l.getD c 0 * 2 ^ (w * c)
  | [] => by simp [pkL]
  | x :: l => by
    rw [pkL, pkL_eq_sum w l, List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, mul_zero, pow_zero, mul_one]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mul_add, mul_one, pow_add]
    ring

theorem getF_pkL (w : ℕ) : ∀ (l : List ℕ) (c : ℕ), (∀ x ∈ l, x < 2 ^ w) →
    getF w (pkL w l) c = l.getD c 0
  | [], c, _ => by simp [getF, pkL]
  | x :: l, 0, h => by
    simp only [getF, mul_zero, pow_zero, Nat.div_one, pkL, List.getD_cons_zero]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h x List.mem_cons_self)]
  | x :: l, c + 1, h => by
    have hx := h x List.mem_cons_self
    have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
    have e : (x + 2 ^ w * pkL w l) / 2 ^ (w * (c + 1)) = pkL w l / 2 ^ (w * c) := by
      rw [mul_add, mul_one, pow_add, mul_comm (2 ^ (w * c)), ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hx, zero_add]
    change (x + 2 ^ w * pkL w l) / 2 ^ (w * (c + 1)) % 2 ^ w = (x :: l).getD (c + 1) 0
    rw [e, List.getD_cons_succ]
    exact getF_pkL w l c fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem sum_map_range' (F : ℕ → ℕ) (v : ℕ) :
    ((List.range v).map F).sum = ∑ y ∈ Finset.range v, F y := by
  induction v with
  | zero => simp
  | succ v ih => rw [List.range_succ, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]; simp

theorem getD_map_range (F : ℕ → ℕ) {n c : ℕ} (hc : c < n) :
    ((List.range n).map F).getD c 0 = F c := by
  simp [List.getD_eq_getElem?_getD, hc]

theorem decode {r x p y q : ℕ} (hp : p < r) (hq : q < r) :
    x * r + p = y * r + q ↔ x = y ∧ p = q := by
  constructor
  · intro h
    have hr : 0 < r := lt_of_le_of_lt (Nat.zero_le _) hp
    have e1 : (x * r + p) / r = x := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt hp, zero_add]
    have e2 : (y * r + q) / r = y := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt hq, zero_add]
    have e3 : (x * r + p) % r = p := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp]
    have e4 : (y * r + q) % r = q := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]
    exact ⟨by rw [← e1, h, e2], by rw [← e3, h, e4]⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The histogram's correlation is the correlation of `val` read at the places of `lab`. -/
theorem pcorr_histo {v r w w2 : ℕ} {add : ℕ → ℕ → ℕ} {lab : ℕ → ℕ} {ord : List ℕ}
    (hr : ord.length = r) (hw : v < 2 ^ w) (hw2 : r < 2 ^ w2) (hlab : ∀ y < v, lab y ∈ ord)
    {g : ℕ} (hadd : ∀ y < v, add y g < v) (val : ℕ → ℕ) :
    pcorr (wts w r (histo v w w2 r (posTab v w2 lab ord) add g)) val r =
      ∑ y ∈ Finset.range v, val (ord.idxOf (lab y)) * val (ord.idxOf (lab (add y g))) := by
  classical
  set pos : ℕ → ℕ := fun y => ord.idxOf (lab y) with hpos
  have hposr (y : ℕ) (hy : y < v) : pos y < r := hr ▸ List.idxOf_lt_length_of_mem (hlab y hy)
  have hP (y : ℕ) (hy : y < v) : getF w2 (posTab v w2 lab ord) y = pos y := by
    rw [posTab, getF_pkL w2 _ y, getD_map_range _ hy]
    intro x hx
    obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hx
    exact lt_trans (hposr y' (List.mem_range.1 hy')) hw2
  set code : ℕ → ℕ := fun y => pos y * r + pos (add y g) with hcode
  set cnt : ℕ → ℕ := fun c => ((Finset.range v).filter fun y => code y = c).card with hcnt
  have hcntlt : ∀ x ∈ (List.range (r * r)).map cnt, x < 2 ^ w := fun x hx => by
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 hx
    exact lt_of_le_of_lt ((Finset.card_filter_le _ _).trans (Finset.card_range v).le) hw
  have hmaps : ∀ y ∈ Finset.range v, code y ∈ Finset.range (r * r) := fun y hy => by
    have h1 := hposr y (Finset.mem_range.1 hy)
    have h2 := hposr _ (hadd y (Finset.mem_range.1 hy))
    simp only [Finset.mem_range, hcode]
    nlinarith
  have hH : histo v w w2 r (posTab v w2 lab ord) add g = pkL w ((List.range (r * r)).map cnt) := by
    have e1 : histo v w w2 r (posTab v w2 lab ord) add g =
        ∑ y ∈ Finset.range v, 2 ^ (w * code y) := by
      rw [histo, sum_map_range']
      exact Finset.sum_congr rfl fun y hy => by
        rw [hP y (Finset.mem_range.1 hy), hP _ (hadd y (Finset.mem_range.1 hy))]
    rw [e1, pkL_eq_sum, List.length_map, List.length_range,
      ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hfib : ∀ y ∈ (Finset.range v).filter (fun y => code y = c),
        2 ^ (w * code y) = 2 ^ (w * c) := fun y hy => by rw [(Finset.mem_filter.1 hy).2]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul,
      getD_map_range _ (Finset.mem_range.1 hc)]
  have hent (a b : ℕ) (ha : a < r) (hb : b < r) :
      ent (wts w r (histo v w w2 r (posTab v w2 lab ord) add g)) a b =
        ((Finset.range v).filter fun y => pos y = a ∧ pos (add y g) = b).card := by
    have hab : a * r + b < r * r := by nlinarith
    have e : ent (wts w r (histo v w w2 r (posTab v w2 lab ord) add g)) a b =
        getF w (histo v w w2 r (posTab v w2 lab ord) add g) (a * r + b) := by
      simp [ent, wts, List.getD_eq_getElem?_getD, ha, hb]
    rw [e, hH, getF_pkL w _ _ hcntlt, getD_map_range _ hab]
    refine congrArg Finset.card (Finset.filter_congr fun y hy => ?_)
    exact decode (hposr _ (hadd y (Finset.mem_range.1 hy))) hb
  calc pcorr (wts w r (histo v w w2 r (posTab v w2 lab ord) add g)) val r
      = ∑ a ∈ Finset.range r, ∑ b ∈ Finset.range r, ∑ y ∈ Finset.range v,
          if pos y = a ∧ pos (add y g) = b then val a * val b else 0 := by
        refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
        rw [hent a b (Finset.mem_range.1 ha) (Finset.mem_range.1 hb), Finset.card_filter,
          Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs <;> ring
    _ = ∑ a ∈ Finset.range r, ∑ y ∈ Finset.range v, ∑ b ∈ Finset.range r,
          if pos y = a ∧ pos (add y g) = b then val a * val b else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ y ∈ Finset.range v, ∑ a ∈ Finset.range r, ∑ b ∈ Finset.range r,
          if pos y = a ∧ pos (add y g) = b then val a * val b else 0 := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun y hy => by
        have h1 := hposr y (Finset.mem_range.1 hy)
        have h2 := hposr _ (hadd y (Finset.mem_range.1 hy))
        rw [Finset.sum_eq_single (pos y) (fun a _ ha => Finset.sum_eq_zero fun b _ => by
            simp [Ne.symm ha]) (fun h => absurd (Finset.mem_range.2 h1) h),
          Finset.sum_eq_single (pos (add y g)) (fun b _ hb => by simp [Ne.symm hb])
            (fun h => absurd (Finset.mem_range.2 h2) h)]
        simp [hpos]



/-- The classes in the order `ord` (a permutation of the roots), with their sizes. -/
def ordCls (v : ℕ) (lab : ℕ → ℕ) (ord : List ℕ) : List (ℕ × ℕ) :=
  ord.map fun c => (c, countTo (fun y => lab y == c) v)

/-- The complement exhaust on `0, …, v − 1` with addition `add`, classes in the order `ord`:
`true` when no `X` fixed by `t` with values `0, 1, 2`, `v − k` ones, `(k − s)/2` twos and
correlation `n·[g = 0] + v − 2s + λ` at every class root exists (`cplCheck_sound`). -/
def cplCheck (v : ℕ) (add : ℕ → ℕ → ℕ) (k : ℕ) (lam : ℤ) (t : ℕ) (s : ℤ) (ord : List ℕ) :
    Bool :=
  let sc := fun y => mulIdx add y t t
  let b := Nat.log2 v + 1
  match scan v b sc v 0 (0, 0, 0) with
  | (_, L, Ds) =>
    let cls := ordCls v (field b L) ord
    let sh := shiftsH v add (field b L) ord k lam s
    let bw := Nat.log2 (sh.map Prod.snd).sum + 1
    labelsOK v sc (field b L) (field b Ds) && ord.isPerm (roots v (field b Ds)) &&
      sh.all (fun p => decide (p.2 < 2 ^ bw)) &&
      go bw (sh.map Prod.snd) (pkL bw (sh.map Prod.snd)) (v - k) (((k : ℤ) - s) / 2).toNat
        (v + 1) ((List.range ord.length).map (lvData sh bw (v + 1) cls)) cls [] 0 0 0

/-- The data of `cplCheck`'s search: the prechecks and the arguments of `go` at the root. -/
def cplData (v : ℕ) (add : ℕ → ℕ → ℕ) (k : ℕ) (lam : ℤ) (t : ℕ) (s : ℤ) (ord : List ℕ) :
    Bool × ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × List ℕ) × List (ℕ × ℕ) :=
  let sc := fun y => mulIdx add y t t
  let b := Nat.log2 v + 1
  match scan v b sc v 0 (0, 0, 0) with
  | (_, L, Ds) =>
    let cls := ordCls v (field b L) ord
    let sh := shiftsH v add (field b L) ord k lam s
    let bw := Nat.log2 (sh.map Prod.snd).sum + 1
    (labelsOK v sc (field b L) (field b Ds) && ord.isPerm (roots v (field b Ds)) &&
        sh.all (fun p => decide (p.2 < 2 ^ bw)),
      bw, sh.map Prod.snd, pkL bw (sh.map Prod.snd), v - k, (((k : ℤ) - s) / 2).toNat, v + 1,
      (List.range ord.length).map (lvData sh bw (v + 1) cls), cls)

/-- `goAt` from the root of `cplData`'s search. -/
def goRoot (D : Bool × ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × List ℕ) × List (ℕ × ℕ))
    (p : List ℕ) : Bool :=
  goAt D.2.1 D.2.2.1 D.2.2.2.1 D.2.2.2.2.1 D.2.2.2.2.2.1 D.2.2.2.2.2.2.1 p D.2.2.2.2.2.2.2.1
    D.2.2.2.2.2.2.2.2 [] 0 0 0

/-- `cplCheck` from its prechecks and `goRoot` on every path of length `d`. -/
theorem cplCheck_of_split {v : ℕ} {add : ℕ → ℕ → ℕ} {k : ℕ} {lam : ℤ} {t : ℕ} {s : ℤ}
    {ord : List ℕ} (d : ℕ) (h1 : (cplData v add k lam t s ord).1 = true)
    (h2 : (paths d).all (goRoot (cplData v add k lam t s ord)) = true) :
    cplCheck v add k lam t s ord = true := by
  simp only [cplCheck]
  simp only [cplData] at h1 h2
  generalize scan _ _ _ _ _ _ = res at h1 h2 ⊢
  obtain ⟨_, L, Ds⟩ := res
  simp only at h1 h2 ⊢
  rw [h1, Bool.true_and]
  exact go_of_goAt d _ _ _ _ _ _ fun p hp => List.all_eq_true.1 h2 p hp

/-- `cplCheck` from its prechecks and `goRoot` at every leaf of a split tree. -/
theorem cplCheck_of_tree {v : ℕ} {add : ℕ → ℕ → ℕ} {k : ℕ} {lam : ℤ} {t : ℕ} {s : ℤ}
    {ord : List ℕ} (T : STree) (h1 : (cplData v add k lam t s ord).1 = true)
    (h2 : T.leaves.all (goRoot (cplData v add k lam t s ord)) = true) :
    cplCheck v add k lam t s ord = true := by
  simp only [cplCheck]
  simp only [cplData] at h1 h2
  generalize scan _ _ _ _ _ _ = res at h1 h2 ⊢
  obtain ⟨_, L, Ds⟩ := res
  simp only at h1 h2 ⊢
  rw [h1, Bool.true_and]
  exact go_of_leaves T _ _ _ _ _ _ fun p hp => List.all_eq_true.1 h2 p hp

theorem cnt_enc (τ : ℕ → ℤ) : ∀ cls : List (ℕ × ℕ),
    cnt (enc τ) 1 cls = cnt τ 2 cls ∧ cnt (enc τ) (-1) cls = cnt τ 1 cls
  | [] => ⟨rfl, rfl⟩
  | (c, z) :: cls => by
    obtain ⟨h1, h2⟩ := cnt_enc τ cls
    simp only [cnt, h1, h2, enc]
    by_cases ha : τ c = 2
    · simp [ha]
    · by_cases hb : τ c = 1
      · simp [hb]
      · simp [ha, hb]

/-- `cplCheck` is `true` only if no `f` on `0, …, v − 1` fixed by `t` (through `mulIdx`)
has values `0, 1, 2`, `v − k` ones, `(k − s)/2` twos and correlation
`n·[g = 0] + v − 2s + λ` at every `g < v`. -/
theorem cplCheck_sound {v : ℕ} {add : ℕ → ℕ → ℕ} {k : ℕ} {lam : ℤ} {t : ℕ} {s : ℤ}
    {ord : List ℕ} (h : cplCheck v add k lam t s ord = true) (f : ℕ → ℤ)
    (hf : ∀ y < v, f y = 0 ∨ f y = 1 ∨ f y = 2)
    (hinv : ∀ y < v, f (mulIdx add y t t) = f y)
    (hZ : ((Finset.range v).filter fun y => f y = 1).card = v - k)
    (hM : ((Finset.range v).filter fun y => f y = 2).card = (((k : ℤ) - s) / 2).toNat)
    (hadd : ∀ y g, y < v → g < v → add y g < v)
    (hcorr : ∀ g < v, ∑ y ∈ Finset.range v, f y * f (add y g) =
      (if g = 0 then (k : ℤ) - lam else 0) + ((v : ℤ) - 2 * s + lam)) : False := by
  simp only [cplCheck] at h
  generalize scan _ _ _ _ _ _ = res at h
  obtain ⟨_, L, Ds⟩ := res
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hl, hperm⟩, hall⟩, hg⟩ := h
  generalize field (Nat.log2 v + 1) L = lab at hl hperm hall hg
  generalize field (Nat.log2 v + 1) Ds = dist at hl hperm hall hg
  rw [List.isPerm_iff] at hperm
  have hlab := labelsOK_spec hl hinv
  have hroot : ∀ y < v, lab y ∈ roots v dist := fun y hy => by
    simp only [roots, List.mem_filter, List.mem_range, beq_iff_eq]
    exact ⟨(hlab y hy).1, (hlab y hy).2.1⟩
  have hroot' : ∀ y < v, lab y ∈ ord := fun y hy => hperm.symm.subset (hroot y hy)
  have hkeys : (ordCls v lab ord).map Prod.fst = ord := by
    simp [ordCls, List.map_map, Function.comp_def]
  have hnodup : ord.Nodup := (List.Perm.nodup_iff hperm).2 (List.nodup_range.filter _)
  have hrlt : ∀ a < ord.length, ord.getD a 0 < v := fun a ha => by
    have hm : ord.getD a 0 ∈ ord := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha]
      exact List.getElem_mem ha
    have hm' := hperm.subset hm
    simp only [roots, List.mem_filter, List.mem_range] at hm'
    exact hm'.1
  have hcnt (e : ℤ) :
      cnt f e (ordCls v lab ord) = ((Finset.range v).filter fun y => f y = e).card := by
    have hmaps : Set.MapsTo lab ↑((Finset.range v).filter fun y => f y = e)
        ↑ord.toFinset := fun y hy => by
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hy
      exact List.mem_toFinset.2 (hroot' y hy.1)
    rw [ordCls, cnt_map, ← List.sum_toFinset _ hnodup, Finset.card_eq_sum_card_fiberwise hmaps]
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
  have hlen : (ordCls v lab ord).length = ord.length := by
    simp [ordCls]
  have hfst (a : ℕ) (ha : a < ord.length) :
      ((ordCls v lab ord).getD a (0, 0)).1 = ord.getD a 0 := by
    unfold ordCls
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem ha]
    rfl
  -- the class values as natural numbers
  have hf0 (y : ℕ) (hy : y < v) : ((f y).toNat : ℤ) = f y :=
    Int.toNat_of_nonneg (by rcases hf y hy with h | h | h <;> rw [h] <;> norm_num)
  have hpc (W : List (List ℕ)) :
      pcorr W (fun a => (f ((ordCls v lab ord).getD a (0, 0)).1).toNat)
          ord.length =
        pcorr W (fun a => (f (ord.getD a 0)).toNat) ord.length := by
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    simp only [hfst a (Finset.mem_range.1 ha), hfst b (Finset.mem_range.1 hb)]
  set sh := shiftsH v add lab ord k lam s with hsh
  have hfull : ∀ p ∈ sh,
      pcorr p.1 (fun a => (f ((ordCls v lab ord).getD a (0, 0)).1).toNat)
        (ordCls v lab ord).length = p.2 := by
    intro p hp
    simp only [hsh, shiftsH, List.mem_map] at hp
    obtain ⟨g, hgm, rfl⟩ := hp
    have hgv : g < v := by
      have hgm' := hperm.subset hgm
      simp only [roots, List.mem_filter, List.mem_range] at hgm'
      exact hgm'.1
    have hget (y : ℕ) (hy : y < v) : ord.getD (ord.idxOf (lab y)) 0 = lab y := by
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem (hroot' y hy)), Option.getD_some,
        List.getElem_idxOf]
    have hZ : (pcorr (wts (Nat.log2 v + 1) ord.length (histo v (Nat.log2 v + 1)
        (Nat.log2 ord.length + 1) ord.length (posTab v (Nat.log2 ord.length + 1) lab ord) add g))
        (fun a => (f (ord.getD a 0)).toNat) ord.length : ℤ) =
          (if g = 0 then (k : ℤ) - lam else 0) + ((v : ℤ) - 2 * s + lam) := by
      rw [pcorr_histo rfl Nat.lt_log2_self Nat.lt_log2_self hroot' (fun y hy => hadd y g hy hgv),
        ← hcorr g hgv]
      push_cast
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [Finset.mem_range] at hy
      rw [hget y hy, hget _ (hadd y g hy hgv), hf0 _ (hlab y hy).1,
        hf0 _ (hlab _ (hadd y g hy hgv)).1, ← (hlab y hy).2.2, ← (hlab _ (hadd y g hy hgv)).2.2]
    simp only
    rw [hlen, hpc]
    omega
  have hcap : ∀ p ∈ sh, p.2 < 2 ^ (Nat.log2 (sh.map Prod.snd).sum + 1) := fun p hp => by
    have := List.all_eq_true.1 hall p hp
    simpa using this
  have hgo := go_sound (sh := sh) (B := v + 1) (b := Nat.log2 (sh.map Prod.snd).sum + 1)
    (Z := v - k) (M := (((k : ℤ) - s) / 2).toNat) rfl (τ := f)
    (fun a ha => by rw [hfst a (hlen ▸ ha)]; exact hf _ (hrlt a (hlen ▸ ha))) hcap hfull
    (ordCls v lab ord) 0 _ 0 0 0 (Nat.zero_le _) List.drop_zero.symm rfl
    (by simp only [pcorr, Finset.range_zero, Finset.sum_empty]; exact (pkL_zero _ sh).symm)
    (by rw [zero_add, (cnt_enc f _).1, hcnt, hM])
    (by rw [zero_add, (cnt_enc f _).2, hcnt, hZ])
  rw [List.range_zero, List.reverse_nil, List.map_nil, List.drop_zero, hlen] at hgo
  rw [hgo] at hg
  exact Bool.false_ne_true hg

/-! ### Soundness on a group -/

section Group

variable {G : Type*} [AddCommGroup G] [Indexed G] [Fintype G]

/-- If `cplCheck` holds on `G`'s numbers, no SDS (|G|, k, λ) on `G` is fixed by `x ↦ t x`
with sign sum `s`. -/
theorem false_of_cplCheck {k : ℕ} {lam : ℤ} {t : ℕ} {s : ℤ} {ord : List ℕ}
    (h : cplCheck (Indexed.size G) (Indexed.addIdx G) k lam t s ord = true) {D : G → SignType}
    (hD : IsSDS k lam D) (ht : ∀ x, D (t • x) = D x) (hs : ∑ x, (D x : ℤ) = s) : False := by
  classical
  let f : ℕ → ℤ := fun y =>
    if hy : y < Indexed.size G then 1 - (D (Indexed.equiv.symm ⟨y, hy⟩) : ℤ) else 0
  have hfe (x : G) : f (Indexed.equiv x) = 1 - D x := by simp [f]
  have hsurj (y : ℕ) (hy : y < Indexed.size G) : ∃ x : G, (Indexed.equiv x : ℕ) = y :=
    ⟨Indexed.equiv.symm ⟨y, hy⟩, by simp⟩
  have hcard : ∑ x : G, (1 : ℤ) = Indexed.size G := by
    rw [sum_equiv (G := G) fun _ => (1 : ℤ)]
    simp
  -- the counts of `f = e` as sums over `G`
  have hcntD (e : ℤ) : (((Finset.range (Indexed.size G)).filter fun y => f y = e).card : ℤ) =
      ∑ x : G, (if 1 - (D x : ℤ) = e then 1 else 0 : ℤ) := by
    rw [Finset.natCast_card_filter, ← sum_equiv (G := G) fun y => if f y = e then (1 : ℤ) else 0]
    simp only [hfe]
  have hterm (x : G) : (D x : ℤ) = (if 1 - (D x : ℤ) = 0 then 1 else 0 : ℤ) -
        (if 1 - (D x : ℤ) = 2 then 1 else 0) ∧
      (if D x ≠ 0 then 1 else 0 : ℤ) = (if 1 - (D x : ℤ) = 0 then 1 else 0) +
        (if 1 - (D x : ℤ) = 2 then 1 else 0) ∧
      (if 1 - (D x : ℤ) = 1 then 1 else 0 : ℤ) = 1 - (if D x ≠ 0 then 1 else 0) := by
    cases D x <;> norm_num
  have hk : (k : ℤ) = ∑ x, (if D x ≠ 0 then 1 else 0 : ℤ) := by
    rw [← hD.1, Finset.natCast_card_filter]
  have e1 := hcntD 1
  have e2 := hcntD 2
  have e0 := hcntD 0
  have hs' : s = ∑ x : G, (if 1 - (D x : ℤ) = 0 then 1 else 0 : ℤ) -
      ∑ x : G, (if 1 - (D x : ℤ) = 2 then 1 else 0 : ℤ) := by
    rw [← hs, ← Finset.sum_sub_distrib]
    exact Fintype.sum_congr _ _ fun x => (hterm x).1
  have hk' : (k : ℤ) = ∑ x : G, (if 1 - (D x : ℤ) = 0 then 1 else 0 : ℤ) +
      ∑ x : G, (if 1 - (D x : ℤ) = 2 then 1 else 0 : ℤ) := by
    rw [hk, ← Finset.sum_add_distrib]
    exact Fintype.sum_congr _ _ fun x => (hterm x).2.1
  have hz' : ∑ x : G, (if 1 - (D x : ℤ) = 1 then 1 else 0 : ℤ) = Indexed.size G - k := by
    rw [hk, ← hcard, ← Finset.sum_sub_distrib]
    exact Fintype.sum_congr _ _ fun x => (hterm x).2.2
  refine cplCheck_sound h f (fun y hy => ?_) (fun y hy => ?_) ?_ ?_ (fun y g hy hg => ?_)
    (fun g hg => ?_)
  · obtain ⟨x, rfl⟩ := hsurj y hy
    rw [hfe]
    cases D x <;> simp
  · obtain ⟨x, rfl⟩ := hsurj y hy
    rw [← Indexed.equiv_nsmul x t t le_rfl, hfe, hfe, ht]
  · have : (((Finset.range (Indexed.size G)).filter fun y => f y = 1).card : ℤ) =
        Indexed.size G - k := by rw [e1, hz']
    omega
  · have hb : ((k : ℤ) - s) / 2 =
        (((Finset.range (Indexed.size G)).filter fun y => f y = 2).card : ℤ) := by
      rw [e2, hk', hs']
      omega
    rw [hb, Int.toNat_natCast]
  · obtain ⟨x, rfl⟩ := hsurj y hy
    obtain ⟨x', rfl⟩ := hsurj g hg
    rw [← Indexed.equiv_add]
    exact (Indexed.equiv _).isLt
  · obtain ⟨gG, rfl⟩ := hsurj g hg
    have hg0 : ((Indexed.equiv gG : ℕ) = 0) ↔ gG = 0 := by
      constructor
      · intro h0
        exact Indexed.equiv.injective (Fin.ext (h0.trans Indexed.equiv_zero.symm))
      · rintro rfl
        exact Indexed.equiv_zero
    rw [← sum_equiv (G := G) fun y => f y * f (Indexed.addIdx G y (Indexed.equiv gG))]
    simp only [← Indexed.equiv_add, hfe]
    have hshift : ∑ x : G, (D (x + gG) : ℤ) = s := by
      rw [← hs]
      exact Fintype.sum_equiv (Equiv.addRight gG) _ _ fun _ => rfl
    have hac := hD.autocorr gG
    have hexp : ∑ x : G, (1 - (D x : ℤ)) * (1 - D (x + gG)) =
        ∑ x : G, (1 : ℤ) - ∑ x : G, (D x : ℤ) - ∑ x : G, (D (x + gG) : ℤ) +
          ∑ x : G, (D x : ℤ) * D (x + gG) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Fintype.sum_congr _ _ fun x => by ring
    rw [hexp, hcard, hs, hshift, hac]
    by_cases h0 : gG = 0
    · have h0' := hg0.2 h0
      subst h0
      simp only [h0', ↓reduceIte]
      ring
    · have h0' : ¬ ((Indexed.equiv gG : ℕ) = 0) := fun h' => h0 (hg0.1 h')
      simp only [h0', h0, ↓reduceIte]
      ring

end Group

/-! ### Rows -/

/-- The complement exhaust on a row `Grp ms`. -/
def cplExhaust (ms : List ℕ) (k : ℕ) (lam : ℤ) (t : ℕ) (s : ℤ) (ord : List ℕ) : Bool :=
  if h : ∀ m ∈ ms, 0 < m then
    cplCheck (@Indexed.size (Grp ms) _ (Grp.indexed ms h))
      (@Indexed.addIdx (Grp ms) _ (Grp.indexed ms h)) k lam t s ord
  else false

/-- If `cplExhaust` holds, no SDS on `Grp ms` is fixed by `x ↦ t x` with sign sum `s`. -/
theorem cplExhaust_sound {ms : List ℕ} {k : ℕ} {lam : ℤ} {t : ℕ} {s : ℤ} {ord : List ℕ}
    (h : cplExhaust ms k lam t s ord = true) (inst : Fintype (Grp ms)) :
    ¬ ∃ D : Grp ms → SignType, IsSDS k lam D ∧ (∀ x, D (t • x) = D x) ∧
      ∑ x, (D x : ℤ) = s := by
  classical
  rintro ⟨D, hD, ht, hs⟩
  unfold cplExhaust at h
  split_ifs at h with hms
  exact @false_of_cplCheck _ _ (Grp.indexed ms hms) _ _ _ _ _ _ h _ hD ht hs

/-- `cplData` on a row `Grp ms`. -/
def cplDataG (ms : List ℕ) (k : ℕ) (lam : ℤ) (t : ℕ) (s : ℤ) (ord : List ℕ) :
    Bool × ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × List ℕ) × List (ℕ × ℕ) :=
  if h : ∀ m ∈ ms, 0 < m then
    cplData (@Indexed.size (Grp ms) _ (Grp.indexed ms h))
      (@Indexed.addIdx (Grp ms) _ (Grp.indexed ms h)) k lam t s ord
  else (false, 0, [], 0, 0, 0, 0, [], [])

/-- `cplExhaust` from `cplDataG`'s prechecks and slices of the paths of length `d`. -/
theorem cplExhaust_of_split {ms : List ℕ} {k : ℕ} {lam : ℤ} {t : ℕ} {s : ℤ} {ord : List ℕ}
    (d : ℕ) (ns : List ℕ) (h1 : (cplDataG ms k lam t s ord).1 = true)
    (h2 : Covers (goRoot (cplDataG ms k lam t s ord)) (paths d) ns) :
    cplExhaust ms k lam t s ord = true := by
  have h2' := all_of_covers _ _ h2
  unfold cplExhaust
  unfold cplDataG at h1 h2'
  split_ifs at h1 h2' ⊢ with hms
  exact cplCheck_of_split d h1 h2'

/-- `cplExhaust` from `cplDataG`'s prechecks and slices of a split tree's leaves. -/
theorem cplExhaust_of_tree {ms : List ℕ} {k : ℕ} {lam : ℤ} {t : ℕ} {s : ℤ} {ord : List ℕ}
    (T : STree) (ns : List ℕ) (h1 : (cplDataG ms k lam t s ord).1 = true)
    (h2 : CoversFrom (goRoot (cplDataG ms k lam t s ord)) T.leaves 0 ns) :
    cplExhaust ms k lam t s ord = true := by
  have h2' := all_of_coversFrom _ _ h2
  rw [List.drop_zero] at h2'
  unfold cplExhaust
  unfold cplDataG at h1 h2'
  split_ifs at h1 h2' ⊢ with hms
  exact cplCheck_of_tree T h1 h2'

end CplSearch

end SignedDifferenceSets

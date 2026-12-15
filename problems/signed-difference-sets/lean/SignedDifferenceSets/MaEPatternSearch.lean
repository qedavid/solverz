module

public import SignedDifferenceSets.MaEPatternCheck

/-!
# C113's full criterion at `j = 1`, `c < p^b`: the search, checked by the kernel

Data on the numbers of `Indexed K`: a column `κ` of the `0/1` pattern is the list of `x < p` with
`E(x, κ) = 1`, the root `ζ` is a list of `|K|` values. `fullDead` checks:
1. every `ζ ∈ [−c, c]^K` with `p Σ ζ = s`, `p² Σ ζ² = Q`, `p² C_ζ(g) = A` (`g ≠ 0`) is in the
   certificate's list (`rootGo`: a DFS with the budget `p² Σ (ζ − t)² = Q − 2tps + p²t²|K|`);
2. for every support `0 :: l` passing (S2) and every size vector with
   `Σ t (p − t) = (p − 1) n'`: if some listed root passes the box and C7's two bounds (`boxM`,
   through `Σ_x g(Y) = p g(a) + t (g(a + p^b) − g(a))` on a column with `t` ones), the column
   search (`searchGo`) finds no columns of those sizes meeting (E1): at every `g ≠ 0` once all
   its pairs in the support are assigned, at `g = 0` at the leaf.
`false_of_fullDead` turns columns and a root with these properties into `False`.
-/

@[expose] public section

namespace SignedDifferenceSets

namespace MaEPattern

/-! ### Lists -/

/-- The entry `i` of `z` (`0` past its end). -/
def zAt (z : List ℤ) (i : ℕ) : ℤ := z.getD i 0

theorem zAt_map_range (f : ℕ → ℤ) {n i : ℕ} (h : i < n) :
    zAt ((List.range n).map f) i = f i := by
  simp [zAt, List.getD_eq_getElem?_getD, h]

/-- The value at key `i` of an association list (`dflt` when absent). -/
def lk {α : Type} (dflt : α) (i : ℕ) : List (ℕ × α) → α
  | [] => dflt
  | (j, a) :: rest => if j = i then a else lk dflt i rest

theorem lk_map {α : Type} (dflt : α) (f : ℕ → α) (i : ℕ) :
    ∀ S : List ℕ, lk dflt i (S.map fun j => (j, f j)) = if i ∈ S then f i else dflt
  | [] => by simp [lk]
  | j :: S => by
    rw [List.map_cons, lk, lk_map dflt f i S]
    by_cases h : j = i
    · subst h
      simp
    · simp [h, Ne.symm h]

theorem zip_take_map {α : Type} (f : ℕ → α) :
    ∀ (S : List ℕ) (m : ℕ), S.zip ((S.map f).take m) = (S.take m).map fun j => (j, f j)
  | [], _ => by simp
  | _ :: _, 0 => by simp
  | j :: S, m + 1 => by simp [zip_take_map f S m]

theorem zip_map_self {α : Type} (f : ℕ → α) (S : List ℕ) :
    S.zip (S.map f) = S.map fun j => (j, f j) := by
  have := zip_take_map f S S.length
  rwa [List.take_of_length_le (by simp), List.take_of_length_le le_rfl] at this

theorem list_sum_range (f : ℕ → ℤ) : ∀ n : ℕ,
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, list_sum_range f n,
      Finset.sum_range_succ]
    simp

/-- All lists of length `m` with entries in `[1, p − 1]`. -/
def vecs (p : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | m + 1 => (List.range' 1 (p - 1)).flatMap fun t => (vecs p m).map (t :: ·)

theorem mem_vecs (p : ℕ) : ∀ l : List ℕ, (∀ t ∈ l, 1 ≤ t ∧ t < p) → l ∈ vecs p l.length
  | [], _ => by simp [vecs]
  | t :: l, h => by
    simp only [List.length_cons, vecs, List.mem_flatMap, List.mem_map, List.mem_range'_1]
    have ht := h t List.mem_cons_self
    exact ⟨t, by omega, l, mem_vecs p l fun t' ht' => h t' (List.mem_cons_of_mem _ ht'), rfl⟩

/-- `|{x ∈ T : x + d mod p ∈ T'}|`: the correlation of two columns at shift `d`. -/
def corr (p : ℕ) (T T' : List ℕ) (d : ℕ) : ℕ := (T.filter fun x => decide ((x + d) % p ∈ T')).length

theorem corr_nil_right (p : ℕ) (T : List ℕ) (d : ℕ) : corr p T [] d = 0 := by simp [corr]

theorem corr_self_zero {p : ℕ} {T : List ℕ} (hT : ∀ x ∈ T, x < p) : corr p T T 0 = T.length := by
  unfold corr
  rw [List.filter_eq_self.2]
  intro x hx
  simp [Nat.mod_eq_of_lt (hT x hx), hx]

/-! ### The roots -/

/-- Every completion of `acc` by `n` values of `vals` whose terms `w (v − t)²` fit in `left`
passes `leaf`. -/
def rootGo (vals : List ℤ) (t w : ℤ) (leaf : List ℤ → Bool) : ℕ → List ℤ → ℤ → Bool
  | 0, acc, _ => leaf acc
  | n + 1, acc, left => vals.all fun v => decide (left < w * ((v - t) * (v - t))) ||
      rootGo vals t w leaf n (acc ++ [v]) (left - w * ((v - t) * (v - t)))

theorem rootGo_sound {vals : List ℤ} {t w : ℤ} {leaf : List ℤ → Bool} (hw : 0 ≤ w) :
    ∀ (z acc : List ℤ) (left : ℤ), rootGo vals t w leaf z.length acc left = true →
      (∀ v ∈ z, v ∈ vals) → w * (z.map fun v => (v - t) * (v - t)).sum ≤ left →
      leaf (acc ++ z) = true
  | [], acc, left, h, _, _ => by simpa [rootGo] using h
  | v :: z, acc, left, h, hv, hle => by
    simp only [List.length_cons, rootGo, List.all_eq_true, Bool.or_eq_true,
      decide_eq_true_eq] at h
    have hz : 0 ≤ (z.map fun v => (v - t) * (v - t)).sum := List.sum_nonneg fun x hx => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
      exact mul_self_nonneg _
    simp only [List.map_cons, List.sum_cons, mul_add] at hle
    rcases h v (hv v List.mem_cons_self) with h1 | h1
    · exfalso
      nlinarith [mul_nonneg hw hz]
    · have := rootGo_sound hw z (acc ++ [v]) _ h1 (fun u hu => hv u (List.mem_cons_of_mem _ hu))
        (by linarith)
      simpa using this

/-- `p Σ z = s`, `p² Σ z² = Q` and `p² Σ_i z_i z_{i+g} = A` for `g = 1, …, N − 1`. -/
def rootRel (p : ℕ) (s Q A : ℤ) (N : ℕ) (add : ℕ → ℕ → ℕ) (z : List ℤ) : Bool :=
  decide ((p : ℤ) * z.sum = s) && decide ((p : ℤ) * p * (z.map fun x => x * x).sum = Q) &&
    (List.range' 1 (N - 1)).all fun g =>
      decide ((p : ℤ) * p * ((List.range N).map fun i => zAt z i * zAt z (add i g)).sum = A)

/-! ### The columns -/

/-- Every extension of `acc` by `n` entries (entry `i` from `ch i`) whose prefixes pass `ok`
fails `leaf`. -/
def searchGo {α : Type} (ch : ℕ → List α) (ok leaf : List α → Bool) : ℕ → List α → Bool
  | 0, acc => !leaf acc
  | n + 1, acc => (ch acc.length).all fun T =>
      !ok (acc ++ [T]) || searchGo ch ok leaf n (acc ++ [T])

theorem searchGo_false {α : Type} {ch : ℕ → List α} {ok leaf : List α → Bool} :
    ∀ (w acc : List α), (∀ i (h : i < w.length), w[i] ∈ ch (acc.length + i)) →
      (∀ m, 0 < m → m ≤ w.length → ok (acc ++ w.take m) = true) → leaf (acc ++ w) = true →
      searchGo ch ok leaf w.length acc = false
  | [], acc, _, _, hl => by simpa [searchGo] using hl
  | T :: w, acc, hch, hok, hl => by
    have hT : T ∈ ch acc.length := by
      have := hch 0 (by simp)
      simpa using this
    have hok1 : ok (acc ++ [T]) = true := by
      have := hok 1 (by omega) (by simp)
      simpa using this
    have ih := searchGo_false w (acc ++ [T])
      (fun i h => by
        have e : (acc ++ [T]).length + i = acc.length + (i + 1) := by simp; omega
        have := hch (i + 1) (by simp; omega)
        rw [e]
        simpa using this)
      (fun m hm hmw => by
        have := hok (m + 1) (by omega) (by simp; omega)
        simpa using this)
      (by simpa using hl)
    rw [List.length_cons, searchGo, Bool.eq_false_iff]
    intro hall
    rw [List.all_eq_true] at hall
    have := hall T hT
    simp [hok1, ih] at this

/-- The prefix test: at every `g ≠ 0` whose pairs `(i, i + g)` in `S` are all among the
assigned columns, (E1) `Σ_i corr(T_i, T_{i+g}, d) = Σ_i corr(T_i, T_{i+g}, 0)` for `d ≠ 0`. -/
def okP (p N : ℕ) (add : ℕ → ℕ → ℕ) (S : List ℕ) (asg : List (List ℕ)) : Bool :=
  (List.range' 1 (N - 1)).all fun g =>
    !(S.all fun i => !decide (add i g ∈ S) ||
        (decide (i ∈ S.take asg.length) && decide (add i g ∈ S.take asg.length))) ||
      (List.range' 1 (p - 1)).all fun d =>
        decide ((S.map fun i =>
            (corr p (lk [] i (S.zip asg)) (lk [] (add i g) (S.zip asg)) d : ℤ)).sum =
          (S.map fun i =>
            (corr p (lk [] i (S.zip asg)) (lk [] (add i g) (S.zip asg)) 0 : ℤ)).sum)

/-- The leaf test: (E1) at `g = 0`, `Σ_i (corr(T_i, T_i, d) − |T_i|) = −n'` for `d ≠ 0`. -/
def leafP (p n' : ℕ) (S : List ℕ) (asg : List (List ℕ)) : Bool :=
  (List.range' 1 (p - 1)).all fun d =>
    decide ((S.map fun i => (corr p (lk [] i (S.zip asg)) (lk [] i (S.zip asg)) d : ℤ) -
      (lk [] i (S.zip asg)).length).sum = -(n' : ℤ))

/-! ### Box and C7 -/

/-- A column with `t` ones, root value `z` and `a = z − p^(b−1) t`:
`Σ_x g(Y) = p g(a) + t (g(a + p^b) − g(a))`. -/
def mterm (p b : ℕ) (g : ℤ → ℤ) (z : ℤ) (t : ℕ) : ℤ :=
  p * g (z - (p : ℤ) ^ (b - 1) * t) +
    t * (g (z - (p : ℤ) ^ (b - 1) * t + (p : ℤ) ^ b) - g (z - (p : ℤ) ^ (b - 1) * t))

/-- The box `|Y| ≤ c` on the support's columns (both values `a`, `a + p^b`) and C7's bounds
`Σ |Y| ≤ k ≤ Σ maxMarked c Y`, sizes read from `prs` (`0` off the support). -/
def boxM (p b c k N : ℕ) (z : List ℤ) (prs : List (ℕ × ℕ)) : Bool :=
  prs.all (fun e => decide (|zAt z e.1 - (p : ℤ) ^ (b - 1) * (e.2 : ℕ)| ≤ c) &&
      decide (|zAt z e.1 - (p : ℤ) ^ (b - 1) * (e.2 : ℕ) + (p : ℤ) ^ b| ≤ c)) &&
    decide (((List.range N).map fun i =>
      mterm p b (fun y => |y|) (zAt z i) (lk 0 i prs)).sum ≤ k) &&
    decide ((k : ℤ) ≤ ((List.range N).map fun i =>
      mterm p b (maxMarked c) (zAt z i) (lk 0 i prs)).sum)

/-! ### The check -/

/-- The roots are complete, and every live (support, sizes) has no columns meeting (E1). -/
def fullDead (p b c k : ℕ) (lam s : ℤ) (n' N : ℕ) (add : ℕ → ℕ → ℕ) (t : ℤ)
    (roots : List (List ℤ)) : Bool :=
  rootGo (classVals 1 0 c) t ((p : ℤ) * p)
      (fun z => !rootRel p s (k + lam * (p * c - 1)) (lam * (p * c)) N add z || decide (z ∈ roots))
      N [] (k + lam * (p * c - 1) - 2 * t * p * s + p * p * t * t * N) &&
    (List.range n').all fun r => (List.sublistsLen r (List.range' 1 (N - 1))).all fun l =>
      !s2Ok add (0 :: l) || (vecs p (l.length + 1)).all fun sz =>
        !decide ((sz.map fun t : ℕ => (t : ℤ) * ((p : ℤ) - t)).sum = ((p : ℤ) - 1) * n') ||
        !(roots.any fun z => boxM p b c k N z ((0 :: l).zip sz)) ||
        searchGo (fun q => List.sublistsLen (sz.getD q 0) (List.range p)) (okP p N add (0 :: l))
          (leafP p n' (0 :: l)) (l.length + 1) []

end MaEPattern

end SignedDifferenceSets

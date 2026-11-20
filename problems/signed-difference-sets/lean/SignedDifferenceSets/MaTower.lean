module

public import SignedDifferenceSets.MaCosetCounts
public import SignedDifferenceSets.Square

/-!
# The Ma tower by value lists (I24 beyond C46)

On a C21 quotient `ZMod (p^j) × K` (fibres `c`, `p^i x = −x` on `K`, `p ∤ |K| > 1`,
`p^e ∣ n = k − λ`, `2b ≤ e`) every level `ZMod (p^m) × K`, `m ≤ j`, is a quotient with fibres
`c p^(j−m)`, coset sums `Y_m` and square sum `Q_m = k + λ (c p^(j−m) − 1)` (C3).
On `ZMod 1 × K` the values of `Y_0` agree mod `p^b` (C5, `IsSDS.contract_congr_pow`), add up to `s`
(`−D` covers `−s`) and their squares to `Q_0`; counting them value by value (`rootOk`) puts every
one in a list `V_0`. A value `v` of `Y_m` is the sum of `Y_{m+1}` over a `u`-coset: `p` values of
`[−c_{m+1}, c_{m+1}]` congruent mod `p^b` (C21's step, `Ma.dvd_contract_sub`, `r = p^m`) whose
defect `p Σy² − v²` is at most `p Q_{m+1} − Q_m = (p − 1) n` (the defects are `≥ 0` and add up to
it); listing these splits (`splitsOk`) puts `Y_{m+1}` in `V_{m+1}`. A row dies when every split
at the top level has defect `0` although the defects add up to `(p − 1) n ≠ 0`
(`IsSDS.false_of_maTower_flat`), or when weights on the top list contradict C7's marking bound
(`IsSDS.false_of_maTower_marks`). With `n = p^(2b)` the splits are Ma's tower: per level one
coset holds an outlier `± p^b`. `MaTowerCert.Kills` checks a row by `decide +kernel`.
-/

@[expose] public section

namespace SignedDifferenceSets

open Ma

namespace MaTower

/-! ### Splits of a value -/

/-- Every completion of `j` values (sum `S`, square sum `T`, `ok` iff all lie in `W`) by `m` more
values from `vs` with sum `v` and defect at most `dmax` has all its values in `W`
(`flat = false`) or defect `0` (`flat = true`). A branch stops once its defect `j T − S²` exceeds
`dmax` (adding values only raises it, `defect_le`). -/
def splitGo (W : List ℤ) (flat : Bool) (v dmax : ℤ) (vs : List ℤ) :
    ℕ → ℤ → ℤ → ℤ → Bool → Bool
  | 0, j, S, T, ok => decide (dmax < j * T - S * S) || decide (S ≠ v) ||
      (bif flat then decide (j * T - S * S = 0) else ok)
  | m + 1, j, S, T, ok => decide (dmax < j * T - S * S) || vs.all fun y =>
      splitGo W flat v dmax vs m (j + 1) (S + y) (T + y * y) (ok && decide (y ∈ W))

theorem splitGo_sound (W : List ℤ) (flat : Bool) (v dmax : ℤ) (vs : List ℤ) :
    ∀ (m : ℕ) (j S T : ℤ) (ok : Bool) (f : ℕ → ℤ), splitGo W flat v dmax vs m j S T ok = true →
      1 ≤ j → S * S ≤ j * T → (∀ i < m, f i ∈ vs) → S + ∑ i ∈ Finset.range m, f i = v →
      (j + m) * (T + ∑ i ∈ Finset.range m, f i * f i) -
        (S + ∑ i ∈ Finset.range m, f i) * (S + ∑ i ∈ Finset.range m, f i) ≤ dmax →
      (flat = false → ok = true ∧ ∀ i < m, f i ∈ W) ∧
      (flat = true → (j + m) * (T + ∑ i ∈ Finset.range m, f i * f i) -
        (S + ∑ i ∈ Finset.range m, f i) * (S + ∑ i ∈ Finset.range m, f i) = 0)
  | 0, j, S, T, ok, f, h, _, _, _, hv, hd => by
    simp only [Finset.range_zero, Finset.sum_empty, add_zero, Nat.cast_zero] at hv hd ⊢
    simp only [splitGo, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with (h | h) | h
    · exact absurd hd (not_le.2 h)
    · exact absurd hv h
    · cases flat
      · simp only [Bool.cond_false] at h
        exact ⟨fun _ => ⟨h, fun i hi => absurd hi (Nat.not_lt_zero i)⟩, fun h' => by simp at h'⟩
      · simp only [Bool.cond_true, decide_eq_true_eq] at h
        exact ⟨fun h' => by simp at h', fun _ => h⟩
  | m + 1, j, S, T, ok, f, h, hj, hinv, hf, hv, hd => by
    simp only [splitGo, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    rcases h with h | h
    · exact absurd (h.trans_le ((defect_le (m + 1) j S T f hj hinv).trans hd)) (lt_irrefl _)
    have hinv' : (S + f 0) * (S + f 0) ≤ (j + 1) * (T + f 0 * f 0) := by
      have := defect_step hj hinv (f 0)
      linarith
    have e : (j + ((m + 1 : ℕ) : ℤ)) * (T + ∑ i ∈ Finset.range (m + 1), f i * f i) -
        (S + ∑ i ∈ Finset.range (m + 1), f i) * (S + ∑ i ∈ Finset.range (m + 1), f i) =
        (j + 1 + (m : ℤ)) * (T + f 0 * f 0 + ∑ i ∈ Finset.range m, f (i + 1) * f (i + 1)) -
        (S + f 0 + ∑ i ∈ Finset.range m, f (i + 1)) *
          (S + f 0 + ∑ i ∈ Finset.range m, f (i + 1)) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      push_cast
      ring
    have hv' : S + f 0 + ∑ i ∈ Finset.range m, f (i + 1) = v := by
      rw [Finset.sum_range_succ'] at hv
      linarith
    have ih := splitGo_sound W flat v dmax vs m (j + 1) (S + f 0) (T + f 0 * f 0)
      (ok && decide (f 0 ∈ W)) (fun i => f (i + 1)) (h (f 0) (hf 0 (Nat.succ_pos m)))
      (by omega) hinv' (fun i hi => hf (i + 1) (by omega)) hv' (by rw [← e]; exact hd)
    refine ⟨fun hfl => ?_, fun hfl => ?_⟩
    · obtain ⟨hok, hW⟩ := ih.1 hfl
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      refine ⟨hok.1, fun i hi => ?_⟩
      rcases i with _ | i
      · exact hok.2
      · exact hW i (by omega)
    · rw [e]
      exact ih.2 hfl

/-- The split check: for every `v ∈ V`, every `p` values of `[−c, c]` congruent mod `q` with sum
`v` and defect `p Σy² − v² ≤ dmax` lie in `W` (`flat = false`) or have defect `0`
(`flat = true`). -/
def splitsOk (p : ℕ) (q c dmax : ℤ) (V W : List ℤ) (flat : Bool) : Bool :=
  V.all fun v => (classVals 1 0 c).all fun y0 =>
    splitGo W flat v dmax (classVals q y0 c) (p - 1) 1 y0 (y0 * y0) (decide (y0 ∈ W))

theorem splitsOk_sound {p : ℕ} {q c dmax : ℤ} {V W : List ℤ} {flat : Bool}
    (h : splitsOk p q c dmax V W flat = true) (hp : 0 < p) (y : ℕ → ℤ)
    (hb : ∀ i < p, |y i| ≤ c) (hc : ∀ i < p, q ∣ y i - y 0)
    (hv : ∑ i ∈ Finset.range p, y i ∈ V)
    (hd : (p : ℤ) * ∑ i ∈ Finset.range p, y i * y i -
      (∑ i ∈ Finset.range p, y i) * ∑ i ∈ Finset.range p, y i ≤ dmax) :
    (flat = false → ∀ i < p, y i ∈ W) ∧
      (flat = true → (p : ℤ) * ∑ i ∈ Finset.range p, y i * y i -
        (∑ i ∈ Finset.range p, y i) * ∑ i ∈ Finset.range p, y i = 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  unfold splitsOk at h
  rw [List.all_eq_true] at h
  have h1 := h _ hv
  rw [List.all_eq_true] at h1
  have h0 := h1 (y 0) (mem_classVals (hb 0 (by omega)) (one_dvd _))
  rw [Nat.add_sub_cancel] at h0
  have e : ((m + 1 : ℕ) : ℤ) * ∑ i ∈ Finset.range (m + 1), y i * y i -
      (∑ i ∈ Finset.range (m + 1), y i) * ∑ i ∈ Finset.range (m + 1), y i =
      (1 + (m : ℤ)) * (y 0 * y 0 + ∑ i ∈ Finset.range m, y (i + 1) * y (i + 1)) -
      (y 0 + ∑ i ∈ Finset.range m, y (i + 1)) * (y 0 + ∑ i ∈ Finset.range m, y (i + 1)) := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    push_cast
    ring
  have hv' : y 0 + ∑ i ∈ Finset.range m, y (i + 1) = ∑ i ∈ Finset.range (m + 1), y i := by
    rw [Finset.sum_range_succ']
    ring
  have key := splitGo_sound W flat _ dmax _ m 1 (y 0) (y 0 * y 0) _ (fun i => y (i + 1)) h0
    le_rfl (by rw [one_mul])
    (fun i hi => mem_classVals (hb (i + 1) (by omega)) (hc (i + 1) (by omega))) hv'
    (by rw [← e]; exact hd)
  refine ⟨fun hfl i hi => ?_, fun hfl => ?_⟩
  · obtain ⟨hok, hW⟩ := key.1 hfl
    rcases i with _ | i
    · simpa using hok
    · exact hW i (by omega)
  · rw [e]
    exact key.2 hfl

/-! ### Counting the root's values -/

/-- Every count vector `n` on `ys` with `Σ n = N`, `Σ n y = S`, `Σ n y² = T` puts positive counts
only on values in `V` (`ok` iff the counts so far do). A branch stops when the square sum is
exceeded or Cauchy–Schwarz `S'² ≤ N' T'` fails for the rest (`counts_cs`). -/
def rootGo (V : List ℤ) : List ℤ → ℕ → ℤ → ℤ → Bool → Bool
  | [], N, S, T, ok => decide (N ≠ 0) || decide (S ≠ 0) || decide (T ≠ 0) || ok
  | y :: ys, N, S, T, ok => (List.range (N + 1)).all fun n =>
      decide (T < n * (y * y)) ||
        decide (((N - n : ℕ) : ℤ) * (T - n * (y * y)) < (S - n * y) * (S - n * y)) ||
        rootGo V ys (N - n) (S - n * y) (T - n * (y * y))
          (ok && (decide (n = 0) || decide (y ∈ V)))

/-- Cauchy–Schwarz for counts: `(Σ n y)² ≤ (Σ n) (Σ n y²)`. -/
theorem counts_cs (n : ℤ → ℕ) : ∀ ys : List ℤ,
    (ys.map fun y => (n y : ℤ) * y).sum * (ys.map fun y => (n y : ℤ) * y).sum ≤
      ((ys.map n).sum : ℤ) * (ys.map fun y => (n y : ℤ) * (y * y)).sum
  | [] => by simp
  | y :: ys => by
    have ih := counts_cs n ys
    simp only [List.map_cons, List.sum_cons]
    push_cast
    set A : ℤ := (((ys.map n).sum : ℕ) : ℤ)
    set B := (ys.map fun y => (n y : ℤ) * y).sum
    set C := (ys.map fun y => (n y : ℤ) * (y * y)).sum
    have hA : 0 ≤ A := Nat.cast_nonneg _
    have hC : 0 ≤ C := List.sum_nonneg fun z hz => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hz
      exact mul_nonneg (Nat.cast_nonneg _) (mul_self_nonneg x)
    have hm : (0 : ℤ) ≤ n y := Nat.cast_nonneg _
    have key : 2 * y * B ≤ C + A * (y * y) := by
      rcases hA.eq_or_lt with h0 | h0
      · rw [← h0] at ih ⊢
        have : B = 0 := by nlinarith
        rw [this]
        nlinarith
      · by_contra hlt
        rw [not_le] at hlt
        have h1 : A * (C + A * (y * y) - 2 * y * B) < 0 :=
          mul_neg_of_pos_of_neg h0 (by linarith)
        nlinarith [sq_nonneg (A * y - B)]
    have : ((n y : ℤ) * y + B) * ((n y : ℤ) * y + B) ≤
        ((n y : ℤ) + A) * ((n y : ℤ) * (y * y) + C) := by
      nlinarith [mul_le_mul_of_nonneg_left key hm]
    simpa [A] using this

theorem rootGo_sound (V : List ℤ) : ∀ (ys : List ℤ) (N : ℕ) (S T : ℤ) (ok : Bool) (n : ℤ → ℕ),
    rootGo V ys N S T ok = true → (ys.map n).sum = N →
    (ys.map fun y => (n y : ℤ) * y).sum = S → (ys.map fun y => (n y : ℤ) * (y * y)).sum = T →
    ok = true ∧ ∀ y ∈ ys, 0 < n y → y ∈ V
  | [], N, S, T, ok, n, h, hN, hS, hT => by
    simp only [List.map_nil, List.sum_nil] at hN hS hT
    subst hN hS hT
    simp only [rootGo, ne_eq, not_true_eq_false, decide_false, Bool.or_false,
      Bool.false_or] at h
    exact ⟨h, by simp⟩
  | y :: ys, N, S, T, ok, n, h, hN, hS, hT => by
    simp only [List.map_cons, List.sum_cons] at hN hS hT
    simp only [rootGo, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      decide_eq_true_eq] at h
    have hC : 0 ≤ (ys.map fun y => (n y : ℤ) * (y * y)).sum := List.sum_nonneg fun z hz => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hz
      exact mul_nonneg (Nat.cast_nonneg _) (mul_self_nonneg x)
    have hN' : N - n y = (ys.map n).sum := by omega
    rcases h (n y) (by omega) with (h1 | h1) | h1
    · exfalso
      linarith
    · exfalso
      rw [hN'] at h1
      have := counts_cs n ys
      rw [← hS, ← hT] at h1
      have e1 : (n y : ℤ) * y + (ys.map fun y => (n y : ℤ) * y).sum - n y * y =
          (ys.map fun y => (n y : ℤ) * y).sum := by ring
      have e2 : (n y : ℤ) * (y * y) + (ys.map fun y => (n y : ℤ) * (y * y)).sum -
          n y * (y * y) = (ys.map fun y => (n y : ℤ) * (y * y)).sum := by ring
      rw [e1, e2] at h1
      linarith
    · have ih := rootGo_sound V ys _ _ _ _ n h1 hN'.symm (by linarith) (by linarith)
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ih
      obtain ⟨⟨hok, hy⟩, hrest⟩ := ih
      refine ⟨hok, fun z hz hpos => ?_⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hy.resolve_left (by omega)
      · exact hrest z hz hpos

/-- The root check: in every residue class mod `q`, the count vectors on its values in
`[−C, C]` with `N` entries, sum `s` and square sum `Q` use only values of `V`. -/
def rootOk (q C : ℤ) (N : ℕ) (s Q : ℤ) (V : List ℤ) : Bool :=
  (List.range q.toNat).all fun r => rootGo V (classVals q r C) N s Q true

theorem classVals_nodup (q t0 c : ℤ) : (classVals q t0 c).Nodup := by
  unfold classVals
  refine List.Nodup.filter _ (List.Nodup.map (fun a b hab => ?_) List.nodup_range)
  simpa using hab

/-- Value counts of a function with all values in a duplicate-free list. -/
theorem sum_map_count {H : Type*} [Fintype H] (Y : H → ℤ) {ys : List ℤ} (hys : ys.Nodup)
    (hY : ∀ x, Y x ∈ ys) (g : ℤ → ℤ) :
    (ys.map fun y => ((Finset.univ.filter fun x => Y x = y).card : ℤ) * g y).sum =
      ∑ x, g (Y x) := by
  rw [← List.sum_toFinset _ hys, ← Finset.sum_fiberwise_of_maps_to' (s := Finset.univ)
    (t := ys.toFinset) (g := Y) (fun x _ => List.mem_toFinset.2 (hY x)) g]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul]

theorem rootOk_sound {H : Type*} [Fintype H] {q C s Q : ℤ} {V : List ℤ} (hq : 0 < q)
    (h : rootOk q C (Fintype.card H) s Q V = true) (Y : H → ℤ) (hb : ∀ x, |Y x| ≤ C)
    (hc : ∀ x x', Y x ≡ Y x' [ZMOD q]) (hs : ∑ x, Y x = s) (hQ : ∑ x, Y x * Y x = Q) (x0 : H) :
    Y x0 ∈ V := by
  classical
  set r := Y x0 % q with hr
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hq.ne'
  have hrq : r < q := Int.emod_lt_of_pos _ hq
  unfold rootOk at h
  rw [List.all_eq_true] at h
  have h1 := h r.toNat (List.mem_range.2 (by omega))
  rw [Int.toNat_of_nonneg hr0] at h1
  have hmem : ∀ x, Y x ∈ classVals q r C := fun x => mem_classVals (hb x) (by
    have := (hc x x0).trans (Int.mod_modEq (Y x0) q).symm
    exact (Int.ModEq.dvd this.symm))
  set n : ℤ → ℕ := fun y => (Finset.univ.filter fun x => Y x = y).card with hn
  have hN : ((classVals q r C).map n).sum = Fintype.card H := by
    have := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := (classVals q r C).toFinset)
      (f := Y) (fun x _ => List.mem_toFinset.2 (hmem x))
    rw [Finset.card_univ, List.sum_toFinset _ (classVals_nodup q r C)] at this
    exact this.symm
  have hS := sum_map_count Y (classVals_nodup q r C) hmem id
  have hT := sum_map_count Y (classVals_nodup q r C) hmem fun y => y * y
  simp only [id] at hS hT
  have := (rootGo_sound V _ _ _ _ true n h1 hN (by rw [hS, hs]) (by rw [hT, hQ])).2 (Y x0)
    (hmem x0) (Finset.card_pos.2 ⟨x0, by simp⟩)
  exact this

/-! ### Weights at the top -/

/-- Weights `y ↦ w0 + w1 y + w3 y² + wA |y| − wM maxMarked c y` on the top level's values. -/
structure TopWeights where
  w0 : ℤ
  w1 : ℤ
  w3 : ℤ
  wA : ℤ
  wM : ℤ
  deriving DecidableEq

/-- One value's weight. -/
def TopWeights.eval (w : TopWeights) (c y : ℤ) : ℤ :=
  w.w0 + w.w1 * y + w.w3 * (y * y) + w.wA * |y| - w.wM * maxMarked c y

/-- `≥ 0` on `V`, `wA, wM ≥ 0`, and the weighted right sides
`w0 N + w1 s + w3 Q + (wA − wM) k` are `< 0`. -/
def TopWeights.Ok (w : TopWeights) (c N s Q k : ℤ) (V : List ℤ) : Prop :=
  (∀ y ∈ V, 0 ≤ w.eval c y) ∧ 0 ≤ w.wA ∧ 0 ≤ w.wM ∧
    w.w0 * N + w.w1 * s + w.w3 * Q + (w.wA - w.wM) * k < 0

instance (w : TopWeights) (c N s Q k : ℤ) (V : List ℤ) : Decidable (w.Ok c N s Q k V) := by
  unfold TopWeights.Ok; infer_instance

end MaTower

open MaTower

/-! ### One level -/

section Level

variable {K : Type} [AddCommGroup K] [Fintype K] [DecidableEq K]

/-- One level of the tower: if the coset sums along `ZMod (r p) × K → ZMod r × K` lie in `V` and
the split check passes, `Y` lies in `W` (`flat = false`), or `p Q0 − Q1 = 0` (`flat = true`). -/
theorem mem_of_splitsOk {r p b c : ℕ} [NeZero (r * p)] [NeZero r] (hp : 0 < p)
    {Y : ZMod (r * p) × K → ℤ} {Q0 Q1 : ℤ} (hbound : ∀ h, |Y h| ≤ c)
    (hcong : ∀ h (i : ℕ), (p : ℤ) ^ b ∣ Y (h + i • maGen K r p) - Y h)
    (hQ0 : ∑ h, Y h * Y h = Q0)
    (hQ1 : ∑ q, (∑ h ∈ fibre (maQuot K r p) q, Y h) * ∑ h ∈ fibre (maQuot K r p) q, Y h = Q1)
    {V W : List ℤ} {flat : Bool} (hV : ∀ q, ∑ h ∈ fibre (maQuot K r p) q, Y h ∈ V)
    (hchk : splitsOk p ((p : ℤ) ^ b) c (p * Q0 - Q1) V W flat = true) :
    (flat = false → ∀ h, Y h ∈ W) ∧ (flat = true → (p : ℤ) * Q0 - Q1 = 0) := by
  set dq : ZMod r × K → ℤ := fun q => (p : ℤ) * ∑ x ∈ fibre (maQuot K r p) q, Y x * Y x -
    (∑ x ∈ fibre (maQuot K r p) q, Y x) * ∑ x ∈ fibre (maQuot K r p) q, Y x with hdq
  have hdq0 : ∀ q, 0 ≤ dq q := by
    intro q
    obtain ⟨h, rfl⟩ := maQuot_surjective K r p q
    have := sq_sum_le_card_mul_sum_sq (s := fibre (maQuot K r p) (maQuot K r p h)) (f := Y)
    rw [fibre_maQuot, Finset.card_image_of_injOn, Finset.card_range, ← fibre_maQuot] at this
    · simp only [hdq, sq] at this ⊢
      linarith
    · intro i hi i' hi' hii'
      exact nsmul_maGen_inj (Nat.pos_of_ne_zero (NeZero.ne r)) (Finset.mem_range.1 hi)
        (Finset.mem_range.1 hi') (add_left_cancel hii')
  have hdsum : ∑ q, dq q = p * Q0 - Q1 := by
    simp only [hdq, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [sum_fibre, hQ0, hQ1]
  have hdle : ∀ q, dq q ≤ p * Q0 - Q1 := fun q =>
    hdsum ▸ Finset.single_le_sum (fun q _ => hdq0 q) (Finset.mem_univ q)
  have hcos : ∀ h, (flat = false → ∀ i < p, Y (h + i • maGen K r p) ∈ W) ∧
      (flat = true → dq (maQuot K r p h) = 0) := by
    intro h
    have hd := hdle (maQuot K r p h)
    have hv := hV (maQuot K r p h)
    simp only [hdq] at hd ⊢
    rw [sum_fibre_maQuot, sum_fibre_maQuot] at hd ⊢
    rw [sum_fibre_maQuot] at hv
    exact splitsOk_sound hchk hp (fun i => Y (h + i • maGen K r p)) (fun i _ => hbound _)
      (fun i _ => by simpa using hcong h i) hv hd
  refine ⟨fun hfl h => ?_, fun hfl => ?_⟩
  · simpa using (hcos h).1 hfl 0 hp
  · rw [← hdsum]
    refine Finset.sum_eq_zero fun q _ => ?_
    obtain ⟨h, rfl⟩ := maQuot_surjective K r p q
    exact (hcos h).2 hfl

end Level

/-! ### The tower -/

section Tower

variable {G K : Type} [AddCommGroup G] [Fintype G] [AddCommGroup K] [Fintype K] [DecidableEq K]

/-- C21's step along `u`, iterated: `p^b ∣ Y(h + m u) − Y(h)`. -/
theorem IsSDS.dvd_contract_nsmul {p r i e b c k : ℕ} {lam : ℤ} [hp : Fact p.Prime]
    [NeZero (r * p)] {φ : G →+ ZMod (r * p) × K} (hφ : Function.Surjective φ)
    (hcard : Fintype.card G = c * Fintype.card (ZMod (r * p) × K)) (hr : 0 < r) (hi : 0 < i)
    (hc : ∀ x : K, p ^ i • x = -x) (hn : (p : ℤ) ^ e ∣ (k : ℤ) - lam) (hb : 2 * b ≤ e)
    (hcert : CycloFacts p r) {D : G → SignType} (hD : IsSDS k lam D) :
    ∀ (m : ℕ) h, (p : ℤ) ^ b ∣ contract φ D (h + m • maGen K r p) - contract φ D h := by
  have hstep : ∀ h, (p : ℤ) ^ b ∣ contract φ D (h + maGen K r p) - contract φ D h := by
    rintro ⟨x, kk⟩
    simpa [maGen] using Ma.dvd_contract_sub hφ hcard hr hi hc hn hb hcert hD x kk
  intro m
  induction m with
  | zero => intro h; simp
  | succ m ih =>
    intro h
    have := dvd_add (hstep (h + m • maGen K r p)) (ih h)
    rw [succ_nsmul, ← add_assoc]
    convert this using 1
    ring

/-- The value lists propagate up the tower: on every level `ZMod (p^m) × K` with `m ≤ L`
(fibres `c p^(j−m)`) the coset sums lie in `V[m]`. -/
theorem IsSDS.mem_maTower {p i e b c j k L : ℕ} {lam : ℤ} [hp : Fact p.Prime]
    {D : G → SignType} (hD : IsSDS k lam D) (hi : 0 < i) (hc : ∀ x : K, p ^ i • x = -x)
    (hn : (p : ℤ) ^ e ∣ (k : ℤ) - lam) (hb : 2 * b ≤ e) (hK : ¬ p ∣ Fintype.card K)
    (hK1 : 1 < Fintype.card K) {s : ℤ} (hs : ∑ x, (D x : ℤ) = s) (V : List (List ℤ))
    (hL : L ≤ j) (hcert : ∀ m < L, CycloFacts p (p ^ m))
    (hroot : rootOk ((p : ℤ) ^ b) ((c * p ^ j : ℕ) : ℤ) (Fintype.card K) s
      (k + lam * (((c * p ^ j : ℕ) : ℤ) - 1)) (V.getD 0 []) = true)
    (hsteps : ∀ m < L, splitsOk p ((p : ℤ) ^ b) ((c * p ^ (j - (m + 1)) : ℕ) : ℤ)
      (((p : ℤ) - 1) * ((k : ℤ) - lam)) (V.getD m []) (V.getD (m + 1) []) false = true) :
    ∀ m ≤ L, ∀ (r : ℕ), r = p ^ m → ∀ (φ : G →+ ZMod r × K), Function.Surjective φ →
      Fintype.card G = c * p ^ (j - m) * (r * Fintype.card K) →
      ∀ h, contract φ D h ∈ V.getD m [] := by
  have hp0 : 0 < p := hp.out.pos
  intro m
  induction m with
  | zero =>
    intro _ r hr φ hφ hcard h
    rw [pow_zero] at hr
    subst hr
    have hcard' : Fintype.card G = c * p ^ j * Fintype.card (ZMod 1 × K) := by
      rw [hcard, Fintype.card_prod, ZMod.card, Nat.sub_zero]
    have hfib := card_fibre_eq hφ hcard'
    have hcK : Fintype.card (ZMod 1 × K) = Fintype.card K := by
      rw [Fintype.card_prod, ZMod.card, one_mul]
    refine rootOk_sound (H := ZMod 1 × K) (pow_pos (by exact_mod_cast hp0 : (0 : ℤ) < p) b)
      (by rw [hcK]; exact hroot) (contract φ D) (fun x => ?_) (fun x x' => ?_) ?_ ?_ h
    · have := abs_contract_le φ D x
      rwa [hfib x] at this
    · refine hD.contract_congr_pow φ hφ hcard' (p := p) (i := i) hi (fun x => ?_) ?_ ?_
        (dvd_trans (pow_dvd_pow _ hb) hn) x x'
      · exact Prod.ext (Subsingleton.elim _ _) (by simpa using hc x.2)
      · rw [hcK, Ne, ZMod.natCast_eq_zero_iff]
        exact hK
      · obtain ⟨κ, hκ⟩ := Fintype.exists_ne_of_one_lt_card hK1 0
        exact ⟨(0, κ), fun h0 => hκ (congrArg Prod.snd h0)⟩
    · rw [← hs]
      exact sum_fibre φ fun x => (D x : ℤ)
    · rw [hD.contract_sq φ, hfib 0, Nat.cast_sub (one_le_of_card hcard'), Nat.cast_one]
  | succ m ih =>
    intro hmL r hr φ hφ hcard h
    have hr' : r = p ^ m * p := by rw [hr, pow_succ]
    subst hr'
    have hpm : 0 < p ^ m := pow_pos hp0 m
    have : NeZero (p ^ m) := ⟨hpm.ne'⟩
    have : NeZero (p ^ m * p) := ⟨(Nat.mul_pos hpm hp0).ne'⟩
    set c' := c * p ^ (j - (m + 1)) with hc'
    have hjm : p ^ (j - m) = p ^ (j - (m + 1)) * p := by
      rw [← pow_succ]
      congr 1
      omega
    have hcardF : Fintype.card G = c' * Fintype.card (ZMod (p ^ m * p) × K) := by
      rw [hcard, Fintype.card_prod, ZMod.card]
    set φ' : G →+ ZMod (p ^ m) × K := (maQuot K (p ^ m) p).comp φ with hφ'
    have hφ's : Function.Surjective φ' := (maQuot_surjective K _ _).comp hφ
    have hcard' : Fintype.card G = c * p ^ (j - m) * (p ^ m * Fintype.card K) := by
      rw [hcard, hjm]
      ring
    have hcardF' : Fintype.card G = p * c' * Fintype.card (ZMod (p ^ m) × K) := by
      rw [hcard', Fintype.card_prod, ZMod.card, hjm, hc']
      ring
    have hV := ih (by omega) (p ^ m) rfl φ' hφ's hcard'
    set Y := contract φ D with hY
    have hfib := card_fibre_eq hφ hcardF
    have hc1 : 1 ≤ c' := one_le_of_card hcardF
    have hpc1 : 1 ≤ p * c' := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hp0.ne' (by omega))
    have hsum : ∀ q, contract φ' D q = ∑ x ∈ fibre (maQuot K (p ^ m) p) q, Y x :=
      fun q => contract_comp φ (maQuot K (p ^ m) p) D q
    have key := mem_of_splitsOk (r := p ^ m) (p := p) (b := b) (c := c') hp0 (Y := Y)
      (Q0 := k + lam * ((c' : ℤ) - 1)) (Q1 := k + lam * ((p : ℤ) * c' - 1))
      (V := V.getD m []) (W := V.getD (m + 1) []) (flat := false)
      (fun x => by have := abs_contract_le φ D x; rwa [hfib x] at this)
      (fun x i => IsSDS.dvd_contract_nsmul hφ hcardF hpm hi hc hn hb (hcert m (by omega)) hD i x)
      (by rw [hD.contract_sq φ, hfib 0, Nat.cast_sub hc1, Nat.cast_one])
      (by
        simp only [← hsum]
        rw [hD.contract_sq φ', card_fibre_eq hφ's hcardF' 0, Nat.cast_sub hpc1]
        push_cast
        ring)
      (fun q => by rw [← hsum]; exact hV q)
      (by
        have e : (p : ℤ) * (k + lam * ((c' : ℤ) - 1)) - (k + lam * ((p : ℤ) * c' - 1)) =
            ((p : ℤ) - 1) * ((k : ℤ) - lam) := by ring
        rw [e]
        exact hsteps m (by omega))
    exact key.1 rfl h

/-- `±D`: an SDS whose sum squares to `s²` has a sign flip with sum `s`. -/
theorem IsSDS.exists_sum_eq {k : ℕ} {lam : ℤ} {D : G → SignType} (hD : IsSDS k lam D) {s : ℤ}
    (hs : s * s = k + lam * ((Fintype.card G : ℤ) - 1)) :
    ∃ D' : G → SignType, IsSDS k lam D' ∧ ∑ x, (D' x : ℤ) = s := by
  have h2 : (∑ x, (D x : ℤ)) * ∑ x, (D x : ℤ) = s * s := by
    rw [hs, ← sq]
    exact hD.sum_sq
  rcases mul_self_eq_mul_self_iff.1 h2 with h | h
  · exact ⟨D, hD, h⟩
  · refine ⟨fun x => -D x, hD.neg, ?_⟩
    simp only [SignType.coe_neg, Finset.sum_neg_distrib, h, neg_neg]

omit [DecidableEq K] in
/-- I24's tower, flat end: on a C21 quotient `ZMod (p^j) × K` with `j = L + 1`, value lists
`V[0..L]` passing the root and step checks, and every split of `V[L]` at the top of defect `0`,
leave no SDS: the defects at the top add up to `(p − 1)(k − λ) ≠ 0`. -/
theorem IsSDS.false_of_maTower_flat {p i e b c j L k r : ℕ} {lam : ℤ} [hp : Fact p.Prime]
    {D : G → SignType} (hD : IsSDS k lam D) (hr : r = p ^ j) {φ : G →+ ZMod r × K}
    (hφ : Function.Surjective φ) (hcard : Fintype.card G = c * (r * Fintype.card K))
    (hi : 0 < i) (hc : ∀ x : K, p ^ i • x = -x) (hn : (p : ℤ) ^ e ∣ (k : ℤ) - lam)
    (hb : 2 * b ≤ e) {nK : ℕ} (hnK : Fintype.card K = nK) (hK : ¬ p ∣ nK) (hK1 : 1 < nK)
    (hkl : (k : ℤ) ≠ lam) (hcert : ∀ m < j, CycloFacts p (p ^ m)) {s : ℤ}
    (hs : s * s = k + lam * ((Fintype.card G : ℤ) - 1)) (V : List (List ℤ)) (hj : j = L + 1)
    (hroot : rootOk ((p : ℤ) ^ b) ((c * p ^ j : ℕ) : ℤ) nK s
      (k + lam * (((c * p ^ j : ℕ) : ℤ) - 1)) (V.getD 0 []) = true)
    (hsteps : ∀ m < L, splitsOk p ((p : ℤ) ^ b) ((c * p ^ (j - (m + 1)) : ℕ) : ℤ)
      (((p : ℤ) - 1) * ((k : ℤ) - lam)) (V.getD m []) (V.getD (m + 1) []) false = true)
    (hflat : splitsOk p ((p : ℤ) ^ b) (c : ℤ) (((p : ℤ) - 1) * ((k : ℤ) - lam)) (V.getD L [])
      [] true = true) : False := by
  classical
  subst hnK
  obtain ⟨D, hD, hsum⟩ := hD.exists_sum_eq hs
  have hp0 : 0 < p := hp.out.pos
  have hr' : r = p ^ L * p := by rw [hr, hj, pow_succ]
  subst hr'
  have hpm : 0 < p ^ L := pow_pos hp0 L
  have : NeZero (p ^ L) := ⟨hpm.ne'⟩
  have : NeZero (p ^ L * p) := ⟨(Nat.mul_pos hpm hp0).ne'⟩
  have hcardF : Fintype.card G = c * Fintype.card (ZMod (p ^ L * p) × K) := by
    rw [hcard, Fintype.card_prod, ZMod.card]
  set φ' : G →+ ZMod (p ^ L) × K := (maQuot K (p ^ L) p).comp φ with hφ'
  have hφ's : Function.Surjective φ' := (maQuot_surjective K _ _).comp hφ
  have hcard' : Fintype.card G = c * p ^ (j - L) * (p ^ L * Fintype.card K) := by
    rw [hcard, show j - L = 1 by omega]
    ring
  have hV := hD.mem_maTower hi hc hn hb hK hK1 hsum V (by omega)
    (fun m hm => hcert m (by omega)) hroot hsteps L le_rfl (p ^ L) rfl φ' hφ's hcard'
  have hcardF' : Fintype.card G = p * c * Fintype.card (ZMod (p ^ L) × K) := by
    rw [hcard, Fintype.card_prod, ZMod.card]
    ring
  set Y := contract φ D with hY
  have hfib := card_fibre_eq hφ hcardF
  have hc1 : 1 ≤ c := one_le_of_card hcardF
  have hpc1 : 1 ≤ p * c := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hp0.ne' (by omega))
  have hsumq : ∀ q, contract φ' D q = ∑ x ∈ fibre (maQuot K (p ^ L) p) q, Y x :=
    fun q => contract_comp φ (maQuot K (p ^ L) p) D q
  have e : (p : ℤ) * (k + lam * ((c : ℤ) - 1)) - (k + lam * ((p : ℤ) * c - 1)) =
      ((p : ℤ) - 1) * ((k : ℤ) - lam) := by ring
  have key := mem_of_splitsOk (r := p ^ L) (p := p) (b := b) (c := c) hp0 (Y := Y)
    (Q0 := k + lam * ((c : ℤ) - 1)) (Q1 := k + lam * ((p : ℤ) * c - 1))
    (V := V.getD L []) (W := []) (flat := true)
    (fun x => by have := abs_contract_le φ D x; rwa [hfib x] at this)
    (fun x i => IsSDS.dvd_contract_nsmul hφ hcardF hpm hi hc hn hb (hcert L (by omega)) hD i x)
    (by rw [hD.contract_sq φ, hfib 0, Nat.cast_sub hc1, Nat.cast_one])
    (by
      simp only [← hsumq]
      rw [hD.contract_sq φ', card_fibre_eq hφ's hcardF' 0, Nat.cast_sub hpc1]
      push_cast
      ring)
    (fun q => by rw [← hsumq]; exact hV q)
    (by rw [e]; exact hflat)
  have h0 := key.2 rfl
  rw [e] at h0
  rcases mul_eq_zero.1 h0 with h | h
  · have := hp.out.one_lt
    have : (1 : ℤ) < p := by exact_mod_cast this
    linarith
  · exact hkl (by linarith)

omit [DecidableEq K] in
/-- I24's tower, weights at the top: on a C21 quotient `ZMod (p^j) × K` with `j = L`, value lists
`V[0..L]` passing the root and step checks and weights `≥ 0` on `V[L]` whose right sides add up
to `< 0` (C7: `Σ |Y| ≤ k ≤ Σ maxMarked c Y`) leave no SDS. -/
theorem IsSDS.false_of_maTower_marks {p i e b c j L k r : ℕ} {lam : ℤ} [hp : Fact p.Prime]
    {D : G → SignType} (hD : IsSDS k lam D) (hr : r = p ^ j) {φ : G →+ ZMod r × K}
    (hφ : Function.Surjective φ) (hcard : Fintype.card G = c * (r * Fintype.card K))
    (hi : 0 < i) (hc : ∀ x : K, p ^ i • x = -x) (hn : (p : ℤ) ^ e ∣ (k : ℤ) - lam)
    (hb : 2 * b ≤ e) {nK : ℕ} (hnK : Fintype.card K = nK) (hK : ¬ p ∣ nK) (hK1 : 1 < nK)
    (hcert : ∀ m < j, CycloFacts p (p ^ m)) {s : ℤ}
    (hs : s * s = k + lam * ((Fintype.card G : ℤ) - 1)) (V : List (List ℤ)) (hj : L = j)
    (hroot : rootOk ((p : ℤ) ^ b) ((c * p ^ j : ℕ) : ℤ) nK s
      (k + lam * (((c * p ^ j : ℕ) : ℤ) - 1)) (V.getD 0 []) = true)
    (hsteps : ∀ m < L, splitsOk p ((p : ℤ) ^ b) ((c * p ^ (j - (m + 1)) : ℕ) : ℤ)
      (((p : ℤ) - 1) * ((k : ℤ) - lam)) (V.getD m []) (V.getD (m + 1) []) false = true)
    {w : TopWeights}
    (hw : w.Ok c ((p ^ j * nK : ℕ) : ℤ) s (k + lam * ((c : ℤ) - 1)) k (V.getD L [])) :
    False := by
  classical
  subst hnK
  obtain ⟨D, hD, hsum⟩ := hD.exists_sum_eq hs
  have hp0 : 0 < p := hp.out.pos
  have : NeZero r := ⟨by rw [hr]; exact (pow_pos hp0 _).ne'⟩
  have hcard' : Fintype.card G = c * p ^ (j - L) * (r * Fintype.card K) := by
    rw [hj, Nat.sub_self, pow_zero, mul_one]
    exact hcard
  have hV := hD.mem_maTower hi hc hn hb hK hK1 hsum V hj.le
    (fun m hm => hcert m (by omega)) hroot hsteps L le_rfl r (by rw [hr, hj]) φ hφ hcard'
  have hcardF : Fintype.card G = c * Fintype.card (ZMod r × K) := by
    rw [hcard, Fintype.card_prod, ZMod.card]
  have hfib := card_fibre_eq hφ hcardF
  have hc1 : 1 ≤ c := one_le_of_card hcardF
  set Y := contract φ D with hY
  obtain ⟨hpos, hA, hM, htot⟩ := hw
  have hall : 0 ≤ ∑ h, w.eval c (Y h) := Finset.sum_nonneg fun h _ => hpos _ (hV h)
  have e : ∑ h, w.eval c (Y h) = w.w0 * ((p ^ j * Fintype.card K : ℕ) : ℤ) +
      w.w1 * ∑ h, Y h + w.w3 * ∑ h, Y h * Y h + w.wA * ∑ h, |Y h| -
        w.wM * ∑ h, maxMarked c (Y h) := by
    simp only [TopWeights.eval, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card,
      nsmul_eq_mul, hr]
    push_cast
    ring
  have hS : ∑ h, Y h = s := by
    rw [← hsum]
    exact sum_fibre φ fun x => (D x : ℤ)
  have hQ : ∑ h, Y h * Y h = k + lam * ((c : ℤ) - 1) := by
    rw [hD.contract_sq φ, hfib 0, Nat.cast_sub hc1, Nat.cast_one]
  have habs : ∑ h, |Y h| ≤ k := hD.sum_abs_contract_le φ
  have hmark : (k : ℤ) ≤ ∑ h, maxMarked c (Y h) :=
    calc (k : ℤ) = ∑ h, (marked φ D h : ℤ) := (hD.sum_marked φ).symm
      _ ≤ ∑ h, maxMarked c (contract φ D h) := Finset.sum_le_sum fun h _ =>
          marked_le_maxMarked φ D h (by
            have := marked_le_card φ D h
            rw [hfib h] at this
            exact_mod_cast this)
  rw [e, hS, hQ] at hall
  have h1 := mul_le_mul_of_nonneg_left habs hA
  have h2 := mul_le_mul_of_nonneg_left hmark hM
  linarith

end Tower

/-! ### Rows -/

/-- A Ma tower certificate: C21's quotient (`p`, `j`, `i`, `e`, `b`, `ks ≠ []`, forms `A` onto
`ZMod (p^j) × Grp ks` with preimages `P`), the sign sum `s`, the value lists `V` (levels
`0 … |V| − 1`) and the end: `none` flat at the top `j = |V|`, `some w` weights at `j = |V| − 1`. -/
structure MaTowerCert where
  p : ℕ
  j : ℕ
  i : ℕ
  e : ℕ
  b : ℕ
  ks : List ℕ
  A : List (List ℕ)
  P : List (List ℕ)
  s : ℤ
  V : List (List ℤ)
  w : Option TopWeights
  deriving DecidableEq

/-- The fibre size `c = |G| / (p^j |K|)` of the certificate's quotient. -/
def MaTowerCert.fib (w : Row) (c : MaTowerCert) : ℕ := w.ms.prod / (c.p ^ c.j * c.ks.prod)

/-- The last listed level `|V| − 1`. -/
def MaTowerCert.top (c : MaTowerCert) : ℕ := c.V.length - 1

/-- C21's hypotheses (`(p, p^m)` among `MaRows.maPairs` for `m < j`), `p ∤ |K| > 1`,
`s² = k + λ (v − 1)` and `k ≠ λ`. -/
def MaTowerCert.Valid (w : Row) (c : MaTowerCert) : Prop :=
  IsPrimeTD c.p ∧ 0 < c.i ∧ c.ks ≠ [] ∧ (∀ d ∈ c.ks, d ∣ c.p ^ c.i + 1) ∧
    c.ks.prod % c.p ≠ 0 ∧ 1 < c.ks.prod ∧
    MapOk w.ms (c.p ^ c.j :: c.ks) c.A ∧ SurjCert w.ms (c.p ^ c.j :: c.ks) c.A c.P ∧
    c.p ^ c.j * c.ks.prod ∣ w.ms.prod ∧ (c.p : ℤ) ^ c.e ∣ w.k - w.lam ∧ 2 * c.b ≤ c.e ∧
    (∀ m ∈ List.range c.j, (c.p, c.p ^ m) ∈ MaRows.maPairs) ∧
    c.s * c.s = w.k + w.lam * ((w.ms.prod : ℤ) - 1) ∧ (w.k : ℤ) ≠ w.lam

/-- The root check and the step checks up to the last listed level. -/
def MaTowerCert.Levels (w : Row) (c : MaTowerCert) : Prop :=
  rootOk ((c.p : ℤ) ^ c.b) ((c.fib w * c.p ^ c.j : ℕ) : ℤ) c.ks.prod c.s
      (w.k + w.lam * (((c.fib w * c.p ^ c.j : ℕ) : ℤ) - 1)) (c.V.getD 0 []) = true ∧
    ∀ m ∈ List.range c.top, splitsOk c.p ((c.p : ℤ) ^ c.b)
      ((c.fib w * c.p ^ (c.j - (m + 1)) : ℕ) : ℤ) (((c.p : ℤ) - 1) * ((w.k : ℤ) - w.lam))
      (c.V.getD m []) (c.V.getD (m + 1) []) false = true

/-- The end: flat splits at the top (`none`) or weights on the top level (`some w`). -/
def MaTowerCert.End (w : Row) (c : MaTowerCert) : Prop :=
  match c.w with
  | none => c.top + 1 = c.j ∧ splitsOk c.p ((c.p : ℤ) ^ c.b) (c.fib w : ℤ)
      (((c.p : ℤ) - 1) * ((w.k : ℤ) - w.lam)) (c.V.getD c.top []) [] true = true
  | some t => c.top = c.j ∧ t.Ok (c.fib w : ℤ) ((c.p ^ c.j * c.ks.prod : ℕ) : ℤ) c.s
      (w.k + w.lam * ((c.fib w : ℤ) - 1)) w.k (c.V.getD c.top [])

/-- The hypotheses, the level checks and the end. -/
def MaTowerCert.Kills (w : Row) (c : MaTowerCert) : Prop :=
  c.Valid w ∧ c.Levels w ∧ c.End w

instance MaTowerCert.instDecidableValid (w : Row) (c : MaTowerCert) : Decidable (c.Valid w) := by
  unfold MaTowerCert.Valid; infer_instance

instance MaTowerCert.instDecidableLevels (w : Row) (c : MaTowerCert) :
    Decidable (c.Levels w) := by
  unfold MaTowerCert.Levels; infer_instance

instance MaTowerCert.instDecidableEnd (w : Row) (c : MaTowerCert) : Decidable (c.End w) := by
  unfold MaTowerCert.End
  split <;> infer_instance

instance MaTowerCert.instDecidableKills (w : Row) (c : MaTowerCert) : Decidable (c.Kills w) := by
  unfold MaTowerCert.Kills; infer_instance

/-- A row a Ma tower certificate kills has no SDS, whatever `Fintype` instance its group
carries. -/
theorem MaTowerCert.not_hasSDS {w : Row} {c : MaTowerCert} (h : c.Kills w)
    (inst : Fintype (Grp w.ms)) : ¬ @HasSDS (Grp w.ms) _ inst w.k w.lam := by
  obtain ⟨p, j, i, e, b, ks, A, P, s, V, fin⟩ := c
  obtain ⟨⟨hp, hi, hne, hks, hkp, hk1, hmap, hsurj, hprod, hn', hbe, hpairs, hs, hkl⟩,
    ⟨hroot, hsteps⟩, hend⟩ := h
  dsimp only [MaTowerCert.End, MaTowerCert.fib, MaTowerCert.top] at hroot hsteps hend
  rintro ⟨D, hD⟩
  obtain ⟨k₀, ks, rfl⟩ := List.exists_cons_of_ne_nil hne
  have : Fact p.Prime := ⟨hp.prime⟩
  have : NeZero (p ^ j) := ⟨(pow_pos hp.prime.pos j).ne'⟩
  let _ : Fintype (Grp (k₀ :: ks)) :=
    Grp.fintype _ fun d hd => Nat.pos_of_dvd_of_pos (hks d hd) (by positivity)
  have hconj (x : Grp (k₀ :: ks)) : p ^ i • x = -x := by
    have := Grp.nsmul_eq_zero (N := p ^ i + 1) (k₀ :: ks) hks x
    rw [add_smul, one_smul] at this
    exact eq_neg_of_add_eq_zero_left this
  let φ : Grp w.ms →+ ZMod (p ^ j) × Grp (k₀ :: ks) := linMap w.ms (p ^ j :: k₀ :: ks) A hmap
  have hφ : Function.Surjective φ := linMap_surjective hmap hsurj
  have hcard : Fintype.card (Grp w.ms) = w.ms.prod / (p ^ j * (k₀ :: ks).prod) *
      (p ^ j * Fintype.card (Grp (k₀ :: ks))) := by
    rw [Grp.card_eq, Grp.card_eq, Nat.div_mul_cancel hprod]
  have hK : ¬ p ∣ (k₀ :: ks).prod := fun h => hkp (Nat.mod_eq_zero_of_dvd h)
  have hcert : ∀ m < j, CycloFacts p (p ^ m) := fun m hm =>
    MaRows.cycloFacts_of_mem_maPairs (hpairs m (List.mem_range.2 hm))
  have hs' : s * s = w.k + w.lam * ((Fintype.card (Grp w.ms) : ℤ) - 1) := by
    rw [Grp.card_eq]
    exact hs
  cases fin with
  | none =>
    obtain ⟨hj, hflat⟩ := hend
    exact hD.false_of_maTower_flat rfl hφ hcard hi hconj hn' hbe (Grp.card_eq _) hK hk1 hkl
      hcert hs' V hj.symm hroot (fun m hm => hsteps m (List.mem_range.2 hm)) hflat
  | some t =>
    obtain ⟨hj, hw⟩ := hend
    exact hD.false_of_maTower_marks rfl hφ hcard hi hconj hn' hbe (Grp.card_eq _) hK hk1 hcert
      hs' V hj hroot (fun m hm => hsteps m (List.mem_range.2 hm)) hw

end SignedDifferenceSets

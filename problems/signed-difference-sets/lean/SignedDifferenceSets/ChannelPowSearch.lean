module

public import SignedDifferenceSets.RuleT
public import SignedDifferenceSets.ChannelMultiplierPow

/-!
# The channel search at order `p^(b+1)` (C82 into rows)

On a cyclic quotient `ZMod m` (`m = p s`, `s = p^b w`) of an SDS with contraction `F`, the
channel difference `Δ = F (· + s) − F` has `|Δ| ≤ 2c`, sum `0`, autocorrelation
`n (2 [g = 0] − [g = s] − [g = −s])` (`delta_autocorr`), and, by Tan 2018 Thm 3.4 at channel order
`q = p^(b+1)` (`IsSDS.twistProfile`, C82), `Δ (T x + b_T) = ± Δ x` for every Kronecker unit `T` with
`T s = s`; for `p = 2` also `Δ (x + s) = −Δ x`. A translation invariance of `Δ` is trivial
(`eq_zero_of_shift`), so the shifts `b_T` meet an order condition (`AdmN`) and commute
(`comm_of_holds`); up to translation they fall into finitely many classes (`CoverOK`,
`exists_class`). Per class, `Δ` is `±` a value on each orbit of the signed affine maps (the forest
certificate `OrbOK`, `orb_eq`; orbits with a sign clash vanish, `orb_zero`); `searchD` runs through
the values of weight `Σ Δ² = 2n` and checks the autocorrelation at chosen shifts
(`false_of_searchD`). Rows: `not_hasSDS_of_chanRow`.
-/

@[expose] public section

open Finset
namespace SignedDifferenceSets.ChannelPowSearch

/-! ### The channel difference `Δ` -/

section Delta

variable {m : ℕ} [NeZero m]

/-- The channel difference `Δ x = F (x + s) − F x`. -/
def delta (F : ZMod m → ℤ) (s x : ZMod m) : ℤ := F (x + s) - F x

/-- The autocorrelation target of `Δ`: `n (2 [g = 0] − [g = s] − [g = −s])`. -/
def tgt (n : ℕ) (s g : ZMod m) : ℤ :=
  n * (2 * (if g = 0 then 1 else 0) - (if g = s then 1 else 0) - (if g = -s then 1 else 0))

theorem sum_add_right (f : ZMod m → ℤ) (a : ZMod m) : ∑ x, f (x + a) = ∑ x, f x :=
  Fintype.sum_equiv (Equiv.addRight a) _ _ fun _ => rfl

theorem delta_autocorr {F : ZMod m → ℤ} {n : ℕ} {μ : ℤ}
    (hF : ∀ g, ∑ h, F h * F (h + g) = (if g = 0 then (n : ℤ) else 0) + μ) (s g : ZMod m) :
    ∑ x, delta F s x * delta F s (x + g) = tgt n s g := by
  have e1 : ∑ x, F (x + s) * F (x + g + s) = ∑ x, F x * F (x + g) := by
    rw [← sum_add_right (fun x => F x * F (x + g)) s]
    exact sum_congr rfl fun x _ => by rw [add_right_comm]
  have e2 : ∑ x, F (x + s) * F (x + g) = ∑ x, F x * F (x + (g - s)) := by
    rw [← sum_add_right (fun x => F x * F (x + (g - s))) s]
    exact sum_congr rfl fun x _ => by congr 2; ring
  have e3 : ∑ x, F x * F (x + g + s) = ∑ x, F x * F (x + (g + s)) :=
    sum_congr rfl fun x _ => by rw [add_assoc]
  have h : ∑ x, delta F s x * delta F s (x + g) = ∑ x, F (x + s) * F (x + g + s) -
      ∑ x, F (x + s) * F (x + g) - ∑ x, F x * F (x + g + s) + ∑ x, F x * F (x + g) := by
    simp only [delta, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [h, e1, e2, e3, hF, hF, hF, tgt]
  have hs1 : (g - s = 0) ↔ g = s := sub_eq_zero
  have hs2 : (g + s = 0) ↔ g = -s := add_eq_zero_iff_eq_neg
  simp only [hs1, hs2]
  split_ifs <;> push_cast <;> ring

theorem delta_sum (F : ZMod m → ℤ) (s : ZMod m) : ∑ x, delta F s x = 0 := by
  simp only [delta, sum_sub_distrib, sum_add_right, sub_self]

omit [NeZero m] in
theorem abs_delta_le {F : ZMod m → ℤ} {c : ℕ} (hb : ∀ x, |F x| ≤ c) (s x : ZMod m) :
    |delta F s x| ≤ 2 * c := by
  have h1 := abs_le.1 (hb (x + s))
  have h2 := abs_le.1 (hb x)
  rw [delta, abs_le]
  constructor <;> linarith

omit [NeZero m] in
theorem delta_add_self {F : ZMod m → ℤ} {s : ZMod m} (hs : s + s = 0) (x : ZMod m) :
    delta F s (x + s) = -delta F s x := by
  simp only [delta, add_assoc, hs, add_zero]
  ring

omit [NeZero m] in
theorem tgt_zero {n : ℕ} {s : ZMod m} (hs : s ≠ 0) : tgt n s 0 = 2 * n := by
  have hs' : (0 : ZMod m) ≠ -s := fun h' => hs (neg_eq_zero.1 h'.symm)
  have h1 : ¬ ((0 : ZMod m) = s) := Ne.symm hs
  simp only [tgt, h1, hs', ↓reduceIte]
  ring

/-- `Δ` cannot be invariant under a translation `d ≠ 0`. -/
theorem eq_zero_of_shift {D : ZMod m → ℤ} {n : ℕ} (hn : 0 < n) {s d : ZMod m} (hs : s ≠ 0)
    (hA : ∀ g, ∑ x, D x * D (x + g) = tgt n s g) (h : ∀ x, D (x + d) = D x) : d = 0 := by
  have h0 := hA 0
  have hd := hA d
  simp only [add_zero] at h0
  rw [sum_congr rfl fun x _ => by rw [h x], h0, tgt_zero hs] at hd
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  by_contra hd0
  simp only [tgt, hd0, ↓reduceIte] at hd
  split_ifs at hd <;> nlinarith

/-- A translation `d` turning `Δ` into `−Δ` is `s`, and `s = −s`. -/
theorem eq_s_of_shift_neg {D : ZMod m → ℤ} {n : ℕ} (hn : 0 < n) {s d : ZMod m} (hs : s ≠ 0)
    (hA : ∀ g, ∑ x, D x * D (x + g) = tgt n s g) (h : ∀ x, D (x + d) = -D x) :
    d = s ∧ s = -s := by
  have h0 := hA 0
  have hd := hA d
  simp only [add_zero] at h0
  rw [sum_congr rfl fun x _ => by rw [h x], sum_congr rfl fun x _ => (neg_mul_eq_mul_neg _ _).symm,
    sum_neg_distrib, h0, tgt_zero hs] at hd
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  rw [tgt] at hd
  split_ifs at hd with h1 h2 h3 h3 h2 h3 h3
  all_goals first | nlinarith | exact ⟨h2, h2 ▸ h3⟩
end Delta

/-! ### Signed affine generators -/

section Gens

variable {m : ℕ} [NeZero m]

/-- The sign `±1` of a flag. -/
def sgn (b : Bool) : ℤ := if b then -1 else 1

theorem sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp [sgn]

theorem sgn_xor (a b : Bool) : sgn (xor a b) = sgn a * sgn b := by
  cases a <;> cases b <;> simp [sgn]

/-- `D (A x + b) = ± D x`. -/
def Holds (D : ZMod m → ℤ) (A b : ℕ) (ng : Bool) : Prop :=
  ∀ x : ZMod m, D (A * x + b) = sgn ng * D x

/-- `Σ_(i < j) A^i`. -/
def geom (A : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => geom A j + A ^ j

theorem geom_succ' (A : ℕ) : ∀ j, A * geom A j + 1 = geom A (j + 1)
  | 0 => by simp [geom]
  | j + 1 => by
    have := geom_succ' A j
    simp only [geom] at this ⊢
    rw [pow_succ]
    nlinarith

omit [NeZero m] in
theorem holds_pow {D : ZMod m → ℤ} {A b : ℕ} {ng : Bool} (h : Holds D A b ng) :
    ∀ (j : ℕ) (x : ZMod m), D ((A : ZMod m) ^ j * x + (geom A j : ℕ) * (b : ZMod m)) =
      sgn ng ^ j * D x
  | 0, x => by simp [geom]
  | j + 1, x => by
    have e : ((A : ZMod m) ^ (j + 1) * x + ((geom A (j + 1) : ℕ) : ZMod m) * b) =
        A * ((A : ZMod m) ^ j * x + (geom A j : ℕ) * (b : ZMod m)) + b := by
      have hg : ((geom A (j + 1) : ℕ) : ZMod m) = A * (geom A j : ℕ) + 1 := by
        rw [← geom_succ']; push_cast; ring
      rw [hg, pow_succ]
      ring
    rw [e, h, holds_pow h j x]
    ring

end Gens

/-! ### Orbit certificates -/

section Orbits

/-- A generator `(A, b, ng)`: `x ↦ A x + b` with sign `ng`. -/
abbrev Gen := ℕ × ℕ × Bool

def genA (gens : List Gen) (i : ℕ) : ℕ := (gens.getD i (1, 0, false)).1
def genB (gens : List Gen) (i : ℕ) : ℕ := (gens.getD i (1, 0, false)).2.1
def genN (gens : List Gen) (i : ℕ) : Bool := (gens.getD i (1, 0, false)).2.2

/-- The orbits of the generators on `ZMod m` with signs: a spanning forest (`dep`, `par`, `gi`)
rooted at `reps`, and witnesses `zw` (orbit, point, generator) of orbits forced to `0`. -/
def OrbOK (m : ℕ) (gens : List Gen) (reps lab : List ℕ) (neg : List Bool) (dep par gi : List ℕ)
    (zw : List (ℕ × ℕ × ℕ)) : Prop :=
  lab.length = m ∧ neg.length = m ∧
  (∀ x ∈ List.range m, lab.getD x 0 < reps.length ∧
    (dep.getD x 0 = 0 → reps.getD (lab.getD x 0) 0 = x ∧ neg.getD x false = false) ∧
    (dep.getD x 0 ≠ 0 → par.getD x 0 < m ∧ dep.getD (par.getD x 0) 0 + 1 = dep.getD x 0 ∧
      gi.getD x 0 < gens.length ∧
      (genA gens (gi.getD x 0) * par.getD x 0 + genB gens (gi.getD x 0)) % m = x ∧
      lab.getD (par.getD x 0) 0 = lab.getD x 0 ∧
      neg.getD x false = xor (neg.getD (par.getD x 0) false) (genN gens (gi.getD x 0)))) ∧
  ∀ e ∈ zw, e.2.1 < m ∧ lab.getD e.2.1 0 = e.1 ∧ e.2.2 < gens.length ∧
    lab.getD ((genA gens e.2.2 * e.2.1 + genB gens e.2.2) % m) 0 = e.1 ∧
    neg.getD ((genA gens e.2.2 * e.2.1 + genB gens e.2.2) % m) false ≠
      xor (neg.getD e.2.1 false) (genN gens e.2.2)

instance (m : ℕ) (gens : List Gen) (reps lab : List ℕ) (neg : List Bool) (dep par gi : List ℕ)
    (zw : List (ℕ × ℕ × ℕ)) : Decidable (OrbOK m gens reps lab neg dep par gi zw) := by
  unfold OrbOK; infer_instance

variable {m : ℕ} [NeZero m]

omit [NeZero m] in
theorem natCast_genMap (gens : List Gen) (i y : ℕ) :
    (((genA gens i * y + genB gens i) % m : ℕ) : ZMod m) =
      (genA gens i : ZMod m) * (y : ZMod m) + (genB gens i : ℕ) := by
  rw [ZMod.natCast_mod]; push_cast; ring

omit [NeZero m] in
theorem orb_eq {D : ZMod m → ℤ} {gens : List Gen} {reps lab : List ℕ} {neg : List Bool}
    {dep par gi : List ℕ} {zw : List (ℕ × ℕ × ℕ)}
    (hD : ∀ i < gens.length, Holds D (genA gens i) (genB gens i) (genN gens i))
    (h : OrbOK m gens reps lab neg dep par gi zw) :
    ∀ x < m, D (x : ZMod m) = sgn (neg.getD x false) * D (reps.getD (lab.getD x 0) 0 : ℕ) := by
  obtain ⟨-, -, hx, -⟩ := h
  have key : ∀ d, ∀ x < m, dep.getD x 0 = d →
      D (x : ZMod m) = sgn (neg.getD x false) * D (reps.getD (lab.getD x 0) 0 : ℕ) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro x hxm hd
      obtain ⟨-, h0, h1⟩ := hx x (List.mem_range.2 hxm)
      by_cases hd0 : d = 0
      · obtain ⟨hr, hn⟩ := h0 (hd.trans hd0)
        rw [hr, hn]; simp [sgn]
      · obtain ⟨hp, hdp, hi, hα, hlab, hneg⟩ := h1 (hd ▸ hd0)
        have ihp := ih _ (by omega) _ hp rfl
        have hxe : ((x : ℕ) : ZMod m) = (genA gens (gi.getD x 0) : ZMod m) *
            ((par.getD x 0 : ℕ) : ZMod m) + (genB gens (gi.getD x 0) : ℕ) := by
          rw [← natCast_genMap, hα]
        rw [hxe, hD _ hi, ihp, hlab, hneg, sgn_xor]
        ring
  exact fun x hx => key _ x hx rfl

theorem sgn_ne {a b : Bool} (h : a ≠ b) : sgn a = -sgn b := by
  cases a <;> cases b <;> simp_all [sgn]

theorem orb_zero {D : ZMod m → ℤ} {gens : List Gen} {reps lab : List ℕ} {neg : List Bool}
    {dep par gi : List ℕ} {zw : List (ℕ × ℕ × ℕ)}
    (hD : ∀ i < gens.length, Holds D (genA gens i) (genB gens i) (genN gens i))
    (h : OrbOK m gens reps lab neg dep par gi zw) {e : ℕ × ℕ × ℕ} (he : e ∈ zw) :
    D (reps.getD e.1 0 : ℕ) = 0 := by
  have hD' := orb_eq hD h
  obtain ⟨-, -, -, hz⟩ := h
  obtain ⟨hx, hl, hi, hly, hny⟩ := hz e he
  set y := (genA gens e.2.2 * e.2.1 + genB gens e.2.2) % m
  have h1 := hD' y (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne m)))
  have h2 := hD' e.2.1 hx
  rw [hly] at h1
  rw [hl] at h2
  have h3 : D (y : ZMod m) = sgn (genN gens e.2.2) * D (e.2.1 : ZMod m) := by
    rw [natCast_genMap]; exact hD _ hi _
  rw [h1, h2, sgn_ne hny, sgn_xor] at h3
  have h4 : sgn (neg.getD e.2.1 false) * sgn (genN gens e.2.2) ≠ 0 := by
    cases neg.getD e.2.1 false <;> cases genN gens e.2.2 <;> simp [sgn]
  have h5 : (2 : ℤ) * (sgn (neg.getD e.2.1 false) * sgn (genN gens e.2.2)) *
      D (reps.getD e.1 0 : ℕ) = 0 := by linear_combination -h3
  rcases mul_eq_zero.1 h5 with h6 | h6
  · exact absurd ((mul_eq_zero.1 h6).resolve_left two_ne_zero) h4
  · exact h6

end Orbits

/-! ### The search -/

section Search

/-- The alphabet `[−B, B]`. -/
def vals (B : ℕ) : List ℤ := (List.range (2 * B + 1)).map fun (i : ℕ) => (i : ℤ) - B

theorem mem_vals {B : ℕ} {v : ℤ} (h : |v| ≤ B) : v ∈ vals B := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  refine List.mem_map.2 ⟨(v + B).toNat, List.mem_range.2 ?_, ?_⟩
  · omega
  · show (((v + B).toNat : ℕ) : ℤ) - B = v
    rw [Int.toNat_of_nonneg (by omega)]; ring

/-- An orbit value fits its item: `0` on a zero orbit, `|c| ≤ B`. -/
abbrev Fits (B : ℕ) (it : ℕ × Bool) (c : ℤ) : Prop := (it.2 = true → c = 0) ∧ |c| ≤ B

/-- The largest weight the free orbits of `items` can carry. -/
def capOf (B : ℕ) (items : List (ℕ × Bool)) : ℤ :=
  (items.map fun it => if it.2 then (0 : ℤ) else it.1 * B * B).sum

/-- The search: values in `[−B, B]` (`0` on the orbits flagged `true`) of total weight
`Σ size · v² = rem`, each completed assignment passing `leaf`. -/
def goD (B : ℕ) (leaf : List ℤ → Bool) : List (ℕ × Bool) → ℤ → List ℤ → Bool
  | [], rem, acc => rem != 0 || leaf acc.reverse
  | (sz, z) :: rest, rem, acc =>
    if z then goD B leaf rest rem (0 :: acc)
    else decide (rem < 0) || decide (capOf B ((sz, z) :: rest) < rem) ||
      (vals B).all fun v => goD B leaf rest (rem - sz * v * v) (v :: acc)

/-- The weight of an assignment. -/
def wsum (items : List (ℕ × Bool)) (cs : List ℤ) : ℤ :=
  (List.zipWith (fun it c => (it.1 : ℤ) * c * c) items cs).sum

theorem wsum_le_cap {B : ℕ} : ∀ (items : List (ℕ × Bool)) (cs : List ℤ),
    List.Forall₂ (Fits B) items cs →
    wsum items cs ≤ capOf B items
  | [], [], _ => by simp [wsum, capOf]
  | it :: items, c :: cs, List.Forall₂.cons ⟨hz, hb⟩ h => by
    have ih := wsum_le_cap items cs h
    simp only [wsum, capOf, List.zipWith_cons_cons, List.sum_cons, List.map_cons] at ih ⊢
    have hc : c * c ≤ (B : ℤ) * B := by
      have := abs_le.1 hb; nlinarith
    have h0 : (0 : ℤ) ≤ it.1 := by positivity
    cases hit : it.2
    · simp only [Bool.false_eq_true, ite_false]
      nlinarith
    · simp only [ite_true]
      rw [hz hit]; simp only [mul_zero, zero_add]; exact ih

theorem wsum_nonneg : ∀ (items : List (ℕ × Bool)) (cs : List ℤ), 0 ≤ wsum items cs
  | [], _ => by simp [wsum]
  | _ :: _, [] => by simp [wsum]
  | it :: items, c :: cs => by
    have := wsum_nonneg items cs
    simp only [wsum, List.zipWith_cons_cons, List.sum_cons] at this ⊢
    have : (0 : ℤ) ≤ it.1 * c * c := by
      rw [mul_assoc]; exact mul_nonneg (by positivity) (mul_self_nonneg c)
    linarith

theorem goD_sound {B : ℕ} {leaf : List ℤ → Bool} : ∀ (items : List (ℕ × Bool)) (rem : ℤ)
    (acc cs : List ℤ), goD B leaf items rem acc = true →
    List.Forall₂ (Fits B) items cs →
    wsum items cs = rem → leaf (acc.reverse ++ cs) = true
  | [], rem, acc, [], h, _, hw => by
    simp only [goD, Bool.or_eq_true, bne_iff_ne] at h
    simp only [wsum, List.zipWith_nil_left, List.sum_nil] at hw
    rcases h with h | h
    · exact absurd hw.symm h
    · simpa using h
  | (sz, z) :: rest, rem, acc, c :: cs, h, List.Forall₂.cons ⟨hz, hb⟩ hf, hw => by
    have hw' : wsum rest cs = rem - sz * c * c := by
      simp only [wsum, List.zipWith_cons_cons, List.sum_cons] at hw ⊢; linarith
    cases z
    · simp only [goD, Bool.false_eq_true, ite_false, Bool.or_eq_true, decide_eq_true_eq,
        List.all_eq_true] at h
      rcases h with (h | h) | h
      · have := wsum_nonneg ((sz, false) :: rest) (c :: cs); linarith
      · have := wsum_le_cap ((sz, false) :: rest) (c :: cs) (List.Forall₂.cons ⟨hz, hb⟩ hf)
        linarith
      · have := goD_sound rest _ (c :: acc) cs (h c (mem_vals hb)) hf hw'
        simpa using this
    · have hc : c = 0 := hz rfl
      subst hc
      simp only [goD, ite_true] at h
      have := goD_sound rest _ (0 :: acc) cs h hf (by rw [hw']; ring)
      simpa using this

end Search

/-! ### The leaf check -/

section Leaf

/-- `B + Δ` on `ZMod m` from the orbit values (labels `lab`, signs `neg`). -/
def dbOf (B : ℕ) (lab : List ℕ) (neg : List Bool) (vs : List ℤ) : List ℕ :=
  List.zipWith (fun l ng => ((B : ℤ) + sgn ng * vs.getD l 0).toNat) lab neg

/-- `Σ_x db x · db (x + g)`. -/
def corrN (db : List ℕ) (g : ℕ) : ℕ := (List.zipWith (· * ·) db (db.rotate g)).sum

/-- The autocorrelation equations at the shifts `gs`, shifted by `B` into `ℕ`. -/
def corrOK (m B n s : ℕ) (db : List ℕ) (g : ℕ) : Bool :=
  corrN db g + n * ((if g % m = s % m then 1 else 0) + (if (g + s) % m = 0 then 1 else 0)) ==
    m * B * B + 2 * n * (if g % m = 0 then 1 else 0)

/-- The leaf: some shift in `gs` fails. -/
def leafD (m B n s : ℕ) (gs lab : List ℕ) (neg : List Bool) (vs : List ℤ) : Bool :=
  !gs.all (corrOK m B n s (dbOf B lab neg vs))

/-- A hash of an assignment, to split the leaves between kernel checks. -/
def codeV (vs : List ℤ) : ℕ := vs.foldl (fun h x => h * 31 + (x + 64).toNat) 0

/-- The orbit items: sizes and zero flags. -/
def itemsOf (m : ℕ) (reps lab : List ℕ) (zw : List (ℕ × ℕ × ℕ)) : List (ℕ × Bool) :=
  (List.range reps.length).map fun l =>
    (OrbitSearch.countTo (fun x => lab.getD x 0 == l) m, zw.any fun e => e.1 == l)

/-- Part `i` of `k` of the search. -/
def searchD (m B n s : ℕ) (reps lab : List ℕ) (neg : List Bool) (zw : List (ℕ × ℕ × ℕ))
    (gs : List ℕ) (k i : ℕ) : Bool :=
  goD B (fun vs => codeV vs % k != i || leafD m B n s gs lab neg vs) (itemsOf m reps lab zw)
    (2 * n) []

theorem sum_zipWith_mul : ∀ (l l' : List ℕ), l.length = l'.length →
    (List.zipWith (· * ·) l l').sum = ∑ i ∈ range l.length, l.getD i 0 * l'.getD i 0
  | [], _, _ => by simp
  | a :: l, [], h => by simp at h
  | a :: l, b :: l', h => by
    rw [List.zipWith_cons_cons, List.sum_cons, sum_zipWith_mul l l' (by simpa using h),
      List.length_cons, Finset.sum_range_succ']
    simp [add_comm]

theorem corrN_eq (db : List ℕ) (g : ℕ) :
    corrN db g = ∑ i ∈ range db.length, db.getD i 0 * db.getD ((i + g) % db.length) 0 := by
  rw [corrN, sum_zipWith_mul _ _ (List.length_rotate _ _).symm]
  refine sum_congr rfl fun i hi => ?_
  congr 1
  have hi' := mem_range.1 hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_rotate hi', ← List.getD_eq_getElem?_getD]

variable {m : ℕ} [NeZero m]

omit [NeZero m] in
theorem dbOf_getD {D : ZMod m → ℤ} {B : ℕ} {reps lab : List ℕ} {neg : List Bool}
    (hl : lab.length = m) (hn : neg.length = m) (hb : ∀ x, |D x| ≤ B)
    (hlr : ∀ x < m, lab.getD x 0 < reps.length)
    (hD : ∀ x < m, D (x : ZMod m) = sgn (neg.getD x false) * D (reps.getD (lab.getD x 0) 0 : ℕ))
    {x : ℕ} (hx : x < m) :
    (((dbOf B lab neg ((List.range reps.length).map fun l => D (reps.getD l 0 : ℕ))).getD x 0 :
      ℕ) : ℤ) = B + D x := by
  have hx1 : x < lab.length := hl ▸ hx
  have hx2 : x < neg.length := hn ▸ hx
  have hv : ((List.range reps.length).map fun l => D (reps.getD l 0 : ℕ)).getD
      (lab.getD x 0) 0 = D (reps.getD (lab.getD x 0) 0 : ℕ) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (hlr x hx)]; rfl
  have e1 : lab.getD x 0 = lab[x] := List.getD_eq_getElem _ _ hx1
  have e2 : neg.getD x false = neg[x] := List.getD_eq_getElem _ _ hx2
  have hval := hD x hx
  rw [dbOf, List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_getElem hx1,
    List.getElem?_eq_getElem hx2]
  simp only [Option.getD_some]
  rw [← e1, ← e2, hv, ← hval, Int.toNat_of_nonneg (by have := abs_le.1 (hb x); linarith)]

theorem sum_map_range (f : ℕ → ℤ) : ∀ J, ((List.range J).map f).sum = ∑ l ∈ range J, f l
  | 0 => by simp
  | J + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_map_range f J,
      Finset.sum_range_succ]
    simp

theorem wsum_map (J : ℕ) (f : ℕ → ℕ × Bool) (g : ℕ → ℤ) :
    wsum ((List.range J).map f) ((List.range J).map g) =
      ∑ l ∈ range J, ((f l).1 : ℤ) * g l * g l := by
  rw [wsum, List.zipWith_map, List.zipWith_self, sum_map_range]

/-- **The search is sound.** No `Δ` with bounds, autocorrelation `tgt`, sum `0` and the generator
relations when the search on its orbits holds. -/
theorem false_of_searchD {D : ZMod m → ℤ} {n B s : ℕ} (hs0 : (s : ZMod m) ≠ 0)
    (hA : ∀ g, ∑ x, D x * D (x + g) = tgt n (s : ZMod m) g) (hsum : ∑ x, D x = 0)
    (hb : ∀ x, |D x| ≤ B) {gens : List Gen}
    (hg : ∀ i < gens.length, Holds D (genA gens i) (genB gens i) (genN gens i))
    {reps lab : List ℕ} {neg : List Bool} {dep par gi : List ℕ} {zw : List (ℕ × ℕ × ℕ)}
    {gs : List ℕ} {k : ℕ} (horb : OrbOK m gens reps lab neg dep par gi zw) (hk : 0 < k)
    (hs : ∀ i < k, searchD m B n s reps lab neg zw gs k i = true) : False := by
  have hD := orb_eq hg horb
  have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  obtain ⟨hl, hnl, hx, -⟩ := id horb
  have hlr : ∀ x < m, lab.getD x 0 < reps.length := fun x h => (hx x (List.mem_range.2 h)).1
  set vs := (List.range reps.length).map fun l => D (reps.getD l 0 : ℕ) with hvs
  have hfit : List.Forall₂ (Fits B) (itemsOf m reps lab zw) vs := by
    rw [itemsOf, hvs, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.2 fun l _ => ⟨fun hz' => ?_, hb _⟩
    obtain ⟨e, he, hel⟩ := List.any_eq_true.1 hz'
    rw [← beq_iff_eq.1 hel]
    exact orb_zero hg horb he
  have hw : wsum (itemsOf m reps lab zw) vs = 2 * n := by
    rw [itemsOf, hvs, wsum_map]
    simp only [OrbitSearch.countTo_eq]
    have h0 := hA 0
    simp only [add_zero, tgt_zero hs0] at h0
    rw [← h0, RuleT.sum_zmod_range (fun x => D x * D x)]
    have e1 : ∀ x ∈ range m, D (x : ZMod m) * D (x : ZMod m) =
        D (reps.getD (lab.getD x 0) 0 : ℕ) * D (reps.getD (lab.getD x 0) 0 : ℕ) := by
      intro x hx'
      rw [hD x (mem_range.1 hx')]
      calc _ = (sgn (neg.getD x false) * sgn (neg.getD x false)) *
            (D (reps.getD (lab.getD x 0) 0 : ℕ) * D (reps.getD (lab.getD x 0) 0 : ℕ)) := by ring
        _ = _ := by rw [sgn_mul_self, one_mul]
    rw [sum_congr rfl e1, ← sum_fiberwise_of_maps_to (s := range m) (t := range reps.length)
      (g := fun x => lab.getD x 0) (fun x hx' => mem_range.2 (hlr x (mem_range.1 hx')))]
    refine sum_congr rfl fun l _ => ?_
    rw [sum_congr rfl fun x hx' => by rw [(mem_filter.1 hx').2], sum_const, nsmul_eq_mul]
    simp only [beq_iff_eq]
    ring
  have hleaf := goD_sound _ _ [] vs (hs (codeV vs % k) (Nat.mod_lt _ hk)) hfit hw
  simp only [List.reverse_nil, List.nil_append, bne_self_eq_false,
    Bool.false_or, leafD, Bool.not_eq_true', List.all_eq_false] at hleaf
  obtain ⟨g, -, hg'⟩ := hleaf
  apply hg'
  set db := dbOf B lab neg vs
  have hdbl : db.length = m := by simp [db, dbOf, hl, hnl]
  have hc : (corrN db g : ℤ) = m * B * B + tgt n (s : ZMod m) (g : ZMod m) := by
    rw [corrN_eq, hdbl]
    push_cast
    rw [sum_congr rfl fun i hi => by
      rw [dbOf_getD hl hnl hb hlr hD (mem_range.1 hi),
        dbOf_getD hl hnl hb hlr hD (Nat.mod_lt _ hm0)]]
    have e3 : ∀ i ∈ range m, ((B : ℤ) + D (i : ZMod m)) * (B + D (((i + g) % m : ℕ) : ZMod m)) =
        ((B : ℤ) + D (i : ZMod m)) * (B + D ((i : ZMod m) + g)) := by
      intro i _; rw [ZMod.natCast_mod]; push_cast; rfl
    rw [sum_congr rfl e3,
      ← RuleT.sum_zmod_range (fun x : ZMod m => ((B : ℤ) + D x) * (B + D (x + g)))]
    have e : ∀ x : ZMod m, ((B : ℤ) + D x) * (B + D (x + g)) =
        B * B + B * D (x + g) + B * D x + D x * D (x + g) := fun x => by ring
    simp only [e, sum_add_distrib, ← mul_sum, sum_add_right (fun x => D x) (g : ZMod m), hsum,
      hA, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    ring
  rw [corrOK, beq_iff_eq]
  have hz : ((g : ZMod m) = 0) ↔ g % m = 0 := by
    rw [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  have hzs : ((g : ZMod m) = s) ↔ g % m = s % m := ZMod.natCast_eq_natCast_iff' g s m
  have hzn : ((g : ZMod m) = -s) ↔ (g + s) % m = 0 := by
    rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, ZMod.natCast_eq_zero_iff,
      Nat.dvd_iff_mod_eq_zero]
  have := hc
  rw [tgt] at this
  simp only [← hz, ← hzs, ← hzn]
  zify
  rw [this]
  split_ifs <;> push_cast <;> ring
end Leaf

/-! ### Normalising the generators -/

section Normal

variable {m : ℕ} [NeZero m]

omit [NeZero m] in
theorem holds_translate {D : ZMod m → ℤ} {A b b' : ℕ} {ng : Bool} (h : Holds D A b ng)
    (e : ZMod m) (hb : (b' : ZMod m) + e = A * e + b) :
    Holds (fun x => D (x + e)) A b' ng := fun x => by
  have := h (x + e)
  change D ((A : ZMod m) * x + b' + e) = sgn ng * D (x + e)
  rw [show (A : ZMod m) * x + b' + e = A * (x + e) + b by linear_combination hb, this]

omit [NeZero m] in
theorem holds_flip {D : ZMod m → ℤ} {s A b b' : ℕ} {ng : Bool} (hs : Holds D 1 s true)
    (h : Holds D A b ng) (hb : (b' : ZMod m) = b + s) : Holds D A b' (!ng) := fun x => by
  have h1 := hs (A * x + b)
  rw [Nat.cast_one, one_mul] at h1
  change D ((A : ZMod m) * x + b') = _
  rw [hb, ← add_assoc, h1, h x]
  cases ng <;> simp [sgn]

/-- The admissible shifts of a generator of order `L` (`Δ (x + N b) = ± Δ x`, `N = Σ A^i`). -/
def AdmN (m s A L b : ℕ) (ng : Bool) : Prop :=
  if ng && L % 2 == 1 then geom A L * b % m = s % m else geom A L * b % m = 0

instance (m s A L b : ℕ) (ng : Bool) : Decidable (AdmN m s A L b ng) := by
  unfold AdmN; infer_instance

theorem sgn_pow (ng : Bool) (L : ℕ) :
    sgn ng ^ L = if (ng && L % 2 == 1) then -1 else 1 := by
  cases ng
  · simp [sgn]
  · simp only [sgn, ite_true, Bool.true_and]
    rcases Nat.even_or_odd L with h | h
    · rw [h.neg_one_pow]; simp [Nat.even_iff.1 h]
    · rw [h.neg_one_pow]; simp [Nat.odd_iff.1 h]

theorem admN_of_holds {D : ZMod m → ℤ} {n s A L b : ℕ} {ng : Bool} (hn : 0 < n)
    (hs0 : (s : ZMod m) ≠ 0) (hA : ∀ g, ∑ x, D x * D (x + g) = tgt n (s : ZMod m) g)
    (h : Holds D A b ng) (hL : (A : ZMod m) ^ L = 1) : AdmN m s A L b ng := by
  have hp := holds_pow h L
  rw [hL, sgn_pow] at hp
  have hz : ∀ t : ℕ, t % m = 0 ↔ (t : ZMod m) = 0 := fun t => by
    rw [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  unfold AdmN
  split_ifs with hc
  · simp only [hc, ↓reduceIte, one_mul] at hp
    have := (eq_s_of_shift_neg hn hs0 hA fun x => by rw [hp x]; ring).1
    rw [← ZMod.natCast_eq_natCast_iff']
    push_cast
    exact this
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, one_mul] at hp
    rw [hz]
    push_cast
    exact eq_zero_of_shift hn hs0 hA hp

theorem comm_of_holds {D : ZMod m → ℤ} {n s A₁ b₁ A₂ b₂ u : ℕ} {n₁ n₂ : Bool} (hn : 0 < n)
    (hs0 : (s : ZMod m) ≠ 0) (hA : ∀ g, ∑ x, D x * D (x + g) = tgt n (s : ZMod m) g)
    (h₁ : Holds D A₁ b₁ n₁) (h₂ : Holds D A₂ b₂ n₂) (hu : (A₁ : ZMod m) * A₂ * u = 1) :
    (A₁ * b₂ + b₁) % m = (A₂ * b₁ + b₂) % m := by
  rw [← ZMod.natCast_eq_natCast_iff']
  push_cast
  have hd := eq_zero_of_shift (d := (A₁ : ZMod m) * (b₂ : ZMod m) + (b₁ : ZMod m) -
      ((A₂ : ZMod m) * (b₁ : ZMod m) + (b₂ : ZMod m))) hn hs0 hA
    fun z => by
      set y := (u : ZMod m) * (z - (A₂ * b₁ + b₂))
      have hy : (A₁ : ZMod m) * A₂ * y = z - (A₂ * b₁ + b₂) := by
        rw [← mul_assoc, hu, one_mul]
      have e1 := h₁ (A₂ * y + b₂)
      have e2 := h₂ (A₁ * y + b₁)
      rw [h₂] at e1
      rw [h₁] at e2
      have l1 : (A₁ : ZMod m) * (A₂ * y + b₂) + b₁ =
          z + (A₁ * b₂ + b₁ - (A₂ * b₁ + b₂)) := by linear_combination hy
      have l2 : (A₂ : ZMod m) * (A₁ * y + b₁) + b₂ = z := by linear_combination hy
      rw [l1] at e1
      rw [l2] at e2
      rw [e1, e2]; ring
  exact sub_eq_zero.1 hd

end Normal

/-! ### Classes, the cover and the row -/

/-- One class of generator shifts with its orbit certificate and its split search. -/
structure Cert where
  b₁ : ℕ
  n₁ : Bool
  b₂ : ℕ
  n₂ : Bool
  reps : List ℕ
  lab : List ℕ
  neg : List Bool
  dep : List ℕ
  par : List ℕ
  gi : List ℕ
  zw : List (ℕ × ℕ × ℕ)
  gs : List ℕ
  k : ℕ

/-- The generators of a class: `T₁`, `T₂` with the class shifts, and `x ↦ x + s` (sign `−`)
when `fl` (`p = 2`). -/
def gensOf (T₁ T₂ s : ℕ) (fl : Bool) (ct : Cert) : List Gen :=
  [(T₁, ct.b₁, ct.n₁), (T₂, ct.b₂, ct.n₂)] ++ if fl then [(1, s, true)] else []

/-- A class is closed: its orbits are certified and every part of its search holds. -/
def CertOK (m B n s T₁ T₂ : ℕ) (fl : Bool) (ct : Cert) : Prop :=
  OrbOK m (gensOf T₁ T₂ s fl ct) ct.reps ct.lab ct.neg ct.dep ct.par ct.gi ct.zw ∧ 0 < ct.k ∧
    ∀ i < ct.k, searchD m B n s ct.reps ct.lab ct.neg ct.zw ct.gs ct.k i = true

/-- Shift `(b, ng)` matches `(b', ng')`, or its flip `(b + s, !ng)` does when `fl`. -/
def MatchN (m s : ℕ) (fl : Bool) (b : ℕ) (ng : Bool) (b' : ℕ) (ng' : Bool) : Prop :=
  (b = b' ∧ ng = ng') ∨ (fl = true ∧ b' = (b + s) % m ∧ ng' = !ng)

instance (m s : ℕ) (fl : Bool) (b : ℕ) (ng : Bool) (b' : ℕ) (ng' : Bool) :
    Decidable (MatchN m s fl b ng b' ng') := by unfold MatchN; infer_instance

/-- The cover: every admissible shift of `T₁` is moved by a translation onto a shift in `R₁`
(up to flip); then every admissible shift of `T₂` commuting with it is moved by a translation
fixing it onto a class. -/
def CoverOK (m s T₁ L₁ T₂ L₂ : ℕ) (fl : Bool) (R₁ : List (ℕ × Bool)) (certs : List Cert) :
    Prop :=
  (∀ b ∈ List.range m, ∀ ng ∈ [false, true], AdmN m s T₁ L₁ b ng →
    ∃ x ∈ List.range m, ∃ r ∈ R₁, MatchN m s fl ((b + T₁ * x + (m - 1) * x) % m) ng r.1 r.2) ∧
  ∀ r ∈ R₁, ∀ b ∈ List.range m, ∀ ng ∈ [false, true], AdmN m s T₂ L₂ b ng →
    (T₁ * b + r.1) % m = (T₂ * r.1 + b) % m →
    ∃ x ∈ List.range m, (T₁ * x + (m - 1) * x) % m = 0 ∧ ∃ ct ∈ certs, ct.b₁ = r.1 ∧
      ct.n₁ = r.2 ∧ MatchN m s fl ((b + T₂ * x + (m - 1) * x) % m) ng ct.b₂ ct.n₂

instance (m s T₁ L₁ T₂ L₂ : ℕ) (fl : Bool) (R₁ : List (ℕ × Bool)) (certs : List Cert) :
    Decidable (CoverOK m s T₁ L₁ T₂ L₂ fl R₁ certs) := by unfold CoverOK; infer_instance

section Classes

variable {m : ℕ} [NeZero m]

theorem translate_cast {T b x : ℕ} :
    (((b + T * x + (m - 1) * x) % m : ℕ) : ZMod m) + x = T * x + b := by
  have hm : ((m - 1 : ℕ) : ZMod m) = -1 := by
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 (NeZero.ne m)), ZMod.natCast_self]; ring
  rw [ZMod.natCast_mod]; push_cast; rw [hm]; ring

omit [NeZero m] in
theorem holds_match {D : ZMod m → ℤ} {s : ℕ} {fl : Bool} (hfl : fl = true → Holds D 1 s true)
    {A b b' : ℕ} {ng ng' : Bool} (h : Holds D A b ng) (hm : MatchN m s fl b ng b' ng') :
    Holds D A b' ng' := by
  rcases hm with ⟨rfl, rfl⟩ | ⟨hf, rfl, rfl⟩
  · exact h
  · exact holds_flip (hfl hf) h (by rw [ZMod.natCast_mod]; push_cast; ring)

omit [NeZero m] in
theorem holds_translate_one {D : ZMod m → ℤ} {s : ℕ} (h : Holds D 1 s true) (e : ZMod m) :
    Holds (fun x => D (x + e)) 1 s true :=
  holds_translate h e (by push_cast; ring)

/-- **The classes cover every channel.** A `Δ` with the generator relations for `T₁`, `T₂` (some
shifts) is, after a translation, a `Δ` with the generators of some class. -/
theorem exists_class {D : ZMod m → ℤ} {n s T₁ L₁ T₂ L₂ u : ℕ} {fl : Bool}
    {R₁ : List (ℕ × Bool)} {certs : List Cert} (hn : 0 < n) (hs0 : (s : ZMod m) ≠ 0)
    (hA : ∀ g, ∑ x, D x * D (x + g) = tgt n (s : ZMod m) g)
    (hfl : fl = true → Holds D 1 s true) {b₁ b₂ : ℕ} {n₁ n₂ : Bool}
    (h₁ : Holds D T₁ b₁ n₁) (h₂ : Holds D T₂ b₂ n₂) (hb₁ : b₁ < m)
    (hL₁ : (T₁ : ZMod m) ^ L₁ = 1) (hL₂ : (T₂ : ZMod m) ^ L₂ = 1)
    (hu : (T₁ : ZMod m) * T₂ * u = 1) (hc : CoverOK m s T₁ L₁ T₂ L₂ fl R₁ certs) :
    ∃ e : ZMod m, ∃ ct ∈ certs, ∀ i < (gensOf T₁ T₂ s fl ct).length,
      Holds (fun x => D (x + e)) (genA (gensOf T₁ T₂ s fl ct) i) (genB (gensOf T₁ T₂ s fl ct) i)
        (genN (gensOf T₁ T₂ s fl ct) i) := by
  have hA' : ∀ e : ZMod m, ∀ g, ∑ x, D (x + e) * D (x + g + e) = tgt n (s : ZMod m) g :=
    fun e g => by
      rw [← hA g, ← sum_add_right (fun x => D x * D (x + g)) e]
      exact sum_congr rfl fun x _ => by rw [add_right_comm]
  obtain ⟨hc1, hc2⟩ := hc
  obtain ⟨x₁, -, r, hr, hm1⟩ := hc1 b₁ (List.mem_range.2 hb₁) n₁ (by cases n₁ <;> simp)
    (admN_of_holds hn hs0 hA h₁ hL₁)
  set D₁ := fun x => D (x + (x₁ : ZMod m))
  have g1 : Holds D₁ T₁ r.1 r.2 :=
    holds_match (fun hf => holds_translate_one (hfl hf) _)
      (holds_translate h₁ _ translate_cast) hm1
  have g2 : Holds D₁ T₂ ((b₂ + T₂ * x₁ + (m - 1) * x₁) % m) n₂ :=
    holds_translate h₂ _ translate_cast
  have hfl1 : fl = true → Holds D₁ 1 s true := fun hf => holds_translate_one (hfl hf) _
  have hu' : (T₁ : ZMod m) * T₂ * u = 1 := hu
  obtain ⟨x₂, -, hx₂, ct, hct, hct1, hct2, hm2⟩ := hc2 r hr _
    (List.mem_range.2 (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne m)))) n₂
    (by cases n₂ <;> simp) (admN_of_holds hn hs0 (hA' _) g2 hL₂)
    (comm_of_holds hn hs0 (hA' _) g1 g2 hu')
  refine ⟨(x₁ : ZMod m) + x₂, ct, hct, fun i hi => ?_⟩
  have e2 : ∀ f : ZMod m → ℤ, (fun x => f (x + ((x₁ : ZMod m) + x₂))) =
      fun x => (fun y => f (y + (x₁ : ZMod m))) (x + (x₂ : ZMod m)) := fun f => by
    funext x; change f _ = f _; congr 1; ring
  rw [e2]
  have hfix : (((r.1 + T₁ * x₂ + (m - 1) * x₂) % m : ℕ) : ZMod m) = r.1 := by
    have := translate_cast (m := m) (T := T₁) (b := r.1) (x := x₂)
    have h0 : ((T₁ * x₂ + (m - 1) * x₂) % m : ℕ) = 0 := hx₂
    have h3 : (((T₁ * x₂ + (m - 1) * x₂ : ℕ)) : ZMod m) = 0 := by
      rw [← ZMod.natCast_mod, h0, Nat.cast_zero]
    rw [ZMod.natCast_mod]; push_cast at h3 ⊢; linear_combination h3
  have k1 : Holds (fun x => D₁ (x + (x₂ : ZMod m))) T₁ ct.b₁ ct.n₁ := by
    rw [hct1, hct2]
    exact holds_translate g1 _ (by
      have := translate_cast (m := m) (T := T₁) (b := r.1) (x := x₂)
      rw [hfix] at this; exact this)
  have k2 : Holds (fun x => D₁ (x + (x₂ : ZMod m))) T₂ ct.b₂ ct.n₂ :=
    holds_match (fun hf => holds_translate_one (hfl1 hf) _)
      (holds_translate g2 _ translate_cast) hm2
  simp only [gensOf] at hi ⊢
  cases fl
  · simp only [Bool.false_eq_true, ite_false, List.append_nil, List.length_cons,
      List.length_nil] at hi
    interval_cases i
    · exact k1
    · exact k2
  · simp only [ite_true, List.cons_append, List.nil_append, List.length_cons,
      List.length_nil] at hi
    interval_cases i
    · exact k1
    · exact k2
    · exact holds_translate_one (hfl1 rfl) _

end Classes

/-! ### The row -/

/-- Tan's hypothesis by trial division: every prime `q ∣ n` has `t ≡ q^e (mod m / q^a)` for some
`q^a ∣ m`. -/
def KronOK (m t n : ℕ) : Prop :=
  ∀ q ∈ List.range (n + 1), n % q = 0 → IsPrimeTD q →
    ∃ a ∈ List.range (m + 1), ∃ e ∈ List.range m, q ^ a ∣ m ∧
      t % m % (m / q ^ a) = q ^ e % (m / q ^ a)

instance (m t n : ℕ) : Decidable (KronOK m t n) := by unfold KronOK; infer_instance

theorem KronOK.spec {m t n : ℕ} (h : KronOK m t n) (hn : 0 < n) {q : ℕ} (hq : q.Prime)
    (hqn : q ∣ n) : ∃ a e : ℕ, q ^ a ∣ m ∧ t % m ≡ q ^ e [MOD m / q ^ a] := by
  obtain ⟨a, -, e, -, h1, h2⟩ := h q (List.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd hn hqn)))
    (Nat.mod_eq_zero_of_dvd hqn) (isPrimeTD_of_prime hq)
  exact ⟨a, e, h1, h2⟩

/-- A row `Grp ms`, `k`, `λ` with a cyclic quotient `ZMod m` (`linMap` by the form `A`, `P` a
preimage of `1`, fibres `c`), `m = p s`, `s = p^b w`, `gcd(n, w) = 1`, two units `T₁`, `T₂` of
orders dividing `L₁`, `L₂` with `T s = s` and Tan's hypothesis, `u` inverting `T₁ T₂`, and the
cover of the classes. All by trial division, for `decide +kernel`. -/
def ChanRow (ms A P : List ℕ) (m c k : ℕ) (lam : ℤ) (p b w s T₁ L₁ T₂ L₂ u : ℕ)
    (R₁ : List (ℕ × Bool)) (certs : List Cert) : Prop :=
  MapOk ms [m] [A] ∧ SurjCert ms [m] [A] [P] ∧ ms.prod = c * m ∧ 0 < m ∧ IsPrimeTD p ∧
    m = p * s ∧ s = p ^ b * w ∧ s % m ≠ 0 ∧ 0 < (k : ℤ) - lam ∧
    Nat.Coprime ((k : ℤ) - lam).toNat w ∧ Nat.Coprime T₁ m ∧ Nat.Coprime T₂ m ∧
    T₁ ^ L₁ % m = 1 % m ∧ T₂ ^ L₂ % m = 1 % m ∧ T₁ * s % m = s % m ∧ T₂ * s % m = s % m ∧
    T₁ * T₂ * u % m = 1 % m ∧ KronOK m T₁ ((k : ℤ) - lam).toNat ∧
    KronOK m T₂ ((k : ℤ) - lam).toNat ∧ (p = 2 → 2 * s % m = 0) ∧
    CoverOK m s T₁ L₁ T₂ L₂ (p == 2) R₁ certs

instance (ms A P : List ℕ) (m c k : ℕ) (lam : ℤ) (p b w s T₁ L₁ T₂ L₂ u : ℕ)
    (R₁ : List (ℕ × Bool)) (certs : List Cert) :
    Decidable (ChanRow ms A P m c k lam p b w s T₁ L₁ T₂ L₂ u R₁ certs) := by
  unfold ChanRow; infer_instance

theorem natCast_eq_of_mod {m a b : ℕ} (h : a % m = b % m) : (a : ZMod m) = b :=
  (ZMod.natCast_eq_natCast_iff' a b m).2 h

/-- The contraction's channel difference meets `T`'s relation. -/
theorem holds_of_twist {m : ℕ} [NeZero m] {F : ZMod m → ℤ} {T s : ℕ}
    (hTs : (T : ZMod m) * s = s) (h : ChannelMultiplier.TwistProfile F (T : ZMod m) s) :
    ∃ b < m, ∃ ng : Bool, Holds (delta F (s : ZMod m)) T b ng := by
  obtain ⟨kk, ε, hε, hT⟩ := h
  have hb : (((T : ZMod m) * kk).val : ZMod m) = T * kk := ZMod.natCast_zmod_val _
  have key : ∀ y : ZMod m, delta F (s : ZMod m) (T * y + (((T : ZMod m) * kk).val : ℕ)) =
      ε * delta F s y := fun y => by
    have := hT (y + kk)
    rw [hb, delta, delta]
    rw [show (T : ZMod m) * y + T * kk + s = T * (y + kk + s) by linear_combination -hTs,
      show (T : ZMod m) * y + T * kk = T * (y + kk) by ring, this,
      show y + kk + (s : ZMod m) - kk = y + s by ring, show y + kk - kk = y by ring]
  refine ⟨((T : ZMod m) * kk).val, ZMod.val_lt _, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hε
  rcases hε with rfl | rfl
  · exact ⟨false, fun y => by rw [key]; simp [sgn]⟩
  · exact ⟨true, fun y => by rw [key]; simp [sgn]⟩

/-- **A row meeting `ChanRow` whose classes all close has no SDS** (Tan 2018 Thm 3.4 at channel
order `q = p^(b+1)`, C82, on `Δ = F(· + s) − F`). -/
theorem not_hasSDS_of_chanRow {ms A P : List ℕ} {m c k : ℕ} {lam : ℤ}
    {p b w s T₁ L₁ T₂ L₂ u : ℕ} {R₁ : List (ℕ × Bool)} {certs : List Cert}
    (h : ChanRow ms A P m c k lam p b w s T₁ L₁ T₂ L₂ u R₁ certs)
    (hcert : ∀ ct ∈ certs, CertOK m (2 * c) ((k : ℤ) - lam).toNat s T₁ T₂ (p == 2) ct)
    (inst : Fintype (Grp ms)) : ¬ @HasSDS (Grp ms) _ inst k lam := by
  rintro ⟨D, hD⟩
  obtain ⟨hmap, hsurj, hprod, hm0, hp, hm, hs, hs0, hn, hnw, hc1, hc2, hL1, hL2, hT1s, hT2s,
    hu, hk1, hk2, hp2, hcov⟩ := h
  have : Fact p.Prime := ⟨hp.prime⟩
  have : NeZero m := ⟨hm0.ne'⟩
  let φ : Grp ms →+ ZMod m := linMap ms [m] [A] hmap
  have hφ : Function.Surjective φ := linMap_surjective hmap hsurj
  have hcard : Fintype.card (Grp ms) = c * m := by rw [Grp.card_eq, hprod]
  have hcardH : Fintype.card (Grp ms) = c * Fintype.card (ZMod m) := by
    rw [ZMod.card]; exact hcard
  set n := ((k : ℤ) - lam).toNat with hndef
  have hnZ : (n : ℤ) = (k : ℤ) - lam := Int.toNat_of_nonneg hn.le
  have hnpos : 0 < n := by omega
  set F := contract φ D
  have hFb : ∀ x, |F x| ≤ c := fun x => by
    have := abs_contract_le φ D x; rwa [card_fibre_eq hφ hcardH] at this
  have hF := hD.contract_autocorr_toNat φ hφ hcard hn
  set Δ := delta F (s : ZMod m)
  have hA : ∀ g, ∑ x, Δ x * Δ (x + g) = tgt n (s : ZMod m) g := delta_autocorr hF _
  have hs0' : (s : ZMod m) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]; exact hs0
  have hq : ∀ T, KronOK m T n → ∀ hco : Nat.Coprime T m, ∀ q : ℕ, q.Prime →
      (q : ℤ) ∣ (k : ℤ) - lam →
      ∃ a e : ℕ, q ^ a ∣ m ∧ ((ZMod.unitOfCoprime T hco : (ZMod m)ˣ) : ZMod m).val ≡ q ^ e
        [MOD m / q ^ a] := fun T hK hco q hq' hqn => by
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast]
    exact hK.spec hnpos hq' (by rw [← hnZ] at hqn; exact_mod_cast hqn)
  have tw : ∀ T, KronOK m T n → (hco : Nat.Coprime T m) → T * s % m = s % m →
      ∃ b < m, ∃ ng : Bool, Holds Δ T b ng := fun T hK hco hTs => by
    have hP := hD.twistProfile (p := p) (b := b) (w := w) (c := c) hm hs φ hφ hcard hn hnw
      (ZMod.unitOfCoprime T hco) (hq T hK hco)
    rw [ZMod.coe_unitOfCoprime] at hP
    have hTs' : (T : ZMod m) * s = s := by
      have := natCast_eq_of_mod (m := m) hTs; push_cast at this; exact this
    exact holds_of_twist hTs' hP
  obtain ⟨b₁, hb₁, n₁, h₁⟩ := tw T₁ hk1 hc1 hT1s
  obtain ⟨b₂, -, n₂, h₂⟩ := tw T₂ hk2 hc2 hT2s
  have hfl : (p == 2) = true → Holds Δ 1 s true := fun h2 x => by
    have hss : (s : ZMod m) + s = 0 := by
      have := natCast_eq_of_mod (m := m) (a := 2 * s) (b := 0)
        (by rw [hp2 (beq_iff_eq.1 h2), Nat.zero_mod])
      push_cast at this; linear_combination this
    change delta F (s : ZMod m) (((1 : ℕ) : ZMod m) * x + s) = sgn true * delta F s x
    rw [Nat.cast_one, one_mul, delta_add_self hss]; simp [sgn]
  have hpow : ∀ T L, T ^ L % m = 1 % m → (T : ZMod m) ^ L = 1 := fun T L h => by
    have := natCast_eq_of_mod (m := m) h; push_cast at this; exact this
  have hu' : (T₁ : ZMod m) * T₂ * u = 1 := by
    have := natCast_eq_of_mod (m := m) hu; push_cast at this; exact this
  obtain ⟨e, ct, hct, hgen⟩ := exists_class hnpos hs0' hA hfl h₁ h₂ hb₁
    (hpow _ _ hL1) (hpow _ _ hL2) hu' hcov
  obtain ⟨horb, hk, hsearch⟩ := hcert ct hct
  refine false_of_searchD (D := fun x => Δ (x + e)) (B := 2 * c) hs0' (fun g => ?_) ?_
    (fun x => ?_) hgen horb hk hsearch
  · rw [← hA g, ← sum_add_right (fun x => Δ x * Δ (x + g)) e]
    exact sum_congr rfl fun x _ => by rw [add_right_comm]
  · rw [sum_add_right (fun x => Δ x) e]; exact delta_sum _ _
  · push_cast; exact abs_delta_le hFb _ _

end SignedDifferenceSets.ChannelPowSearch

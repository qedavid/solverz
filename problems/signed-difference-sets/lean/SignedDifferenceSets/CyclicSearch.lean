module

public import SignedDifferenceSets.CyclicSpectrum
public import SignedDifferenceSets.Symmetry

/-!
# The spectral decision on a cyclic group as a kernel search (A3, H118)

Level by level over the divisors `d > 1` of `v`, increasing, the search chooses the coset sums
`a = lev D d` on `ZMod d`. The lower levels fix `B = ∑_{e ∣ d, e < d} prim e` (`bval`, from their
primitive parts), so `P = d a − B` is the primitive part at `d` (`sum_prim_lev`). Kronecker descent
(`prim_descent`) gives `P (t e) = ε P (e + j)` for the level's `t`: along the cycles of
`π y = t (y − j)` each value of `a` fixes the next (`propagate`), one free value per cycle (`scan`).
A complete `a` must meet C3 (autocorrelation `n [g = 0] + λ v/d`), contract to the lower levels and
meet C7 (`Σ |a| ≤ k`, parity, `maxMarked`) (`leafOK`); the search (`go`) is `true` when nothing
survives the last level `d = v`. The sign of `Σ D = ±s` is tried both ways, and every twist
`(ε, j)` unless `t ≡ 1`. `not_hasSDS_of_cycSearch`: an SDS's own values pass every test, so a
`true` search rules it out.
-/

@[expose] public section

namespace SignedDifferenceSets

namespace CyclicSearch

open CyclicSpectrum

/-! ### The search -/

/-- The proper divisors of `d`, increasing. -/
def properDivsL (d : ℕ) : List ℕ := (List.range d).filter fun e => 0 < e && d % e == 0

/-- The divisors `d > 1` of `v`, increasing. -/
def divsL (v : ℕ) : List ℕ := (List.range (v + 1)).filter fun d => 1 < d && v % d == 0

/-- The lower levels `(d, P, a)`: primitive part and coset sums on `ZMod d`, as lists. -/
abbrev Lower := List (ℕ × List ℤ × List ℤ)

/-- The primitive part listed for `d`. -/
def getP (L : Lower) (d : ℕ) : List ℤ := ((L.lookup d).map Prod.fst).getD []

/-- The coset sums listed for `d`. -/
def getA (L : Lower) (d : ℕ) : List ℤ := ((L.lookup d).map Prod.snd).getD []

/-- `B(e) = ∑_{d' ∣ d, d' < d} P_{d'}(e mod d')`. -/
def bval (L : Lower) (d e : ℕ) : ℤ :=
  ((properDivsL d).map fun d' => (getP L d').getD (e % d') 0).sum

/-- `π y = t (y − j)` on `ZMod d`, on the numbers `0, …, d − 1`. -/
def piMap (d t j y : ℕ) : ℕ := t * ((y + d - j) % d) % d

/-- The assignment `A` with `z ↦ x`. -/
def setA (A : ℕ → Option ℤ) (z : ℕ) (x : ℤ) : ℕ → Option ℤ :=
  fun i => if i = z then some x else A i

/-- From `a y = ay`, the relation `d a(π y) − B(π y) = ε (d a y − B y)` fixes `a` along the cycle
of `y` until it meets an assigned point, where it must agree; `none` when it fails. -/
def propagate (d t j : ℕ) (ε : ℤ) (B : List ℤ) (C : ℕ) :
    ℕ → ℕ → ℤ → (ℕ → Option ℤ) → Option (ℕ → Option ℤ)
  | 0, _, _, A => some A
  | fuel + 1, y, ay, A =>
    if (ε * ((d : ℤ) * ay - B.getD y 0) + B.getD (piMap d t j y) 0) % (d : ℤ) = 0 then
      match A (piMap d t j y) with
      | some x => if x = (ε * ((d : ℤ) * ay - B.getD y 0) + B.getD (piMap d t j y) 0) / d then
          some A else none
      | none =>
        if ((ε * ((d : ℤ) * ay - B.getD y 0) + B.getD (piMap d t j y) 0) / d).natAbs ≤ C then
          propagate d t j ε B C fuel (piMap d t j y)
            ((ε * ((d : ℤ) * ay - B.getD y 0) + B.getD (piMap d t j y) 0) / d)
            (setA A (piMap d t j y)
              ((ε * ((d : ℤ) * ay - B.getD y 0) + B.getD (piMap d t j y) 0) / d))
        else none
    else none

/-- The value at `y` forced by a lower level `d'` whose fibre through `y` is otherwise assigned:
the fibre must sum to the lower level's coset sum. -/
def forced (L : Lower) (d y : ℕ) (A : ℕ → Option ℤ) : Option ℤ :=
  (properDivsL d).findSome? fun d' =>
    if ((List.range (d / d')).filter fun w => !(y % d' + d' * w == y)).all
        (fun w => (A (y % d' + d' * w)).isSome) then
      some ((getA L d').getD (y % d') 0 -
        (((List.range (d / d')).filter fun w => !(y % d' + d' * w == y)).map
          fun w => (A (y % d' + d' * w)).getD 0).sum)
    else none

/-- Every completion of `A` over the points `ys`: at each unassigned point a forced value or a free
one in `[−C, C]`, propagated along its cycle; `cont` must hold at every complete assignment. -/
def scan (L : Lower) (d t j : ℕ) (ε : ℤ) (B : List ℤ) (C : ℕ) (cont : List ℤ → Bool) :
    List ℕ → (ℕ → Option ℤ) → Bool
  | [], A => cont ((List.range d).map fun i => (A i).getD 0)
  | y :: ys, A =>
    match A y with
    | some _ => scan L d t j ε B C cont ys A
    | none =>
      match forced L d y A with
      | some c =>
        if c.natAbs ≤ C then
          match propagate d t j ε B C d y c (setA A y c) with
          | none => true
          | some A' => scan L d t j ε B C cont ys A'
        else true
      | none => (List.range (2 * C + 1)).all fun c =>
          match propagate d t j ε B C d y ((c : ℤ) - C) (setA A y ((c : ℤ) - C)) with
          | none => true
          | some A' => scan L d t j ε B C cont ys A'

/-- `⌊√N⌋`, counting up with fuel. -/
def sqrtAux (N : ℕ) : ℕ → ℕ → ℕ
  | 0, c => c
  | fuel + 1, c => if (c + 1) * (c + 1) ≤ N then sqrtAux N fuel (c + 1) else c

/-- `⌊√N⌋`. -/
def sqrtF (N : ℕ) : ℕ := sqrtAux N (N + 1) 0

/-- The bound on `|a|` at level `d`: `min (v/d) ⌊√(n + λ v/d)⌋` (C3 at shift `0`). -/
def boundC (v d n : ℕ) (lam : ℤ) : ℕ := min (v / d) (sqrtF ((n : ℤ) + lam * (v / d : ℕ)).toNat)

/-- C3 on `ZMod d`: `∑_e a(e) a(e + g) = n [g = 0] + μ`. -/
def autoOK (d : ℕ) (a : List ℤ) (n : ℕ) (mu : ℤ) : Bool :=
  (List.range d).all fun g =>
    ((List.range d).map fun e => a.getD e 0 * a.getD ((e + g) % d) 0).sum ==
      (if g = 0 then (n : ℤ) else 0) + mu

/-- `a` contracts to every lower level's coset sums. -/
def compatOK (L : Lower) (d : ℕ) (a : List ℤ) : Bool :=
  (properDivsL d).all fun d' => (List.range d').all fun e' =>
    ((List.range (d / d')).map fun w => a.getD (e' + d' * w) 0).sum == (getA L d').getD e' 0

/-- The tests on a complete `a` at level `d`: contraction, C7, C3 (cheapest first). -/
def leafOK (v k : ℕ) (lam : ℤ) (n : ℕ) (L : Lower) (d : ℕ) (a : List ℤ) : Bool :=
  compatOK L d a && decide ((a.map fun x => |x|).sum ≤ k) &&
    ((k : ℤ) - (a.map fun x => |x|).sum) % 2 == 0 &&
    decide ((k : ℤ) ≤ (a.map fun x => maxMarked (v / d : ℕ) x).sum) &&
    autoOK d a n (lam * (v / d : ℕ))

/-- The twists `(ε, j)` tried at a level: `(1, 0)` when `t ≡ 1`, `(±1, 0)` at the level `d₀`
where a translate of `D` is normalised, all others elsewhere. -/
def twists (d t d0 : ℕ) : List (ℤ × ℕ) :=
  if t % d = 1 then [(1, 0)] else if d = d0 then [(1, 0), (-1, 0)] else
    (List.range d).map (fun j => ((1 : ℤ), j)) ++ (List.range d).map (fun j => ((-1 : ℤ), j))

/-- `B(π y) ≡ ε B(y) (mod d)` at every point: a twist with no integral `a`. -/
def residueOK (d t j : ℕ) (ε : ℤ) (B : List ℤ) : Bool :=
  (List.range d).all fun y => (B.getD (piMap d t j y) 0 - ε * B.getD y 0) % (d : ℤ) == 0

/-- One level `(d, t)` above the lower levels `L`, with `B` computed once; `next` continues with
the next levels. -/
def goLevel (v k : ℕ) (lam : ℤ) (n d0 d t : ℕ) (L : Lower) (B : List ℤ)
    (next : Lower → Bool) : Bool :=
  (twists d t d0).all fun p =>
    !residueOK d t p.2 p.1 B ||
      scan L d t p.2 p.1 B (boundC v d n lam)
        (fun a => !leafOK v k lam n L d a ||
          next ((d, (List.range d).map (fun e => d * a.getD e 0 - B.getD e 0), a) :: L))
        (List.range d) fun _ => none

/-- The search over the levels `(d, t)` from the lower levels `L`: `true` when no choice of the
remaining levels passes every test. -/
def go (v k : ℕ) (lam : ℤ) (n d0 : ℕ) : List (ℕ × ℕ) → Lower → Bool
  | [], _ => false
  | (d, t) :: rest, L =>
    goLevel v k lam n d0 d t L ((List.range d).map (bval L d)) (go v k lam n d0 rest)

/-- The search from both signs of `Σ D = ±s`, normalised at the level `d₀`. -/
def cycSearch (v k : ℕ) (lam s : ℤ) (d0 : ℕ) (levels : List (ℕ × ℕ)) : Bool :=
  go v k lam ((k : ℤ) - lam).toNat d0 levels [(1, [s], [s])] &&
    go v k lam ((k : ℤ) - lam).toNat d0 levels [(1, [-s], [-s])]

/-- `t` is a power of each prime `q ∣ n` modulo `d / q^a` for some `q^a ∣ d` (trial division). -/
def DecompTD (n d t : ℕ) : Prop :=
  ∀ q ∈ List.range (n + 1), n % q = 0 → IsPrimeTD q →
    ∃ a ∈ List.range (d + 1), d % q ^ a = 0 ∧
      ∃ e ∈ List.range d, t % (d / q ^ a) = q ^ e % (d / q ^ a)

instance (n d t : ℕ) : Decidable (DecompTD n d t) := by unfold DecompTD; infer_instance

/-- The row `ZMod v`, `k`, `λ` with C1's `s` and the levels `(d, t)`: every divisor `d > 1` of `v`
in increasing order, each `t` prime to `d` and `≡ 1` or in the decomposition group mod `d`; at the
level `d₀`, `t − 1` is a unit. -/
def CycRow (v k : ℕ) (lam s : ℤ) (d0 : ℕ) (levels : List (ℕ × ℕ)) : Prop :=
  1 < v ∧ 0 < (k : ℤ) - lam ∧ s * s = k + lam * ((v : ℤ) - 1) ∧ levels.map Prod.fst = divsL v ∧
    (∀ p ∈ levels, Nat.gcd p.2 p.1 = 1 ∧
      (p.2 % p.1 = 1 ∨ DecompTD ((k : ℤ) - lam).toNat p.1 p.2)) ∧
    ∀ p ∈ levels, p.1 = d0 → Nat.gcd (p.2 + p.1 - 1) p.1 = 1

instance (v k : ℕ) (lam s : ℤ) (d0 : ℕ) (levels : List (ℕ × ℕ)) :
    Decidable (CycRow v k lam s d0 levels) := by
  unfold CycRow; infer_instance

/-! ### List facts -/

theorem mem_properDivsL {d e : ℕ} : e ∈ properDivsL d ↔ e ∈ d.properDivisors := by
  simp only [properDivsL, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, Nat.mem_properDivisors]
  constructor
  · rintro ⟨hlt, -, hmod⟩
    exact ⟨Nat.dvd_of_mod_eq_zero hmod, hlt⟩
  · rintro ⟨hdvd, hlt⟩
    refine ⟨hlt, Nat.pos_of_ne_zero ?_, Nat.mod_eq_zero_of_dvd hdvd⟩
    rintro rfl
    rw [zero_dvd_iff] at hdvd
    omega

theorem sum_properDivsL (d : ℕ) (f : ℕ → ℤ) :
    ((properDivsL d).map f).sum = ∑ e ∈ d.properDivisors, f e := by
  have hnd : (properDivsL d).Nodup := List.nodup_range.filter _
  rw [← List.sum_toFinset f hnd]
  congr 1
  ext e
  rw [List.mem_toFinset, mem_properDivsL]

theorem mem_divsL {v d : ℕ} : d ∈ divsL v ↔ d ∣ v ∧ 1 < d ∧ d ≤ v := by
  simp only [divsL, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq]
  constructor
  · rintro ⟨hlt, h1, hmod⟩
    exact ⟨Nat.dvd_of_mod_eq_zero hmod, h1, by omega⟩
  · rintro ⟨hdvd, h1, hle⟩
    exact ⟨by omega, h1, Nat.mod_eq_zero_of_dvd hdvd⟩

theorem pairwise_divsL (v : ℕ) : (divsL v).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

theorem sum_map_range (f : ℕ → ℤ) (d : ℕ) :
    ((List.range d).map f).sum = ∑ i ∈ Finset.range d, f i := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

theorem sum_range_zmod {d : ℕ} [NeZero d] (F : ZMod d → ℤ) :
    ((List.range d).map fun e : ℕ => F (e : ZMod d)).sum = ∑ h, F h := by
  rw [sum_map_range]
  refine Finset.sum_bij' (fun i _ => (i : ZMod d)) (fun h _ => h.val) (fun _ _ => Finset.mem_univ _)
    (fun h _ => Finset.mem_range.2 h.val_lt) (fun i hi => ZMod.val_cast_of_lt
      (Finset.mem_range.1 hi)) (fun h _ => ZMod.natCast_zmod_val h) (fun _ _ => rfl)

theorem getD_map_range (f : ℕ → ℤ) {d e : ℕ} (he : e < d) :
    ((List.range d).map f).getD e 0 = f e := by
  rw [List.getD_eq_getElem _ _ (by simpa using he), List.getElem_map, List.getElem_range]

theorem piMap_lt {d : ℕ} (hd : 0 < d) (t j y : ℕ) : piMap d t j y < d := Nat.mod_lt _ hd

theorem cast_piMap {d : ℕ} (t j y : ℕ) (hj : j ≤ d) :
    ((piMap d t j y : ℕ) : ZMod d) = (t : ZMod d) * ((y : ZMod d) - j) := by
  rw [piMap, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_sub (by omega),
    Nat.cast_add, ZMod.natCast_self, add_zero]

/-! ### `propagate` and `scan` reach the true values -/

/-- `A` agrees with `a` where it is defined. -/
def Agrees (a : ℕ → ℤ) (A : ℕ → Option ℤ) : Prop := ∀ i x, A i = some x → x = a i

theorem Agrees.setA {a : ℕ → ℤ} {A : ℕ → Option ℤ} (h : Agrees a A) (z : ℕ) :
    Agrees a (setA A z (a z)) := by
  intro i x hx
  unfold CyclicSearch.setA at hx
  split_ifs at hx with hi
  · subst hi
    exact (Option.some_injective _ hx).symm
  · exact h i x hx

theorem sum_filter_eq (l : List ℕ) (p : ℕ → Bool) (g : ℕ → ℤ) :
    ((l.filter p).map g).sum = (l.map fun w => if p w then g w else 0).sum := by
  induction l with
  | nil => simp
  | cons x l ih => by_cases h : p x <;> simp [h, ih]

theorem sqrtAux_spec (N : ℕ) : ∀ fuel c, N < c + fuel →
    N < (sqrtAux N fuel c + 1) * (sqrtAux N fuel c + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro c hc
    simp only [sqrtAux]
    nlinarith
  | succ fuel ih =>
    intro c hc
    simp only [sqrtAux]
    split_ifs with h
    · exact ih (c + 1) (by omega)
    · omega

theorem natAbs_le_sqrtF {x : ℤ} {N : ℕ} (h : x.natAbs * x.natAbs ≤ N) : x.natAbs ≤ sqrtF N := by
  have h1 := sqrtAux_spec N (N + 1) 0 (by omega)
  by_contra hc
  have h2 : (sqrtF N + 1) * (sqrtF N + 1) ≤ x.natAbs * x.natAbs :=
    Nat.mul_le_mul (by unfold sqrtF at *; omega) (by unfold sqrtF at *; omega)
  unfold sqrtF at h2
  omega

/-- A forced value is the true one when the lower levels hold the true fibre sums. -/
theorem forced_true {L : Lower} {d y : ℕ} {A : ℕ → Option ℤ} {a : ℕ → ℤ} {c : ℤ}
    (hA : Agrees a A) (hy : y < d)
    (hcomp : ∀ d' ∈ properDivsL d, ∀ e' < d',
      ((List.range (d / d')).map fun w => a (e' + d' * w)).sum = (getA L d').getD e' 0)
    (h : forced L d y A = some c) : c = a y := by
  obtain ⟨d', hd', hf⟩ := List.exists_of_findSome?_eq_some h
  split_ifs at hf with hall
  obtain ⟨hd'd, -⟩ := Nat.mem_properDivisors.1 (mem_properDivsL.1 hd')
  have hpos : 0 < d' := Nat.pos_of_ne_zero (by rintro rfl; rw [zero_dvd_iff] at hd'd; omega)
  rw [← Option.some_inj.1 hf]
  have hothers : (((List.range (d / d')).filter fun w => !(y % d' + d' * w == y)).map
      fun w => (A (y % d' + d' * w)).getD 0) =
      ((List.range (d / d')).filter fun w => !(y % d' + d' * w == y)).map
        fun w => a (y % d' + d' * w) := by
    refine List.map_congr_left fun w hw => ?_
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (List.all_eq_true.1 hall w hw)
    rw [hx, Option.getD_some, hA _ _ hx]
  rw [hothers, ← hcomp d' hd' (y % d') (Nat.mod_lt _ hpos), sum_filter_eq, sum_map_range,
    sum_map_range, ← Finset.sum_sub_distrib]
  have hmd := Nat.mod_add_div y d'
  have hw0 : y / d' < d / d' := Nat.div_lt_div_of_lt_of_dvd hd'd hy
  rw [Finset.sum_eq_single (y / d')]
  · simp [hmd]
  · intro w _ hw
    have hne : y % d' + d' * w ≠ y := fun h' => hw
      (Nat.eq_of_mul_eq_mul_left hpos (by omega))
    simp [hne]
  · exact fun h' => absurd (Finset.mem_range.2 hw0) h'

section Scan

variable {d t j : ℕ} {ε : ℤ} {B : List ℤ} {C : ℕ} {a : ℕ → ℤ}

theorem propagate_true (hd : 0 < d) (hC : ∀ y < d, (a y).natAbs ≤ C)
    (hrel : ∀ y < d, ε * ((d : ℤ) * a y - B.getD y 0) + B.getD (piMap d t j y) 0 =
      d * a (piMap d t j y)) :
    ∀ fuel y A, y < d → Agrees a A → ∃ A', propagate d t j ε B C fuel y (a y) A = some A' ∧
      Agrees a A' ∧ ∀ i, A i ≠ none → A' i ≠ none := by
  intro fuel
  induction fuel with
  | zero => exact fun y A _ hA => ⟨A, rfl, hA, fun _ h => h⟩
  | succ fuel ih =>
    intro y A hy hA
    have hz := piMap_lt hd t j y
    have hd0 : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
    have hnum := hrel y hy
    have hmod : (d * a (piMap d t j y)) % (d : ℤ) = 0 := Int.mul_emod_right _ _
    have hdiv : (d * a (piMap d t j y)) / (d : ℤ) = a (piMap d t j y) :=
      Int.mul_ediv_cancel_left _ hd0
    simp only [propagate, hnum, hmod, hdiv, ite_true]
    rcases hAz : A (piMap d t j y) with _ | x
    · simp only [hC _ hz, ite_true]
      obtain ⟨A', h1, h2, h3⟩ := ih (piMap d t j y) _ hz (hA.setA _)
      refine ⟨A', h1, h2, fun i hi => h3 i ?_⟩
      unfold CyclicSearch.setA
      split_ifs <;> simp_all
    · simp only [hA _ x hAz, ite_true]
      exact ⟨A, rfl, hA, fun _ h => h⟩

theorem scan_true {L : Lower} (hd : 0 < d) (hC : ∀ y < d, (a y).natAbs ≤ C)
    (hrel : ∀ y < d, ε * ((d : ℤ) * a y - B.getD y 0) + B.getD (piMap d t j y) 0 =
      d * a (piMap d t j y))
    (hcomp : ∀ d' ∈ properDivsL d, ∀ e' < d',
      ((List.range (d / d')).map fun w => a (e' + d' * w)).sum = (getA L d').getD e' 0)
    {cont : List ℤ → Bool} :
    ∀ ys A, (∀ y ∈ ys, y < d) → Agrees a A → (∀ i < d, i ∉ ys → A i ≠ none) →
      scan L d t j ε B C cont ys A = true → cont ((List.range d).map a) = true := by
  intro ys
  induction ys with
  | nil =>
    intro A _ hA hall hs
    simp only [scan] at hs
    convert hs using 2
    refine List.map_congr_left fun i hi => ?_
    have hi' := List.mem_range.1 hi
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (hall i hi' List.not_mem_nil)
    rw [hx, Option.getD_some, hA i x hx]
  | cons y ys ih =>
    intro A hys hA hall hs
    have hy := hys y List.mem_cons_self
    have hys' : ∀ y' ∈ ys, y' < d := fun y' h => hys y' (List.mem_cons_of_mem _ h)
    have hmono_ok : ∀ A' : ℕ → Option ℤ, (∀ i, setA A y (a y) i ≠ none → A' i ≠ none) →
        ∀ i < d, i ∉ ys → A' i ≠ none := by
      intro A' hmono i hi hiy
      by_cases hiy' : i = y
      · subst hiy'
        exact hmono i (by simp [CyclicSearch.setA])
      · refine hmono i ?_
        simp only [CyclicSearch.setA, hiy', ite_false]
        exact hall i hi (fun h => (List.mem_cons.1 h).elim hiy' hiy)
    rcases hAy : A y with _ | x
    · rcases hF : forced L d y A with _ | c
      swap
      · simp only [scan, hAy, hF] at hs
        obtain rfl := forced_true hA hy hcomp hF
        rw [ite_eq_left (hC y hy)] at hs
        obtain ⟨A', hA', hag, hmono⟩ := propagate_true hd hC hrel d y _ hy (hA.setA y)
        rw [hA'] at hs
        exact ih A' hys' hag (hmono_ok A' hmono) hs
      simp only [scan, hAy, hF] at hs
      have hc : (a y + C).toNat < 2 * C + 1 := by
        have := hC y hy
        omega
      have hcv : (((a y + C).toNat : ℕ) : ℤ) - C = a y := by
        have := hC y hy
        omega
      have h1 := List.all_eq_true.1 hs _ (List.mem_range.2 hc)
      rw [hcv] at h1
      obtain ⟨A', hA', hag, hmono⟩ := propagate_true hd hC hrel d y _ hy (hA.setA y)
      rw [hA'] at h1
      exact ih A' hys' hag (hmono_ok A' hmono) h1
    · simp only [scan, hAy] at hs
      refine ih A hys' hA (fun i hi hiy => ?_) hs
      by_cases hiy' : i = y
      · rw [hiy', hAy]
        exact Option.some_ne_none x
      · exact hall i hi (fun h => (List.mem_cons.1 h).elim hiy' hiy)

end Scan

/-! ### The true values of an SDS -/

variable {v : ℕ} [NeZero v]

/-- The coset sums of `D` on `ZMod d`, as a list. -/
def trueA (D : ZMod v → SignType) {d : ℕ} (hd : d ∣ v) : List ℤ :=
  (List.range d).map fun e : ℕ => lev D hd (e : ZMod d)

/-- The primitive part of `lev D d` at `d`, as a list. -/
def trueP (D : ZMod v → SignType) {d : ℕ} (hd : d ∣ v) : List ℤ :=
  haveI : NeZero d := ⟨fun h => NeZero.ne v (zero_dvd_iff.1 (h ▸ hd))⟩
  (List.range d).map fun e : ℕ => prim (lev D hd) d (e : ZMod d)

/-- The lower levels hold the true values for every divisor below the remaining ones. -/
structure Inv (D : ZMod v → SignType) (rem : List ℕ) (L : Lower) : Prop where
  pairwise : rem.Pairwise (· < ·)
  dvd : ∀ d ∈ rem, d ∣ v ∧ 1 < d
  complete : ∀ d', d' ∣ v → 1 < d' → d' ∉ rem → ∀ d ∈ rem, d' < d
  low : ∀ d' (hd' : d' ∣ v), 0 < d' → (∀ d ∈ rem, d' < d) →
    L.lookup d' = some (trueP D hd', trueA D hd')

section True

variable {k : ℕ} {lam : ℤ} {D : ZMod v → SignType}

theorem neZero_of_dvd {d : ℕ} (hd : d ∣ v) : NeZero d :=
  ⟨fun h => NeZero.ne v (zero_dvd_iff.1 (h ▸ hd))⟩

theorem trueA_getD (D : ZMod v → SignType) {d : ℕ} (hd : d ∣ v) {e : ℕ} (he : e < d) :
    (trueA D hd).getD e 0 = lev D hd (e : ZMod d) := getD_map_range _ he

theorem trueP_getD (D : ZMod v → SignType) {d : ℕ} [NeZero d] (hd : d ∣ v) {e : ℕ}
    (he : e < d) : (trueP D hd).getD e 0 = prim (lev D hd) d (e : ZMod d) :=
  getD_map_range _ he

theorem lev_natAbs_le (D : ZMod v → SignType) {d : ℕ} [NeZero d] (hd : d ∣ v) (x : ZMod d) :
    (lev D hd x).natAbs ≤ v / d := by
  have hcard : Fintype.card (ZMod v) = v / d * Fintype.card (ZMod d) := by
    rw [ZMod.card, ZMod.card, Nat.div_mul_cancel hd]
  have h := abs_contract_le (castMap hd) D x
  rw [card_fibre_eq (castMap_surjective hd) hcard] at h
  have h' : |lev D hd x| ≤ ((v / d : ℕ) : ℤ) := h
  rw [Int.abs_eq_natAbs] at h'
  exact_mod_cast h'

/-- The primitive part at a divisor `d'` of `d` is the one computed on `ZMod d'`. -/
theorem prim_lev_cast (D : ZMod v → SignType) {d d' : ℕ} [NeZero d] [NeZero d'] (hd : d ∣ v)
    (hd' : d' ∣ d) (x : ZMod d) :
    prim (lev D hd) d' x = prim (lev D (hd'.trans hd)) d' (castMap hd' x) := by
  classical
  let pv : ℕ → ℤ := fun e' => if h : e' ∣ d then lev D (h.trans hd) (castMap h x) else 0
  rw [prim_lev D hd hd' x pv fun e' he' => by simp only [pv, dite_eq_left he'],
    prim_lev D (hd'.trans hd) dvd_rfl (castMap hd' x) pv fun e' he' => ?_]
  simp only [pv, dite_eq_left (he'.trans hd')]
  congr 1
  rw [← AddMonoidHom.comp_apply, castMap_comp]

theorem bval_true {L : Lower} {d : ℕ} [NeZero d] (hd : d ∣ v)
    (hlow : ∀ d' (hd' : d' ∣ v), 0 < d' → d' < d →
      L.lookup d' = some (trueP D hd', trueA D hd'))
    {e : ℕ} (_he : e < d) :
    bval L d e = d * lev D hd (e : ZMod d) - prim (lev D hd) d (e : ZMod d) := by
  have hsum := sum_prim_lev D hd (e : ZMod d)
  rw [← Nat.insert_self_properDivisors (NeZero.ne d),
    Finset.sum_insert Nat.self_notMem_properDivisors] at hsum
  rw [bval, sum_properDivsL, ← hsum, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun d' hd'm => ?_
  obtain ⟨hd'd, hlt⟩ := Nat.mem_properDivisors.1 hd'm
  have hd'v := hd'd.trans hd
  have : NeZero d' := neZero_of_dvd hd'v
  have hpos : 0 < d' := Nat.pos_of_ne_zero (NeZero.ne d')
  rw [getP, hlow d' hd'v hpos hlt, Option.map_some, Option.getD_some,
    trueP_getD D hd'v (Nat.mod_lt _ hpos), prim_lev_cast D hd hd'd]
  congr 1
  rw [castMap_apply, ZMod.cast_natCast hd'd, ZMod.natCast_mod]

theorem natCast_eq_zero_of_lt {d g : ℕ} [NeZero d] (hg : g < d) :
    ((g : ℕ) : ZMod d) = 0 ↔ g = 0 := by
  constructor
  · intro h
    have := congrArg ZMod.val h
    rwa [ZMod.val_cast_of_lt hg, ZMod.val_zero] at this
  · rintro rfl
    simp

/-- The descent relation for the true values, in the search's form; at the level `d₀` the
normalised relation `hnorm` (twist `j = 0`) is used. -/
theorem rel_true (hD : IsSDS k lam D) (hn : 0 < (k : ℤ) - lam) {L : Lower} {d t : ℕ} (d0 : ℕ)
    [NeZero d] (hd : d ∣ v) (hd1 : 1 < d)
    (hlow : ∀ d' (hd' : d' ∣ v), 0 < d' → d' < d →
      L.lookup d' = some (trueP D hd', trueA D hd'))
    (ht : Nat.gcd t d = 1) (hdec : t % d = 1 ∨ DecompTD ((k : ℤ) - lam).toNat d t)
    (hnorm : d = d0 → t % d ≠ 1 → ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ∀ e, prim (lev D hd) d ((t : ZMod d) * e) = ε * prim (lev D hd) d e) :
    ∃ p ∈ twists d t d0, ∀ y < d,
      p.1 * ((d : ℤ) * lev D hd (y : ZMod d) - ((List.range d).map (bval L d)).getD y 0) +
        ((List.range d).map (bval L d)).getD (piMap d t p.2 y) 0 =
      d * lev D hd ((piMap d t p.2 y : ℕ) : ZMod d) := by
  have hB : ∀ e < d, ((List.range d).map (bval L d)).getD e 0 =
      d * lev D hd (e : ZMod d) - prim (lev D hd) d (e : ZMod d) := fun e he => by
    rw [getD_map_range _ he, bval_true hd hlow he]
  have hd0 : 0 < d := by omega
  suffices h : ∃ p ∈ twists d t d0, ∀ y < d,
      prim (lev D hd) d ((piMap d t p.2 y : ℕ) : ZMod d) = p.1 * prim (lev D hd) d (y : ZMod d) by
    obtain ⟨p, hp, hrel⟩ := h
    refine ⟨p, hp, fun y hy => ?_⟩
    rw [hB y hy, hB _ (piMap_lt hd0 t p.2 y), hrel y hy]
    ring
  by_cases ht1 : t % d = 1
  · refine ⟨(1, 0), by simp [twists, ht1], fun y hy => ?_⟩
    have htd : (t : ZMod d) = 1 := by
      rw [← ZMod.natCast_mod, ht1, Nat.cast_one]
    rw [cast_piMap t 0 y (Nat.zero_le d), htd, Nat.cast_zero, sub_zero, one_mul, one_mul]
  by_cases hdd : d = d0
  · obtain ⟨ε, hε, hrel⟩ := hnorm hdd ht1
    subst hdd
    refine ⟨(ε, 0), ?_, fun y hy => ?_⟩
    · simp only [twists, ht1, ↓reduceIte]
      rcases hε with rfl | rfl <;> simp
    · rw [cast_piMap t 0 y (Nat.zero_le d), Nat.cast_zero, sub_zero]
      exact hrel _
  · have hdec' := hdec.resolve_left ht1
    have htu : ((ZMod.unitOfCoprime t ht : (ZMod d)ˣ) : ZMod d) = t :=
      ZMod.coe_unitOfCoprime t ht
    have hnn : ((k : ℤ) - lam).toNat ≠ 0 := by omega
    have hpos : 0 < ((k : ℤ) - lam).toNat := by omega
    obtain ⟨ε, hε, j, hj⟩ := prim_descent hd1 hnn ((IsSDS.lev_autocorr hD) hn.le hd)
      (ZMod.unitOfCoprime t ht) fun q hq hqn => by
        obtain ⟨a, -, ha, e, -, he⟩ := hdec' q
          (List.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd hpos hqn)))
          (Nat.mod_eq_zero_of_dvd hqn) (isPrimeTD_of_prime hq)
        refine ⟨a, e, Nat.dvd_of_mod_eq_zero ha, ?_⟩
        rw [htu, ZMod.val_natCast, Nat.ModEq,
          Nat.mod_mod_of_dvd _ (Nat.div_dvd_of_dvd (Nat.dvd_of_mod_eq_zero ha))]
        exact he
    refine ⟨(ε, j.val), ?_, fun y hy => ?_⟩
    · simp only [twists, ht1, hdd, ite_false, List.mem_append, List.mem_map, List.mem_range]
      rcases hε with rfl | rfl
      · exact Or.inl ⟨j.val, j.val_lt, rfl⟩
      · exact Or.inr ⟨j.val, j.val_lt, rfl⟩
    · have h := hj ((y : ZMod d) - j)
      rw [sub_add_cancel, htu] at h
      rw [cast_piMap t j.val y j.val_lt.le, ZMod.natCast_zmod_val]
      exact h

/-- The true coset sums contract to the lower levels. -/
theorem compat_true {L : Lower} {d : ℕ} [NeZero d] (hd : d ∣ v)
    (hlow : ∀ d' (hd' : d' ∣ v), 0 < d' → d' < d →
      L.lookup d' = some (trueP D hd', trueA D hd')) :
    ∀ d' ∈ properDivsL d, ∀ e' < d',
      ((List.range (d / d')).map fun w => lev D hd ((e' + d' * w : ℕ) : ZMod d)).sum =
        (getA L d').getD e' 0 := by
  intro d' hd'm e' he'
  obtain ⟨hd'd, hlt⟩ := Nat.mem_properDivisors.1 (mem_properDivsL.1 hd'm)
  have hd'v := hd'd.trans hd
  have : NeZero d' := neZero_of_dvd hd'v
  have hpos : 0 < d' := Nat.pos_of_ne_zero (NeZero.ne d')
  rw [getA, hlow d' hd'v hpos hlt, Option.map_some, Option.getD_some, trueA_getD D hd'v he']
  have hper := per_lev D hd hd'd (e' : ZMod d)
  rw [per, ← sum_map_range, castMap_apply, ZMod.cast_natCast hd'd] at hper
  rw [← hper]
  refine congrArg List.sum (List.map_congr_left fun w _ => ?_)
  rw [Nat.cast_add]

/-- The true coset sums are within `boundC`. -/
theorem lev_le_boundC (hD : IsSDS k lam D) (hn : 0 < (k : ℤ) - lam) {d : ℕ} [NeZero d]
    (hd : d ∣ v) (x : ZMod d) :
    (lev D hd x).natAbs ≤ boundC v d ((k : ℤ) - lam).toNat lam := by
  refine le_min (lev_natAbs_le D hd x) (natAbs_le_sqrtF ?_)
  have h0 := (IsSDS.lev_autocorr hD) hn.le hd 0
  simp only [add_zero, ite_true] at h0
  have h1 : lev D hd x * lev D hd x ≤ ∑ h, lev D hd h * lev D hd h :=
    Finset.single_le_sum (f := fun h => lev D hd h * lev D hd h)
      (fun h _ => mul_self_nonneg _) (Finset.mem_univ x)
  rw [h0, ← Int.natAbs_mul_self'] at h1
  have hz : (0 : ℤ) ≤ ((((k : ℤ) - lam).toNat : ℕ) : ℤ) + lam * ((v / d : ℕ) : ℤ) :=
    le_trans (by positivity) h1
  exact (Int.le_toNat hz).2 (by exact_mod_cast h1)

/-- The true coset sums pass the leaf tests. -/
theorem leafOK_true (hD : IsSDS k lam D) (hn : 0 < (k : ℤ) - lam) {L : Lower} {d : ℕ}
    [NeZero d] (hd : d ∣ v)
    (hlow : ∀ d' (hd' : d' ∣ v), 0 < d' → d' < d →
      L.lookup d' = some (trueP D hd', trueA D hd')) :
    leafOK v k lam ((k : ℤ) - lam).toNat L d (trueA D hd) = true := by
  have hcard : Fintype.card (ZMod v) = v / d * Fintype.card (ZMod d) := by
    rw [ZMod.card, ZMod.card, Nat.div_mul_cancel hd]
  have hfib := card_fibre_eq (castMap_surjective (m := v) hd) hcard
  have hA : ∀ e < d, (trueA D hd).getD e 0 = lev D hd (e : ZMod d) :=
    fun e he => trueA_getD D hd he
  have hmapA : ∀ F : ℤ → ℤ, ((trueA D hd).map F).sum = ∑ h, F (lev D hd h) := by
    intro F
    rw [trueA, List.map_map]
    exact sum_range_zmod (fun h => F (lev D hd h))
  simp only [leafOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simp only [compatOK, List.all_eq_true, List.mem_range, beq_iff_eq]
    intro d' hd'm e' he'
    rw [← compat_true hd hlow d' hd'm e' he']
    obtain ⟨hd'd, -⟩ := Nat.mem_properDivisors.1 (mem_properDivsL.1 hd'm)
    refine congrArg List.sum (List.map_congr_left fun w hw => ?_)
    have hw' := List.mem_range.1 hw
    have hlt' : e' + d' * w < d := by
      have h1 : d' * w + d' ≤ d := by
        have := Nat.mul_le_mul_left d' (Nat.succ_le_of_lt hw')
        rwa [Nat.mul_succ, Nat.mul_div_cancel' hd'd] at this
      omega
    rw [hA _ hlt']
  · rw [hmapA]
    exact hD.sum_abs_contract_le (castMap hd)
  · rw [hmapA]
    exact hD.sum_abs_contract_parity (castMap hd)
  · rw [hmapA, ← hD.sum_marked (castMap hd)]
    refine Finset.sum_le_sum fun h _ => marked_le_maxMarked _ D h ?_
    have := marked_le_card (castMap hd) D h
    rw [hfib] at this
    exact_mod_cast this
  · simp only [autoOK, List.all_eq_true, List.mem_range, beq_iff_eq]
    intro g hg
    have h1 : ((List.range d).map fun e =>
        (trueA D hd).getD e 0 * (trueA D hd).getD ((e + g) % d) 0).sum =
        ∑ h, lev D hd h * lev D hd (h + (g : ZMod d)) := by
      rw [← sum_range_zmod]
      refine congrArg List.sum (List.map_congr_left fun e he => ?_)
      have he' := List.mem_range.1 he
      rw [hA e he', hA _ (Nat.mod_lt _ (NeZero.pos d)), ZMod.natCast_mod, Nat.cast_add]
    rw [h1, (IsSDS.lev_autocorr hD) hn.le hd]
    simp only [natCast_eq_zero_of_lt hg]

end True

/-! ### Soundness -/

theorem go_false {k : ℕ} {lam : ℤ} {D : ZMod v → SignType} (hD : IsSDS k lam D)
    (hn : 0 < (k : ℤ) - lam) (d0 : ℕ) :
    ∀ (levels : List (ℕ × ℕ)) (L : Lower), Inv D (levels.map Prod.fst) L →
      (∀ p ∈ levels, Nat.gcd p.2 p.1 = 1 ∧
        (p.2 % p.1 = 1 ∨ DecompTD ((k : ℤ) - lam).toNat p.1 p.2)) →
      (∀ d t, (d, t) ∈ levels → d = d0 → t % d ≠ 1 → ∀ (hd : d ∣ v) (_ : NeZero d),
        ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
          ∀ e, prim (lev D hd) d ((t : ZMod d) * e) = ε * prim (lev D hd) d e) →
      go v k lam ((k : ℤ) - lam).toNat d0 levels L = true → False := by
  intro levels
  induction levels with
  | nil => intro L _ _ _ h; simp [go] at h
  | cons p rest ih =>
    obtain ⟨d, t⟩ := p
    intro L hinv hlev hnorm hgo
    obtain ⟨hdv, hd1⟩ := hinv.dvd d List.mem_cons_self
    have : NeZero d := neZero_of_dvd hdv
    have hd0 : 0 < d := by omega
    have hpw := List.pairwise_cons.1 hinv.pairwise
    have hlow : ∀ d' (hd' : d' ∣ v), 0 < d' → d' < d →
        L.lookup d' = some (trueP D hd', trueA D hd') := fun d' hd' hpos hlt =>
      hinv.low d' hd' hpos fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hlt
        · exact hlt.trans (hpw.1 x hx)
    obtain ⟨ht, hdec⟩ := hlev (d, t) List.mem_cons_self
    obtain ⟨tw, htw, hrel⟩ := rel_true hD hn d0 hdv hd1 hlow ht hdec
      fun hdd ht1 => hnorm d t List.mem_cons_self hdd ht1 hdv inferInstance
    simp only [go, goLevel, List.all_eq_true] at hgo
    have h1 := hgo tw htw
    have hres : residueOK d t tw.2 tw.1 ((List.range d).map (bval L d)) = true := by
      simp only [residueOK, List.all_eq_true, List.mem_range, beq_iff_eq]
      intro y hy
      have e := hrel y hy
      have : ((List.range d).map (bval L d)).getD (piMap d t tw.2 y) 0 -
          tw.1 * ((List.range d).map (bval L d)).getD y 0 =
          d * (lev D hdv ((piMap d t tw.2 y : ℕ) : ZMod d) - tw.1 * lev D hdv (y : ZMod d)) := by
        linear_combination e
      rw [this]
      exact Int.mul_emod_right _ _
    rw [hres, Bool.not_true, Bool.false_or] at h1
    have hcont := scan_true (a := fun y : ℕ => lev D hdv (y : ZMod d)) hd0
      (fun y _ => lev_le_boundC hD hn hdv _) hrel (compat_true hdv hlow) (List.range d)
      (fun _ => none)
      (fun y hy => List.mem_range.1 hy) (fun _ _ h => absurd h (by simp))
      (fun i hi hni => absurd (List.mem_range.2 hi) hni) h1
    rw [show (List.range d).map (fun y : ℕ => lev D hdv (y : ZMod d)) = trueA D hdv from rfl,
      leafOK_true hD hn hdv hlow, Bool.not_true, Bool.false_or] at hcont
    have hP : ((List.range d).map fun e => (d : ℤ) * (trueA D hdv).getD e 0 -
        ((List.range d).map (bval L d)).getD e 0) = trueP D hdv := by
      refine List.map_congr_left fun e he => ?_
      have he' := List.mem_range.1 he
      rw [trueA_getD D hdv he', getD_map_range _ he', bval_true hdv hlow he']
      ring
    rw [hP] at hcont
    refine ih _ ⟨hpw.2, fun x hx => hinv.dvd x (List.mem_cons_of_mem _ hx), ?_, ?_⟩
      (fun p hp => hlev p (List.mem_cons_of_mem _ hp))
      (fun d' t' hp => hnorm d' t' (List.mem_cons_of_mem _ hp)) hcont
    · intro d' hd' h1' hnot x hx
      by_cases hdd : d' = d
      · rw [hdd]
        exact hpw.1 x hx
      · exact hinv.complete d' hd' h1' (fun h => (List.mem_cons.1 h).elim hdd hnot) x
          (List.mem_cons_of_mem _ hx)
    · intro d' hd' hpos hall
      by_cases hdd : d' = d
      · subst hdd
        simp
      · have hlt : d' < d := by
          rcases lt_or_gt_of_ne hdd with h | h
          · exact h
          · exfalso
            have hmem : d' ∈ ((d, t) :: rest).map Prod.fst := by
              by_contra hm
              exact absurd (hinv.complete d' hd' (by omega) hm d List.mem_cons_self) (by omega)
            rcases List.mem_cons.1 hmem with h' | h'
            · exact hdd h'
            · exact absurd (hall d' h') (lt_irrefl _)
        rw [List.lookup_cons, show (d' == d) = false from beq_false_of_ne hdd]
        exact hlow d' hd' hpos hlt

/-- A translate of an SDS normalised at the level `d₀`: there the descent relation holds with
`j = 0`, provided `t − 1` is a unit modulo `d₀`. -/
theorem exists_normalised {k : ℕ} {lam : ℤ} {D : ZMod v → SignType} (hD : IsSDS k lam D)
    (hn : 0 < (k : ℤ) - lam) {d t : ℕ} [NeZero d] (hd : d ∣ v) (hd1 : 1 < d)
    (ht : Nat.gcd t d = 1) (_ht1 : t % d ≠ 1) (hdec : DecompTD ((k : ℤ) - lam).toNat d t)
    (htu : Nat.gcd (t + d - 1) d = 1) :
    ∃ b : ZMod v, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ e,
      prim (lev (fun x => D (x + b)) hd) d ((t : ZMod d) * e) =
        ε * prim (lev (fun x => D (x + b)) hd) d e := by
  have htu' : ((ZMod.unitOfCoprime t ht : (ZMod d)ˣ) : ZMod d) = t :=
    ZMod.coe_unitOfCoprime t ht
  have hnn : ((k : ℤ) - lam).toNat ≠ 0 := by omega
  have hpos : 0 < ((k : ℤ) - lam).toNat := by omega
  obtain ⟨ε, hε, j, hj⟩ := prim_descent hd1 hnn ((IsSDS.lev_autocorr hD) hn.le hd)
    (ZMod.unitOfCoprime t ht) fun q hq hqn => by
      obtain ⟨a, -, ha, e, -, he⟩ := hdec q
        (List.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd hpos hqn)))
        (Nat.mod_eq_zero_of_dvd hqn) (isPrimeTD_of_prime hq)
      refine ⟨a, e, Nat.dvd_of_mod_eq_zero ha, ?_⟩
      rw [htu', ZMod.val_natCast, Nat.ModEq,
        Nat.mod_mod_of_dvd _ (Nat.div_dvd_of_dvd (Nat.dvd_of_mod_eq_zero ha))]
      exact he
  rw [htu'] at hj
  -- `u = t − 1` is a unit; `β = j t u⁻¹` has `t⁻¹ β + j = β`
  let u : (ZMod d)ˣ := ZMod.unitOfCoprime (t + d - 1) htu
  have hu : (u : ZMod d) = (t : ZMod d) - 1 := by
    rw [ZMod.coe_unitOfCoprime, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self,
      add_zero, Nat.cast_one]
  let tU : (ZMod d)ˣ := ZMod.unitOfCoprime t ht
  set β : ZMod d := j * (t : ZMod d) * ((u⁻¹ : (ZMod d)ˣ) : ZMod d) with hβ
  have hβj : (t : ZMod d) * β = (t : ZMod d) * j + β := by
    have h1 : (u : ZMod d) * ((u⁻¹ : (ZMod d)ˣ) : ZMod d) = 1 := Units.mul_inv u
    rw [hu] at h1
    rw [hβ]
    linear_combination (j * (t : ZMod d)) * h1
  obtain ⟨b, hb⟩ := castMap_surjective hd β
  refine ⟨b, ε, hε, fun e => ?_⟩
  have hlev : lev (fun x => D (x + b)) hd = fun x => lev D hd (x + β) := by
    funext x
    rw [lev_translate, hb]
  rw [hlev, prim_translate, prim_translate]
  -- `P (t e + β) = P (t (e + β − j)) = ε P (e + β)`
  have h2 : (t : ZMod d) * e + β = (t : ZMod d) * (e + β - j) := by
    linear_combination -hβj
  rw [h2, hj, sub_add_cancel]

/-- A cyclic row whose search holds has no SDS. -/
theorem not_hasSDS_of_cycSearch {v k : ℕ} {lam s : ℤ} {d0 : ℕ} {levels : List (ℕ × ℕ)}
    (h : CycRow v k lam s d0 levels) (hs : cycSearch v k lam s d0 levels = true)
    (inst : Fintype (ZMod v)) : ¬ @HasSDS (ZMod v) _ inst k lam := by
  obtain ⟨hv, hn, hss, hlev, hts, hunit⟩ := h
  have : NeZero v := ⟨by omega⟩
  obtain rfl : inst = ZMod.fintype v := Subsingleton.elim _ _
  rintro ⟨D0, hD0⟩
  have hnd : (levels.map Prod.fst).Nodup := by
    rw [hlev]
    exact (pairwise_divsL v).imp (fun h => ne_of_lt h)
  -- normalise at `d₀` when it is a level with `t ≢ 1`
  obtain ⟨D, hD, hnorm⟩ : ∃ D : ZMod v → SignType, IsSDS k lam D ∧
      ∀ d t, (d, t) ∈ levels → d = d0 → t % d ≠ 1 → ∀ (hd : d ∣ v) (_ : NeZero d),
        ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
          ∀ e, prim (lev D hd) d ((t : ZMod d) * e) = ε * prim (lev D hd) d e := by
    by_cases hx : ∃ t0, (d0, t0) ∈ levels ∧ t0 % d0 ≠ 1
    · obtain ⟨t0, ht0, ht01⟩ := hx
      have hd0v : d0 ∣ v := (mem_divsL.1 (hlev ▸ List.mem_map_of_mem (f := Prod.fst) ht0)).1
      have hd01 : 1 < d0 := (mem_divsL.1 (hlev ▸ List.mem_map_of_mem (f := Prod.fst) ht0)).2.1
      have : NeZero d0 := neZero_of_dvd hd0v
      obtain ⟨hcop, hdec⟩ := hts _ ht0
      obtain ⟨b, ε, hε, hrel⟩ := exists_normalised hD0 hn hd0v hd01 hcop ht01
        (hdec.resolve_left ht01) (hunit _ ht0 rfl)
      refine ⟨fun x => D0 (x + b), hD0.translate b, fun d t hdt hdd _ht1 hd _ => ?_⟩
      subst hdd
      have htt : t = t0 := by
        have := List.inj_on_of_nodup_map hnd hdt ht0 rfl
        exact (Prod.mk.inj this).2
      subst htt
      exact ⟨ε, hε, hrel⟩
    · exact ⟨D0, hD0, fun d t hdt hdd ht1 => absurd ⟨t, hdd ▸ hdt, hdd ▸ ht1⟩ hx⟩
  have h1 : (1 : ℕ) ∣ v := one_dvd v
  have hs0 := (IsSDS.lev_autocorr hD) hn.le h1 0
  rw [Fintype.sum_subsingleton _ (0 : ZMod 1), add_zero, ite_eq_left rfl,
    Int.toNat_of_nonneg hn.le, Nat.div_one] at hs0
  have hsum : lev D h1 0 * lev D h1 0 = s * s := by
    rw [hs0, hss]
    ring
  have hinv : ∀ s' : ℤ, lev D h1 0 = s' →
      Inv D (levels.map Prod.fst) [(1, [s'], [s'])] := by
    intro s' hs'
    rw [hlev]
    refine ⟨pairwise_divsL v, fun d hd => ?_, fun d' hd' h1' hnot => ?_,
      fun d' hd' hpos hall => ?_⟩
    · obtain ⟨h1, h2, -⟩ := mem_divsL.1 hd
      exact ⟨h1, h2⟩
    · exact absurd (mem_divsL.2 ⟨hd', h1', Nat.le_of_dvd (by omega) hd'⟩) hnot
    · have hd'1 : d' = 1 := by
        by_contra hne
        have hmem := mem_divsL.2 ⟨hd', by omega, Nat.le_of_dvd (by omega) hd'⟩
        exact lt_irrefl _ (hall d' hmem)
      subst hd'1
      have hP : trueP D hd' = [s'] := by
        simp only [trueP, List.range_one, List.map_cons, List.map_nil, Nat.cast_zero]
        rw [prim, primV_eq]
        simp [per_self, ← hs']
      have hA : trueA D hd' = [s'] := by
        simp [trueA, ← hs']
      rw [hP, hA]
      simp
  simp only [cycSearch, Bool.and_eq_true] at hs
  rcases mul_self_eq_mul_self_iff.1 hsum with h | h
  · exact go_false hD hn d0 levels _ (hinv s h) hts hnorm hs.1
  · exact go_false hD hn d0 levels _ (hinv (-s) h) hts hnorm hs.2

/-! ### Splitting the search over several declarations -/

/-- `go` cut after `i` levels: every configuration reached there must be listed in `T`. -/
def goCut (v k : ℕ) (lam : ℤ) (n d0 : ℕ) (T : List Lower) : ℕ → List (ℕ × ℕ) → Lower → Bool
  | 0, _, L => decide (L ∈ T)
  | _ + 1, [], _ => false
  | i + 1, (d, t) :: rest, L =>
    goLevel v k lam n d0 d t L ((List.range d).map (bval L d)) (goCut v k lam n d0 T i rest)

theorem scan_mono {L : Lower} {d t j : ℕ} {ε : ℤ} {B : List ℤ} {C : ℕ}
    {c1 c2 : List ℤ → Bool} (h : ∀ a, c1 a = true → c2 a = true) :
    ∀ ys A, scan L d t j ε B C c1 ys A = true → scan L d t j ε B C c2 ys A = true := by
  intro ys
  induction ys with
  | nil =>
    intro A hs
    simp only [scan] at hs ⊢
    exact h _ hs
  | cons y ys ih =>
    intro A hs
    rcases hAy : A y with _ | x
    · rcases hF : forced L d y A with _ | c
      · simp only [scan, hAy, hF, List.all_eq_true] at hs ⊢
        intro c' hc'
        have h1 := hs c' hc'
        rcases hP : propagate d t j ε B C d y ((c' : ℤ) - C) (setA A y ((c' : ℤ) - C)) with
          _ | A'
        · rfl
        · simp only [hP] at h1 ⊢
          exact ih A' h1
      · simp only [scan, hAy, hF] at hs ⊢
        split_ifs at hs ⊢ with hc
        · rcases hP : propagate d t j ε B C d y c (setA A y c) with _ | A'
          · rfl
          · simp only [hP] at hs ⊢
            exact ih A' hs
        · rfl
    · simp only [scan, hAy] at hs ⊢
      exact ih A hs

theorem goLevel_mono {v k : ℕ} {lam : ℤ} {n d0 d t : ℕ} {L : Lower} {B : List ℤ}
    {n1 n2 : Lower → Bool} (h : ∀ L', n1 L' = true → n2 L' = true)
    (h1 : goLevel v k lam n d0 d t L B n1 = true) : goLevel v k lam n d0 d t L B n2 = true := by
  simp only [goLevel, List.all_eq_true, Bool.or_eq_true] at h1 ⊢
  intro p hp
  rcases h1 p hp with hr | hs
  · exact Or.inl hr
  · refine Or.inr (scan_mono (fun a ha => ?_) _ _ hs)
    simp only [Bool.or_eq_true] at ha ⊢
    exact ha.imp_right (h _)

theorem go_of_goCut {v k : ℕ} {lam : ℤ} {n d0 : ℕ} {T : List Lower} :
    ∀ i levels L, goCut v k lam n d0 T i levels L = true →
      (∀ L' ∈ T, go v k lam n d0 (levels.drop i) L' = true) →
        go v k lam n d0 levels L = true := by
  intro i
  induction i with
  | zero =>
    intro levels L h hT'
    simp only [goCut, decide_eq_true_eq] at h
    simpa using hT' L h
  | succ i ih =>
    intro levels L h hT'
    rcases levels with _ | ⟨⟨d, t⟩, rest⟩
    · simp [goCut] at h
    · simp only [goCut] at h
      simp only [go]
      exact goLevel_mono (fun L' hL' => ih rest L' hL' (by simpa using hT')) h

/-- The search from its cut at depth `i` and the table `Ts` of configurations there, each chunk
checked in its own declaration. -/
theorem cycSearch_of_cut {v k : ℕ} {lam s : ℤ} {d0 : ℕ} {levels : List (ℕ × ℕ)} (i : ℕ)
    (Ts : List (List Lower))
    (h1 : goCut v k lam ((k : ℤ) - lam).toNat d0 Ts.flatten i levels [(1, [s], [s])] = true)
    (h2 : goCut v k lam ((k : ℤ) - lam).toNat d0 Ts.flatten i levels [(1, [-s], [-s])] = true)
    (hT : Ts.Forall fun T =>
      ∀ L ∈ T, go v k lam ((k : ℤ) - lam).toNat d0 (levels.drop i) L = true) :
    cycSearch v k lam s d0 levels = true := by
  have hT' : ∀ L ∈ Ts.flatten,
      go v k lam ((k : ℤ) - lam).toNat d0 (levels.drop i) L = true := by
    intro L hL
    obtain ⟨T, hT1, hT2⟩ := List.mem_flatten.1 hL
    exact (List.forall_iff_forall_mem.1 hT) T hT1 L hT2
  simp only [cycSearch, Bool.and_eq_true]
  exact ⟨go_of_goCut i levels _ h1 hT', go_of_goCut i levels _ h2 hT'⟩

/-- One configuration whose continuation is itself cut after `i` more levels (nested slices). -/
theorem forall_go_of_cut {v k : ℕ} {lam : ℤ} {n d0 : ℕ} {levels : List (ℕ × ℕ)} {L : Lower}
    (i : ℕ) (Ts : List (List Lower)) (h : goCut v k lam n d0 Ts.flatten i levels L = true)
    (hT : Ts.Forall fun T => ∀ L' ∈ T, go v k lam n d0 (levels.drop i) L' = true) :
    ∀ L' ∈ [L], go v k lam n d0 levels L' = true := by
  intro L' hL'
  rw [List.mem_singleton] at hL'
  subst hL'
  refine go_of_goCut i levels L' h fun L'' hL'' => ?_
  obtain ⟨T, hT1, hT2⟩ := List.mem_flatten.1 hL''
  exact (List.forall_iff_forall_mem.1 hT) T hT1 L'' hT2

end CyclicSearch

end SignedDifferenceSets

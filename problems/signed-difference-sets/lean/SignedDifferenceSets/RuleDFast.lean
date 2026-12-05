module

public import SignedDifferenceSets.RuleDSplit

/-!
# Rule D's joined-column search on one natural number (`fsearch`)

`jsearch` (`RuleDJoint.lean`) keeps the `p²` point sums as a `List ℤ` and reads every column
through `lineIdx` at each node; the kernel pays about 0.5 MB per node. `fsearch` runs the same
search on one natural number `c`: after `L` directions, the point sums shifted by `L p` are the
base-`2^(j+1)` digits of `c` (`packF`); each option's column at each direction is precomputed as
such a number (`tbl`), so adding a column is one addition. The range test runs on all digits at
once (`rangeBits`: add a constant per digit, mask the digits' top bits), the leaf test reads the
digits by `%`, `/` (`fieldsAll`). The range test is tighter than `jsearch`'s: with every entry in
`[mn, mx]`, `mn ≤ 0 ≤ mx` (`entOK`), the `r` directions left add `[r mn, r mx]` at each point,
so a point sum outside `p d₁ + [-p - r mx, p - r mn]` closes the subtree (`jsearch_of_out`).
`jsearch_of_fsearch`: `fsearch` true gives `jsearch` true when moreover the entries lie in
`[-p, p]` (`bndOK`) and `2 p (p + 1) < 2^j`.
-/

@[expose] public section

open Finset

namespace SignedDifferenceSets.RuleD

open Tomography

/-! ### The search (decidable) -/

/-- The number with base-`B` digits `g 0, …, g (n - 1)`. -/
def packF (B : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, g => g 0 + B * packF B n fun x => g (x + 1)

/-- `f` holds at the `n` lowest base-`B` digits of `c`. -/
def fieldsAll (B : ℕ) (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, c => f (c % B) && fieldsAll B f n (c / B)

/-- Direction `L`'s column as a number: digit `x` is `col(L x) + p`. -/
def ccode (p B L : ℕ) (col : List ℤ) : ℕ :=
  packF B (p * p) fun x => (col.getD (lineIdx p L x) 0 + p).toNat

/-- The options with their columns coded at direction `L`. -/
def tblL (p B : ℕ) (O : List (ℤ × List ℤ)) (L : ℕ) : List (ℤ × ℕ) :=
  O.map fun o => (o.1, ccode p B L o.2)

/-- The coded options of the `p + 1` directions. -/
def tbl (p B : ℕ) (O : List (ℤ × List ℤ)) : List (List (ℤ × ℕ)) :=
  (List.range (p + 1)).map (tblL p B O)

/-- Every column entry lies in `[-p, p]`. -/
def bndOK (p : ℕ) (O : List (ℤ × List ℤ)) : Bool :=
  O.all fun o => o.2.all fun z => decide (|z| ≤ p)

/-- Every column entry lies in `[mn, mx]`, and `mn ≤ 0 ≤ mx`. -/
def entOK (mn mx : ℤ) (O : List (ℤ × List ℤ)) : Bool :=
  decide (mn ≤ 0) && decide (0 ≤ mx) && O.all fun o => o.2.all fun z => decide (mn ≤ z ∧ z ≤ mx)

/-- The number whose `n` base-`2^(j+1)` digits all equal `a`. -/
def constF (j n a : ℕ) : ℕ := packF (2 ^ (j + 1)) n fun _ => a

/-- The range test after direction `L`, `r` directions left, on all digits at once: a digit
`w < 2^j` is at most `hi` iff `w + 2^j - 1 - hi < 2^j`, at least `lo` iff `w + 2^j - lo ≥ 2^j`. -/
def rangeBits (p j : ℕ) (d1 mn mx : ℤ) (r L c : ℕ) : Bool :=
  (c + constF j (p * p) (2 ^ j - 1 - ((L + 1 : ℤ) * p + p * d1 + p - r * mn).toNat)) &&&
      constF j (p * p) (2 ^ j) == 0 &&
    (c + constF j (p * p) (2 ^ j - ((L + 1 : ℤ) * p + p * d1 - p - r * mx).toNat)) &&&
      constF j (p * p) (2 ^ j) == constF j (p * p) (2 ^ j)

/-- `jsearch` on the coded state: `true` when no choice completes `c`. -/
def fsearch (p m j : ℕ) (t d1 mn mx : ℤ) : List (List (ℤ × ℕ)) → ℕ → ℕ → ℤ → Bool
  | [], _, c, S =>
    !((t - p * m * S) % (p * p) == 0 && fieldsAll (2 ^ (j + 1)) (fun w => w % p == 0) (p * p) c)
  | T :: Ts, L, c, S => T.all fun o =>
    !rangeBits p j d1 mn mx Ts.length L (c + o.2) ||
      fsearch p m j t d1 mn mx Ts (L + 1) (c + o.2) (S + o.1)

/-- One option of `fsearch`'s top level. -/
def fstep (p m j : ℕ) (t d1 mn mx : ℤ) (Ts : List (List (ℤ × ℕ))) (L c : ℕ) (S : ℤ)
    (o : ℤ × ℕ) : Bool :=
  !rangeBits p j d1 mn mx Ts.length L (c + o.2) ||
    fsearch p m j t d1 mn mx Ts (L + 1) (c + o.2) (S + o.1)

theorem fsearch_cons_of {p m j : ℕ} {t d1 mn mx : ℤ} {T : List (ℤ × ℕ)}
    {Ts : List (List (ℤ × ℕ))} {L c : ℕ} {S : ℤ}
    (h : ∀ o ∈ T, fstep p m j t d1 mn mx Ts L c S o = true) :
    fsearch p m j t d1 mn mx (T :: Ts) L c S = true := by
  rw [fsearch]
  exact List.all_eq_true.2 h

/-- An option by the search below it, the state given as a literal. -/
theorem fstep_of {p m j : ℕ} {t d1 mn mx : ℤ} {Ts : List (List (ℤ × ℕ))} {L c c' : ℕ}
    {S S' : ℤ} {o : ℤ × ℕ} (hc : c + o.2 = c') (hS : S + o.1 = S')
    (h : fsearch p m j t d1 mn mx Ts (L + 1) c' S' = true) :
    fstep p m j t d1 mn mx Ts L c S o = true := by
  rw [fstep, hc, hS, h, Bool.or_true]

/-! ### Digits -/

theorem packF_eq (B : ℕ) : ∀ (n : ℕ) (g : ℕ → ℕ), packF B n g = ∑ x ∈ range n, g x * B ^ x
  | 0, g => by simp [packF]
  | n + 1, g => by
    rw [packF, packF_eq B n, sum_range_succ', mul_sum, add_comm]
    simp only [pow_zero, mul_one]
    congr 1
    exact sum_congr rfl fun x _ => by ring

theorem packF_congr {B n : ℕ} {g h : ℕ → ℕ} (hgh : ∀ x < n, g x = h x) :
    packF B n g = packF B n h := by
  rw [packF_eq, packF_eq]
  exact sum_congr rfl fun x hx => by rw [hgh x (mem_range.1 hx)]

theorem packF_add (B n : ℕ) (g h : ℕ → ℕ) :
    packF B n g + packF B n h = packF B n fun x => g x + h x := by
  rw [packF_eq, packF_eq, packF_eq, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => by ring

theorem fieldsAll_packF (B : ℕ) (f : ℕ → Bool) :
    ∀ (n : ℕ) (g : ℕ → ℕ), (∀ x < n, g x < B) → (∀ x < n, f (g x) = true) →
      fieldsAll B f n (packF B n g) = true
  | 0, _, _, _ => rfl
  | n + 1, g, hg, hf => by
    have h0 := hg 0 (by omega)
    have hB : 0 < B := by omega
    rw [packF, fieldsAll, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0,
      Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt h0, zero_add, hf 0 (by omega), Bool.true_and]
    exact fieldsAll_packF B f n _ (fun x hx => hg (x + 1) (by omega))
      fun x hx => hf (x + 1) (by omega)

theorem land_packF (k : ℕ) :
    ∀ (n : ℕ) (g h : ℕ → ℕ), (∀ x < n, g x < 2 ^ k) → (∀ x < n, h x < 2 ^ k) →
      packF (2 ^ k) n g &&& packF (2 ^ k) n h = packF (2 ^ k) n fun x => g x &&& h x
  | 0, _, _, _, _ => by simp [packF]
  | n + 1, g, h, hg, hh => by
    have ih := land_packF k n (fun x => g (x + 1)) (fun x => h (x + 1))
      (fun x hx => hg (x + 1) (by omega)) (fun x hx => hh (x + 1) (by omega))
    simp only [packF]
    rw [add_comm (g 0), add_comm (h 0), add_comm (g 0 &&& h 0), ← ih]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ (hg 0 (by omega)),
      Nat.testBit_two_pow_mul_add _ (hh 0 (by omega)),
      Nat.testBit_two_pow_mul_add _ (Nat.and_lt_two_pow _ (hh 0 (by omega)))]
    split_ifs <;> simp [Nat.testBit_and]

/-- A digit's top bit: `y &&& 2^j` for `y < 2^(j+1)`. -/
theorem and_two_pow_of_lt {y j : ℕ} (hy : y < 2 ^ (j + 1)) :
    y &&& 2 ^ j = if 2 ^ j ≤ y then 2 ^ j else 0 := by
  rw [Nat.and_two_pow]
  split_ifs with h
  · obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le h
    have hz : z < 2 ^ j := by rw [pow_succ] at hy; omega
    rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hz]
    simp
  · rw [Nat.testBit_lt_two_pow (by omega)]
    simp

theorem packF_zero (B n : ℕ) : packF B n (fun _ => 0) = 0 := by
  rw [packF_eq]
  simp

/-- All digits at most `hi`: the masked sum is `0`. -/
theorem range_hi {j n hi : ℕ} {g : ℕ → ℕ} (hg : ∀ x < n, g x < 2 ^ j)
    (hle : ∀ x < n, g x ≤ hi) :
    (packF (2 ^ (j + 1)) n g + constF j n (2 ^ j - 1 - hi)) &&& constF j n (2 ^ j) = 0 := by
  have h2 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
  have hb1 : ∀ x < n, g x + (2 ^ j - 1 - hi) < 2 ^ (j + 1) := fun x hx => by
    have := hg x hx; omega
  have hb2 : ∀ x < n, 2 ^ j < 2 ^ (j + 1) := fun _ _ => Nat.pow_lt_pow_succ (by norm_num)
  unfold constF
  rw [packF_add, land_packF (j + 1) n _ _ hb1 hb2, ← packF_zero (2 ^ (j + 1)) n]
  refine packF_congr fun x hx => ?_
  have := hg x hx
  have := hle x hx
  rw [and_two_pow_of_lt (by omega)]
  split_ifs <;> omega

/-- All digits at least `lo`: the masked sum is the mask. -/
theorem range_lo {j n lo : ℕ} {g : ℕ → ℕ} (hg : ∀ x < n, g x < 2 ^ j)
    (hle : ∀ x < n, lo ≤ g x) :
    (packF (2 ^ (j + 1)) n g + constF j n (2 ^ j - lo)) &&& constF j n (2 ^ j) =
      constF j n (2 ^ j) := by
  have h2 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
  have hb1 : ∀ x < n, g x + (2 ^ j - lo) < 2 ^ (j + 1) := fun x hx => by
    have := hg x hx; omega
  have hb2 : ∀ x < n, 2 ^ j < 2 ^ (j + 1) := fun _ _ => Nat.pow_lt_pow_succ (by norm_num)
  unfold constF
  rw [packF_add, land_packF (j + 1) n _ _ hb1 hb2]
  refine packF_congr fun x hx => ?_
  have := hg x hx
  have := hle x hx
  rw [and_two_pow_of_lt (by omega)]
  split_ifs <;> omega

/-! ### Soundness -/

theorem abs_getD_le {p : ℕ} {l : List ℤ} (h : ∀ z ∈ l, |z| ≤ p) (i : ℕ) : |l.getD i 0| ≤ p := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : l[i]? with
  | none => simp
  | some z => simpa using h z (List.mem_of_getElem? hi)

/-- A shifted point sum is a digit: nonnegative, below `B`. -/
theorem digit_of {v : ℤ} {L p B : ℕ} (hv : |v| ≤ L * p) (hB : 2 * p * L < B) :
    0 ≤ v + L * p ∧ (v + L * p).toNat < B := by
  have h := abs_le.1 hv
  have h0 : 0 ≤ v + L * p := by linarith
  refine ⟨h0, ?_⟩
  have hB' : ((2 * p * L : ℕ) : ℤ) < B := by exact_mod_cast hB
  have : ((v + L * p).toNat : ℤ) < B := by
    rw [Int.toNat_of_nonneg h0]
    push_cast at hB'
    linarith
  exact_mod_cast this

/-- A point sum outside `p d₁ + [-p - r mx, p - r mn]` closes `jsearch` below it. -/
theorem jsearch_of_out {p m : ℕ} {t d1 mn mx : ℤ} {O : List (ℤ × List ℤ)}
    (hM : ∀ o ∈ O, ∀ i, mn ≤ o.2.getD i 0 ∧ o.2.getD i 0 ≤ mx) :
    ∀ (r L : ℕ) (acc : List ℤ) (S : ℤ) (x : ℕ), x < acc.length →
      (acc.getD x 0 < p * d1 - p - r * mx ∨ p * d1 + p - r * mn < acc.getD x 0) →
      jsearch p m t d1 O r L acc S = true := by
  intro r
  induction r with
  | zero =>
    intro L acc S x hx hout
    rw [jsearch]
    cases hl : leafOK p m t d1 S acc
    · rfl
    · exfalso
      rw [leafOK, Bool.and_eq_true] at hl
      have hv := List.all_eq_true.1 hl.2 (acc.getD x 0)
        (by rw [List.getD_eq_getElem _ _ hx]; exact List.getElem_mem _)
      simp only [Bool.or_eq_true, beq_iff_eq] at hv
      push_cast at hout
      rcases hv with (h | h) | h <;> rcases hout with h' | h' <;> linarith
  | succ r ih =>
    intro L acc S x hx hout
    rw [jsearch, List.all_eq_true]
    intro o ho
    have hz := hM o ho (lineIdx p L x)
    have hj := ih (L + 1) (addCol p L acc o.2) (S + o.1) x (by rw [length_addCol]; exact hx)
      (by
        rw [getD_addCol _ _ _ _ hx]
        push_cast at hout ⊢
        rcases hout with h | h
        · left; linarith
        · right; linarith)
    rw [hj, Bool.or_true]

theorem jsearch_of_fsearch_aux {p m j : ℕ} {t d1 mn mx : ℤ} {O : List (ℤ × List ℤ)}
    (hO : ∀ o ∈ O, ∀ z ∈ o.2, |z| ≤ p)
    (hM : ∀ o ∈ O, ∀ i, mn ≤ o.2.getD i 0 ∧ o.2.getD i 0 ≤ mx) :
    ∀ (r L : ℕ) (acc : List ℤ) (S : ℤ), acc.length = p * p →
      (∀ x < p * p, |acc.getD x 0| ≤ L * p) → 2 * p * (L + r) < 2 ^ j →
      fsearch p m j t d1 mn mx ((List.range' L r).map (tblL p (2 ^ (j + 1)) O)) L
        (packF (2 ^ (j + 1)) (p * p) fun x => (acc.getD x 0 + L * p).toNat) S = true →
      jsearch p m t d1 O r L acc S = true := by
  have hjj : 2 ^ j < 2 ^ (j + 1) := Nat.pow_lt_pow_succ (by norm_num)
  intro r
  induction r with
  | zero =>
    intro L acc S hlen hb hB h
    simp only [List.range'_zero, List.map_nil, fsearch] at h
    rw [jsearch]
    cases hl : leafOK p m t d1 S acc
    · rfl
    · exfalso
      rw [leafOK, Bool.and_eq_true] at hl
      obtain ⟨hc, ha⟩ := hl
      have hf : fieldsAll (2 ^ (j + 1)) (fun w => w % p == 0) (p * p)
          (packF (2 ^ (j + 1)) (p * p) fun x => (acc.getD x 0 + L * p).toNat) = true := by
        refine fieldsAll_packF _ _ _ _
          (fun x hx => ((digit_of (hb x hx) (by omega)).2).trans hjj) fun x hx => ?_
        have hd := (digit_of (hb x hx) (by omega)).1
        have hv := List.all_eq_true.1 ha (acc.getD x 0)
          (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
        simp only [Bool.or_eq_true, beq_iff_eq] at hv
        have hdv : (p : ℤ) ∣ ((acc.getD x 0 + L * p).toNat : ℕ) := by
          rw [Int.toNat_of_nonneg hd]
          rcases hv with (h1 | h1) | h1
          · exact ⟨d1 - 1 + L, by linarith⟩
          · exact ⟨d1 + L, by linarith⟩
          · exact ⟨d1 + 1 + L, by linarith⟩
        simp only [beq_iff_eq]
        exact Nat.mod_eq_zero_of_dvd (Int.natCast_dvd_natCast.1 hdv)
      rw [hc, hf] at h
      exact absurd h (by decide)
  | succ r ih =>
    intro L acc S hlen hb hB h
    simp only [List.range'_succ, List.map_cons, fsearch, tblL, List.all_map,
      List.length_map, List.length_range'] at h
    rw [jsearch, List.all_eq_true]
    intro o ho
    have hz := abs_getD_le (hO o ho)
    have hB0 : 2 * p * L < 2 ^ j := lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hB
    have hB1 : 2 * p * (L + 1) < 2 ^ j := lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hB
    have hB2 : 2 * p * (L + 1 + r) < 2 ^ j := by
      rw [show L + 1 + r = L + (r + 1) by omega]; exact hB
    have ho' := List.all_eq_true.1 h o ho
    simp only [Function.comp_apply] at ho'
    set acc' := addCol p L acc o.2 with hacc'
    have hlen' : acc'.length = p * p := by rw [hacc', length_addCol, hlen]
    have hget (x : ℕ) (hx : x < p * p) :
        acc'.getD x 0 = acc.getD x 0 + o.2.getD (lineIdx p L x) 0 :=
      getD_addCol _ _ _ _ (by omega)
    have hb' (x : ℕ) (hx : x < p * p) : |acc'.getD x 0| ≤ ((L + 1 : ℕ) : ℤ) * p := by
      rw [hget x hx]
      have := abs_add_le (acc.getD x 0) (o.2.getD (lineIdx p L x) 0)
      have h1 := hb x hx
      have h2 := hz (lineIdx p L x)
      push_cast
      linarith
    have hkey : packF (2 ^ (j + 1)) (p * p) (fun x => (acc.getD x 0 + L * p).toNat) +
        ccode p (2 ^ (j + 1)) L o.2 =
        packF (2 ^ (j + 1)) (p * p) fun x => (acc'.getD x 0 + ((L + 1 : ℕ) : ℤ) * p).toNat := by
      rw [ccode, packF_add]
      refine packF_congr fun x hx => ?_
      have h1 := (digit_of (hb x hx) hB0).1
      have h2 := abs_le.1 (hz (lineIdx p L x))
      rw [hget x hx, ← Int.toNat_add h1 (by linarith)]
      congr 1
      push_cast
      ring
    rw [hkey] at ho'
    have hrec : jsearch p m t d1 O r (L + 1) acc' (S + o.1) = true := by
      rcases Bool.or_eq_true _ _ ▸ ho' with hr | hs
      · -- the range test fails: some point sum is out of reach
        have hr' : rangeBits p j d1 mn mx r L (packF (2 ^ (j + 1)) (p * p) fun x =>
            (acc'.getD x 0 + ((L + 1 : ℕ) : ℤ) * p).toNat) = false := by
          simpa using hr
        by_contra hne
        have hin : ∀ x < p * p, p * d1 - p - r * mx ≤ acc'.getD x 0 ∧
            acc'.getD x 0 ≤ p * d1 + p - r * mn := by
          intro x hx
          by_contra hn
          rw [not_and_or, not_le, not_le] at hn
          exact hne (jsearch_of_out hM r (L + 1) acc' (S + o.1) x (by omega) hn)
        rw [rangeBits, range_hi (fun x hx => (digit_of (hb' x hx) hB1).2) (fun x hx => ?_),
          range_lo (fun x hx => (digit_of (hb' x hx) hB1).2) (fun x hx => ?_)] at hr'
        · simp at hr'
        all_goals
          have h1 := hin x hx
          apply Int.toNat_le_toNat
          push_cast
          linarith
      · exact ih (L + 1) acc' (S + o.1) hlen' hb' hB2 hs
    rw [hrec, Bool.or_true]

/-- An empty `fsearch` over the coded options gives an empty `jsearch`. -/
theorem jsearch_of_fsearch {p m j : ℕ} {t d1 mn mx : ℤ} {O : List (ℤ × List ℤ)}
    (hO : bndOK p O = true) (hE : entOK mn mx O = true) (hB : 2 * p * (p + 1) < 2 ^ j)
    (h : fsearch p m j t d1 mn mx (tbl p (2 ^ (j + 1)) O) 0 0 0 = true) :
    jsearch p m t d1 O (p + 1) 0 (List.replicate (p * p) 0) 0 = true := by
  have hO' : ∀ o ∈ O, ∀ z ∈ o.2, |z| ≤ p := by
    intro o ho z hz
    simpa using List.all_eq_true.1 (List.all_eq_true.1 hO o ho) z hz
  simp only [entOK, Bool.and_eq_true, decide_eq_true_eq] at hE
  obtain ⟨⟨hmn, hmx⟩, hE⟩ := hE
  have hM : ∀ o ∈ O, ∀ i, mn ≤ o.2.getD i 0 ∧ o.2.getD i 0 ≤ mx := by
    intro o ho i
    rw [List.getD_eq_getElem?_getD]
    cases hi : o.2[i]? with
    | none => exact ⟨hmn, hmx⟩
    | some z =>
      simpa using List.all_eq_true.1 (List.all_eq_true.1 hE o ho) z (List.mem_of_getElem? hi)
  refine jsearch_of_fsearch_aux hO' hM (p + 1) 0 _ 0 (by simp) (fun x hx => ?_)
    (by rwa [zero_add]) ?_
  · rw [List.getD_eq_getElem _ _ (by simpa using hx), List.getElem_replicate]
    simp
  · have h0 : (packF (2 ^ (j + 1)) (p * p) fun x => ((List.replicate (p * p) (0 : ℤ)).getD x 0 +
        ((0 : ℕ) : ℤ) * p).toNat) = 0 := by
      rw [packF_congr (h := fun _ => 0) fun x hx => by
        rw [List.getD_eq_getElem _ _ (by simpa using hx), List.getElem_replicate]; simp]
      exact packF_zero _ _
    rw [h0, ← List.range_eq_range']
    exact h

/-- `jointAt` (`RuleDVec`) by `fsearch` over its options. -/
theorem jointAt_of {p m N j : ℕ} {C t d1 mn mx : ℤ} {l : List ℤ} {x0 : ℕ}
    {O : List (ℤ × List ℤ)} (hd : l.getD x0 0 = d1)
    (hO : optsR p m C d1 (reachL C ((others N x0).map fun i => types p (l.getD i 0))) = O)
    (hb : bndOK p O = true) (hE : entOK mn mx O = true) (hB : 2 * p * (p + 1) < 2 ^ j)
    (h : fsearch p m j t d1 mn mx (tbl p (2 ^ (j + 1)) O) 0 0 0 = true) :
    jointAt p m N C t l x0 = true := by
  rw [jointAt, hd, hO]
  exact jsearch_of_fsearch hb hE hB h

theorem vecCaseAt_of_jointAt {p m N : ℕ} {lam C t : ℤ} {l : List ℤ} {x0 : ℕ} (hx : x0 < N)
    (h : jointAt p m N C t l x0 = true) : vecCaseAt p m N lam C t l x0 = true := by
  simp only [vecCaseAt, h, decide_eq_true hx, Bool.and_true, Bool.or_true]

end SignedDifferenceSets.RuleD

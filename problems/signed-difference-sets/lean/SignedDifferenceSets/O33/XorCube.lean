module

public import SignedDifferenceSets.Pds
public import SignedDifferenceSets.Index

/-!
# Checking a PDS in `(ℤ/2)ⁿ` with bitset arithmetic

For `G ≅ (ℤ/2)ⁿ` numbered so that addition is XOR, a set `P ⊆ G` (bit mask `P`) is checked
as a PDS by `decide +kernel` on `cube`, which costs `2ⁿ` steps of big-number operations
instead of `4ⁿ` products. `P` is spread to one bit per 16-bit digit (`spread`); its
translate by `g` is reached by one bit-block swap per step of a walk over the cube
(`xswap`), and `|P ∩ (P + g)|` is the digit sum of an AND, by `n` folds (`sumDig`).
`isPDS_of_cube` turns a `true` into `IsPDS`.
-/

@[expose] public section

namespace SignedDifferenceSets.XorCube

/-! ### Bit lemmas -/

theorem xor_two_pow_of_testBit_false {b c : ℕ} (h : b.testBit c = false) :
    b ^^^ 2 ^ c = b + 2 ^ c := by
  have hq : b / 2 ^ c % 2 = 0 := by
    have := Nat.testBit_eq_decide_div_mod_eq (x := b) (i := c)
    rw [h] at this
    have h2 := Nat.mod_two_eq_zero_or_one (b / 2 ^ c)
    rcases h2 with h2 | h2
    · exact h2
    · simp [h2] at this
  have hb : b + 2 ^ c = 2 ^ c * (b / 2 ^ c + 1) + b % 2 ^ c := by
    have := Nat.div_add_mod b (2 ^ c)
    rw [Nat.mul_add, Nat.mul_one]
    omega
  rw [hb]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos c)), Nat.testBit_xor,
    Nat.testBit_two_pow]
  conv_lhs => rw [← Nat.div_add_mod b (2 ^ c)]
  rw [Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos c))]
  by_cases hj : j < c
  · simp [hj, show c ≠ j by omega]
  · simp only [hj, ↓reduceIte]
    obtain ⟨k, rfl⟩ : ∃ k, j = c + k := ⟨j - c, by omega⟩
    rw [Nat.add_sub_cancel_left]
    cases k with
    | zero =>
      simp only [Nat.add_zero, decide_true, Bool.xor_true, Nat.testBit_zero]
      simp [Nat.add_mod, hq]
    | succ k =>
      rw [Nat.testBit_succ, Nat.testBit_succ, show (b / 2 ^ c + 1) / 2 = b / 2 ^ c / 2 by omega]
      simp

theorem xor_two_pow_add_of_testBit_true {b c : ℕ} (h : b.testBit c = true) :
    (b ^^^ 2 ^ c) + 2 ^ c = b := by
  have h' : (b ^^^ 2 ^ c).testBit c = false := by simp [h]
  rw [← xor_two_pow_of_testBit_false h', Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-- Bit `c` of `b − 2^m` is bit `c` of `b`, for `2^m ≤ b < 2^(m+1)` and `c ≠ m`. -/
theorem testBit_sub_two_pow {b m c : ℕ} (h1 : 2 ^ m ≤ b) (h2 : b < 2 ^ (m + 1)) (hc : c ≠ m) :
    (b - 2 ^ m).testBit c = b.testBit c := by
  have hm := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h1 h2
  have := xor_two_pow_add_of_testBit_true hm
  rw [show b - 2 ^ m = b ^^^ 2 ^ m by omega, Nat.testBit_xor, Nat.testBit_two_pow]
  simp [Ne.symm hc]

theorem shiftLeft_four (x : ℕ) : x <<< 4 = 16 * x := by
  rw [Nat.shiftLeft_eq, Nat.mul_comm]

/-! ### Spreading a mask to one bit per 16-bit digit -/

/-- The bits `i < m` of `P`, moved to bit `16 i`. -/
def spread (P : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => spread P m ||| (if P.testBit m then 2 ^ (16 * m) else 0)

theorem testBit_spread (P m b : ℕ) :
    (spread P m).testBit b = true ↔ b % 16 = 0 ∧ b / 16 < m ∧ P.testBit (b / 16) = true := by
  induction m with
  | zero => simp [spread]
  | succ m ih =>
    simp only [spread, Nat.testBit_or, Bool.or_eq_true, ih]
    split_ifs with hP
    · rw [Nat.testBit_two_pow, decide_eq_true_iff]
      constructor
      · rintro (⟨h1, h2, h3⟩ | rfl)
        · exact ⟨h1, by omega, h3⟩
        · refine ⟨by omega, by omega, ?_⟩
          rwa [show 16 * m / 16 = m by omega]
      · rintro ⟨h1, h2, h3⟩
        by_cases h : b / 16 < m
        · exact Or.inl ⟨h1, h, h3⟩
        · exact Or.inr (by omega)
    · simp only [Nat.zero_testBit, Bool.false_eq_true, or_false]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, by omega, h3⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, ?_, h3⟩
        by_contra h
        exact hP (by rwa [show b / 16 = m by omega] at h3)

/-! ### Translating by `2^c` at the bit level -/

/-- The bits `b < 2^m` whose bit `c` is clear. -/
def maskZ (c : ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 => maskZ c m ||| (if m = c then 0 else maskZ c m <<< 2 ^ m)

/-- The bits `b < 2^m` whose bit `c` is set. -/
def maskO (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => maskO c m ||| ((if m = c then maskZ c m else maskO c m) <<< 2 ^ m)

theorem testBit_maskZ (c m b : ℕ) :
    (maskZ c m).testBit b = true ↔ b < 2 ^ m ∧ b.testBit c = false := by
  induction m generalizing b with
  | zero =>
    change (1 : ℕ).testBit b = true ↔ b < 2 ^ 0 ∧ b.testBit c = false
    rw [Nat.testBit_one_eq_true_iff_self_eq_zero, Nat.pow_zero]
    constructor
    · rintro rfl
      exact ⟨Nat.one_pos, Nat.zero_testBit c⟩
    · rintro ⟨h, -⟩
      omega
  | succ m ih =>
    simp only [maskZ, Nat.testBit_or, Bool.or_eq_true, ih]
    by_cases hb : b < 2 ^ m
    · have hlt : b < 2 ^ (m + 1) := by rw [Nat.pow_succ]; omega
      split_ifs with hm
      · simp [hb, hlt]
      · simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff, ih, hb, hlt,
          true_and]
        constructor
        · rintro (h | ⟨h, -⟩)
          · exact h
          · omega
        · exact Or.inl
    · simp only [hb, false_and, false_or]
      by_cases hb2 : b < 2 ^ (m + 1)
      · split_ifs with hm
        · subst hm
          simp [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega) hb2]
        · simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff, ih,
            hb2, true_and, testBit_sub_two_pow (by omega) hb2 (Ne.symm hm)]
          constructor
          · exact fun h => h.2.2
          · intro h
            refine ⟨by omega, ?_, h⟩
            rw [Nat.pow_succ] at hb2
            omega
      · simp only [hb2, false_and, iff_false]
        split_ifs with hm
        · simp
        · simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff, ih, not_and]
          intro _ h
          rw [Nat.pow_succ] at hb2
          omega

theorem testBit_maskO (c m b : ℕ) :
    (maskO c m).testBit b = true ↔ b < 2 ^ m ∧ b.testBit c = true := by
  induction m generalizing b with
  | zero =>
    simp only [maskO, Nat.zero_testBit, Bool.false_eq_true, false_iff, not_and]
    intro hb
    rw [show b = 0 by simpa using hb]
    simp
  | succ m ih =>
    simp only [maskO, Nat.testBit_or, Bool.or_eq_true, ih]
    by_cases hb : b < 2 ^ m
    · have hlt : b < 2 ^ (m + 1) := by rw [Nat.pow_succ]; omega
      have : ¬ b ≥ 2 ^ m := by omega
      split_ifs <;> simp [Nat.testBit_shiftLeft, hb, hlt, this]
    · simp only [hb, false_and, false_or]
      by_cases hb2 : b < 2 ^ (m + 1)
      · have hge : b ≥ 2 ^ m := by omega
        have hsub : b - 2 ^ m < 2 ^ m := by rw [Nat.pow_succ] at hb2; omega
        split_ifs with hm
        · subst hm
          simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff, hge,
            testBit_maskZ, hsub, Nat.testBit_lt_two_pow hsub, and_self, hb2,
            Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hge hb2]
        · simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff, hge,
            true_and, ih, hsub, hb2, testBit_sub_two_pow hge hb2 (Ne.symm hm)]
      · simp only [hb2, false_and, iff_false]
        split_ifs with hm
        · simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff,
            testBit_maskZ, not_and]
          intro _ h
          rw [Nat.pow_succ] at hb2
          omega
        · simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff, ih, not_and]
          intro _ h
          rw [Nat.pow_succ] at hb2
          omega

/-- `S` with bit `b` moved to bit `b ^^^ 2^c`, for the bits `b < 2^w`. -/
def xswap (w c S : ℕ) : ℕ :=
  ((S <<< 2 ^ c) &&& maskO c w) ||| ((S >>> 2 ^ c) &&& maskZ c w)

theorem testBit_xswap {w c S b : ℕ} (hb : b < 2 ^ w) :
    (xswap w c S).testBit b = S.testBit (b ^^^ 2 ^ c) := by
  simp only [xswap, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight]
  cases hc : b.testBit c
  · have hO' : (maskO c w).testBit b = false := by
      cases h : (maskO c w).testBit b
      · rfl
      · have := ((testBit_maskO c w b).mp h).2
        rw [hc] at this
        exact absurd this (by simp)
    have hZ' : (maskZ c w).testBit b = true := (testBit_maskZ c w b).mpr ⟨hb, hc⟩
    rw [hO', hZ', xor_two_pow_of_testBit_false hc, Nat.add_comm]
    simp
  · have hO' : (maskO c w).testBit b = true := (testBit_maskO c w b).mpr ⟨hb, hc⟩
    have hZ' : (maskZ c w).testBit b = false := by
      cases h : (maskZ c w).testBit b
      · rfl
      · have := ((testBit_maskZ c w b).mp h).2
        rw [hc] at this
        exact absurd this (by simp)
    have h1 := xor_two_pow_add_of_testBit_true hc
    have hge := Nat.ge_two_pow_of_testBit hc
    rw [hO', hZ', show b ^^^ 2 ^ c = b - 2 ^ c by omega]
    simp [hge]

/-! ### Digit sums -/

/-- The number with 16-bit digits `a 0, …, a (m − 1)`, least significant first. -/
def enc (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => enc a m + a m * 2 ^ (16 * m)

theorem enc_add_len (a : ℕ → ℕ) (m n : ℕ) :
    enc a (m + n) = enc a m + 2 ^ (16 * m) * enc (fun i => a (m + i)) n := by
  induction n with
  | zero => simp [enc]
  | succ n ih =>
    rw [← Nat.add_assoc, enc, ih, enc, Nat.mul_add, Nat.mul_add, Nat.pow_add]
    ring

theorem enc_lt {a : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, a i < 2 ^ 16) : enc a n < 2 ^ (16 * n) := by
  induction n with
  | zero => simp [enc]
  | succ n ih =>
    have h1 := ih fun i hi => h i (by omega)
    have h2 : a n + 1 ≤ 2 ^ 16 := h n (by omega)
    calc enc a n + a n * 2 ^ (16 * n) < 2 ^ (16 * n) + a n * 2 ^ (16 * n) := by omega
      _ = (a n + 1) * 2 ^ (16 * n) := by ring
      _ ≤ 2 ^ 16 * 2 ^ (16 * n) := Nat.mul_le_mul_right _ h2
      _ = 2 ^ (16 * (n + 1)) := by rw [← Nat.pow_add]; ring_nf

theorem enc_add (a b : ℕ → ℕ) (n : ℕ) :
    enc a n + enc b n = enc (fun i => a i + b i) n := by
  induction n with
  | zero => simp [enc]
  | succ n ih => simp only [enc, ← ih]; ring

/-- The digit sum of `X` with `2^k` 16-bit digits, by `k` folds of the top half onto the
bottom half. -/
def sumDig : ℕ → ℕ → ℕ
  | 0, X => X % 2 ^ 16
  | k + 1, X => sumDig k (X % 2 ^ (16 * 2 ^ k) + X / 2 ^ (16 * 2 ^ k))

theorem sumDig_enc (k : ℕ) : ∀ (a : ℕ → ℕ) (c : ℕ), (∀ i < 2 ^ k, a i ≤ c) →
    c * 2 ^ k < 2 ^ 16 → sumDig k (enc a (2 ^ k)) = ∑ i ∈ Finset.range (2 ^ k), a i := by
  induction k with
  | zero =>
    intro a c ha hc
    simp only [Nat.pow_zero, Nat.mul_one] at hc
    have := ha 0 (by simp)
    simp [sumDig, enc]
    omega
  | succ k ih =>
    intro a c ha hc
    have hk : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; ring
    have hc' : c < 2 ^ 16 := by
      have : c ≤ c * 2 ^ (k + 1) := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
      omega
    have hlo := enc_lt (a := a) (n := 2 ^ k) fun i hi => by
      have := ha i (by omega); omega
    rw [sumDig, hk, enc_add_len, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlo, Nat.zero_add,
      enc_add, Finset.sum_range_add, ← Finset.sum_add_distrib]
    refine ih _ (2 * c) (fun i hi => ?_) (by rw [Nat.pow_succ] at hc; linarith)
    have := ha i (by omega)
    have := ha (2 ^ k + i) (by omega)
    omega

/-- A number whose set bits are among `0, 16, …, 16 (n − 1)` has digits its bits there. -/
theorem eq_enc_of_sparse (n : ℕ) : ∀ X : ℕ,
    (∀ b, X.testBit b = true → b % 16 = 0 ∧ b < 16 * n) →
      X = enc (fun i => if X.testBit (16 * i) then 1 else 0) n := by
  induction n with
  | zero =>
    intro X h
    apply Nat.eq_of_testBit_eq
    intro b
    cases hb : X.testBit b
    · simp [enc]
    · have := (h b hb).2; omega
  | succ n ih =>
    intro X h
    have hhi : ∀ b, (X / 2 ^ 16).testBit b = true → b % 16 = 0 ∧ b < 16 * n := by
      intro b hb
      rw [Nat.testBit_div_two_pow] at hb
      have := h _ hb
      omega
    have hlo : X % 2 ^ 16 = if X.testBit 0 then 1 else 0 := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_mod_two_pow]
      by_cases hj : j = 0
      · subst hj
        cases hx : X.testBit 0 <;> simp
      · have h1 : (1 : ℕ).testBit j = false := by
          cases h1 : (1 : ℕ).testBit j
          · rfl
          · exact absurd (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h1) hj
        have h2 : (decide (j < 16) && X.testBit j) = false := by
          cases hx : X.testBit j
          · simp
          · have := h j hx
            have hj16 : ¬ j < 16 := by omega
            simp [hj16]
        rw [h2]
        split_ifs <;> simp [h1]
    have hf : (fun i => if (X / 2 ^ 16).testBit (16 * i) = true then 1 else 0) =
        fun i => if X.testBit (16 * (1 + i)) = true then 1 else 0 := by
      funext i
      rw [Nat.testBit_div_two_pow, show 16 * i + 16 = 16 * (1 + i) by ring]
    rw [Nat.add_comm n 1, enc_add_len]
    conv_lhs => rw [← Nat.mod_add_div X (2 ^ 16), ih _ hhi, hlo, hf]
    simp [enc]

/-! ### The walk over the cube -/

/-- The test at shift `g`: `T` is `SP` translated by `g`, and `|P ∩ (P + g)|` is `λ′` or `μ`. -/
def test (n P SP lam' mu g T : ℕ) : Bool :=
  g == 0 || sumDig n (SP &&& T) == if P.testBit g then lam' else mu

/-- `test` at `g ^^^ h` for every `h < 2^j`; `T` is `SP` translated by `g`. -/
def cube (n P SP lam' mu : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, g, T => test n P SP lam' mu g T
  | j + 1, g, T => cube n P SP lam' mu j g T &&
      cube n P SP lam' mu j (g ^^^ 2 ^ j) (xswap (n + 4) (j + 4) T)

/-- `|P ∩ (P + g)|` over the numbers below `2^n`. -/
def dot (n P g : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (2 ^ n), if P.testBit i = true ∧ P.testBit (i ^^^ g) = true then 1 else 0

/-- `T` is `SP` translated by element `g`, on the bits below `2^(n+4)`. -/
def Shifted (n SP g T : ℕ) : Prop :=
  ∀ b < 2 ^ (n + 4), T.testBit b = SP.testBit (b ^^^ g <<< 4)

theorem shifted_xswap {n SP g T j : ℕ} (hj : j < n) (h : Shifted n SP g T) :
    Shifted n SP (g ^^^ 2 ^ j) (xswap (n + 4) (j + 4) T) := by
  intro b hb
  have hlt : b ^^^ 2 ^ (j + 4) < 2 ^ (n + 4) :=
    Nat.xor_lt_two_pow hb (Nat.pow_lt_pow_right (by norm_num) (by omega))
  rw [testBit_xswap hb, h _ hlt, Nat.shiftLeft_xor_distrib, Nat.shiftLeft_eq (2 ^ j),
    ← Nat.pow_add, Nat.xor_assoc, Nat.xor_comm (2 ^ (j + 4))]

theorem testBit_spread_shift {P m x : ℕ} :
    (spread P m).testBit (x <<< 4) = true ↔ x < m ∧ P.testBit x = true := by
  rw [testBit_spread, shiftLeft_four]
  simp only [Nat.mul_mod_right, true_and, show 16 * x / 16 = x by omega]

theorem test_sound {n P lam' mu g T : ℕ} (hn : n < 16) (hg : g < 2 ^ n)
    (hT : Shifted n (spread P (2 ^ n)) g T) (h : test n P (spread P (2 ^ n)) lam' mu g T = true) :
    g = 0 ∨ dot n P g = if P.testBit g then lam' else mu := by
  simp only [test, Bool.or_eq_true, beq_iff_eq] at h
  refine h.imp id fun h => ?_
  rw [← h]
  set SP := spread P (2 ^ n)
  have hsparse : ∀ b, (SP &&& T).testBit b = true → b % 16 = 0 ∧ b < 16 * 2 ^ n := by
    intro b hb
    rw [Nat.testBit_and, Bool.and_eq_true, testBit_spread] at hb
    omega
  rw [eq_enc_of_sparse _ _ hsparse, sumDig_enc n _ 1 (fun i _ => by split_ifs <;> simp)
    (by rw [Nat.one_mul]; exact Nat.pow_lt_pow_right (by norm_num) hn), dot]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  have hb : 16 * i < 2 ^ (n + 4) := by rw [Nat.pow_add]; omega
  have hx : i ^^^ g < 2 ^ n := Nat.xor_lt_two_pow hi hg
  rw [Nat.testBit_and, hT _ hb, ← shiftLeft_four, ← Nat.shiftLeft_xor_distrib]
  congr 1
  apply propext
  rw [Bool.and_eq_true, testBit_spread_shift, testBit_spread_shift]
  simp [hi, hx]

theorem cube_sound {n P lam' mu : ℕ} (hn : n < 16) (j : ℕ) : ∀ g T, j ≤ n → g < 2 ^ n →
    Shifted n (spread P (2 ^ n)) g T → cube n P (spread P (2 ^ n)) lam' mu j g T = true →
      ∀ h < 2 ^ j, g ^^^ h = 0 ∨ dot n P (g ^^^ h) = if P.testBit (g ^^^ h) then lam' else mu := by
  induction j with
  | zero =>
    intro g T _ hg hT hc h hh
    obtain rfl : h = 0 := by simpa using hh
    rw [Nat.xor_zero]
    exact test_sound hn hg hT hc
  | succ j ih =>
    intro g T hj hg hT hc h hh
    simp only [cube, Bool.and_eq_true] at hc
    have hjn : 2 ^ j < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) (by omega)
    by_cases hlt : h < 2 ^ j
    · exact ih g T (by omega) hg hT hc.1 h hlt
    · have hbit := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega) hh
      have h1 := xor_two_pow_add_of_testBit_true hbit
      have hh' : h ^^^ 2 ^ j < 2 ^ j := by rw [Nat.pow_succ] at hh; omega
      have := ih (g ^^^ 2 ^ j) _ (by omega) (Nat.xor_lt_two_pow hg hjn)
        (shifted_xswap (by omega) hT) hc.2 _ hh'
      rwa [Nat.xor_assoc, ← Nat.xor_assoc (2 ^ j), Nat.xor_comm (2 ^ j), Nat.xor_assoc,
        Nat.xor_self, Nat.xor_zero] at this

/-! ### From numbers to the group -/

/-- `G` is `(ℤ/2)ⁿ` in its numbering: `2ⁿ` elements, addition XOR. -/
def XorIndexed (G : Type*) [AddCommGroup G] [Indexed G] (n : ℕ) : Prop :=
  Indexed.size G = 2 ^ n ∧ ∀ a b, a < 2 ^ n → b < 2 ^ n → Indexed.addIdx G a b = a ^^^ b

theorem xorIndexed_zmod2 : XorIndexed (ZMod 2) 1 := by
  refine ⟨rfl, fun a b ha hb => ?_⟩
  change (a + b) % 2 = a ^^^ b
  interval_cases a <;> interval_cases b <;> rfl

theorem XorIndexed.prod {H : Type*} [AddCommGroup H] [Indexed H] {n : ℕ}
    (hH : XorIndexed H n) : XorIndexed (ZMod 2 × H) (n + 1) := by
  obtain ⟨hs, ha⟩ := hH
  refine ⟨?_, fun a b hab hbb => ?_⟩
  · change 2 * Indexed.size H = 2 ^ (n + 1)
    rw [hs, Nat.pow_succ, Nat.mul_comm]
  · change Indexed.addIdx H (a % Indexed.size H) (b % Indexed.size H) +
        Indexed.size H * ((a / Indexed.size H + b / Indexed.size H) % 2) = a ^^^ b
    rw [hs, ha _ _ (Nat.mod_lt _ (Nat.two_pow_pos n)) (Nat.mod_lt _ (Nat.two_pow_pos n))]
    have ha2 : a / 2 ^ n < 2 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n)]; rw [Nat.pow_succ] at hab; omega
    have hb2 : b / 2 ^ n < 2 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n)]; rw [Nat.pow_succ] at hbb; omega
    have hx : (a / 2 ^ n + b / 2 ^ n) % 2 = a / 2 ^ n ^^^ b / 2 ^ n := by
      generalize a / 2 ^ n = x at ha2 ⊢
      generalize b / 2 ^ n = y at hb2 ⊢
      interval_cases x <;> interval_cases y <;> rfl
    rw [hx, ← Nat.xor_mod_two_pow, ← Nat.xor_div_two_pow, Nat.mod_add_div]

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Indexed G]

omit [DecidableEq G] in
/-- The elements whose numbers are bits of `P`. -/
def finsetOf (P : ℕ) : Finset G :=
  Finset.univ.filter fun x => P.testBit (Indexed.equiv x) = true

omit [Fintype G] [DecidableEq G] in
theorem add_self_of_xorIndexed {n : ℕ} (hG : XorIndexed G n) (x : G) : x + x = 0 := by
  apply Indexed.equiv.injective
  apply Fin.ext
  have hx : (Indexed.equiv x : ℕ) < 2 ^ n := hG.1 ▸ (Indexed.equiv x).isLt
  rw [Indexed.equiv_add, hG.2 _ _ hx hx, Nat.xor_self, Indexed.equiv_zero]

omit [DecidableEq G] in
theorem card_finsetOf {n P : ℕ} (hG : XorIndexed G n) (hn : n < 16) :
    (finsetOf (G := G) P).card = sumDig n (spread P (2 ^ n)) := by
  have hsparse : ∀ b, (spread P (2 ^ n)).testBit b = true → b % 16 = 0 ∧ b < 16 * 2 ^ n := by
    intro b hb
    rw [testBit_spread] at hb
    omega
  rw [eq_enc_of_sparse _ _ hsparse, sumDig_enc n _ 1 (fun i _ => by split_ifs <;> simp)
    (by rw [Nat.one_mul]; exact Nat.pow_lt_pow_right (by norm_num) hn), finsetOf,
    Finset.card_filter]
  have := Equiv.sum_comp (Indexed.equiv (G := G))
    (fun i : Fin (Indexed.size G) => if P.testBit i = true then 1 else 0)
  rw [this, Fin.sum_univ_eq_sum_range (fun i => if P.testBit i = true then 1 else 0), hG.1]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [← shiftLeft_four]
  congr 1
  apply propext
  rw [testBit_spread_shift]
  simp [hi]

/-- A `true` from `cube` makes `finsetOf P` a PDS with parameters (λ′, μ). -/
theorem isPDS_of_cube {n P lam' mu : ℕ} (hG : XorIndexed G n) (hn : n < 16)
    (h0 : P.testBit 0 = false)
    (hc : cube n P (spread P (2 ^ n)) lam' mu n 0 (spread P (2 ^ n)) = true) :
    IsPDS (finsetOf (G := G) P) lam' mu := by
  have hall := cube_sound (lam' := lam') (mu := mu) hn n 0 _ le_rfl (Nat.two_pow_pos n)
    (fun b _ => by rw [Nat.zero_shiftLeft, Nat.xor_zero]) hc
  refine ⟨?_, ?_, fun g hg => ?_⟩
  · ext x
    have hx : -x = x := neg_eq_of_add_eq_zero_right (add_self_of_xorIndexed hG x)
    rw [Finset.mem_neg', hx]
  · simp [finsetOf, Indexed.equiv_zero, h0]
  · rw [card_pairs_sub_eq, Finset.card_filter]
    have he : ∀ i : Fin (Indexed.size G), (i : ℕ) < 2 ^ n := fun i => hG.1 ▸ i.isLt
    have hgn := he (Indexed.equiv g)
    have := hall _ hgn
    rw [Nat.zero_xor] at this
    rcases this with h | h
    · exact absurd h (equiv_ne_zero hg)
    · have hmem : ∀ y : G, y ∈ finsetOf P ↔ P.testBit (Indexed.equiv y) = true := by
        intro y; simp [finsetOf]
      simp only [hmem, Indexed.equiv_add, hG.2 _ _ (he _) hgn]
      rw [← h, dot]
      have := Equiv.sum_comp (Indexed.equiv (G := G)) (fun i : Fin (Indexed.size G) =>
        if P.testBit i = true ∧ P.testBit (i ^^^ (Indexed.equiv g : ℕ)) = true then 1 else 0)
      rw [this, Fin.sum_univ_eq_sum_range (fun i =>
        if P.testBit i = true ∧ P.testBit (i ^^^ (Indexed.equiv g : ℕ)) = true then 1 else 0),
        show Finset.range (Indexed.size G) = Finset.range (2 ^ n) by rw [hG.1]]

end SignedDifferenceSets.XorCube

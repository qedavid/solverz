module

public import SignedDifferenceSets.KleinTomography

/-!
# The fixed-fibre squeeze: Walsh values and their checks (G2 angle B)

`d : (Fin r → ZMod 2) → ℤ` stands for the contraction of the fixed fibre to `E = U/2U`, and
`walsh d w = Σ_e (−1)^(w·e) d e` for its real characters. `FibreOK` collects what an SDS fixed by
`x ↦ t x` forces (`FixedFibre.lean`): `|d| ≤ c`, `walsh d w ≡ ±√n` (`w ≠ 0`) and
`walsh d 0 ≡ ±s` modulo `f`, and `Σ d` even when asked. Parseval (`sum_walsh_sq`) gives
`Σ_w walsh² = 2^r Σ d²` with `Σ d² ≡ Σ d = walsh d 0 (mod 2)` and `Σ d² ≤ 2^r c²`.
`sqCheck` rules every such `d` out by the squares alone (a reachability bitmask over the
`2^r − 1` nontrivial squares, `false_of_sqCheck`); `exact2Check` runs through every
`d ∈ [−c, c]^4` for `r = 2` (`false_of_exact2Check`).
-/

@[expose] public section

namespace SignedDifferenceSets.FixedFibre

open KleinTomography

/-! ### Walsh values -/

section Walsh

variable {r : ℕ}

/-- The pairing of `Fin r → ZMod 2` with itself. -/
def dot (w e : Fin r → ZMod 2) : ZMod 2 := ∑ i, w i * e i

theorem dot_add_right (w e e' : Fin r → ZMod 2) : dot w (e + e') = dot w e + dot w e' := by
  simp [dot, mul_add, Finset.sum_add_distrib]

theorem dot_comm (w e : Fin r → ZMod 2) : dot w e = dot e w := by
  simp [dot, mul_comm]

theorem dot_zero_left (e : Fin r → ZMod 2) : dot 0 e = 0 := by simp [dot]

/-- The real characters `e ↦ (−1)^(w·e)` sum to `2^r` at `e = 0` and to `0` elsewhere. -/
theorem sum_bitSign_dot (e : Fin r → ZMod 2) :
    ∑ w, bitSign (dot w e) = if e = 0 then (2 : ℤ) ^ r else 0 := by
  classical
  split_ifs with he
  · subst he
    simp [dot, bitSign, ZMod.card]
  · obtain ⟨i, hi⟩ : ∃ i, e i ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      exact he (funext h)
    have hei : e i = 1 := by
      revert hi; generalize e i = z; revert z; decide
    let u : Fin r → ZMod 2 := Pi.single i 1
    have hu : dot u e = 1 := by
      rw [dot, Finset.sum_eq_single i (fun j _ hj => by simp [u, hj])
        (by simp)]
      simp [u, hei]
    have hS : ∑ w, bitSign (dot (w + u) e) = ∑ w, bitSign (dot w e) :=
      Fintype.sum_equiv (Equiv.addRight u) _ _ (fun _ => rfl)
    have h1 : bitSign 1 = -1 := by decide
    have key (w : Fin r → ZMod 2) : dot (w + u) e = dot w e + 1 := by
      rw [dot_comm, dot_add_right, dot_comm e w, dot_comm e u, hu]
    simp only [key, bitSign_add, h1, mul_neg, mul_one, Finset.sum_neg_distrib] at hS
    linarith

theorem abs_bitSign_eq_one (z : ZMod 2) : |bitSign z| = 1 := by
  revert z; decide

/-- The Walsh value of `d` at the character `w`. -/
def walsh (d : (Fin r → ZMod 2) → ℤ) (w : Fin r → ZMod 2) : ℤ := ∑ e, bitSign (dot w e) * d e

theorem walsh_zero (d : (Fin r → ZMod 2) → ℤ) : walsh d 0 = ∑ e, d e := by
  simp [walsh, dot_zero_left, bitSign]

theorem add_eq_zero_iff_two (a b : ZMod 2) : a + b = 0 ↔ b = a := by
  revert a b; decide

/-- Parseval on `Fin r → ZMod 2`. -/
theorem sum_walsh_sq (d : (Fin r → ZMod 2) → ℤ) :
    ∑ w, walsh d w * walsh d w = 2 ^ r * ∑ e, d e * d e := by
  classical
  calc ∑ w, walsh d w * walsh d w
      = ∑ w, ∑ e, ∑ e', bitSign (dot w e) * d e * (bitSign (dot w e') * d e') := by
        simp only [walsh, Finset.sum_mul_sum]
    _ = ∑ e, ∑ e', ∑ w, d e * d e' * bitSign (dot w (e + e')) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e' _ => Finset.sum_congr rfl fun w _ => ?_
        rw [dot_add_right, bitSign_add]
        ring
    _ = ∑ e, ∑ e', d e * d e' * ∑ w, bitSign (dot w (e + e')) := by
        simp only [Finset.mul_sum]
    _ = ∑ e, ∑ e', d e * d e' * (if e' = e then (2 : ℤ) ^ r else 0) := by
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => ?_
        rw [sum_bitSign_dot]
        congr 1
        refine if_congr ⟨fun h => funext fun i => ?_, fun h => ?_⟩ rfl rfl
        · exact (add_eq_zero_iff_two _ _).1 (congrFun h i)
        · subst h
          exact funext fun i => (add_eq_zero_iff_two _ _).2 rfl
    _ = 2 ^ r * ∑ e, d e * d e := by
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun e _ => by ring

theorem abs_walsh_le (d : (Fin r → ZMod 2) → ℤ) {c : ℕ} (hd : ∀ e, |d e| ≤ c)
    (w : Fin r → ZMod 2) : |walsh d w| ≤ 2 ^ r * c := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ e, |bitSign (dot w e) * d e| ≤ ∑ _e : Fin r → ZMod 2, (c : ℤ) :=
        Finset.sum_le_sum fun e _ => by
          rw [abs_mul, abs_bitSign_eq_one, one_mul]; exact hd e
    _ = 2 ^ r * c := by simp [ZMod.card]

theorem walsh_modEq_two (d : (Fin r → ZMod 2) → ℤ) (w : Fin r → ZMod 2) :
    walsh d w ≡ ∑ e, d e [ZMOD 2] := by
  refine (Int.modEq_iff_dvd.2 ?_).symm
  have : walsh d w - ∑ e, d e = ∑ e, (bitSign (dot w e) - 1) * d e := by
    simp only [walsh, ← Finset.sum_sub_distrib, sub_mul, one_mul]
  rw [this]
  exact Finset.dvd_sum fun e _ => (two_dvd_bitSign_sub_one _).mul_right _

end Walsh

/-! ### What an SDS fixed by `t` forces on the fixed fibre -/

/-- `|d| ≤ c`, `walsh d w ≡ ±√n` for `w ≠ 0` and `walsh d 0 ≡ ±s` mod `f` (through square roots
`S`), and `Σ d` even if `par`. -/
def FibreOK (r c f : ℕ) (n s2 : ℤ) (par : Bool) (d : (Fin r → ZMod 2) → ℤ) : Prop :=
  (∀ e, |d e| ≤ c) ∧ (∀ w, w ≠ 0 → ∃ S : ℤ, S * S = n ∧ walsh d w ≡ S [ZMOD f]) ∧
    (∃ S : ℤ, S * S = s2 ∧ walsh d 0 ≡ S [ZMOD f]) ∧ (par = true → Even (∑ e, d e))

/-! ### The check on squares -/

/-- `a ≡ ±rt (mod f)`. -/
def congPM (f rt : ℕ) (a : ℤ) : Bool := (a - rt) % f == 0 || (a + rt) % f == 0

/-- The values `a ∈ [−B, B]` with `a ≡ π (mod 2)` and `a ≡ ±rt (mod f)`. -/
def allowed (B f rt π : ℕ) : List ℤ :=
  ((List.range (2 * B + 1)).map fun i : ℕ => (i : ℤ) - B).filter fun a =>
    a % 2 == (π : ℤ) && congPM f rt a

/-- One more square: the bitmask of `x + a²` for `x ∈ M`, `a ∈ A`. -/
def stepMask (A : List ℤ) (M : ℕ) : ℕ := A.foldr (fun a acc => acc ||| (M <<< (a * a).toNat)) 0

/-- The sums of `j` squares of `A`, as a bitmask. -/
def reach (A : List ℤ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => stepMask A (reach A j)

/-- Some `a₀` and sum `T` of `2^r − 1` squares, all of parity `π`, give `a₀² + T = 2^r Q` with
`Q ≤ 2^r c²` and `Q ≡ a₀ (mod 2)`. -/
def sqBad (r c f rt rt0 π : ℕ) : Bool :=
  (allowed (2 ^ r * c) f rt0 π).any fun a0 =>
    (List.range ((2 ^ r - 1) * ((2 ^ r * c) * (2 ^ r * c)) + 1)).any fun T =>
      (reach (allowed (2 ^ r * c) f rt π) (2 ^ r - 1)).testBit T &&
        ((a0 * a0).toNat + T) % 2 ^ r == 0 &&
        decide (((a0 * a0).toNat + T) / 2 ^ r ≤ 2 ^ r * (c * c)) &&
        ((((a0 * a0).toNat + T) / 2 ^ r : ℕ) - a0) % 2 == 0

/-- No parity class (only the even one when `par`) passes `sqBad`. -/
def sqCheck (r c f rt rt0 : ℕ) (par : Bool) : Bool :=
  !sqBad r c f rt rt0 0 && (par || !sqBad r c f rt rt0 1)

theorem testBit_stepMask {A : List ℤ} {M x : ℕ} {a : ℤ} (ha : a ∈ A) (hx : M.testBit x = true) :
    (stepMask A M).testBit (x + (a * a).toNat) = true := by
  induction A with
  | nil => simp at ha
  | cons b A ih =>
    simp only [stepMask, List.foldr_cons] at ih ⊢
    rw [Nat.testBit_or]
    rcases List.mem_cons.1 ha with rfl | h
    · simp [Nat.testBit_shiftLeft, hx]
    · simp [ih h]

theorem testBit_reach {ι : Type*} (A : List ℤ) (g : ι → ℤ) (s : Finset ι)
    (hg : ∀ i ∈ s, g i ∈ A) : (reach A s.card).testBit (∑ i ∈ s, (g i * g i).toNat) = true := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [reach]
  | insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, Finset.sum_insert ha, reach, add_comm]
    exact testBit_stepMask (hg a (Finset.mem_insert_self a s))
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

theorem congPM_of {f rt : ℕ} {a : ℤ} (hc : ∃ S : ℤ, S * S = rt * rt ∧ a ≡ S [ZMOD f]) :
    congPM f rt a = true := by
  obtain ⟨S, hS, haS⟩ := hc
  rcases mul_self_eq_mul_self_iff.1 hS with rfl | rfl
  · have h : (a - rt) % f = 0 := Int.emod_eq_zero_of_dvd haS.symm.dvd
    simp [congPM, h]
  · have h : (a + rt) % f = 0 :=
      Int.emod_eq_zero_of_dvd (by simpa [sub_neg_eq_add] using haS.symm.dvd)
    simp [congPM, h]

theorem mem_range_map {B : ℕ} {a : ℤ} (hB : |a| ≤ B) :
    a ∈ (List.range (2 * B + 1)).map fun i : ℕ => (i : ℤ) - B := by
  obtain ⟨h1, h2⟩ := abs_le.1 hB
  have ht := Int.toNat_of_nonneg (show 0 ≤ a + B by omega)
  refine List.mem_map.2 ⟨(a + B).toNat, List.mem_range.2 ?_, ?_⟩
  · omega
  · omega

theorem mem_allowed {B f rt π : ℕ} {a : ℤ} (hB : |a| ≤ B) (hπ : a % 2 = π)
    (hc : ∃ S : ℤ, S * S = rt * rt ∧ a ≡ S [ZMOD f]) : a ∈ allowed B f rt π := by
  rw [allowed, List.mem_filter]
  exact ⟨mem_range_map hB, by simp [hπ, congPM_of hc]⟩

theorem two_dvd_mul_self_sub (x : ℤ) : (2 : ℤ) ∣ x * x - x := by
  rcases Int.even_or_odd x with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact ⟨2 * j * j - j, by ring⟩
  · exact ⟨2 * j * j + j, by ring⟩

/-- `sqCheck` rules out every `d` meeting `FibreOK`. -/
theorem false_of_sqCheck {r c f rt rt0 : ℕ} {par : Bool} (h : sqCheck r c f rt rt0 par = true)
    {d : (Fin r → ZMod 2) → ℤ} (hd : FibreOK r c f ((rt : ℤ) * rt) ((rt0 : ℤ) * rt0) par d) :
    False := by
  classical
  obtain ⟨hbox, hw, h0, hpar⟩ := hd
  have hN : 0 < 2 ^ r := Nat.two_pow_pos r
  set π := ((∑ e, d e) % 2).toNat with hπdef
  have hπ2 : ((∑ e, d e) % 2) = (π : ℤ) :=
    (Int.toNat_of_nonneg (Int.emod_nonneg _ two_ne_zero)).symm
  have hπ (w : Fin r → ZMod 2) : walsh d w % 2 = (π : ℤ) := by
    rw [walsh_modEq_two, hπ2]
  have hB (w : Fin r → ZMod 2) : |walsh d w| ≤ ((2 ^ r * c : ℕ) : ℤ) := by
    push_cast; exact abs_walsh_le d hbox w
  have hmem0 : walsh d 0 ∈ allowed (2 ^ r * c) f rt0 π := mem_allowed (hB 0) (hπ 0) h0
  set s := (Finset.univ : Finset (Fin r → ZMod 2)).erase 0 with hs
  have hcard : s.card = 2 ^ r - 1 := by
    simp [s, Finset.card_erase_of_mem, ZMod.card]
  have hreach := testBit_reach (allowed (2 ^ r * c) f rt π) (walsh d) s
    (fun w hw' => mem_allowed (hB w) (hπ w) (hw w (Finset.ne_of_mem_erase hw')))
  rw [hcard] at hreach
  set T := ∑ w ∈ s, (walsh d w * walsh d w).toNat with hT
  have hTint : (T : ℤ) = ∑ w ∈ s, walsh d w * walsh d w := by
    rw [hT, Nat.cast_sum]
    exact Finset.sum_congr rfl fun w _ => Int.toNat_of_nonneg (mul_self_nonneg _)
  have hTle : T ≤ (2 ^ r - 1) * ((2 ^ r * c) * (2 ^ r * c)) := by
    rw [← hcard, hT]
    refine Finset.sum_le_card_nsmul _ _ _ fun w _ => ?_
    have h1 := abs_le.1 (hB w)
    have h2 : walsh d w * walsh d w ≤ ((2 ^ r * c : ℕ) : ℤ) * ((2 ^ r * c : ℕ) : ℤ) := by
      nlinarith
    have h3 := Int.toNat_of_nonneg (mul_self_nonneg (walsh d w))
    zify
    push_cast at h2 ⊢
    omega
  set Q := ∑ e, d e * d e with hQ
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun e _ => mul_self_nonneg _
  have hpars := sum_walsh_sq d
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), ← hs, ← hTint, ← hQ] at hpars
  have hQle : Q ≤ 2 ^ r * (c * c) := by
    calc Q ≤ ∑ _e : Fin r → ZMod 2, ((c : ℤ) * c) := Finset.sum_le_sum fun e _ => by
          have := abs_le.1 (hbox e); nlinarith
      _ = 2 ^ r * (c * c) := by simp [ZMod.card]
  have hQpar : (2 : ℤ) ∣ Q - walsh d 0 := by
    rw [walsh_zero, hQ, ← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun e _ => two_dvd_mul_self_sub _
  have ha0 := Int.toNat_of_nonneg (mul_self_nonneg (walsh d 0))
  have hQt := Int.toNat_of_nonneg hQ0
  have hsum : (walsh d 0 * walsh d 0).toNat + T = 2 ^ r * Q.toNat := by
    zify; rw [ha0, hQt]; linarith
  have hbad : sqBad r c f rt rt0 π = true := by
    simp only [sqBad, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      List.mem_range]
    refine ⟨walsh d 0, hmem0, T, by omega, ⟨⟨⟨hreach, ?_⟩, ?_⟩, ?_⟩⟩
    · rw [hsum, Nat.mul_mod_right]
    · rw [hsum, Nat.mul_div_cancel_left _ hN]; zify; rw [hQt]; linarith
    · rw [hsum, Nat.mul_div_cancel_left _ hN, hQt]
      exact Int.emod_eq_zero_of_dvd hQpar
  simp only [sqCheck, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at h
  have hπlt : π < 2 := by omega
  interval_cases hπv : π
  · rw [hbad] at h; exact absurd h.1 (by decide)
  · rcases h.2 with hp | hp
    · obtain ⟨j, hj⟩ := hpar hp
      omega
    · rw [hbad] at hp; exact absurd hp (by decide)

/-! ### The exact check for `r = 2` -/

/-- The four conditions and the parity at `d = (x₀, x₁, x₂, x₃)` on `![0,0], ![0,1], ![1,0],
![1,1]`. -/
def exact2Ok (f rt rt0 : ℕ) (par : Bool) (x0 x1 x2 x3 : ℤ) : Bool :=
  congPM f rt0 (x0 + x1 + x2 + x3) && congPM f rt (x0 - x1 + x2 - x3) &&
    congPM f rt (x0 + x1 - x2 - x3) && congPM f rt (x0 - x1 - x2 + x3) &&
    (!par || (x0 + x1 + x2 + x3) % 2 == 0)

/-- No `d ∈ [−c, c]^4` passes `exact2Ok`. -/
def exact2Check (c f rt rt0 : ℕ) (par : Bool) : Bool :=
  ((List.range (2 * c + 1)).map fun i : ℕ => (i : ℤ) - c).all fun x0 =>
  ((List.range (2 * c + 1)).map fun i : ℕ => (i : ℤ) - c).all fun x1 =>
  ((List.range (2 * c + 1)).map fun i : ℕ => (i : ℤ) - c).all fun x2 =>
  ((List.range (2 * c + 1)).map fun i : ℕ => (i : ℤ) - c).all fun x3 =>
    !exact2Ok f rt rt0 par x0 x1 x2 x3

theorem walsh_two (d : (Fin 2 → ZMod 2) → ℤ) (w : Fin 2 → ZMod 2) :
    walsh d w = bitSign (dot w ![0, 0]) * d ![0, 0] + bitSign (dot w ![0, 1]) * d ![0, 1] +
      bitSign (dot w ![1, 0]) * d ![1, 0] + bitSign (dot w ![1, 1]) * d ![1, 1] := by
  have huniv : (Finset.univ : Finset (Fin 2 → ZMod 2)) =
      {![0, 0], ![0, 1], ![1, 0], ![1, 1]} := by decide
  rw [walsh, huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- `exact2Check` rules out every `d` meeting `FibreOK` for `r = 2`. -/
theorem false_of_exact2Check {c f rt rt0 : ℕ} {par : Bool}
    (h : exact2Check c f rt rt0 par = true) {d : (Fin 2 → ZMod 2) → ℤ}
    (hd : FibreOK 2 c f ((rt : ℤ) * rt) ((rt0 : ℤ) * rt0) par d) : False := by
  obtain ⟨hbox, hw, h0, hpar⟩ := hd
  have s00 : bitSign (dot ![0, 0] ![0, 0]) = 1 ∧ bitSign (dot ![0, 0] ![0, 1]) = 1 ∧
      bitSign (dot ![0, 0] ![1, 0]) = 1 ∧ bitSign (dot ![0, 0] ![1, 1]) = 1 := by decide
  have s01 : bitSign (dot ![0, 1] ![0, 0]) = 1 ∧ bitSign (dot ![0, 1] ![0, 1]) = -1 ∧
      bitSign (dot ![0, 1] ![1, 0]) = 1 ∧ bitSign (dot ![0, 1] ![1, 1]) = -1 := by decide
  have s10 : bitSign (dot ![1, 0] ![0, 0]) = 1 ∧ bitSign (dot ![1, 0] ![0, 1]) = 1 ∧
      bitSign (dot ![1, 0] ![1, 0]) = -1 ∧ bitSign (dot ![1, 0] ![1, 1]) = -1 := by decide
  have s11 : bitSign (dot ![1, 1] ![0, 0]) = 1 ∧ bitSign (dot ![1, 1] ![0, 1]) = -1 ∧
      bitSign (dot ![1, 1] ![1, 0]) = -1 ∧ bitSign (dot ![1, 1] ![1, 1]) = 1 := by decide
  have w00 := walsh_two d ![0, 0]
  have w01 := walsh_two d ![0, 1]
  have w10 := walsh_two d ![1, 0]
  have w11 := walsh_two d ![1, 1]
  rw [s00.1, s00.2.1, s00.2.2.1, s00.2.2.2] at w00
  rw [s01.1, s01.2.1, s01.2.2.1, s01.2.2.2] at w01
  rw [s10.1, s10.2.1, s10.2.2.1, s10.2.2.2] at w10
  rw [s11.1, s11.2.1, s11.2.2.1, s11.2.2.2] at w11
  have hz : (![0, 0] : Fin 2 → ZMod 2) = 0 := by decide
  have hok : exact2Ok f rt rt0 par (d ![0, 0]) (d ![0, 1]) (d ![1, 0]) (d ![1, 1]) = true := by
    simp only [exact2Ok, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · have := congPM_of h0; rw [← hz, w00] at this; simpa using this
    · have := congPM_of (hw ![0, 1] (by decide)); rw [w01] at this
      simpa [sub_eq_add_neg] using this
    · have := congPM_of (hw ![1, 0] (by decide)); rw [w10] at this
      simpa [sub_eq_add_neg] using this
    · have := congPM_of (hw ![1, 1] (by decide)); rw [w11] at this
      simpa [sub_eq_add_neg] using this
    · cases par
      · exact Or.inl rfl
      · right
        have hs := walsh_zero d
        rw [← hz, w00] at hs
        obtain ⟨j, hj⟩ := hpar rfl
        omega
  simp only [exact2Check, List.all_eq_true] at h
  have := h (d ![0, 0]) (mem_range_map (hbox ![0, 0])) (d ![0, 1]) (mem_range_map (hbox ![0, 1]))
    (d ![1, 0]) (mem_range_map (hbox ![1, 0])) (d ![1, 1]) (mem_range_map (hbox ![1, 1]))
  rw [hok] at this
  exact absurd this (by decide)

end SignedDifferenceSets.FixedFibre

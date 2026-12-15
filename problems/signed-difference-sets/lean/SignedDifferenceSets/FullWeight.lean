module

public import SignedDifferenceSets.Moments
public import SignedDifferenceSets.Symmetry

/-!
# G6 angle D: `k = v − 1`, the minus set is fixed by doubling (R76)

An SDS `(v, v − 1, λ)` on a group of odd order, translated so its zero sits at `0`, is
`D = G − [0] − 2E` with `E` its minus set, `t = |E|`, `ΣD = v − 1 − 2t`. Its autocorrelation at
`g ≠ 0` reads `2(e(g) + e(−g)) + 4N(g) = β`, `β = λ − v + 2 + 4t`, `N(g) = #{x ∈ E : x + g ∈ E}`
(`autocorr_eq`). If `4 ∣ λ − v + 2`, `E = −E` and `e(g) + N(g) = β/4`; pairing `a ↦ 2y − a`
gives `N(2y) ≡ e(y)` mod 2, so `e(y) + e(2y) ≡ β/4` (D2, `FullWeight.parity`). With `β/4` odd,
`e(2y) = 1 − e(y)` off `0` forces `2t = v − 1` (`not_hasSDS_of_d2`). With `β/4 = 2` (the
`(243, 242, 161)` rows, D3), `E` is closed under doubling and `N ≤ 2`; an element of order 9 or 27
in `E` gives three pairs at one difference (`not_hasSDS_of_d3`).
-/

@[expose] public section

namespace SignedDifferenceSets

namespace FullWeight

variable {G : Type}

/-- The minus set's indicator. -/
def e (D : G → SignType) (x : G) : ℤ := if D x = -1 then 1 else 0

theorem e_mem (D : G → SignType) (x : G) : e D x = 0 ∨ e D x = 1 := by
  unfold e
  by_cases h : D x = -1
  · exact Or.inr (ite_eq_left h)
  · exact Or.inl (ite_eq_right h)

theorem e_mul_self (D : G → SignType) (x : G) : e D x * e D x = e D x := by
  rcases e_mem D x with h | h <;> rw [h] <;> norm_num

variable [AddCommGroup G]

/-- `#{x ∈ E : x + g ∈ E}`. -/
def N [Fintype G] (D : G → SignType) (g : G) : ℤ := ∑ x, e D x * e D (x + g)

theorem N_nonneg_term (D : G → SignType) (x g : G) : 0 ≤ e D x * e D (x + g) := by
  rcases e_mem D x with h | h <;> rcases e_mem D (x + g) with h' | h' <;> rw [h, h'] <;> norm_num

/-- `m • x = (m % M) • x` when `M • x = 0`. -/
theorem nsmul_mod {M : ℕ} {x : G} (hx : M • x = 0) (m : ℕ) : m • x = (m % M) • x := by
  conv_lhs => rw [← Nat.mod_add_div m M]
  rw [add_nsmul, mul_nsmul, hx, nsmul_zero, add_zero]

/-- In a group of odd order, `2x = 0` only at `0`. -/
theorem eq_zero_of_two_nsmul [Fintype G] (hodd : Odd (Fintype.card G)) {x : G} (h : 2 • x = 0) :
    x = 0 := by
  have h1 : addOrderOf x ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero h
  have h2 : addOrderOf x ∣ Fintype.card G := addOrderOf_dvd_card
  have h3 : addOrderOf x = 1 := by
    rcases (Nat.dvd_prime Nat.prime_two).1 h1 with h' | h'
    · exact h'
    · rw [h'] at h2
      exact absurd (Nat.odd_iff.1 hodd) (by omega)
  exact AddMonoid.addOrderOf_eq_one_iff.1 h3

theorem two_nsmul_injective [Fintype G] (hodd : Odd (Fintype.card G)) :
    Function.Injective fun x : G => 2 • x := by
  intro x y hxy
  have h : 2 • (x - y) = 0 := by
    rw [nsmul_sub]
    exact sub_eq_zero.2 hxy
  exact sub_eq_zero.1 (eq_zero_of_two_nsmul hodd h)

/-- Doubling permutes `G`. -/
theorem sum_two_nsmul [Fintype G] (hodd : Odd (Fintype.card G)) (f : G → ℤ) :
    ∑ y, f (2 • y) = ∑ y, f y :=
  Fintype.sum_bijective _ ((two_nsmul_injective hodd).bijective_of_finite) _ _ fun _ => rfl

variable [Fintype G] {lam : ℤ} {D : G → SignType}

/-- Off `0` the set is a full sign vector: `D = 1 − [x = 0] − 2e`. -/
theorem coe_eq [DecidableEq G] (hD : IsSDS (Fintype.card G - 1) lam D) (h0 : D 0 = 0) (x : G) :
    (D x : ℤ) = 1 - (if x = 0 then 1 else 0) - 2 * e D x := by
  by_cases hx : x = 0
  · subst hx
    simp [h0, e]
  · have hsub : Finset.univ.filter (fun y => D y ≠ 0) ⊆ Finset.univ.erase 0 := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact Finset.mem_erase.2 ⟨fun h => hy (h ▸ h0), Finset.mem_univ _⟩
    have heq := Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hD.1])
    have hx' : x ∈ Finset.univ.filter (fun y => D y ≠ 0) := by
      rw [heq]
      exact Finset.mem_erase.2 ⟨hx, Finset.mem_univ _⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx'
    rw [ite_eq_right hx]
    unfold e
    cases hd : D x
    · exact absurd hd hx'
    · simp
    · simp

/-- `ΣD = v − 1 − 2t`. -/
theorem sum_eq (hD : IsSDS (Fintype.card G - 1) lam D) (h0 : D 0 = 0) :
    ∑ x, (D x : ℤ) = Fintype.card G - 1 - 2 * ∑ x, e D x := by
  classical
  rw [Finset.sum_congr rfl fun x _ => coe_eq hD h0 x, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp

/-- The autocorrelation at `g ≠ 0` through `e` and `N`. -/
theorem autocorr_eq (hD : IsSDS (Fintype.card G - 1) lam D) (h0 : D 0 = 0) {g : G}
    (hg : g ≠ 0) :
    lam = Fintype.card G - 2 - 4 * ∑ x, e D x + 2 * e D g + 2 * e D (-g) + 4 * N D g := by
  classical
  rw [← hD.2 g hg]
  have hx : ∀ x, (D x : ℤ) * D (x + g) =
      1 - (if x = 0 then 1 else 0) - (if x + g = 0 then 1 else 0) +
        (if x = 0 then 1 else 0) * (if x + g = 0 then 1 else 0) - 2 * e D (x + g) +
        2 * ((if x = 0 then 1 else 0) * e D (x + g)) - 2 * e D x +
        2 * (e D x * (if x + g = 0 then 1 else 0)) + 4 * (e D x * e D (x + g)) := by
    intro x
    rw [coe_eq hD h0 x, coe_eq hD h0 (x + g)]
    ring
  have s0 : ∑ x : G, (if x = 0 then (1 : ℤ) else 0) = 1 := by simp
  have s6 : ∑ _x : G, (1 : ℤ) = Fintype.card G := by simp
  have s1 : ∑ x : G, (if x + g = 0 then (1 : ℤ) else 0) = 1 :=
    (Fintype.sum_equiv (Equiv.addRight g) (fun x => if x + g = 0 then (1 : ℤ) else 0)
      (fun x => if x = 0 then 1 else 0) fun _ => rfl).trans s0
  have s2 : ∑ x : G, ((if x = 0 then (1 : ℤ) else 0) * (if x + g = 0 then 1 else 0)) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx0 : x = 0
    · subst hx0
      rw [ite_eq_left rfl, ite_eq_right (show ¬ (0 : G) + g = 0 by simpa using hg), mul_zero]
    · rw [ite_eq_right hx0, zero_mul]
  have s3 : ∑ x, e D (x + g) = ∑ x, e D x :=
    Fintype.sum_equiv (Equiv.addRight g) _ _ fun _ => rfl
  have s4 : ∑ x : G, ((if x = 0 then (1 : ℤ) else 0) * e D (x + g)) = e D g := by
    rw [Finset.sum_eq_single (0 : G) (fun b _ hb => by rw [ite_eq_right hb, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl, one_mul, zero_add]
  have s5 : ∑ x : G, (e D x * (if x + g = 0 then (1 : ℤ) else 0)) = e D (-g) := by
    rw [Finset.sum_eq_single (-g)
      (fun b _ hb => by rw [ite_eq_right (fun h => hb (eq_neg_of_add_eq_zero_left h)), mul_zero])
      (fun h => absurd (Finset.mem_univ _) h), ite_eq_left (neg_add_cancel g), mul_one]
  rw [Finset.sum_congr rfl fun x _ => hx x]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, s0, s1, s2, s3, s4,
    s5, s6]
  unfold N
  ring

/-- With `4 ∣ λ − v + 2`, `E = −E`. -/
theorem e_neg (hD : IsSDS (Fintype.card G - 1) lam D) (h0 : D 0 = 0)
    (h4 : (4 : ℤ) ∣ lam - Fintype.card G + 2) (g : G) : e D (-g) = e D g := by
  by_cases hg : g = 0
  · subst hg
    rw [neg_zero]
  have ha := autocorr_eq hD h0 hg
  obtain ⟨q, hq⟩ := h4
  have h2 : (2 : ℤ) ∣ e D g + e D (-g) := ⟨q + ∑ x, e D x - N D g, by linarith⟩
  rcases e_mem D g with h1 | h1 <;> rcases e_mem D (-g) with h2' | h2' <;>
    rw [h1, h2'] at h2 ⊢ <;> norm_num at h2

/-- With `4 ∣ λ − v + 2`, `4(e(g) + N(g)) = β`. -/
theorem e_add_N (hD : IsSDS (Fintype.card G - 1) lam D) (h0 : D 0 = 0)
    (h4 : (4 : ℤ) ∣ lam - Fintype.card G + 2) {g : G} (hg : g ≠ 0) :
    4 * (e D g + N D g) = lam - Fintype.card G + 2 + 4 * ∑ x, e D x := by
  have ha := autocorr_eq hD h0 hg
  rw [e_neg hD h0 h4] at ha
  linarith

/-- Pairing `a ↦ 2y − a`: `N(2y) ≡ e(y)` mod 2. -/
theorem two_dvd_N_sub (hodd : Odd (Fintype.card G)) (hD : IsSDS (Fintype.card G - 1) lam D)
    (h0 : D 0 = 0) (h4 : (4 : ℤ) ∣ lam - Fintype.card G + 2) (y : G) :
    (2 : ℤ) ∣ N D (2 • y) - e D y := by
  classical
  have hN : N D (2 • y) = ∑ b, e D (y + b) * e D (y - b) := by
    unfold N
    refine (Fintype.sum_equiv (Equiv.subRight y) (fun b => e D (y + b) * e D (y - b))
      (fun x => e D x * e D (x + 2 • y)) fun b => ?_).symm
    change e D (y + b) * e D (y - b) = e D (b - y) * e D (b - y + 2 • y)
    rw [show b - y + 2 • y = y + b by rw [two_nsmul]; abel, show b - y = -(y - b) by abel,
      e_neg hD h0 h4, mul_comm]
  have hsplit : ∀ b, e D (y + b) * e D (y - b) =
      (if b = 0 then e D (y + b) * e D (y - b) else 0) +
        (if b = 0 then 0 else e D (y + b) * e D (y - b)) := by
    intro b
    by_cases hb : b = 0
    · rw [ite_eq_left hb, ite_eq_left hb, add_zero]
    · rw [ite_eq_right hb, ite_eq_right hb, zero_add]
  have hev : ((∑ b, (if b = 0 then 0 else e D (y + b) * e D (y - b)) : ℤ) : ZMod 2) = 0 := by
    rw [Int.cast_sum]
    refine Finset.sum_ninvolution (fun b => -b) (fun b => ?_) (fun b hb hbb => ?_)
      (fun b => Finset.mem_univ _) (fun b => neg_neg b)
    · by_cases hb : b = 0
      · subst hb
        rw [neg_zero, ite_eq_left rfl, Int.cast_zero, add_zero]
      · rw [ite_eq_right hb, ite_eq_right (neg_ne_zero.2 hb), sub_neg_eq_add, ← sub_eq_add_neg,
          mul_comm (e D (y - b)), ← Int.cast_add, ← two_mul, Int.cast_mul]
        exact mul_eq_zero_of_left (by decide) _
    · apply hb
      have hb0 : b = 0 := eq_zero_of_two_nsmul hodd (by
        rw [two_nsmul]
        nth_rewrite 1 [← hbb]
        exact neg_add_cancel b)
      rw [ite_eq_left hb0, Int.cast_zero]
  have hev' : (2 : ℤ) ∣ ∑ b, (if b = 0 then 0 else e D (y + b) * e D (y - b)) := by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 hev
  rw [hN, Finset.sum_congr rfl fun b _ => hsplit b, Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ (0 : G), ite_eq_left (Finset.mem_univ _), add_zero, sub_zero,
    e_mul_self, add_sub_cancel_left]
  exact hev'

/-- D2: `e(y) + e(2y) ≡ β/4` mod 2 off `0`. -/
theorem parity (hodd : Odd (Fintype.card G)) (hD : IsSDS (Fintype.card G - 1) lam D)
    (h0 : D 0 = 0) (h4 : (4 : ℤ) ∣ lam - Fintype.card G + 2) {y : G} (hy : y ≠ 0) :
    (2 : ℤ) ∣ e D y + e D (2 • y) - (lam - Fintype.card G + 2 + 4 * ∑ x, e D x) / 4 := by
  have h2y : 2 • y ≠ 0 := fun h => hy (eq_zero_of_two_nsmul hodd h)
  have hb := e_add_N hD h0 h4 h2y
  obtain ⟨t, ht⟩ := two_dvd_N_sub hodd hD h0 h4 y
  rw [← hb, Int.mul_ediv_cancel_left _ (by norm_num : (4 : ℤ) ≠ 0)]
  exact ⟨-t, by linarith⟩

/-- Every SDS `(v, v − 1, λ)` has a zero. -/
theorem exists_zero (hD : IsSDS (Fintype.card G - 1) lam D) (hv : 0 < Fintype.card G) :
    ∃ z, D z = 0 := by
  by_contra h
  have hall : (Finset.univ.filter fun x => D x ≠ 0) = Finset.univ :=
    Finset.filter_true_of_mem fun x _ hx => h ⟨x, hx⟩
  have h1 := hD.1
  rw [hall, Finset.card_univ] at h1
  omega

/-- A normalized SDS `(v, v − 1, λ)`: zero at `0` and a chosen sign sum. -/
theorem exists_normalized (hD₀ : IsSDS (Fintype.card G - 1) lam D) :
    ∃ D' : G → SignType, IsSDS (Fintype.card G - 1) lam D' ∧ D' 0 = 0 ∧
      0 ≤ ∑ x, (D' x : ℤ) := by
  classical
  obtain ⟨z, hz⟩ := exists_zero hD₀ Fintype.card_pos
  have hT : IsSDS (Fintype.card G - 1) lam (fun x => D (x + z)) := hD₀.translate z
  by_cases hs : 0 ≤ ∑ x, (D (x + z) : ℤ)
  · exact ⟨_, hT, by simp [hz], hs⟩
  · refine ⟨_, hT.neg, by simp [hz], ?_⟩
    simp only [SignType.coe_neg, Finset.sum_neg_distrib]
    linarith

/-- `(ΣD)² = k + λ(v − 1)`. -/
theorem sum_sq (hD : IsSDS (Fintype.card G - 1) lam D) :
    (∑ x, (D x : ℤ)) ^ 2 = ((Fintype.card G - 1 : ℕ) : ℤ) + lam * (Fintype.card G - 1) := by
  classical
  have hsq := hD.sum_contract_sq (AddMonoidHom.id G) Function.surjective_id (c := 1)
    (by rw [one_mul])
  have hsumc : ∑ y, contract (AddMonoidHom.id G) D y = ∑ x, (D x : ℤ) :=
    sum_fibre (AddMonoidHom.id G) fun x => (D x : ℤ)
  rw [hsumc, Nat.cast_one, one_mul] at hsq
  exact hsq

end FullWeight

open FullWeight

/-- D2 for `k = v − 1`, `v` odd, `4 ∣ λ − v + 2`: no SDS when every `t` with
`(v − 1 − 2t)² = k + λ(v − 1)` has `β/4` odd and `2t ≠ v − 1`. -/
theorem not_hasSDS_of_d2 {G : Type} [AddCommGroup G] [Fintype G] {lam : ℤ}
    (hodd : Odd (Fintype.card G)) (h4 : (4 : ℤ) ∣ lam - Fintype.card G + 2)
    (hkill : ∀ t : ℕ, t ≤ Fintype.card G →
      ((Fintype.card G : ℤ) - 1 - 2 * t) ^ 2 =
        ((Fintype.card G - 1 : ℕ) : ℤ) + lam * (Fintype.card G - 1) →
      ¬ (2 : ℤ) ∣ (lam - Fintype.card G + 2 + 4 * t) / 4 ∧ 2 * t ≠ Fintype.card G - 1) :
    ¬ HasSDS G (Fintype.card G - 1) lam := by
  classical
  rintro ⟨D₀, hD₀⟩
  have hv : 0 < Fintype.card G := Fintype.card_pos
  obtain ⟨D, hD, h0, -⟩ := exists_normalized hD₀
  have he0 : e D 0 = 0 := by simp [e, h0]
  have ht0 : 0 ≤ ∑ x, e D x :=
    Finset.sum_nonneg fun x _ => by rcases e_mem D x with h | h <;> simp [h]
  have htle : ∑ x, e D x ≤ Fintype.card G := by
    have : ∑ x, e D x ≤ ∑ _x : G, (1 : ℤ) :=
      Finset.sum_le_sum fun x _ => by rcases e_mem D x with h | h <;> simp [h]
    simpa using this
  obtain ⟨tn, htn⟩ : ∃ tn : ℕ, ∑ x, e D x = tn :=
    ⟨(∑ x, e D x).toNat, (Int.toNat_of_nonneg ht0).symm⟩
  have hsq := sum_sq hD
  rw [sum_eq hD h0, htn] at hsq
  obtain ⟨hodd4, hne⟩ := hkill tn (by omega) hsq
  apply hne
  -- `β/4` odd: `e(2y) = 1 − e(y)` off `0`
  have hflip : ∀ y : G, e D (2 • y) = 1 - e D y - (if y = 0 then 1 else 0) := by
    intro y
    by_cases hy : y = 0
    · subst hy
      rw [smul_zero, he0, ite_eq_left rfl]
      ring
    rw [ite_eq_right hy]
    have hp := parity hodd hD h0 h4 hy
    rw [htn] at hp
    rcases e_mem D y with h1 | h1 <;> rcases e_mem D (2 • y) with h2 | h2 <;> rw [h1, h2] at hp ⊢
    · exact absurd (by simpa using hp) hodd4
    · norm_num
    · norm_num
    · exact absurd (by
        have := dvd_sub (dvd_refl (2 : ℤ)) hp
        simpa using this) hodd4
  have h2 := sum_two_nsmul hodd (e D)
  rw [Finset.sum_congr rfl fun y _ => hflip y, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    htn] at h2
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, ite_eq_left] at h2
  omega

/-- D3: no SDS `(243, 242, 161)` on a group of exponent dividing 27 with an element of order
at least 9. -/
theorem not_hasSDS_of_d3 {G : Type} [AddCommGroup G] [Fintype G]
    (hcard : Fintype.card G = 243) (hexp : ∀ x : G, 27 • x = 0) (hy : ∃ y : G, 3 • y ≠ 0) :
    ¬ HasSDS G 242 161 := by
  classical
  rintro ⟨D₀, hD₀⟩
  have hodd : Odd (Fintype.card G) := by rw [hcard]; decide
  have h242 : (242 : ℕ) = Fintype.card G - 1 := by rw [hcard]
  rw [h242] at hD₀
  obtain ⟨D, hD, h0, hpos⟩ := exists_normalized hD₀
  have hsq := sum_sq hD
  rw [sum_eq hD h0, hcard] at hsq
  rw [sum_eq hD h0, hcard] at hpos
  have ht : ∑ x, e D x = 22 := by
    push_cast at hsq hpos
    nlinarith [sq_nonneg (∑ x, e D x - 22), sq_nonneg (∑ x, e D x - 220)]
  have h4 : (4 : ℤ) ∣ 161 - Fintype.card G + 2 := by rw [hcard]; norm_num
  have hEN : ∀ g : G, g ≠ 0 → e D g + N D g = 2 := by
    intro g hg
    have := e_add_N hD h0 h4 hg
    rw [ht, hcard] at this
    push_cast at this
    linarith
  have hdbl : ∀ y : G, e D (2 • y) = e D y := by
    intro y
    by_cases hy0 : y = 0
    · subst hy0
      rw [smul_zero]
    have hp := parity hodd hD h0 h4 hy0
    rw [ht, hcard] at hp
    norm_num at hp
    rcases e_mem D y with h1 | h1 <;> rcases e_mem D (2 • y) with h2 | h2 <;> rw [h1, h2] at hp ⊢
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
  have hpow : ∀ z : G, e D z = 1 → ∀ t : ℕ, e D ((2 ^ t) • z) = 1 := by
    intro z hz t
    induction t with
    | zero => rw [pow_zero, one_nsmul]; exact hz
    | succ t ih => rw [pow_succ, mul_nsmul, hdbl, ih]
  have hz0 : ∀ z : G, 3 • z ≠ 0 → z ≠ 0 := fun z h hz => h (by rw [hz, smul_zero])
  have h2z : ∀ z : G, z ≠ 0 → 2 • z ≠ 0 := fun z hz h => hz (eq_zero_of_two_nsmul hodd h)
  -- an element of the minus set of order at least 9
  obtain ⟨y, hy3⟩ := hy
  obtain ⟨z, hz, hz3⟩ : ∃ z, e D z = 1 ∧ 3 • z ≠ 0 := by
    have hNy := hEN y (hz0 y hy3)
    have hNpos : 0 < N D y := by
      rcases e_mem D y with h | h <;> rw [h] at hNy <;> linarith
    obtain ⟨x, -, hx⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ)
      (f := fun _ => (0 : ℤ)) (g := fun x => e D x * e D (x + y)) (by simpa [N] using hNpos)
    have hx1 : e D x = 1 ∧ e D (x + y) = 1 := by
      rcases e_mem D x with h | h <;> rcases e_mem D (x + y) with h' | h' <;> rw [h, h'] at hx <;>
        norm_num at hx
      exact ⟨h, h'⟩
    by_cases hx3 : 3 • x = 0
    · refine ⟨x + y, hx1.2, fun h => hy3 ?_⟩
      rw [nsmul_add, hx3, zero_add] at h
      exact h
    · exact ⟨x, hx1.1, hx3⟩
  -- three pairs at one difference
  have hthree : ∀ g : G, g ≠ 0 → e D (g + z) = 1 → e D (g + 2 • z) = 1 →
      e D (g + 4 • z) = 1 → False := by
    intro g hg h1 h2 h4'
    have hz' := hz0 z hz3
    have hne1 : z ≠ 2 • z := fun h => hz' (by
      have : 2 • z - z = 0 := by rw [← h, sub_self]
      rwa [two_nsmul, add_sub_cancel_right] at this)
    have hne2 : z ≠ 4 • z := fun h => hz3 (by
      have : 4 • z - z = 0 := by rw [← h, sub_self]
      rw [show (4 : ℕ) = 3 + 1 from rfl, add_nsmul, one_nsmul, add_sub_cancel_right] at this
      exact this)
    have hne3 : 2 • z ≠ 4 • z := fun h => h2z z hz' (by
      have : 4 • z - 2 • z = 0 := by rw [← h, sub_self]
      rw [show (4 : ℕ) = 2 + 2 from rfl, add_nsmul, add_sub_cancel_right] at this
      exact this)
    have hS : ({z, 2 • z, 4 • z} : Finset G) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hS
      (f := fun x => e D x * e D (x + g)) fun x _ _ => N_nonneg_term D x g
    rw [Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_insert (by simp [hne3]),
      Finset.sum_singleton] at hle
    have e2 : e D (2 • z) = 1 := by simpa using hpow z hz 1
    have e4 : e D (4 • z) = 1 := by simpa using hpow z hz 2
    rw [hz, e2, e4, add_comm z g, add_comm (2 • z) g, add_comm (4 • z) g, h1, h2, h4'] at hle
    have := hEN g hg
    have hNle : N D g ≤ 2 := by rcases e_mem D g with h | h <;> rw [h] at this <;> linarith
    unfold N at hNle
    linarith
  have h27 := hexp z
  have hmod : ∀ M a b : ℕ, M • z = 0 → a % M = b % M → a • z = b • z := fun M a b hM hab => by
    rw [nsmul_mod hM a, hab, ← nsmul_mod hM b]
  by_cases h9 : 9 • z = 0
  · -- order 9: the difference `3z`, pairs at `z, 2z, 4z`
    refine hthree (3 • z) hz3 ?_ ?_ ?_
    · rw [← succ_nsmul, hmod 9 (3 + 1) (2 ^ 2) h9 (by norm_num)]
      exact hpow z hz 2
    · rw [← add_nsmul, hmod 9 (3 + 2) (2 ^ 5) h9 (by norm_num)]
      exact hpow z hz 5
    · rw [← add_nsmul, hmod 9 (3 + 4) (2 ^ 4) h9 (by norm_num)]
      exact hpow z hz 4
  · -- order 27: the difference `9z`, pairs at `z, 2z, 4z`
    refine hthree (9 • z) h9 ?_ ?_ ?_
    · rw [← succ_nsmul, hmod 27 (9 + 1) (2 ^ 6) h27 (by norm_num)]
      exact hpow z hz 6
    · rw [← add_nsmul, hmod 27 (9 + 2) (2 ^ 13) h27 (by norm_num)]
      exact hpow z hz 13
    · rw [← add_nsmul, hmod 27 (9 + 4) (2 ^ 8) h27 (by norm_num)]
      exact hpow z hz 8

end SignedDifferenceSets

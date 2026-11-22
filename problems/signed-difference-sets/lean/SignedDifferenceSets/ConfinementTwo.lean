module

public import SignedDifferenceSets.Confinement

/-!
# Confinement (A3 of R78) on `ZMod (2^a w)`, `w` odd

The `p = 2` case of `Confinement`. Let `f : ZMod m → ℤ`, `m = 2^a w`, `w` odd, `gcd(n, w) = 1`,
have autocorrelation `n [g = 0] + μ`, and let `t ≡ 1 (mod w)` with `t^r = 1`, `r` even, lie in the
decomposition group of every prime over `n` on each `ZMod (m / g)`, `g ∣ w`; `S = ∑_(l<r) t^l`.

* (A1 per level, `exists_level_two`) `level_rel` gives `ε^r ζ^(u j S) = 1`, so `ζ^(u j S) = 1`;
  with `κ` the `V`-part of `u j` vanishes and `c κ j = 0` (`s₁ S κ = c κ`); `ε = −1` is
  `ζ^(u m/2)` at odd `u`: `χ_(u t)(f) = ζ^(u y_g) χ_u(f)` with `c y_g = 0`.
* (uniformity, `uniform_two`) as in `uniform`, now `∑_(u odd, level g) ζ^(u z)` is `ℓ_g`, `−ℓ_g` or
  `0` for `z = 0`, `z = m/2` or `2 z ≠ 0` (`sum_level_two`); a decided check on pairs of subsets.
* (A2, A3, `mul_le_two`) a translate `f'` has `χ_(u t)(f') = χ_u(f')` at odd `u`; `Δ(x) =
  f'(x + m/2) − f'(x)` is `t`-invariant and `x + m/2` lies in the `t`-orbit of `x` off `C ∣ x`, so
  `Δ(x) = −Δ(x) = 0`; with values in `{0, ±1}` each coset adds at most `4`: `2 n ≤ 4 #{C ∣ x}`.

`not_hasSDS_of_confineTwoRow` closes a row on `ZMod m` whose `ConfineTwoRow` holds by `decide`.
-/

@[expose] public section

open Finset ComplexConjugate

namespace SignedDifferenceSets

namespace Confinement

variable {m : ℕ} [NeZero m]

/-- `ζ^(m/2) = −1` for `m` even. -/
theorem stdAddChar_half (hm2 : 2 ∣ m) :
    (ZMod.stdAddChar ((m / 2 : ℕ) : ZMod m) : ℂ) = -1 := by
  have h2 : (2 : ZMod m) * ((m / 2 : ℕ) : ZMod m) = 0 := by
    rw [show (2 : ZMod m) = ((2 : ℕ) : ZMod m) by norm_num, ← Nat.cast_mul,
      Nat.mul_div_cancel' hm2, ZMod.natCast_self]
  have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hne : ((m / 2 : ℕ) : ZMod m) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have hlt : m / 2 < m := Nat.div_lt_self hm0 one_lt_two
    have hpos : 0 < m / 2 := Nat.div_pos (Nat.le_of_dvd hm0 hm2) two_pos
    exact absurd (Nat.le_of_dvd hpos h) (not_le.2 hlt)
  have hsq : (ZMod.stdAddChar ((m / 2 : ℕ) : ZMod m) : ℂ) *
      ZMod.stdAddChar ((m / 2 : ℕ) : ZMod m) = 1 := by
    rw [← AddChar.map_add_eq_mul, ← two_mul, h2, AddChar.map_zero_eq_one]
  have h1 : (ZMod.stdAddChar ((m / 2 : ℕ) : ZMod m) : ℂ) ≠ 1 := by
    rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := m)), Ne,
      ZMod.injective_stdAddChar.eq_iff]
    exact hne
  rcases mul_self_eq_one_iff.1 hsq with h | h
  · exact absurd h h1
  · exact h

/-- An odd `u` fixes `m/2`. -/
theorem mul_half_of_odd (hm2 : 2 ∣ m) {u : ZMod m} (hu : ¬ 2 ∣ u.val) :
    u * ((m / 2 : ℕ) : ZMod m) = ((m / 2 : ℕ) : ZMod m) := by
  obtain ⟨b, hb⟩ : ∃ b, u.val = 2 * b + 1 := ⟨u.val / 2, by omega⟩
  have h2 : ((2 : ℕ) : ZMod m) * ((m / 2 : ℕ) : ZMod m) = 0 := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hm2, ZMod.natCast_self]
  rw [← ZMod.natCast_zmod_val u, hb]
  push_cast
  linear_combination (b : ZMod m) * h2

/-! ### A1 at one level, `p = 2` -/

/-- A1 at the level `g ∣ w` for `m = 2^a w`: one `y` with `c y = 0` and
`χ_(u t)(f) = ζ^(u y) χ_u(f)` at every odd `u` with `gcd(u, w) = g`. -/
theorem exists_level_two {f : ZMod m → ℤ} {n : ℕ} {μ : ℤ} (hn : n ≠ 0)
    (hf : ∀ g, ∑ h, f h * f (h + g) = (if g = 0 then (n : ℤ) else 0) + μ)
    {a w r c : ℕ} (ha : 0 < a) (hm : m = 2 ^ a * w) (hw2 : ¬ 2 ∣ w) (t : (ZMod m)ˣ)
    (htr : (t : ZMod m) ^ r = 1) (hr : Even r) {κ s1 s2 : ZMod m}
    (hs1 : s1 * (∑ l ∈ range r, (t : ZMod m) ^ l) * κ = (c : ZMod m) * κ)
    (hs2 : s2 * (∑ l ∈ range r, (t : ZMod m) ^ l) * (1 - κ) = 1 - κ)
    (hhalf : (c : ZMod m) * ((m / 2 : ℕ) : ZMod m) = 0)
    {g : ℕ} (hg : g ∣ w) (hs : ∃ s : ZMod m, s * g * κ = κ)
    (hinert : ∀ r : ℕ, r.Prime → r ∣ n → ∃ a e : ℕ, r ^ a ∣ m / g ∧
      (t : ZMod m).val % (m / g) ≡ r ^ e [MOD m / g / r ^ a]) :
    ∃ y : ZMod m, (c : ZMod m) * y = 0 ∧ ∀ u : ZMod m, ¬ 2 ∣ u.val → Nat.gcd u.val w = g →
      Descent.chi (u * (t : ZMod m)) f = ZMod.stdAddChar (u * y) * Descent.chi u f := by
  classical
  have hw0 : w ≠ 0 := fun h => NeZero.ne m (by rw [hm, h, mul_zero])
  have hm2 : 2 ∣ m := ⟨2 ^ (a - 1) * w, by
    rw [hm, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel ha]⟩
  obtain ⟨ε, j, hε, hrel0⟩ := level_rel hn hf Nat.prime_two ha hm t htr hg hinert
  have hεr : ε ^ r = 1 := by
    rcases hε with rfl | rfl
    exacts [one_pow r, hr.neg_one_pow]
  -- at every `u` of the level: `u j = κ u j` and `c κ u j = 0`
  have hkey : ∀ u : ZMod m, ¬ 2 ∣ u.val → Nat.gcd u.val w = g →
      u * (j : ZMod m) = κ * (u * j) ∧ (c : ZMod m) * (κ * (u * j)) = 0 := by
    intro u hu hgu
    have h2 := (hrel0 u hu hgu).2
    rw [hεr, one_mul, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := m)),
      ZMod.injective_stdAddChar.eq_iff] at h2
    constructor
    · linear_combination (s2 * (1 - κ)) * h2 - (u * j) * hs2
    · linear_combination (s1 * κ) * h2 - (u * j) * hs1
  obtain ⟨s, hs⟩ := hs
  have hglt : g < m := by
    have hgw : g ≤ w := Nat.le_of_dvd (Nat.pos_of_ne_zero hw0) hg
    have h2a : 2 ≤ 2 ^ a := Nat.le_self_pow ha.ne' 2
    have : 2 * w ≤ 2 ^ a * w := Nat.mul_le_mul_right w h2a
    omega
  have hgv : ((g : ZMod m)).val = g := ZMod.val_natCast_of_lt hglt
  have hg2 : ¬ 2 ∣ g := fun h => hw2 (h.trans hg)
  have hcκ : (c : ZMod m) * (κ * j) = 0 := by
    obtain ⟨-, h⟩ := hkey g (by rwa [hgv]) (by rw [hgv]; exact Nat.gcd_eq_left hg)
    linear_combination s * h - (c * j : ZMod m) * hs
  set half : ZMod m := ((m / 2 : ℕ) : ZMod m) with hhalfdef
  have hζh := stdAddChar_half hm2
  rcases hε with rfl | rfl
  · refine ⟨κ * j, hcκ, fun u hu hgu => ?_⟩
    rw [(hrel0 u hu hgu).1, one_mul, (hkey u hu hgu).1]
    congr 2
    ring
  · refine ⟨κ * j + half, by rw [mul_add, hcκ, hhalf, add_zero], fun u hu hgu => ?_⟩
    rw [(hrel0 u hu hgu).1, (hkey u hu hgu).1, mul_add, AddChar.map_add_eq_mul,
      mul_half_of_odd hm2 hu, hζh]
    congr 1
    rw [show κ * (u * (j : ZMod m)) = u * (κ * j) by ring]
    ring

/-! ### Uniformity, `p = 2` -/

/-- `2 z = 0` in `ZMod m` (`m` even) only for `z = 0` and `z = m/2`. -/
theorem eq_zero_or_half (hm2 : 2 ∣ m) {z : ZMod m} (hz : (2 : ZMod m) * z = 0) :
    z = 0 ∨ z = ((m / 2 : ℕ) : ZMod m) := by
  have hm' : m = m / 2 * 2 := (Nat.div_mul_cancel hm2).symm
  have h := (InertiaDescent.natCast_mul_eq_zero_iff hm' two_pos z).1 (by exact_mod_cast hz)
  obtain ⟨k, hk⟩ := h
  have hk2 : k < 2 := by
    have := ZMod.val_lt z
    rw [hk] at this
    nth_rewrite 2 [hm'] at this
    exact Nat.lt_of_mul_lt_mul_left this
  interval_cases k
  · left
    rw [← ZMod.natCast_zmod_val z, hk, mul_zero, Nat.cast_zero]
  · right
    rw [← ZMod.natCast_zmod_val z, hk, mul_one]

/-- Over odd `u` with `gcd(u, w) = g`, `∑ ζ^(u z) = 0` when `c z = 0`, `2 z ≠ 0`, `gcd(c, w) = 1`
(shifting by `2 w` keeps the set and multiplies the sum by `ζ^(2 w z) ≠ 1`). -/
theorem sum_level_two {w c : ℕ} (hwm : w ∣ m) (hm2 : 2 ∣ m) (h2w : 2 * w < m)
    (hcw : Nat.Coprime c w) (g : ℕ) {z : ZMod m} (hcz : (c : ZMod m) * z = 0)
    (hz2 : (2 : ZMod m) * z ≠ 0) :
    ∑ u : ZMod m, (if ¬ 2 ∣ u.val ∧ Nat.gcd u.val w = g then
      (ZMod.stdAddChar (u * z) : ℂ) else 0) = 0 := by
  classical
  have hshift : ∀ u : ZMod m, (2 ∣ (u + ((2 * w : ℕ) : ZMod m)).val ↔ 2 ∣ u.val) ∧
      Nat.gcd (u + ((2 * w : ℕ) : ZMod m)).val w = Nat.gcd u.val w := by
    intro u
    rw [ZMod.val_add, ZMod.val_natCast_of_lt h2w]
    refine ⟨?_, ?_⟩
    · rw [Nat.dvd_mod_iff hm2, Nat.dvd_add_left (dvd_mul_right 2 w)]
    · rw [Nat.gcd_comm, Nat.gcd_rec, Nat.mod_mod_of_dvd _ hwm, Nat.add_mul_mod_self_right,
        ← Nat.gcd_rec, Nat.gcd_comm]
  have hwz : ((2 * w : ℕ) : ZMod m) * z ≠ 0 := by
    intro h
    apply hz2
    obtain ⟨α, β, hαβ⟩ := Nat.isCoprime_iff_coprime.2 hcw
    have h1 : ((α * c + β * w : ℤ) : ZMod m) = 1 := by rw [hαβ, Int.cast_one]
    push_cast at h1 h
    calc (2 : ZMod m) * z = ((α : ZMod m) * c + β * w) * (2 * z) := by rw [h1, one_mul]
      _ = 0 := by linear_combination (2 * α : ZMod m) * hcz + (β : ZMod m) * h
  set F : ZMod m → ℂ := fun u =>
    if ¬ 2 ∣ u.val ∧ Nat.gcd u.val w = g then (ZMod.stdAddChar (u * z) : ℂ) else 0 with hF
  have hs : ∑ u, ZMod.stdAddChar (((2 * w : ℕ) : ZMod m) * z) * F u = ∑ u, F u := by
    refine Fintype.sum_equiv (Equiv.addRight ((2 * w : ℕ) : ZMod m)) _ _ fun u => ?_
    simp only [hF, Equiv.coe_addRight, (hshift u).1, (hshift u).2]
    split_ifs
    · rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    · rw [mul_zero]
  have hne : (ZMod.stdAddChar (((2 * w : ℕ) : ZMod m) * z) : ℂ) ≠ 1 := by
    rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := m)), Ne,
      ZMod.injective_stdAddChar.eq_iff]
    exact hwz
  rw [← Finset.mul_sum] at hs
  have h2 : ((ZMod.stdAddChar (((2 * w : ℕ) : ZMod m) * z) : ℂ) - 1) * ∑ u, F u = 0 := by
    linear_combination hs
  exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hne)

/-- Uniformity for `p = 2`: if every level `g ∣ w` has `χ_(u t)(f) = ζ^(u Y_g) χ_u(f)` at odd `u`
(`c Y_g = 0`) and the check on pairs `(S₀, S₁)` holds for the level counts `ℓ_g`, then
`Y_g = Y_1` for every `g`. -/
theorem uniform_two {f : ZMod m → ℤ} {n : ℕ} {μ : ℤ}
    (hf : ∀ g, ∑ h, f h * f (h + g) = (if g = 0 then (n : ℤ) else 0) + μ)
    {w c : ℕ} (hwm : w ∣ m) (hw0 : w ≠ 0) (hm2 : 2 ∣ m) (h2w : 2 * w < m)
    (hcw : Nat.Coprime c w) (t : ZMod m) (Y : ℕ → ZMod m)
    (hY : ∀ g ∈ w.divisors, (c : ZMod m) * Y g = 0 ∧ ∀ u : ZMod m, ¬ 2 ∣ u.val →
      Nat.gcd u.val w = g → Descent.chi (u * t) f = ZMod.stdAddChar (u * Y g) * Descent.chi u f)
    (ℓ : ℕ → ℕ)
    (hℓ : ∀ g ∈ w.divisors,
      ℓ g = (univ.filter fun u : ZMod m => ¬ 2 ∣ u.val ∧ Nat.gcd u.val w = g).card)
    (hsub : ∀ S0 ∈ w.divisors.powerset, ∀ S1 ∈ w.divisors.powerset, 1 ∈ S0 → S0 ∩ S1 = ∅ →
      ((m / 2 : ℕ) : ℤ) ∣ n * ∑ g ∈ w.divisors,
        (if g ∈ S0 then (ℓ g : ℤ) else if g ∈ S1 then -(ℓ g : ℤ) else 0) → S0 = w.divisors) :
    ∀ g ∈ w.divisors, Y g = Y 1 := by
  classical
  have hm' : m = 2 * (m / 2) := (Nat.mul_div_cancel' hm2).symm
  have hm2' : 0 < m / 2 := by
    have := NeZero.ne m
    omega
  have h1d : 1 ∈ w.divisors := Nat.one_mem_divisors.2 hw0
  set y0 := Y 1 with hy0
  set half : ZMod m := ((m / 2 : ℕ) : ZMod m) with hhalf
  have hζh := stdAddChar_half hm2
  set E : ZMod m → ℤ := fun x => ∑ a, f a * f (t * a - x) with hEdef
  have hconj : ∀ u, conj (Descent.chi u f) = ∑ b, (f b : ℂ) * ZMod.stdAddChar (-(u * b)) := by
    intro u
    simp only [Descent.chi, map_sum, map_mul, map_intCast, AddChar.map_neg_eq_conj]
  have hE : ∀ u, Descent.chi u E = Descent.chi (u * t) f * conj (Descent.chi u f) := by
    intro u
    rw [hconj, show Descent.chi (u * t) f = ∑ a, (f a : ℂ) * ZMod.stdAddChar (u * t * a) from rfl,
      Finset.sum_mul_sum]
    unfold Descent.chi
    simp only [hEdef, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Fintype.sum_equiv (Equiv.subLeft (t * a)) _ _ fun x => ?_
    simp only [Equiv.subLeft_apply]
    have hψ : (ZMod.stdAddChar (u * t * a) : ℂ) * ZMod.stdAddChar (-(u * (t * a - x))) =
        ZMod.stdAddChar (u * x) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    linear_combination (-(f a : ℂ) * f (t * a - x)) * hψ
  have hfaith : ∀ u : ZMod m, ¬ 2 ∣ u.val →
      Descent.chi u E = (n : ℂ) * ZMod.stdAddChar (u * Y (Nat.gcd u.val w)) := by
    intro u hpu
    have hg : Nat.gcd u.val w ∈ w.divisors := Nat.mem_divisors.2 ⟨Nat.gcd_dvd_right _ _, hw0⟩
    have hu0 : u ≠ 0 := fun h => hpu (by rw [h, ZMod.val_zero]; exact dvd_zero 2)
    rw [hE, (hY _ hg).2 u hpu rfl, mul_assoc, Descent.chi_mul_conj_eq hf hu0]
    push_cast
    ring
  have hF := KroneckerDescent.sum_chi_mul_stdAddChar E y0
  have hsplit : ∑ u, Descent.chi u E * ZMod.stdAddChar (-(u * y0)) =
      ∑ u, (if ((m / 2 : ℕ) : ZMod m) * u = 0 then
        Descent.chi u E * ZMod.stdAddChar (-(u * y0)) else 0) +
      ∑ u, (if ¬ 2 ∣ u.val then Descent.chi u E * ZMod.stdAddChar (-(u * y0)) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    have := InertiaDescent.natCast_mul_eq_zero_iff hm' hm2' u
    by_cases hpu : 2 ∣ u.val
    · rw [ite_eq_left (this.2 hpu), ite_eq_right (not_not.2 hpu), add_zero]
    · rw [ite_eq_right (mt this.1 hpu), ite_eq_left hpu, zero_add]
  have hpart2 : ∑ u, (if ¬ 2 ∣ u.val then
      Descent.chi u E * ZMod.stdAddChar (-(u * y0)) else 0) =
      (n : ℂ) * ∑ g ∈ w.divisors,
        (if Y g = y0 then (ℓ g : ℂ) else if Y g = y0 + half then -(ℓ g : ℂ) else 0) := by
    have h1 : ∀ u : ZMod m, (if ¬ 2 ∣ u.val then
        Descent.chi u E * ZMod.stdAddChar (-(u * y0)) else 0) =
        (n : ℂ) * ∑ g ∈ w.divisors, (if ¬ 2 ∣ u.val ∧ Nat.gcd u.val w = g then
          (ZMod.stdAddChar (u * (Y g - y0)) : ℂ) else 0) := by
      intro u
      by_cases hpu : 2 ∣ u.val
      · simp [hpu]
      · have hg : Nat.gcd u.val w ∈ w.divisors :=
          Nat.mem_divisors.2 ⟨Nat.gcd_dvd_right _ _, hw0⟩
        simp only [hpu, not_false_eq_true, true_and, ite_true]
        rw [Finset.sum_ite_eq w.divisors (Nat.gcd u.val w), ite_eq_left hg, hfaith u hpu,
          mul_assoc, ← AddChar.map_add_eq_mul]
        congr 2
        ring
    rw [Finset.sum_congr rfl fun u _ => h1 u, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun g hg => ?_
    by_cases hY0 : Y g = y0
    · rw [ite_eq_left hY0, hY0, sub_self, hℓ g hg]
      simp only [mul_zero, AddChar.map_zero_eq_one]
      rw [Finset.sum_boole]
    · rw [ite_eq_right hY0]
      by_cases hY1 : Y g = y0 + half
      · rw [ite_eq_left hY1, hY1, add_sub_cancel_left, hℓ g hg]
        have h1 : ∀ u : ZMod m, (if ¬ 2 ∣ u.val ∧ Nat.gcd u.val w = g then
            (ZMod.stdAddChar (u * half) : ℂ) else 0) =
            -(if ¬ 2 ∣ u.val ∧ Nat.gcd u.val w = g then (1 : ℂ) else 0) := by
          intro u
          split_ifs with h
          · rw [hhalf, mul_half_of_odd hm2 h.1, hζh]
          · rw [neg_zero]
        rw [Finset.sum_congr rfl fun u _ => h1 u, Finset.sum_neg_distrib, Finset.sum_boole]
      · rw [ite_eq_right hY1]
        refine sum_level_two hwm hm2 h2w hcw g ?_ ?_
        · linear_combination (hY g hg).1 - (hY 1 h1d).1
        · intro h2
          rcases eq_zero_or_half hm2 h2 with h | h
          · exact hY0 (sub_eq_zero.1 h)
          · exact hY1 (by rw [hhalf, ← h]; ring)
  rw [hsplit, sum_filter_chi hm' two_pos hm2' E y0, hpart2] at hF
  have hZ : (m : ℤ) * E y0 = ((m / 2 : ℕ) : ℤ) *
      (∑ y, if ((2 : ℕ) : ZMod m) * (y - y0) = 0 then E y else 0) +
      n * ∑ g ∈ w.divisors,
        (if Y g = y0 then (ℓ g : ℤ) else if Y g = y0 + half then -(ℓ g : ℤ) else 0) := by
    have h : (((m : ℤ) * E y0 : ℤ) : ℂ) = ((((m / 2 : ℕ) : ℤ) *
        (∑ y, if ((2 : ℕ) : ZMod m) * (y - y0) = 0 then E y else 0) +
        n * ∑ g ∈ w.divisors,
          (if Y g = y0 then (ℓ g : ℤ) else if Y g = y0 + half then -(ℓ g : ℤ) else 0) : ℤ) :
          ℂ) := by
      simp only [Int.cast_add, Int.cast_mul, Int.cast_sum, Int.cast_ite, Int.cast_natCast,
        Int.cast_neg, Int.cast_zero]
      linear_combination -hF
    exact_mod_cast h
  set S0 := w.divisors.filter (fun g => Y g = y0) with hS0
  set S1 := w.divisors.filter (fun g => Y g = y0 + half) with hS1
  have hSsum : ∑ g ∈ w.divisors,
      (if Y g = y0 then (ℓ g : ℤ) else if Y g = y0 + half then -(ℓ g : ℤ) else 0) =
      ∑ g ∈ w.divisors, (if g ∈ S0 then (ℓ g : ℤ) else if g ∈ S1 then -(ℓ g : ℤ) else 0) :=
    Finset.sum_congr rfl fun g hg => by
      simp only [hS0, hS1, Finset.mem_filter, hg, true_and]
  have hdvd : ((m / 2 : ℕ) : ℤ) ∣ n * ∑ g ∈ w.divisors,
      (if g ∈ S0 then (ℓ g : ℤ) else if g ∈ S1 then -(ℓ g : ℤ) else 0) := by
    rw [← hSsum]
    refine ⟨2 * E y0 - ∑ y, (if ((2 : ℕ) : ZMod m) * (y - y0) = 0 then E y else 0), ?_⟩
    have hmZ : (m : ℤ) = 2 * ((m / 2 : ℕ) : ℤ) := by
      conv_lhs => rw [hm']
      push_cast
      ring
    rw [hmZ] at hZ
    linear_combination -hZ
  have hhalf0 : half ≠ 0 := by
    intro h
    have := hζh
    rw [← hhalf, h, AddChar.map_zero_eq_one] at this
    norm_num at this
  have hdisj : S0 ∩ S1 = ∅ := by
    rw [← Finset.disjoint_iff_inter_eq_empty, Finset.disjoint_left]
    intro g h0 h1
    have e0 := (Finset.mem_filter.1 h0).2
    have e1 := (Finset.mem_filter.1 h1).2
    apply hhalf0
    linear_combination e0 - e1
  have h1S : 1 ∈ S0 := Finset.mem_filter.2 ⟨h1d, rfl⟩
  have hSeq := hsub S0 (Finset.mem_powerset.2 (Finset.filter_subset _ _)) S1
    (Finset.mem_powerset.2 (Finset.filter_subset _ _)) h1S hdisj hdvd
  intro g hg
  have : g ∈ S0 := hSeq ▸ hg
  exact (Finset.mem_filter.1 this).2

/-! ### A2 and the count A3, `p = 2` -/

/-- `|s| M − S² ≤ |s|²` for values in `{0, ±1}`, `M = ∑ v²`, `S = ∑ v`. -/
theorem delta_le_sq {ι : Type*} (s : Finset ι) (v : ι → ℤ)
    (hv : ∀ i, v i = -1 ∨ v i = 0 ∨ v i = 1) :
    (s.card : ℤ) * ∑ i ∈ s, v i * v i - (∑ i ∈ s, v i) * (∑ i ∈ s, v i) ≤
      (s.card : ℤ) * s.card := by
  have hMle : ∑ i ∈ s, v i * v i ≤ s.card := by
    calc ∑ i ∈ s, v i * v i ≤ ∑ _i ∈ s, (1 : ℤ) := Finset.sum_le_sum fun i _ => by
          rcases hv i with h | h | h <;> rw [h] <;> norm_num
      _ = s.card := by simp
  have h0 : (0 : ℤ) ≤ s.card := Int.natCast_nonneg _
  nlinarith [mul_self_nonneg (∑ i ∈ s, v i)]

/-- A2 and A3 for `p = 2`: if `χ_(u t)(f) = ζ^(u y₀) χ_u(f)` at every odd `u` (`c y₀ = 0`),
`(t − 1) b₀ = m / c`, `t` fixes `m/2`, and `x + m/2` lies in the `t`-orbit of every `x` with
`C ∤ x`, then a translate of `f` is constant on `x + {0, m/2}` for those `x`, and with values in
`{0, ±1}` `2 n ≤ 4 #{C ∣ x}`. -/
theorem mul_le_two {f : ZMod m → ℤ} {n : ℕ} {μ : ℤ}
    (hf : ∀ g, ∑ h, f h * f (h + g) = (if g = 0 then (n : ℤ) else 0) + μ)
    (hf1 : ∀ h, f h = -1 ∨ f h = 0 ∨ f h = 1)
    {c C r NA : ℕ} (hm2 : 2 ∣ m) (hcm : c ∣ m) (hc0 : 0 < c) (hCm : C ∣ m / 2)
    (t : (ZMod m)ˣ) {y0 : ZMod m} (hy0 : (c : ZMod m) * y0 = 0)
    (hrel : ∀ u : ZMod m, ¬ 2 ∣ u.val →
      Descent.chi (u * (t : ZMod m)) f = ZMod.stdAddChar (u * y0) * Descent.chi u f)
    {b0 : ZMod m} (hb0 : ((t : ZMod m) - 1) * b0 = ((m / c : ℕ) : ZMod m))
    (hth : (t : ZMod m) * ((m / 2 : ℕ) : ZMod m) = ((m / 2 : ℕ) : ZMod m))
    (horb : ∀ x : ZMod m, ¬ C ∣ x.val → ∃ i ∈ range r,
      (t : ZMod m) ^ i * x = x + ((m / 2 : ℕ) : ZMod m))
    (hP : (univ.filter fun z : ZMod m => ((2 : ℕ) : ZMod m) * z = 0).card = 2)
    (hA : (univ.filter fun x : ZMod m => C ∣ x.val).card = NA) :
    (2 : ℤ) * n ≤ 4 * NA := by
  classical
  set m' := m / 2 with hm'
  have hmp : m = 2 * m' := (Nat.mul_div_cancel' hm2).symm
  have hmp' : m = m' * 2 := by rw [hmp, mul_comm]
  have hm'0 : 0 < m' := Nat.pos_of_ne_zero fun h => NeZero.ne m (by rw [hmp, h, mul_zero])
  have hCdvd : C ∣ m := hCm.trans ⟨2, hmp'⟩
  have hfaith : ∀ u : ZMod m, (m' : ZMod m) * u = 0 ↔ 2 ∣ u.val :=
    InertiaDescent.natCast_mul_eq_zero_iff hmp hm'0
  have hPmem : ∀ z : ZMod m, ((2 : ℕ) : ZMod m) * z = 0 ↔ m' ∣ z.val :=
    InertiaDescent.natCast_mul_eq_zero_iff hmp' two_pos
  set T : ZMod m := (t : ZMod m) - 1 with hTdef
  -- the translate
  obtain ⟨k, hk⟩ := (InertiaDescent.natCast_mul_eq_zero_iff
    (Nat.div_mul_cancel hcm).symm hc0 y0).1 hy0
  set b : ZMod m := (k : ZMod m) * b0 with hb
  have hTb : T * b = y0 := by
    rw [hb, ← ZMod.natCast_zmod_val y0, hk, Nat.cast_mul]
    linear_combination (k : ZMod m) * hb0
  set f' : ZMod m → ℤ := fun x => f (x + b) with hf'
  have hrel' : ∀ u : ZMod m, (m' : ZMod m) * u ≠ 0 →
      Descent.chi (u * (t : ZMod m)) f' = Descent.chi u f' := by
    intro u hu
    have hpu : ¬ 2 ∣ u.val := fun h => hu ((hfaith u).2 h)
    rw [hf', FieldDescent.chi_translate, FieldDescent.chi_translate, hrel u hpu, ← mul_assoc,
      ← AddChar.map_add_eq_mul]
    congr 2
    rw [← hTb, hTdef]
    ring
  set H : ZMod m → ℤ := fun x => f' ((t : ZMod m) * x) - f' x with hH
  have hHchi : ∀ u : ZMod m, (m' : ZMod m) * u ≠ 0 → Descent.chi u H = 0 := by
    intro u hu
    have hu' : (m' : ZMod m) * (u * ((t⁻¹ : (ZMod m)ˣ) : ZMod m)) ≠ 0 := by
      intro h
      apply hu
      calc (m' : ZMod m) * u =
          (m' : ZMod m) * (u * ((t⁻¹ : (ZMod m)ˣ) : ZMod m)) * (t : ZMod m) := by
            rw [mul_assoc, mul_assoc, Units.inv_mul, mul_one]
        _ = 0 := by rw [h, zero_mul]
    have h1 := hrel' _ hu'
    rw [mul_assoc, Units.inv_mul, mul_one] at h1
    rw [hH, CyclicSpectrum.chi_sub, KroneckerDescent.chi_comp_mul, ← h1, sub_self]
  have hper : ∀ z : ZMod m, ((2 : ℕ) : ZMod m) * z = 0 → ∀ x, H (x + z) = H x := by
    intro z hz x
    have hchi0 : ∀ u, Descent.chi u (fun x => H (x + z) - H x) = 0 := by
      intro u
      rw [CyclicSpectrum.chi_sub, FieldDescent.chi_translate]
      by_cases hu : (m' : ZMod m) * u = 0
      · have huz : u * z = 0 := by
          obtain ⟨a, ha⟩ := (hfaith u).1 hu
          rw [← ZMod.natCast_zmod_val u, ha, Nat.cast_mul]
          linear_combination (a : ZMod m) * hz
        rw [mul_neg, huz, neg_zero, AddChar.map_zero_eq_one, one_mul, sub_self]
      · rw [hHchi u hu, mul_zero, sub_zero]
    have h : H (x + z) - H x = 0 := InertiaDescent.eq_zero_of_chi hchi0 x
    linarith
  -- `f'(x + m/2) = f'(x)` off `C ∣ x`
  set half : ZMod m := ((m' : ℕ) : ZMod m) with hhalf
  have h2half : ((2 : ℕ) : ZMod m) * half = 0 := by
    rw [hhalf, ← Nat.cast_mul, ← hmp, ZMod.natCast_self]
  have hconst : ∀ x : ZMod m, ¬ C ∣ x.val → ∀ z : ZMod m, ((2 : ℕ) : ZMod m) * z = 0 →
      f' (x + z) = f' x := by
    intro x hx
    have hD : ∀ y, f' ((t : ZMod m) * y + half) - f' ((t : ZMod m) * y) =
        f' (y + half) - f' y := by
      intro y
      have h := hper half h2half y
      simp only [hH] at h
      rw [mul_add, hth] at h
      linarith
    have hDi : ∀ i : ℕ, f' ((t : ZMod m) ^ i * x + half) - f' ((t : ZMod m) ^ i * x) =
        f' (x + half) - f' x := by
      intro i
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ', mul_assoc, hD, ih]
    obtain ⟨i, -, hi⟩ := horb x hx
    have h := hDi i
    rw [hi] at h
    have hhh : x + half + half = x := by
      push_cast at h2half
      linear_combination h2half
    rw [hhh] at h
    have hx0 : f' (x + half) = f' x := by linarith
    intro z hz
    have hz' : (2 : ZMod m) * z = 0 := by exact_mod_cast hz
    rcases eq_zero_or_half hm2 hz' with rfl | rfl
    · rw [add_zero]
    · exact hx0
  -- the count
  set P := univ.filter fun z : ZMod m => ((2 : ℕ) : ZMod m) * z = 0 with hPdef
  have hPm : ∀ z, z ∈ P ↔ ((2 : ℕ) : ZMod m) * z = 0 := fun z => by
    simp only [hPdef, Finset.mem_filter, Finset.mem_univ, true_and]
  have hP0 : (0 : ZMod m) ∈ P := (hPm 0).2 (mul_zero _)
  have hPshift : ∀ z' ∈ P, ∀ F : ZMod m → ℤ, ∑ z ∈ P, F (z' + z) = ∑ z ∈ P, F z := by
    intro z' hz' F
    have hz'0 := (hPm z').1 hz'
    refine Finset.sum_nbij' (fun z => z' + z) (fun z => z - z') ?_ ?_ ?_ ?_ ?_
    · intro z hz
      rw [hPm] at hz ⊢
      rw [mul_add, hz'0, hz, add_zero]
    · intro z hz
      rw [hPm] at hz ⊢
      rw [mul_sub, hz'0, hz, sub_zero]
    · intro z _
      simp
    · intro z _
      simp
    · intro z _
      rfl
  have hauto : ∀ z, ∑ x, f' x * f' (x + z) = (if z = 0 then (n : ℤ) else 0) + μ := by
    intro z
    rw [← hf z]
    exact Fintype.sum_equiv (Equiv.addRight b) _ _ fun x => by
      simp only [hf', Equiv.coe_addRight, add_right_comm]
  have hsq : ∑ x, f' x * f' x = n + μ := by
    have h := hauto 0
    simpa only [add_zero, ite_true] using h
  set Tx : ZMod m → ℤ := fun x => ∑ z ∈ P, f' x * (f' x - f' (x + z)) with hTx
  have hsumT : ∑ x, Tx x = n := by
    have h1 : ∑ x, Tx x = ((2 : ℕ) : ℤ) * ∑ x, f' x * f' x - ∑ x, ∑ z ∈ P, f' x * f' (x + z) := by
      simp only [hTx, mul_sub, Finset.sum_sub_distrib, Finset.sum_const, hP, nsmul_eq_mul,
        Finset.mul_sum]
    rw [h1, hsq, Finset.sum_comm, Finset.sum_congr rfl fun z _ => hauto z,
      Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left hP0, Finset.sum_const, hP,
      nsmul_eq_mul]
    push_cast
    ring
  have hT0 : ∀ x, ¬ C ∣ x.val → Tx x = 0 := by
    intro x hx
    exact Finset.sum_eq_zero fun z hz => by
      rw [hconst x hx z ((hPm z).1 hz), sub_self, mul_zero]
  have hdivshift : ∀ z' ∈ P, ∀ x : ZMod m, C ∣ (x + z').val ↔ C ∣ x.val := by
    intro z' hz' x
    have hz'p : C ∣ z'.val := hCm.trans ((hPmem z').1 ((hPm z').1 hz'))
    rw [ZMod.val_add, Nat.dvd_mod_iff hCdvd]
    exact ⟨fun h => by simpa using Nat.dvd_sub h hz'p, fun h => dvd_add h hz'p⟩
  set I : ZMod m → ℤ := fun x => if C ∣ x.val then Tx x else 0 with hI
  have hTI : ∑ x, Tx x = ∑ x, I x := Finset.sum_congr rfl fun x _ => by
    simp only [hI]
    split_ifs with h
    · rfl
    · exact hT0 x h
  have hδ : ∀ x, ∑ z' ∈ P, Tx (x + z') ≤ 4 := by
    intro x
    have hS : ∀ z' ∈ P, ∑ z ∈ P, f' (x + z' + z) = ∑ z ∈ P, f' (x + z) := by
      intro z' hz'
      have h := hPshift z' hz' (fun z => f' (x + z))
      simpa only [add_assoc] using h
    have h1 : ∑ z' ∈ P, Tx (x + z') = ∑ z' ∈ P, ((P.card : ℤ) * (f' (x + z') * f' (x + z')) -
        f' (x + z') * ∑ z ∈ P, f' (x + z)) := by
      refine Finset.sum_congr rfl fun z' hz' => ?_
      simp only [hTx, mul_sub, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum, hS z' hz']
    rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    have h := delta_le_sq P (fun z => f' (x + z)) (fun z => hf1 _)
    have hc : (P.card : ℤ) = 2 := by exact_mod_cast hP
    rw [hc] at h ⊢
    linarith
  have hmain : (2 : ℤ) * ∑ x, I x ≤ ∑ x : ZMod m, (if C ∣ x.val then (4 : ℤ) else 0) := by
    have h2 : ∀ z' ∈ P, ∑ x, I x = ∑ x, (if C ∣ x.val then Tx (x + z') else 0) := by
      intro z' hz'
      exact (Fintype.sum_equiv (Equiv.addRight z')
        (fun x => if C ∣ x.val then Tx (x + z') else 0) I fun x => by
          simp only [hI, Equiv.coe_addRight, hdivshift z' hz' x]).symm
    have h1 : (2 : ℤ) * ∑ x, I x =
        ∑ x, (if C ∣ x.val then ∑ z' ∈ P, Tx (x + z') else 0) := by
      calc (2 : ℤ) * ∑ x, I x = ∑ _z' ∈ P, ∑ x, I x := by
            rw [Finset.sum_const, hP, nsmul_eq_mul]
            norm_num
        _ = ∑ z' ∈ P, ∑ x, (if C ∣ x.val then Tx (x + z') else 0) := Finset.sum_congr rfl h2
        _ = ∑ x, ∑ z' ∈ P, (if C ∣ x.val then Tx (x + z') else 0) := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun x _ => by by_cases h : C ∣ x.val <;> simp [h]
    rw [h1]
    exact Finset.sum_le_sum fun x _ => by
      split_ifs
      · exact hδ x
      · exact le_refl 0
  have hcardA : ∑ x : ZMod m, (if C ∣ x.val then (4 : ℤ) else 0) = 4 * NA := by
    rw [← Finset.sum_filter, Finset.sum_const, hA, nsmul_eq_mul]
    ring
  rw [← hTI, hsumT] at hmain
  linarith

/-! ### Rows, `p = 2` -/

/-- The certificate of a row `ZMod m`, `k`, `λ` with `m = 2^a w`, `w` odd: `gcd(n, w) = gcd(c, w)
= 1`, `n = k − λ`, `2 w < m`; `t` a unit with `t^r = 1`, `r` even, `S = ∑_(l<r) t^l`, `s₁ S κ =
c κ`, `s₂ S (1 − κ) = 1 − κ` for some `s₁`, `s₂`, `c (m/2) = 0`, `c ∣ m`, `C ∣ m/2`; `s g κ = κ` at
each level; the prime entries `R` as in `ConfineCert`; `(t − 1) b₀ = m/c`, `t (m/2) = m/2`;
`x + m/2` in the `t`-orbit of `x` when `C ∤ x`; `|{2 z = 0}| = 2`, `#{C ∣ x} = NA`; the level
counts `L` (pairs `(g, ℓ_g)`) and the check on pairs of subsets. -/
def ConfineTwoArith (m : ℕ) [NeZero m] (k : ℕ) (lam : ℤ) (n a w t r c C κ : ℕ) : Prop :=
  m = 2 ^ a * w ∧ 0 < a ∧ ¬ 2 ∣ w ∧ Nat.Coprime n w ∧ Nat.Coprime c w ∧ 2 * w < m ∧
    (k : ℤ) - lam = n ∧ Nat.Coprime t m ∧ (t : ZMod m) ^ r = 1 ∧ r % 2 = 0 ∧
    (∃ s1 ∈ range m, (s1 : ZMod m) * (∑ l ∈ range r, (t : ZMod m) ^ l) * κ = (c : ZMod m) * κ) ∧
    (∃ s2 ∈ range m,
      (s2 : ZMod m) * (∑ l ∈ range r, (t : ZMod m) ^ l) * (1 - κ) = 1 - (κ : ZMod m)) ∧
    (c : ZMod m) * ((m / 2 : ℕ) : ZMod m) = 0 ∧ c ∣ m ∧ 0 < c ∧ C ∣ m / 2

instance (m : ℕ) [NeZero m] (k : ℕ) (lam : ℤ) (n a w t r c C κ : ℕ) :
    Decidable (ConfineTwoArith m k lam n a w t r c C κ) := by
  unfold ConfineTwoArith; infer_instance

/-- See `ConfineTwoArith` for the first part. -/
def ConfineTwoCert (m : ℕ) [NeZero m] (k : ℕ) (lam : ℤ) (n a w t r c C κ b0 NA : ℕ)
    (R : List (ℕ × ℕ × ℕ)) (L : List (ℕ × ℕ)) : Prop :=
  ConfineTwoArith m k lam n a w t r c C κ ∧
    (∀ g ∈ w.divisors, ∃ s ∈ range m, (s : ZMod m) * g * κ = κ) ∧
    (∀ r ∈ range (n + 1), IsPrimeTD r → n % r = 0 → ∃ x ∈ R, x.1 = r ∧ ∀ g ∈ w.divisors,
      m / g % r ^ x.2.1 = 0 ∧
        t % m % (m / g) % (m / g / r ^ x.2.1) = r ^ x.2.2 % (m / g / r ^ x.2.1)) ∧
    ((t : ZMod m) - 1) * (b0 : ZMod m) = ((m / c : ℕ) : ZMod m) ∧
    (t : ZMod m) * ((m / 2 : ℕ) : ZMod m) = ((m / 2 : ℕ) : ZMod m) ∧
    (∀ x : ZMod m, ¬ C ∣ x.val → ∃ i ∈ range r,
      (t : ZMod m) ^ i * x = x + ((m / 2 : ℕ) : ZMod m)) ∧
    (univ.filter fun z : ZMod m => ((2 : ℕ) : ZMod m) * z = 0).card = 2 ∧
    (univ.filter fun x : ZMod m => C ∣ x.val).card = NA ∧
    (∀ g ∈ w.divisors, (L.lookup g).getD 0 =
      (univ.filter fun u : ZMod m => ¬ 2 ∣ u.val ∧ Nat.gcd u.val w = g).card) ∧
    (∀ S0 ∈ w.divisors.powerset, ∀ S1 ∈ w.divisors.powerset, 1 ∈ S0 → S0 ∩ S1 = ∅ →
      ((m / 2 : ℕ) : ℤ) ∣ n * ∑ g ∈ w.divisors,
        (if g ∈ S0 then (((L.lookup g).getD 0 : ℕ) : ℤ)
          else if g ∈ S1 then -(((L.lookup g).getD 0 : ℕ) : ℤ) else 0) → S0 = w.divisors)

instance (m : ℕ) [NeZero m] (k : ℕ) (lam : ℤ) (n a w t r c C κ b0 NA : ℕ)
    (R : List (ℕ × ℕ × ℕ)) (L : List (ℕ × ℕ)) :
    Decidable (ConfineTwoCert m k lam n a w t r c C κ b0 NA R L) := by
  unfold ConfineTwoCert; infer_instance

/-- A row the rule kills for `p = 2`: a certificate and `4 NA < 2 n`. -/
def ConfineTwoRow (m : ℕ) [NeZero m] (k : ℕ) (lam : ℤ) (n a w t r c C κ b0 NA : ℕ)
    (R : List (ℕ × ℕ × ℕ)) (L : List (ℕ × ℕ)) : Prop :=
  ConfineTwoCert m k lam n a w t r c C κ b0 NA R L ∧ 4 * NA < 2 * n

instance (m : ℕ) [NeZero m] (k : ℕ) (lam : ℤ) (n a w t r c C κ b0 NA : ℕ)
    (R : List (ℕ × ℕ × ℕ)) (L : List (ℕ × ℕ)) :
    Decidable (ConfineTwoRow m k lam n a w t r c C κ b0 NA R L) := by
  unfold ConfineTwoRow; infer_instance

/-- A row meeting `ConfineTwoRow` has no SDS on `ZMod m` (`exists_level_two`, `uniform_two`,
`mul_le_two`). -/
theorem not_hasSDS_of_confineTwoRow {m : ℕ} [NeZero m] {k : ℕ} {lam : ℤ}
    {n a w t r c C κ b0 NA : ℕ} {R : List (ℕ × ℕ × ℕ)} {L : List (ℕ × ℕ)}
    (h : ConfineTwoRow m k lam n a w t r c C κ b0 NA R L) : ¬ HasSDS (ZMod m) k lam := by
  classical
  rintro ⟨D, hD⟩
  obtain ⟨⟨⟨hm, ha, hw2, hnw, hcw, h2w, hn, htm, htr, hr, ⟨s1, -, hs1⟩, ⟨s2, -, hs2⟩, hhalf,
    hcm, hc0, hCm⟩, hs, hR, hb0, hth, horb, hP, hA, hL, hsub⟩, hbound⟩ := h
  have hw0 : w ≠ 0 := fun h0 => NeZero.ne m (by rw [hm, h0, mul_zero])
  have hwm : w ∣ m := Dvd.intro_left (2 ^ a) hm.symm
  have hm2 : 2 ∣ m := ⟨2 ^ (a - 1) * w, by
    rw [hm, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel ha]⟩
  set f : ZMod m → ℤ := fun x => (D x : ℤ) with hfdef
  have hf : ∀ g, ∑ h, f h * f (h + g) = (if g = 0 then (n : ℤ) else 0) + lam := by
    intro g
    by_cases hg : g = 0
    · subst hg
      rw [ite_eq_left rfl]
      simp only [hfdef, add_zero]
      have hk : ∑ x, (D x : ℤ) * D x = k := by
        rw [← hD.1, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        cases D x <;> simp
      rw [hk]
      linarith
    · rw [ite_eq_right hg, zero_add]
      exact hD.2 g hg
  have hf1 : ∀ h, f h = -1 ∨ f h = 0 ∨ f h = 1 := fun h => by
    simp only [hfdef]
    cases D h <;> simp
  have hn0 : n ≠ 0 := by omega
  set tu : (ZMod m)ˣ := ZMod.unitOfCoprime t htm with htudef
  have htu : (tu : ZMod m) = t := ZMod.coe_unitOfCoprime t htm
  have hlev : ∀ g, ∃ y : ZMod m, g ∈ w.divisors → (c : ZMod m) * y = 0 ∧
      ∀ u : ZMod m, ¬ 2 ∣ u.val → Nat.gcd u.val w = g →
        Descent.chi (u * (tu : ZMod m)) f = ZMod.stdAddChar (u * y) * Descent.chi u f := by
    intro g
    by_cases hg : g ∈ w.divisors
    · have hgw := Nat.dvd_of_mem_divisors hg
      obtain ⟨s, -, hs'⟩ := hs g hg
      obtain ⟨y, hy⟩ := exists_level_two hn0 hf ha hm hw2 tu (by rw [htu]; exact htr)
        (Nat.even_iff.2 hr) (by rw [htu]; exact hs1) (by rw [htu]; exact hs2) hhalf hgw
        ⟨s, hs'⟩ fun r hr' hrn => by
          obtain ⟨x, -, -, hx⟩ := hR r (Finset.mem_range.2 (Nat.lt_succ_of_le
            (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hrn))) (isPrimeTD_of_prime hr')
            (Nat.mod_eq_zero_of_dvd hrn)
          obtain ⟨h1, h2⟩ := hx g hg
          refine ⟨x.2.1, x.2.2, Nat.dvd_of_mod_eq_zero h1, ?_⟩
          rw [htu, ZMod.val_natCast]
          exact h2
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h0 => absurd h0 hg⟩
  choose Y hY using hlev
  have hYall := uniform_two hf hwm hw0 hm2 h2w hcw (tu : ZMod m) Y hY
    (fun g => (L.lookup g).getD 0) hL hsub
  have h1d : 1 ∈ w.divisors := Nat.one_mem_divisors.2 hw0
  have hrel : ∀ u : ZMod m, ¬ 2 ∣ u.val →
      Descent.chi (u * (tu : ZMod m)) f = ZMod.stdAddChar (u * Y 1) * Descent.chi u f := by
    intro u hu
    have hg : Nat.gcd u.val w ∈ w.divisors := Nat.mem_divisors.2 ⟨Nat.gcd_dvd_right _ _, hw0⟩
    rw [(hY _ hg).2 u hu rfl, hYall _ hg]
  have key := mul_le_two hf hf1 hm2 hcm hc0 hCm tu (hY 1 h1d).1 hrel (b0 := (b0 : ZMod m))
    (by rw [htu]; exact hb0) (by rw [htu]; exact hth) (by rw [htu]; exact horb) hP hA
  omega

end Confinement

end SignedDifferenceSets

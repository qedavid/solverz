module

public import SignedDifferenceSets.Multipliers.Johnsen

/-!
# C109: the signed Johnsen condition `m ∣ gcd(v, s)`

Let `D` be an SDS with parameters `(v, k, λ)` on `G`, `k − λ = m²`, `s = ∑ D`, and `−1` a multiplier
up to sign: `D x = ±D (−x − g)`. Then `m ∣ v · D x − s` for every `x`
(`IsSDS.dvd_card_mul_sub_sum`), so `m ∣ v` and `m ∣ s` when `0 < k < v`
(`IsSDS.dvd_card_and_dvd_sum`); for a difference set (`s = k`) this is Johnsen's Thm 3.4.
Proof (R110): for `ψ ≠ 0`, `ψ(D) · conj ψ(D) = m²` and `conj ψ(D) = ±ψ(g) ψ(D)`, so
`η = ψ(D) / m` has `η⁴ᵛ = 1` and is an algebraic integer; by Fourier inversion
`v · D x − s = m ∑_{ψ ≠ 0} η_ψ ψ(−x)`, a rational algebraic integer times `m`.
No Kronecker theorem is needed. Test: O22 (`Answer.N170`), `m = 3`, `v = 36`, `s = 9`.
-/

@[expose] public section

namespace SignedDifferenceSets.Multipliers

open Finset ComplexConjugate

variable {G : Type*} [AddCommGroup G] [Fintype G] {k : ℕ} {lam : ℤ} {D : G → SignType}

/-- The character value `ψ(D) = ∑ₓ D x · ψ x`. -/
noncomputable def charVal (D : G → SignType) (ψ : AddChar G ℂ) : ℂ :=
  ∑ x, ((D x : ℤ) : ℂ) * ψ x

/-- An SDS has `∑ D x ² = k`. -/
theorem _root_.SignedDifferenceSets.IsSDS.sum_mul_self (hD : IsSDS k lam D) :
    ∑ y, (D y : ℤ) * (D y : ℤ) = k := by
  classical
  rw [← hD.1, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  cases D x <;> simp

/-- `conj ψ(D) · ψ(D) = k − λ` for `ψ ≠ 0`. -/
theorem _root_.SignedDifferenceSets.IsSDS.conj_charVal_mul (hD : IsSDS k lam D)
    {ψ : AddChar G ℂ} (hψ : ψ ≠ 0) : conj (charVal D ψ) * charVal D ψ = (k : ℂ) - lam := by
  classical
  have hsum : ∑ h, ψ h = 0 := AddChar.sum_eq_zero_iff_ne_zero.2 hψ
  calc conj (charVal D ψ) * charVal D ψ
      = ∑ y, ∑ x, ((D y : ℤ) : ℂ) * ψ (-y) * (((D x : ℤ) : ℂ) * ψ x) := by
        rw [charVal, map_sum, Finset.sum_mul_sum]
        simp only [map_mul, map_intCast, AddChar.map_neg_eq_conj]
    _ = ∑ y, ∑ h, ((D y : ℤ) : ℂ) * ((D (y + h) : ℤ) : ℂ) * ψ h := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← Equiv.sum_comp (Equiv.addLeft y)]
        refine Finset.sum_congr rfl fun h _ => ?_
        simp only [Equiv.coe_addLeft]
        rw [AddChar.map_add_eq_mul]
        have : ψ (-y) * ψ y = 1 := by
          rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
        linear_combination ((D y : ℤ) : ℂ) * ((D (y + h) : ℤ) : ℂ) * ψ h * this
    _ = ∑ h, ((∑ y, (D y : ℤ) * (D (y + h) : ℤ) : ℤ) : ℂ) * ψ h := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h _ => ?_
        simp only [Int.cast_sum, Int.cast_mul, Finset.sum_mul]
    _ = (k : ℂ) - lam := by
        have hrest : ∑ h ∈ univ.erase 0, ((∑ y, (D y : ℤ) * (D (y + h) : ℤ) : ℤ) : ℂ) * ψ h =
            lam * ∑ h ∈ univ.erase 0, ψ h := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun h hh => by rw [hD.2 h (Finset.ne_of_mem_erase hh)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), hrest,
          Finset.sum_erase_eq_sub (Finset.mem_univ 0), hsum, AddChar.map_zero_eq_one]
        simp only [add_zero, hD.sum_mul_self]
        push_cast
        ring

/-- `D (−x − g) = ε D x` gives `conj ψ(D) = ε ψ(g) ψ(D)`. -/
theorem conj_charVal_of_symm {g : G} {ε : ℂ}
    (hs : ∀ x, ((D (-x - g) : ℤ) : ℂ) = ε * ((D x : ℤ) : ℂ)) (ψ : AddChar G ℂ) :
    conj (charVal D ψ) = ε * ψ g * charVal D ψ := by
  let e : G ≃ G := (Equiv.neg G).trans (Equiv.subRight g)
  calc conj (charVal D ψ) = ∑ y, ((D y : ℤ) : ℂ) * ψ (-y) := by
        rw [charVal, map_sum]
        simp only [map_mul, map_intCast, AddChar.map_neg_eq_conj]
    _ = ∑ z, ((D (-z - g) : ℤ) : ℂ) * ψ (-(-z - g)) :=
        (Fintype.sum_equiv e (fun z => ((D (-z - g) : ℤ) : ℂ) * ψ (-(-z - g)))
          (fun y => ((D y : ℤ) : ℂ) * ψ (-y)) fun _ => rfl).symm
    _ = ε * ψ g * charVal D ψ := by
        rw [charVal, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [hs, show -(-z - g) = z + g by abel, AddChar.map_add_eq_mul]
        ring

/-- A complex number with `z ^ N = 1`, `N > 0`, is an algebraic integer. -/
theorem isIntegral_of_pow_eq_one {z : ℂ} {N : ℕ} (hN : 0 < N) (h : z ^ N = 1) :
    IsIntegral ℤ z :=
  IsIntegral.of_pow hN (by rw [h]; exact isIntegral_one)

/-- `ψ x ^ |G| = 1`. -/
theorem addChar_pow_card_eq_one (ψ : AddChar G ℂ) (x : G) : ψ x ^ Fintype.card G = 1 := by
  rw [← AddChar.map_nsmul_eq_pow, card_nsmul_eq_zero, AddChar.map_zero_eq_one]

/-- Fourier inversion: `∑_ψ ψ(D) ψ(−x) = |G| · D x`. -/
theorem sum_charVal_mul (D : G → SignType) (x : G) :
    ∑ ψ : AddChar G ℂ, charVal D ψ * ψ (-x) = Fintype.card G * ((D x : ℤ) : ℂ) := by
  classical
  simp only [charVal, Finset.sum_mul]
  rw [Finset.sum_comm]
  have e : ∀ y, ∑ ψ : AddChar G ℂ, ((D y : ℤ) : ℂ) * ψ y * ψ (-x) =
      ((D y : ℤ) : ℂ) * ∑ ψ : AddChar G ℂ, ψ (y - x) := by
    intro y
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul]
    ring
  simp only [e, AddChar.sum_apply_eq_ite, sub_eq_zero, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ x]
  simp only [Finset.mem_univ, ↓reduceIte]
  ring

/-- `m ∣ N` when `N = m · A` with `A` an algebraic integer. -/
theorem dvd_of_eq_mul_isIntegral {N m : ℤ} {A : ℂ} (hA : IsIntegral ℤ A)
    (h : (N : ℂ) = m * A) : m ∣ N := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp only [Int.cast_zero, zero_mul, Int.cast_eq_zero] at h
    simp [h]
  have hmC : (m : ℂ) ≠ 0 := Int.cast_ne_zero.2 hm
  have hq : algebraMap ℚ ℂ ((N : ℚ) / m) = A := by
    rw [map_div₀, map_intCast, map_intCast, h]
    field_simp
  have hqi : IsIntegral ℤ ((N : ℚ) / m) := by
    rw [← isIntegral_algebraMap_iff (A := ℚ) (B := ℂ), hq]
    exact hA
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hqi
  refine ⟨y, ?_⟩
  have hmQ : (m : ℚ) ≠ 0 := Int.cast_ne_zero.2 hm
  have : (N : ℚ) = m * y := by
    rw [eq_div_iff hmQ] at hy
    simp only [algebraMap_int_eq, eq_intCast] at hy
    linarith
  exact_mod_cast this

omit [Fintype G] in
/-- From `D x = ±D (−x − g)`: some `ε = ±1` has `D (−x − g) = ε D x` for all `x`. -/
theorem exists_sign_of_symm {g : G}
    (hsym : (∀ x, D x = D (-x - g)) ∨ ∀ x, D x = -D (-x - g)) :
    ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ x, ((D (-x - g) : ℤ) : ℂ) = ε * ((D x : ℤ) : ℂ) := by
  have hinv (x : G) : -(-x - g) - g = x := by abel
  rcases hsym with h | h
  · refine ⟨1, by norm_num, fun x => ?_⟩
    rw [one_mul, h (-x - g), hinv]
  · refine ⟨-1, by norm_num, fun x => ?_⟩
    rw [h (-x - g), hinv, SignType.coe_neg, Int.cast_neg]
    ring

/-- **The signed Johnsen condition.** An SDS with `k − λ = m²` and `D x = ±D (−x − g)` has
`m ∣ |G| · D x − ∑ D` for every `x`. -/
theorem _root_.SignedDifferenceSets.IsSDS.dvd_card_mul_sub_sum (hD : IsSDS k lam D) {m : ℕ}
    (hn : (k : ℤ) - lam = m ^ 2)
    (hsym : ∃ g : G, (∀ x, D x = D (-x - g)) ∨ ∀ x, D x = -D (-x - g)) (x : G) :
    (m : ℤ) ∣ Fintype.card G * (D x : ℤ) - ∑ y, (D y : ℤ) := by
  classical
  obtain ⟨g, hg⟩ := hsym
  obtain ⟨ε, hε, hs⟩ := exists_sign_of_symm hg
  have hnC : (k : ℂ) - lam = (m : ℂ) ^ 2 := by exact_mod_cast hn
  -- `ψ(D)² · εψ(g) = m²` for `ψ ≠ 0`.
  have hsq {ψ : AddChar G ℂ} (hψ : ψ ≠ 0) : charVal D ψ ^ 2 * (ε * ψ g) = (m : ℂ) ^ 2 := by
    rw [← hnC, ← hD.conj_charVal_mul hψ, conj_charVal_of_symm hs]
    ring
  -- `η = ψ(D) / m` is an algebraic integer and `ψ(D) = m η`.
  have hη {ψ : AddChar G ℂ} (hψ : ψ ≠ 0) :
      IsIntegral ℤ (charVal D ψ / m) ∧ charVal D ψ = m * (charVal D ψ / m) := by
    rcases eq_or_ne (m : ℂ) 0 with hm | hm
    · have h0 : charVal D ψ = 0 := by
        have := hsq hψ
        rw [hm] at this
        have hu : ε * ψ g ≠ 0 := by
          refine mul_ne_zero (fun h => by simp [h] at hε) ?_
          exact fun h => by simpa [h] using addChar_pow_card_eq_one ψ g
        exact pow_eq_zero_iff (n := 2) two_ne_zero |>.1
          ((mul_eq_zero.1 (by simpa using this)).resolve_right hu)
      simp [h0, hm, isIntegral_zero]
    refine ⟨?_, by field_simp⟩
    have hN : 0 < 4 * Fintype.card G := by have := Fintype.card_pos (α := G); omega
    refine isIntegral_of_pow_eq_one hN ?_
    have h1 : (charVal D ψ / m) ^ 2 * (ε * ψ g) = 1 := by
      rw [div_pow, div_mul_eq_mul_div, hsq hψ, div_self (pow_ne_zero 2 hm)]
    have h2 : (ε * ψ g) ^ (2 * Fintype.card G) = 1 := by
      rw [mul_pow, pow_mul, hε, one_pow, one_mul, pow_mul', addChar_pow_card_eq_one, one_pow]
    have h3 := congrArg (· ^ (2 * Fintype.card G)) h1
    simp only [one_pow] at h3
    rw [mul_pow, h2, mul_one, ← pow_mul,
      show 2 * (2 * Fintype.card G) = 4 * Fintype.card G by ring] at h3
    exact h3
  -- Fourier inversion, the trivial character split off.
  have hinv := sum_charVal_mul D x
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : AddChar G ℂ))] at hinv
  have h0 : charVal D 0 * (0 : AddChar G ℂ) (-x) = ((∑ y, (D y : ℤ) : ℤ) : ℂ) := by
    simp [charVal]
  set A : ℂ := ∑ ψ ∈ Finset.univ.erase 0, charVal D ψ / m * ψ (-x) with hA
  have hrest : ∑ ψ ∈ Finset.univ.erase (0 : AddChar G ℂ), charVal D ψ * ψ (-x) = m * A := by
    rw [hA, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ψ hψ => ?_
    conv_lhs => rw [(hη (Finset.ne_of_mem_erase hψ)).2]
    ring
  have hAi : IsIntegral ℤ A :=
    IsIntegral.sum _ fun ψ hψ => (hη (Finset.ne_of_mem_erase hψ)).1.mul
      (isIntegral_of_pow_eq_one Fintype.card_pos (addChar_pow_card_eq_one ψ (-x)))
  refine dvd_of_eq_mul_isIntegral hAi ?_
  rw [h0, hrest] at hinv
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  linear_combination -hinv

/-- With `0 < k < v`: `m ∣ v` and `m ∣ s`, so `m ∣ gcd(v, s)`. -/
theorem _root_.SignedDifferenceSets.IsSDS.dvd_card_and_dvd_sum (hD : IsSDS k lam D) {m : ℕ}
    (hn : (k : ℤ) - lam = m ^ 2)
    (hsym : ∃ g : G, (∀ x, D x = D (-x - g)) ∨ ∀ x, D x = -D (-x - g))
    (hk0 : 0 < k) (hkv : k < Fintype.card G) :
    (m : ℤ) ∣ Fintype.card G ∧ (m : ℤ) ∣ ∑ y, (D y : ℤ) := by
  classical
  have hs : (m : ℤ) ∣ ∑ y, (D y : ℤ) := by
    obtain ⟨x, hx⟩ : ∃ x, D x = 0 := by
      by_contra hall
      simp only [not_exists] at hall
      have : (Finset.univ.filter fun x => D x ≠ 0) = Finset.univ :=
        Finset.filter_true_of_mem fun x _ => hall x
      have hc := hD.1
      rw [this, Finset.card_univ] at hc
      omega
    have := hD.dvd_card_mul_sub_sum hn hsym x
    simpa [hx] using this
  refine ⟨?_, hs⟩
  obtain ⟨x, hx⟩ : ∃ x, D x ≠ 0 := by
    have hc : 0 < (Finset.univ.filter fun x => D x ≠ 0).card := by rw [hD.1]; exact hk0
    obtain ⟨x, hx⟩ := Finset.card_pos.1 hc
    exact ⟨x, (Finset.mem_filter.1 hx).2⟩
  have hv : (m : ℤ) ∣ Fintype.card G * (D x : ℤ) := by
    simpa using dvd_add (hD.dvd_card_mul_sub_sum hn hsym x) hs
  rcases hd : D x with _ | _ | _
  · exact absurd hd hx
  · simpa [hd] using hv
  · simpa [hd] using hv

/-- `−1` a multiplier (`t = |G| − 1`): `m ∣ v · D x − s` for every `x`. -/
theorem _root_.SignedDifferenceSets.IsSDS.dvd_card_mul_sub_sum_of_isMultiplier
    (hD : IsSDS k lam D) {m : ℕ}
    (hn : (k : ℤ) - lam = m ^ 2) (hM : IsMultiplier D (Fintype.card G - 1)) (x : G) :
    (m : ℤ) ∣ Fintype.card G * (D x : ℤ) - ∑ y, (D y : ℤ) :=
  let ⟨g, hg⟩ := exists_neg_of_isMultiplier hM
  hD.dvd_card_mul_sub_sum hn ⟨g, Or.inl hg⟩ x

/-- `−1` a multiplier and `0 < k < v`: `m ∣ v` and `m ∣ s`. -/
theorem _root_.SignedDifferenceSets.IsSDS.dvd_card_and_dvd_sum_of_isMultiplier
    (hD : IsSDS k lam D) {m : ℕ}
    (hn : (k : ℤ) - lam = m ^ 2) (hM : IsMultiplier D (Fintype.card G - 1))
    (hk0 : 0 < k) (hkv : k < Fintype.card G) :
    (m : ℤ) ∣ Fintype.card G ∧ (m : ℤ) ∣ ∑ y, (D y : ℤ) :=
  let ⟨g, hg⟩ := exists_neg_of_isMultiplier hM
  hD.dvd_card_and_dvd_sum hn ⟨g, Or.inl hg⟩ hk0 hkv

namespace Johnsen.N170

open Answer.N170

/-- O22 has `s = ∑ D = 9` (10 plus, 1 minus). -/
theorem sum_eq : ∑ y, (sds y : ℤ) = 9 := by
  decide +kernel

/-- The signed condition on O22: `m = 3` divides `v = 36` and `s = 9`, though not `k = 11`. -/
theorem signed_dvd :
    (3 : ℤ) ∣ Fintype.card (ZMod 6 × ZMod 6) ∧ (3 : ℤ) ∣ ∑ y, (sds y : ℤ) :=
  isSDS.dvd_card_and_dvd_sum_of_isMultiplier (m := 3) (by norm_num) isMultiplier_card_sub_one
    (by norm_num) (by rw [card_eq]; norm_num)

/-- Consistent with the data: `gcd(36, 9) = 9`, and `3 ∣ 9`. -/
theorem signed_dvd_gcd : (3 : ℤ) ∣ Int.gcd (Fintype.card (ZMod 6 × ZMod 6)) (∑ y, (sds y : ℤ)) := by
  rw [card_eq, sum_eq]; decide

end Johnsen.N170

end SignedDifferenceSets.Multipliers

module

public import SignedDifferenceSets.Confinement

/-!
# P2, general form: thm. confinement and prop. levels with the printed `t` (C72)

`Confinement.mul_le_of_confined` and `Confinement.exists_level` take the arithmetic of `t` as
hypotheses (`T = t − 1` with `T² = pT = T (u/p) = 0`, `T b₀ = u/p`, `T x` generating `P`, two
cardinalities; `t^p = 1`, `Σ_(l<p) t^l = p`, an idempotent `κ`, the decomposition groups per
level, `n ≠ 0`). Here they are derived from the printed conditions on an integer `t`:

- `mul_le_of_confined` (thm. confinement): `p` odd, `p² ∣ u`, `t ≡ 1 (mod u/p)`,
  `t ≢ 1 (mod u)`, `y ∈ P` with `χ(f^(t)) = χ(y) χ(f)` for every `χ` nontrivial on `P` (the
  `χ_x` with `p ∤ x`) give `p (p − 1) n ≤ (u/p)(p² − 1)`;
- `exists_level` (prop. levels): `u = p² w`, `p ∤ w`, `t ≡ 1 (mod p w)`, `t ≢ 1 (mod u)`, `t` in
  the decomposition group modulo `u` of every prime `r ∣ n` (`t ≡ r^e` modulo the `r`-free part
  of `u`) give for each `g ∣ w` a `y_g ∈ P` for the characters of order `u/g` (the `χ_x` with
  `p ∤ x`, `gcd(x, w) = g`);
- `mul_le_of_levels` (prop. levels, last sentence): one `y` for all levels gives the bound.

`f` is the SDS as an integer function (autocorrelation `n [g = 0] + μ`); the characters are
`Descent.chi`. Arithmetic helpers: `card_filter_dvd_val`, `card_natCast_mul_eq_zero`,
`natCast_mul_eq_of_modEq`, `one_add_pow_of_mul_self_eq_zero`, `exists_eq_one_add`,
`chi_eq_zero_of_autocorr_zero`.
-/

@[expose] public section

open Finset ComplexConjugate

namespace SignedDifferenceSets.General

/-! ### Arithmetic in `ZMod u` -/

/-- `#{x : ZMod u | e ∣ x.val} = u / e` for `e ∣ u`. -/
theorem card_filter_dvd_val {u e : ℕ} [NeZero u] (he : e ∣ u) (he0 : 0 < e) :
    (univ.filter fun x : ZMod u => e ∣ x.val).card = u / e := by
  have h1 : (univ.filter fun x : ZMod u => e ∣ x.val).card =
      ((range u).filter (e ∣ ·)).card := by
    refine card_nbij (fun x => x.val) (fun x hx => ?_)
      (fun x _ y _ hxy => ZMod.val_injective u hxy) (fun y hy => ?_)
    · have hx' := (mem_filter.1 (mem_coe.1 hx)).2
      exact mem_coe.2 (mem_filter.2 ⟨mem_range.2 (ZMod.val_lt x), hx'⟩)
    · obtain ⟨hy1, hy2⟩ := mem_filter.1 (mem_coe.1 hy)
      refine ⟨(y : ZMod u), mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩), ?_⟩
      · rw [ZMod.val_natCast_of_lt (mem_range.1 hy1)]
        exact hy2
      · exact ZMod.val_natCast_of_lt (mem_range.1 hy1)
  have h2 : (range u).filter (e ∣ ·) = (range (u / e)).image (e * ·) := by
    ext x
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hx, i, rfl⟩
      exact ⟨i, (Nat.mul_lt_mul_left he0).1 (by rwa [Nat.mul_div_cancel' he]), rfl⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨?_, dvd_mul_right e i⟩
      calc e * i < e * (u / e) := (Nat.mul_lt_mul_left he0).2 hi
        _ = u := Nat.mul_div_cancel' he
  rw [h1, h2, card_image_of_injective _ fun a b h => Nat.eq_of_mul_eq_mul_left he0 h,
    card_range]

/-- `#{z : ZMod u | d z = 0} = d` for `u = e d`. -/
theorem card_natCast_mul_eq_zero {u d e : ℕ} [NeZero u] (hu : u = e * d) (hd : 0 < d) :
    (univ.filter fun z : ZMod u => (d : ZMod u) * z = 0).card = d := by
  have he : 0 < e := Nat.pos_of_ne_zero fun h => NeZero.ne u (by rw [hu, h, zero_mul])
  rw [filter_congr fun z _ => InertiaDescent.natCast_mul_eq_zero_iff hu hd z,
    card_filter_dvd_val ⟨d, hu⟩ he, hu, Nat.mul_div_cancel_left d he]

/-- `e a = e b` in `ZMod (e d)` if `a ≡ b (mod d)`. -/
theorem natCast_mul_eq_of_modEq {u d e a b : ℕ} (hu : u = e * d) (h : a ≡ b [MOD d]) :
    (e : ZMod u) * a = (e : ZMod u) * b := by
  have h' := Nat.ModEq.mul_left' e h
  rw [← hu] at h'
  have := (ZMod.natCast_eq_natCast_iff _ _ _).2 h'
  push_cast at this
  exact this

/-- `(1 + T)^k = 1 + k T` if `T² = 0`. -/
theorem one_add_pow_of_mul_self_eq_zero {R : Type*} [CommRing R] {T : R} (hT : T * T = 0) :
    ∀ k : ℕ, (1 + T) ^ k = 1 + k * T
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, one_add_pow_of_mul_self_eq_zero hT k]
    push_cast
    linear_combination (k : R) * hT

/-- `t ≡ 1 (mod u/p)`, `t ≢ 1 (mod u)` with `u = p m'`, `p ∣ m'`: `t` is a unit mod `u` and
`t = 1 + m' j` with `p ∤ j`. -/
theorem exists_eq_one_add {u p m' t : ℕ} (hp : p.Prime) (hu : u = p * m') (hpm : p ∣ m')
    (ht : t ≡ 1 [MOD m']) (ht1 : ¬ t ≡ 1 [MOD u]) :
    Nat.Coprime t u ∧ ∃ j : ℕ, ¬ p ∣ j ∧ (t : ZMod u) = 1 + (m' : ZMod u) * j := by
  have hcop : Nat.Coprime t m' := by
    have := ht.gcd_eq
    rwa [Nat.gcd_one_left] at this
  refine ⟨(Nat.Coprime.mul_right hcop hcop).coprime_dvd_right
    (by rw [hu]; exact Nat.mul_dvd_mul_right hpm m'), ?_⟩
  have ht0 : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · rw [h0] at hcop
      have h1 : m' = 1 := by simpa using hcop
      rw [h1] at hpm
      exact absurd (Nat.le_of_dvd one_pos hpm) (by have := hp.two_le; omega)
    · exact h0
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' ht0).1 ht.symm
  refine ⟨j, fun ⟨l, hl⟩ => ht1 ?_, ?_⟩
  · have h1 : t - 1 = u * l := by rw [hj, hl, hu]; ring
    have e : t = 1 + u * l := by rw [← h1]; omega
    rw [e]
    exact Nat.add_mul_mod_self_left 1 u l
  · have e : t = 1 + m' * j := by rw [← hj]; omega
    rw [e]
    push_cast
    ring

/-- With autocorrelation `0 [g = 0] + μ`, every character `χ_a`, `a ≠ 0`, vanishes. -/
theorem chi_eq_zero_of_autocorr_zero {u : ℕ} [NeZero u] {f : ZMod u → ℤ} {μ : ℤ}
    (hf : ∀ g, ∑ h, f h * f (h + g) = (if g = 0 then ((0 : ℕ) : ℤ) else 0) + μ) {a : ZMod u}
    (ha : a ≠ 0) : Descent.chi a f = 0 := by
  have h := Descent.chi_mul_conj_eq hf ha
  rw [Complex.mul_conj] at h
  simpa using h

/-! ### Thm. confinement -/

/-- Thm. confinement (C72) as printed: `p` odd, `p² ∣ u`, `f` with values in `{0, ±1}` and
autocorrelation `n [g = 0] + μ`, `t ≡ 1 (mod u/p)`, `t ≢ 1 (mod u)`, and `y ∈ P` with
`χ(f^(t)) = χ(y) χ(f)` for every character nontrivial on `P` give
`p (p − 1) n ≤ (u/p)(p² − 1)`. -/
theorem mul_le_of_confined {u : ℕ} [NeZero u] {f : ZMod u → ℤ} {n : ℕ} {μ : ℤ}
    (hf : ∀ g, ∑ h, f h * f (h + g) = (if g = 0 then (n : ℤ) else 0) + μ)
    (hf1 : ∀ h, f h = -1 ∨ f h = 0 ∨ f h = 1) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpu : p * p ∣ u) {t : ℕ} (ht : t ≡ 1 [MOD u / p]) (ht1 : ¬ t ≡ 1 [MOD u]) {y : ZMod u}
    (hy : (p : ZMod u) * y = 0)
    (hrel : ∀ x : ZMod u, ¬ p ∣ x.val →
      Descent.chi (x * (t : ZMod u)) f = ZMod.stdAddChar (x * y) * Descent.chi x f) :
    (p : ℤ) * (p - 1) * n ≤ ((u / p : ℕ) : ℤ) * ((p : ℤ) * p - 1) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp0 := hp.pos
  obtain ⟨m', hm'⟩ : ∃ m', u / p = m' := ⟨_, rfl⟩
  have hpdvd : p ∣ u := (Dvd.intro p rfl).trans hpu
  have hum : u = p * m' := by rw [← hm']; exact (Nat.mul_div_cancel' hpdvd).symm
  have hum' : u = m' * p := by rw [hum, mul_comm]
  have hpm' : p ∣ m' := by rw [← hm']; exact Nat.dvd_div_of_mul_dvd hpu
  rw [hm'] at ht
  obtain ⟨hcop, j, hpj, htj⟩ := exists_eq_one_add hp hum hpm' ht ht1
  set tu : (ZMod u)ˣ := ZMod.unitOfCoprime t hcop
  have htu : (tu : ZMod u) = t := ZMod.coe_unitOfCoprime t hcop
  have hT : (t : ZMod u) - 1 = (m' : ZMod u) * j := by rw [htj]; ring
  have hm'2 : (m' : ZMod u) * m' = 0 := by
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff, hum]
    exact Nat.mul_dvd_mul_right hpm' m'
  have hpm'Z : (p : ZMod u) * m' = 0 := by rw [← Nat.cast_mul, ← hum, ZMod.natCast_self]
  -- `b₀ = j⁻¹ mod p`
  have hjp : (j : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  set jinv := ((j : ZMod p)⁻¹).val
  have hjinv : j * jinv ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ _).1 (by
    push_cast
    rw [ZMod.natCast_zmod_val, mul_inv_cancel₀ hjp])
  refine Confinement.mul_le_of_confined hf hf1 hp hp2 hpu tu hy (by rwa [htu]) (b0 := jinv)
    (by rw [htu, hT]; linear_combination ((j : ZMod u) * j) * hm'2)
    (by rw [htu, hT]; linear_combination (j : ZMod u) * hpm'Z)
    (by rw [hm', htu, hT]; linear_combination (j : ZMod u) * hm'2) ?_ ?_
    (card_natCast_mul_eq_zero hum' hp0) (card_filter_dvd_val hpdvd hp0)
  · rw [hm', htu, hT, mul_assoc, ← Nat.cast_mul, natCast_mul_eq_of_modEq hum' hjinv,
      Nat.cast_one, mul_one]
  · intro x hx k _
    rw [hm']
    set a := j * x.val with ha_def
    have ha : (a : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun h => (hp.dvd_mul.1 h).elim hpj hx
    set i := ((k : ZMod p) * (a : ZMod p)⁻¹).val
    have hia : i * a ≡ k [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ _).1 (by
      push_cast
      rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ ha, mul_one])
    refine ⟨i, mem_range.2 (ZMod.val_lt _), ?_⟩
    rw [htu, hT]
    calc ((k * m' : ℕ) : ZMod u) = (m' : ZMod u) * k := by push_cast; ring
      _ = (m' : ZMod u) * ((i * a : ℕ) : ZMod u) := (natCast_mul_eq_of_modEq hum' hia).symm
      _ = (i : ZMod u) * ((m' : ZMod u) * j * x) := by
        conv_rhs => rw [← ZMod.natCast_zmod_val x]
        rw [ha_def]
        push_cast
        ring

/-! ### Prop. levels -/

/-- Prop. levels (C72) as printed: `u = p² w`, `p` odd, `p ∤ w`, `t ≡ 1 (mod p w)`,
`t ≢ 1 (mod u)`, `t` in the decomposition group modulo `u` of every prime `r ∣ n`; then for each
`g ∣ w` there is `y ∈ P` with `χ_x(f^(t)) = χ_x(y) χ_x(f)` for the characters `χ_x` of order
`u/g` (`p ∤ x`, `gcd(x, w) = g`). -/
theorem exists_level {u : ℕ} [NeZero u] {f : ZMod u → ℤ} {n : ℕ} {μ : ℤ}
    (hf : ∀ g, ∑ h, f h * f (h + g) = (if g = 0 then (n : ℤ) else 0) + μ) {p w : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hu : u = p * p * w) (hpw : ¬ p ∣ w) {t : ℕ}
    (ht : t ≡ 1 [MOD p * w]) (ht1 : ¬ t ≡ 1 [MOD u])
    (hdec : ∀ r : ℕ, r.Prime → r ∣ n → ∃ e : ℕ, t ≡ r ^ e [MOD u / r ^ u.factorization r])
    {g : ℕ} (hg : g ∣ w) :
    ∃ y : ZMod u, (p : ZMod u) * y = 0 ∧ ∀ x : ZMod u, ¬ p ∣ x.val → Nat.gcd x.val w = g →
      Descent.chi (x * (t : ZMod u)) f = ZMod.stdAddChar (x * y) * Descent.chi x f := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p * p) := ⟨Nat.mul_ne_zero hp.ne_zero hp.ne_zero⟩
  have hp0 := hp.pos
  have hum : u = p * (p * w) := by rw [hu, mul_assoc]
  obtain ⟨hcop, j, -, htj⟩ := exists_eq_one_add hp hum (dvd_mul_right p w) ht ht1
  set tu : (ZMod u)ˣ := ZMod.unitOfCoprime t hcop
  have htu : (tu : ZMod u) = t := ZMod.coe_unitOfCoprime t hcop
  -- `n = 0`: every character with `p ∤ x` vanishes
  rcases Nat.eq_zero_or_pos n with hn0 | hn0
  · subst hn0
    refine ⟨0, mul_zero _, fun x hx _ => ?_⟩
    have hx0 : x ≠ 0 := fun h => hx (by rw [h, ZMod.val_zero]; exact dvd_zero p)
    have hxt : x * (t : ZMod u) ≠ 0 := by
      rw [← htu]
      exact fun h => hx0 ((Units.mul_left_eq_zero tu).1 h)
    rw [chi_eq_zero_of_autocorr_zero hf hx0, chi_eq_zero_of_autocorr_zero hf hxt, mul_zero]
  have hpw1 : Nat.Coprime p w := (Nat.Prime.coprime_iff_not_dvd hp).2 hpw
  have hp21 : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).2 hp2
  have hpw2 : Nat.Coprime p (2 * w) := Nat.Coprime.mul_right hp21 hpw1
  -- `T = t − 1 = p w j`: `T² = 0`, `p T = 0`
  set T : ZMod u := ((p * w : ℕ) : ZMod u) * j with hTdef
  have htT : (t : ZMod u) = 1 + T := htj
  have hpT : (p : ZMod u) * T = 0 := by
    rw [hTdef, ← mul_assoc, ← Nat.cast_mul, ← hum, ZMod.natCast_self, zero_mul]
  have hTT : T * T = 0 := by
    have hdvd : u ∣ (p * w) * (p * w) := by rw [hu]; exact ⟨w, by ring⟩
    have h0 : ((p * w : ℕ) : ZMod u) * ((p * w : ℕ) : ZMod u) = 0 := by
      rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      exact hdvd
    rw [hTdef]
    linear_combination ((j : ZMod u) * j) * h0
  have htp : (t : ZMod u) ^ p = 1 := by
    rw [htT, one_add_pow_of_mul_self_eq_zero hTT, hpT, add_zero]
  have hS : ∑ l ∈ range p, (t : ZMod u) ^ l = p := by
    obtain ⟨q, hq⟩ := (hp.eq_two_or_odd'.resolve_left hp2)
    have hsum : ∑ l ∈ range p, l = p * q := by
      have h := sum_range_id_mul_two p
      rw [hq, Nat.add_sub_cancel] at h
      rw [hq]
      exact Nat.eq_of_mul_eq_mul_right two_pos (by rw [h]; ring)
    simp only [htT, one_add_pow_of_mul_self_eq_zero hTT, sum_add_distrib, sum_const, card_range,
      nsmul_eq_mul, mul_one, ← sum_mul]
    rw [← Nat.cast_sum, hsum, Nat.cast_mul, mul_comm (p : ZMod u), mul_assoc, hpT, mul_zero,
      add_zero]
  -- `κ = w w⁻¹`, with `w⁻¹` taken mod `p²`
  have hwq : Nat.Coprime w (p * p) := (Nat.Coprime.mul_left hpw1 hpw1).symm
  set winv := ((w : ZMod (p * p))⁻¹).val
  have hwinv : w * winv ≡ 1 [MOD p * p] := (ZMod.natCast_eq_natCast_iff _ _ _).1 (by
    push_cast
    rw [ZMod.natCast_zmod_val]
    exact ZMod.coe_mul_inv_eq_one w hwq)
  have huw : u = w * (p * p) := by rw [hu, mul_comm]
  have hqκ : ((p * p : ℕ) : ZMod u) * ((w * winv : ℕ) : ZMod u) = 0 := by
    rw [← Nat.cast_mul, ← mul_assoc, ← hu, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have hwκ : (w : ZMod u) * (1 - ((w * winv : ℕ) : ZMod u)) = 0 := by
    have h := natCast_mul_eq_of_modEq huw hwinv
    rw [Nat.cast_one] at h
    linear_combination -h
  have hs : ∃ s : ZMod u, s * g * ((w * winv : ℕ) : ZMod u) = ((w * winv : ℕ) : ZMod u) := by
    have hgq : Nat.Coprime g (p * p) := Nat.Coprime.coprime_dvd_left hg hwq
    refine ⟨(((g : ZMod (p * p))⁻¹).val : ℕ), ?_⟩
    have hginv : ((g : ZMod (p * p))⁻¹).val * g * winv ≡ winv [MOD p * p] := by
      have h1 : ((g : ZMod (p * p))⁻¹).val * g ≡ 1 [MOD p * p] :=
        (ZMod.natCast_eq_natCast_iff _ _ _).1 (by
          push_cast
          rw [ZMod.natCast_zmod_val]
          exact (mul_comm _ _).trans (ZMod.coe_mul_inv_eq_one g hgq))
      simpa using h1.mul_right winv
    have h := natCast_mul_eq_of_modEq huw hginv
    push_cast at h ⊢
    linear_combination h
  refine (Confinement.exists_level hn0.ne' hf hp hu (Nat.Coprime.mul_left hpw2 hpw2) hpw2 tu
    (by rw [htu]; exact htp) (by rw [htu]; exact hS) hqκ hwκ hg hs fun r hr hrn => ?_).imp
    fun y hy => ⟨hy.1, fun x hx hxg => by rw [← htu]; exact hy.2 x hx hxg⟩
  -- the decomposition group at the level `u / g`
  obtain ⟨e, he⟩ := hdec r hr hrn
  have hgu : u / g ∣ u := Nat.div_dvd_of_dvd (hg.trans ⟨p * p, by rw [huw]⟩)
  refine ⟨(u / g).factorization r, e, Nat.ordProj_dvd _ r, ?_⟩
  rw [htu, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hgu]
  have h1 : u / g / r ^ (u / g).factorization r ∣ u / g := Nat.div_dvd_of_dvd (Nat.ordProj_dvd _ r)
  exact ((Nat.mod_modEq t (u / g)).of_dvd h1).trans
    (he.of_dvd (Nat.ordCompl_dvd_ordCompl_of_dvd hgu r))

/-- Prop. levels (C72), last sentence: if one `y ∈ P` serves every level `g ∣ w`, then
`p (p − 1) n ≤ (u/p)(p² − 1)`. -/
theorem mul_le_of_levels {u : ℕ} [NeZero u] {f : ZMod u → ℤ} {n : ℕ} {μ : ℤ}
    (hf : ∀ g, ∑ h, f h * f (h + g) = (if g = 0 then (n : ℤ) else 0) + μ)
    (hf1 : ∀ h, f h = -1 ∨ f h = 0 ∨ f h = 1) {p w : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hu : u = p * p * w) {t : ℕ} (ht : t ≡ 1 [MOD p * w]) (ht1 : ¬ t ≡ 1 [MOD u]) {y : ZMod u}
    (hy : (p : ZMod u) * y = 0)
    (hall : ∀ g, g ∣ w → ∀ x : ZMod u, ¬ p ∣ x.val → Nat.gcd x.val w = g →
      Descent.chi (x * (t : ZMod u)) f = ZMod.stdAddChar (x * y) * Descent.chi x f) :
    (p : ℤ) * (p - 1) * n ≤ ((u / p : ℕ) : ℤ) * ((p : ℤ) * p - 1) := by
  have hup : u / p = p * w := by rw [hu, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
  exact mul_le_of_confined hf hf1 hp hp2 ⟨w, hu⟩ (by rwa [hup]) ht1 hy fun x hx =>
    hall _ (Nat.gcd_dvd_right _ _) x hx rfl

end SignedDifferenceSets.General

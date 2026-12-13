module

public import SignedDifferenceSets.IntegerChannel
public import SignedDifferenceSets.General.Confinement

/-!
# P2, general form: thm. intchannel with the printed `t` (C76)

`IntegerChannel.exists_level_sign`, `fixed_of_rel` and `mul_le_of_fixed` take the arithmetic of
`t` as hypotheses (`t^(p−1) = 1`, `Σ_(l<p−1) t^l = (p − 1)(1 − κ)` for an idempotent `κ`,
`t` fixing `V`, the powers of `t` carrying `w` to all of `P ∖ 0`, two cardinalities, the
decomposition groups per level, `n ≠ 0`). Here, on `ℤ_u`, `u = p w`, `p` an odd prime, `p ∤ w`,
they come from the printed conditions on an integer `t`: `t ≡ 1 (mod w)` and `t` a primitive
root mod `p`.

- `exists_level_sign` (thm. intchannel, first part): with `gcd(p − 1, 2w) = 2` and `t` in the
  decomposition group modulo `u` of every prime `r ∣ n`, each `g ∣ w` has `ε_g = ±1` and
  `y_g ∈ P` with `χ_x(f^(t)) = ε_g χ_x(y_g) χ_x(f)` for the characters of order `u/g`
  (`p ∤ x`, `gcd(x, w) = g`);
- `le_of_channel` (second part): if all `ε_g = 1` and all `y_g` are one `y`, then `n ≤ 4w`
  (a translate of `f` is fixed by `t`: `fixed_of_rel`, `mul_le_of_fixed`).

Helpers: `exists_eq_one_add_of_primitive` (`t = 1 + w j`, `p ∤ j`, `t` a unit) and
`exists_kappa` (`κ = w w⁻¹`, `w⁻¹` mod `p`).
-/

@[expose] public section

open Finset

namespace SignedDifferenceSets.General

/-- `t ≡ 1 (mod w)` and a primitive root mod an odd prime `p`: `t` is a unit mod `p w` and
`t = 1 + w j` with `p ∤ j`. -/
theorem exists_eq_one_add_of_primitive {p w t : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ht : t ≡ 1 [MOD w]) (hprim : IsPrimitiveRoot (t : ZMod p) (p - 1)) :
    Nat.Coprime t (p * w) ∧ ∃ j : ℕ, ¬ p ∣ j ∧ (t : ZMod (p * w)) = 1 + (w : ZMod (p * w)) * j := by
  have : Fact p.Prime := ⟨hp⟩
  have hp3 : 1 < p - 1 := by have := hp.two_le; omega
  have ht0 : (t : ZMod p) ≠ 0 := hprim.ne_zero (by omega)
  have hpt : ¬ p ∣ t := fun h => ht0 ((ZMod.natCast_eq_zero_iff t p).2 h)
  have hcw : Nat.Coprime t w := by
    have := ht.gcd_eq
    rwa [Nat.gcd_one_left] at this
  have hcp : Nat.Coprime t p := Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpt)
  refine ⟨Nat.Coprime.mul_right hcp hcw, ?_⟩
  have ht1 : 1 ≤ t := Nat.pos_of_ne_zero fun h => hpt (by rw [h]; exact dvd_zero p)
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' ht1).1 ht.symm
  have e : t = 1 + w * j := by rw [← hj]; omega
  refine ⟨j, fun hpj => hprim.ne_one hp3 ?_, by rw [e]; push_cast; ring⟩
  rw [e]
  push_cast
  rw [(ZMod.natCast_eq_zero_iff j p).2 hpj, mul_zero, add_zero]

/-- `κ = w w⁻¹` (`w⁻¹` mod `p`): `p κ = 0` and `w (1 − κ) = 0` in `ZMod (p w)`. -/
theorem exists_kappa {p w : ℕ} (hp : p.Prime) (hwp : Nat.Coprime w p) :
    ∃ winv : ℕ, w * winv ≡ 1 [MOD p] ∧
      (p : ZMod (p * w)) * ((w * winv : ℕ) : ZMod (p * w)) = 0 ∧
      (w : ZMod (p * w)) * (1 - ((w * winv : ℕ) : ZMod (p * w))) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨winv, hwinvp⟩ : ∃ winv : ℕ, (w : ZMod p) * (winv : ZMod p) = 1 :=
    ⟨((w : ZMod p)⁻¹).val, by rw [ZMod.natCast_zmod_val]; exact ZMod.coe_mul_inv_eq_one w hwp⟩
  have hwinv : w * winv ≡ 1 [MOD p] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).1 (by rw [Nat.cast_mul, hwinvp, Nat.cast_one])
  refine ⟨winv, hwinv, ?_, ?_⟩
  · rw [← Nat.cast_mul, ← mul_assoc, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  · have h := natCast_mul_eq_of_modEq (e := w) (mul_comm p w) hwinv
    rw [Nat.cast_one] at h
    linear_combination -h

/-- Thm. intchannel (C76), first part, as printed: `u = p w`, `p` odd, `p ∤ w`,
`gcd(p − 1, 2w) = 2`, `t ≡ 1 (mod w)` a primitive root mod `p` in the decomposition group modulo
`u` of every prime `r ∣ n`; then each `g ∣ w` has `ε = ±1` and `y ∈ P` with
`χ_x(f^(t)) = ε χ_x(y) χ_x(f)` for the characters `χ_x` of order `u/g`. -/
theorem exists_level_sign {u : ℕ} [NeZero u] {f : ZMod u → ℤ} {n : ℕ} {μ : ℤ}
    (hf : ∀ g, ∑ h, f h * f (h + g) = (if g = 0 then (n : ℤ) else 0) + μ) {p w : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hu : u = p * w) (hpw : ¬ p ∣ w)
    (hgcd : Nat.gcd (p - 1) (2 * w) = 2) {t : ℕ} (ht : t ≡ 1 [MOD w])
    (hprim : IsPrimitiveRoot (t : ZMod p) (p - 1))
    (hdec : ∀ r : ℕ, r.Prime → r ∣ n → ∃ e : ℕ, t ≡ r ^ e [MOD u / r ^ u.factorization r])
    {g : ℕ} (hg : g ∣ w) :
    ∃ (ε : ℤ) (y : ZMod u), (ε = 1 ∨ ε = -1) ∧ (p : ZMod u) * y = 0 ∧
      ∀ x : ZMod u, ¬ p ∣ x.val → Nat.gcd x.val w = g →
        Descent.chi (x * (t : ZMod u)) f = ε * ZMod.stdAddChar (x * y) * Descent.chi x f := by
  classical
  subst hu
  have : Fact p.Prime := ⟨hp⟩
  have hpw1 : Nat.Coprime p w := (Nat.Prime.coprime_iff_not_dvd hp).2 hpw
  obtain ⟨hcop, -⟩ := exists_eq_one_add_of_primitive hp hp2 ht hprim
  set tu : (ZMod (p * w))ˣ := ZMod.unitOfCoprime t hcop
  have htu : (tu : ZMod (p * w)) = t := ZMod.coe_unitOfCoprime t hcop
  rcases Nat.eq_zero_or_pos n with hn0 | hn0
  · subst hn0
    refine ⟨1, 0, Or.inl rfl, mul_zero _, fun x hx _ => ?_⟩
    have hx0 : x ≠ 0 := fun h => hx (by rw [h, ZMod.val_zero]; exact dvd_zero p)
    have hxt : x * (t : ZMod (p * w)) ≠ 0 := by
      rw [← htu]
      exact fun h => hx0 ((Units.mul_left_eq_zero tu).1 h)
    rw [chi_eq_zero_of_autocorr_zero hf hx0, chi_eq_zero_of_autocorr_zero hf hxt, mul_zero]
  -- `t^(p−1) = 1`
  have htr : (t : ZMod (p * w)) ^ (p - 1) = 1 := by
    have h1 : t ^ (p - 1) ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ _).1 (by
      rw [Nat.cast_pow, Nat.cast_one]
      exact hprim.pow_eq_one)
    have h2 : t ^ (p - 1) ≡ 1 [MOD w] := by simpa using ht.pow (p - 1)
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).2
      ((Nat.modEq_and_modEq_iff_modEq_mul hpw1).1 ⟨h1, h2⟩)
    rwa [Nat.cast_pow, Nat.cast_one] at h
  -- `κ` and `Σ_(l<p−1) t^l = (p − 1)(1 − κ)`: `0` mod `p`, `p − 1` mod `w`
  obtain ⟨winv, hwinv, hpκ, hwκ⟩ := exists_kappa hp hpw1.symm
  have hS : ∑ l ∈ range (p - 1), (t : ZMod (p * w)) ^ l =
      ((p - 1 : ℕ) : ZMod (p * w)) * (1 - ((w * winv : ℕ) : ZMod (p * w))) := by
    have hsum0 : ∑ l ∈ range (p - 1), (t : ZMod p) ^ l = 0 := by
      have h := geom_sum_mul (t : ZMod p) (p - 1)
      rw [hprim.pow_eq_one, sub_self] at h
      exact (mul_eq_zero.1 h).resolve_right
        (sub_ne_zero.2 (hprim.ne_one (by have := hp.two_le; have := hp2; omega)))
    have hwp : (w : ZMod p) * (winv : ZMod p) = 1 := by
      have := (ZMod.natCast_eq_natCast_iff _ _ _).2 hwinv
      rwa [Nat.cast_mul, Nat.cast_one] at this
    have hmod : ∑ l ∈ range (p - 1), t ^ l + (p - 1) * (w * winv) ≡ p - 1 [MOD p * w] := by
      refine (Nat.modEq_and_modEq_iff_modEq_mul hpw1).1 ⟨?_, ?_⟩
      · refine (ZMod.natCast_eq_natCast_iff _ _ _).1 ?_
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_pow]
        rw [hsum0, hwp, zero_add, mul_one]
      · refine (ZMod.natCast_eq_natCast_iff _ _ _).1 ?_
        have ht' : (t : ZMod w) = 1 := by
          have := (ZMod.natCast_eq_natCast_iff _ _ _).2 ht
          rwa [Nat.cast_one] at this
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_pow]
        rw [ht', ZMod.natCast_self]
        simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, zero_mul, mul_zero,
          add_zero]
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).2 hmod
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_pow] at h ⊢
    linear_combination h
  refine (IntegerChannel.exists_level_sign hn0.ne' hf hp rfl hpw1 (hp.even_sub_one hp2) hgcd tu
    (by rw [htu]; exact htr) (by rw [htu]; exact hS) hpκ hwκ hg fun r hr hrn => ?_).imp
    fun ε h => h.imp fun y hy =>
      ⟨hy.1, hy.2.1, fun x hx hxg => by rw [← htu]; exact hy.2.2 x hx hxg⟩
  -- the decomposition group at the level `p w / g`
  obtain ⟨e, he⟩ := hdec r hr hrn
  have hgu : p * w / g ∣ p * w := Nat.div_dvd_of_dvd (hg.trans (dvd_mul_left w p))
  refine ⟨(p * w / g).factorization r, e, Nat.ordProj_dvd _ r, ?_⟩
  rw [htu, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hgu]
  have h1 : p * w / g / r ^ (p * w / g).factorization r ∣ p * w / g :=
    Nat.div_dvd_of_dvd (Nat.ordProj_dvd _ r)
  exact ((Nat.mod_modEq t (p * w / g)).of_dvd h1).trans
    (he.of_dvd (Nat.ordCompl_dvd_ordCompl_of_dvd hgu r))

/-- Thm. intchannel (C76), second part, as printed: if every level has `ε = 1` and one `y ∈ P`
serves them all, then `n ≤ 4w`. -/
theorem le_of_channel {u : ℕ} [NeZero u] {f : ZMod u → ℤ} {n : ℕ} {μ : ℤ}
    (hf : ∀ g, ∑ h, f h * f (h + g) = (if g = 0 then (n : ℤ) else 0) + μ)
    (hf1 : ∀ h, f h = -1 ∨ f h = 0 ∨ f h = 1) {p w : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hu : u = p * w) (hpw : ¬ p ∣ w) {t : ℕ} (ht : t ≡ 1 [MOD w])
    (hprim : IsPrimitiveRoot (t : ZMod p) (p - 1)) {y : ZMod u} (hy : (p : ZMod u) * y = 0)
    (hall : ∀ g, g ∣ w → ∀ x : ZMod u, ¬ p ∣ x.val → Nat.gcd x.val w = g →
      Descent.chi (x * (t : ZMod u)) f = ZMod.stdAddChar (x * y) * Descent.chi x f) :
    n ≤ 4 * w := by
  classical
  subst hu
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp0 := hp.pos
  have hw : 0 < w := Nat.pos_of_ne_zero fun h => NeZero.ne (p * w) (by rw [h, mul_zero])
  have hpw1 : Nat.Coprime p w := (Nat.Prime.coprime_iff_not_dvd hp).2 hpw
  have hpw' : p * w = w * p := mul_comm p w
  obtain ⟨hcop, j, hpj, htj⟩ := exists_eq_one_add_of_primitive hp hp2 ht hprim
  set tu : (ZMod (p * w))ˣ := ZMod.unitOfCoprime t hcop
  have htu : (tu : ZMod (p * w)) = t := ZMod.coe_unitOfCoprime t hcop
  -- `t` fixes `V = {w z = 0}`
  have hpt : (p : ZMod (p * w)) * ((t : ZMod (p * w)) - 1) = 0 := by
    rw [htj, add_sub_cancel_left, ← mul_assoc, ← Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have htV : ∀ z : ZMod (p * w), (w : ZMod (p * w)) * z = 0 → (tu : ZMod (p * w)) * z = z := by
    intro z hz
    rw [htu, IntegerChannel.eq_natCast_mul rfl hw hz]
    linear_combination ((z.val / p : ℕ) : ZMod (p * w)) * hpt
  -- `b₀` with `(t − 1) b₀ = w`, and the translate by `b` with `(t − 1) b = y`
  have hjp : (j : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  obtain ⟨b0, hb0p⟩ : ∃ b0 : ℕ, j * b0 ≡ 1 [MOD p] :=
    ⟨((j : ZMod p)⁻¹).val, (ZMod.natCast_eq_natCast_iff _ _ _).1 (by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, mul_inv_cancel₀ hjp, Nat.cast_one])⟩
  have hb0 : ((t : ZMod (p * w)) - 1) * b0 = w := by
    rw [htj, add_sub_cancel_left, mul_assoc, ← Nat.cast_mul,
      natCast_mul_eq_of_modEq (e := w) hpw' hb0p, Nat.cast_one, mul_one]
  have htrans : ((t : ZMod (p * w)) - 1) * (((y.val / w : ℕ) : ZMod (p * w)) * b0) = y := by
    conv_rhs => rw [IntegerChannel.eq_natCast_mul hpw' hp0 hy]
    linear_combination ((y.val / w : ℕ) : ZMod (p * w)) * hb0
  set b : ZMod (p * w) := ((y.val / w : ℕ) : ZMod (p * w)) * b0
  obtain ⟨winv, -, hpκ, hwκ⟩ := exists_kappa hp hpw1.symm
  have hrel' : ∀ x : ZMod (p * w), (w : ZMod (p * w)) * x ≠ 0 →
      Descent.chi (x * (tu : ZMod (p * w))) (fun z => f (z + b)) =
        Descent.chi x (fun z => f (z + b)) := by
    intro x hx
    have hpx : ¬ p ∣ x.val := fun h => hx ((InertiaDescent.natCast_mul_eq_zero_iff rfl hw x).2 h)
    have h1 := hall _ (Nat.gcd_dvd_right _ _) x hpx rfl
    rw [htu]
    have h2 := IntegerChannel.chi_translate_rel (f := f) (u := x) (c := 1)
      (by rw [one_mul]; exact h1) htrans
    rwa [one_mul] at h2
  have hfix := IntegerChannel.fixed_of_rel rfl hw tu htV hpκ hwκ hrel'
  -- the powers of `t` carry `w` to every `z ≠ 0` with `p z = 0`
  have hU : ∀ z : ZMod (p * w), (p : ZMod (p * w)) * z = 0 → z ≠ 0 →
      ∃ i : ℕ, z = (tu : ZMod (p * w)) ^ i * w := by
    intro z hz hz0
    have hzw := IntegerChannel.eq_natCast_mul hpw' hp0 hz
    have ha : ((z.val / w : ℕ) : ZMod p) ≠ 0 := by
      intro h0
      apply hz0
      rw [hzw]
      obtain ⟨c, hc⟩ := (ZMod.natCast_eq_zero_iff _ p).1 h0
      rw [hc, Nat.cast_mul, ← mul_assoc, ← Nat.cast_mul, mul_comm w p, ZMod.natCast_self,
        zero_mul]
    have : NeZero (p - 1) := ⟨by have := hp.two_le; omega⟩
    obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha)
    refine ⟨i, ?_⟩
    have hia : t ^ i ≡ z.val / w [MOD p] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).1 (by rw [Nat.cast_pow]; exact hi)
    have h := natCast_mul_eq_of_modEq (e := w) hpw' hia
    rw [Nat.cast_pow] at h
    rw [htu]
    conv_lhs => rw [hzw]
    linear_combination -h
  have key := IntegerChannel.mul_le_of_fixed (f := fun z => f (z + b))
    (IntegerChannel.autocorr_translate hf b) (fun _ => hf1 _) rfl hp0 hw (tu : ZMod (p * w))
    hfix htV hpκ hwκ hU (card_natCast_mul_eq_zero hpw' hp0) (card_natCast_mul_eq_zero rfl hw)
  have hp1 : (0 : ℤ) < p - 1 := by have := hp.two_le; omega
  have : (n : ℤ) ≤ 4 * w := by nlinarith
  exact_mod_cast this

end SignedDifferenceSets.General

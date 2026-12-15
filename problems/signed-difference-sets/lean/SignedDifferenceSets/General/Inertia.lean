module

public import SignedDifferenceSets.InertiaDescent
public import SignedDifferenceSets.General.Card

/-!
# P2, general form: the inertia theorem (C56)

- `no_autocorr_inertia` (Thm. inertia): for odd primes `p ≠ e` no `f : ZMod (p e) → ℤ` has
  autocorrelation `p [g = 0] + μ`.
- `IsSDS.no_contraction_inertia`: so no SDS with `n = p` has a contraction onto `ZMod (p e)`.

`InertiaDescent.false_of_inertia` assumes the inertia element `t` (`t ≡ 1 mod e`, `t` a
primitive root mod `p`) and `w` with `(t − 1) w ≡ 1 (mod p)`; here both are built (CRT and a
generator of `(ZMod p)ˣ`), as the paper's remark says.
-/

@[expose] public section

open Finset

namespace SignedDifferenceSets.General

/-- The inertia element: `t ≡ 1 (mod e)`, `t^(p−1) ≡ 1 (mod p e)`, `(t − 1) w ≡ 1 (mod p)`,
and every nonzero residue mod `p` a power of `t`. -/
theorem exists_inertia_element {p e : ℕ} (hp : p.Prime) (he : e.Prime) (hp2 : p ≠ 2)
    (hpe : p ≠ e) :
    ∃ t w : ℕ, t % e = 1 ∧ t ^ (p - 1) % (p * e) = 1 ∧ (t - 1) * w % p = 1 ∧
      ∀ a : ZMod p, a ≠ 0 → ∃ i : ℕ, (t : ZMod p) ^ i = a := by
  have : Fact p.Prime := ⟨hp⟩
  have hp3 : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
  have : Fact (2 < p) := ⟨hp3⟩
  have co : Nat.Coprime p e := (Nat.coprime_primes hp he).2 hpe
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  set t : ℕ := (Nat.chineseRemainder co (γ : ZMod p).val 1 : ℕ) with ht
  have htp : t ≡ (γ : ZMod p).val [MOD p] := (Nat.chineseRemainder co _ 1).2.1
  have hte' : t ≡ 1 [MOD e] := (Nat.chineseRemainder co _ 1).2.2
  have hte : t % e = 1 := by
    have h : t % e = 1 % e := hte'
    rwa [Nat.mod_eq_of_lt he.one_lt] at h
  have htγ : (t : ZMod p) = γ := by
    rw [(ZMod.natCast_eq_natCast_iff t _ p).2 htp, ZMod.natCast_zmod_val]
  -- every nonzero residue is a power of `t`
  have hgen : ∀ a : ZMod p, a ≠ 0 → ∃ i : ℕ, (t : ZMod p) ^ i = a := by
    intro a ha
    have hu : Units.mk0 a ha ∈ Submonoid.powers γ :=
      mem_powers_iff_mem_zpowers.2 (hγ _)
    obtain ⟨i, hi⟩ := hu
    have hi' : γ ^ i = Units.mk0 a ha := hi
    refine ⟨i, ?_⟩
    rw [htγ, ← Units.val_pow_eq_pow_val, hi', Units.val_mk0]
  have hγ0 : (t : ZMod p) ≠ 0 := by rw [htγ]; exact γ.ne_zero
  have hγ1 : (t : ZMod p) ≠ 1 := by
    intro h1
    obtain ⟨i, hi⟩ := hgen (-1) (neg_ne_zero.2 one_ne_zero)
    rw [h1, one_pow] at hi
    exact ZMod.neg_one_ne_one hi.symm
  have ht1 : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · rw [h, Nat.zero_mod] at hte; exact absurd hte zero_ne_one
    · exact h
  -- `t^(p − 1) ≡ 1` modulo `p` and `e`, hence modulo `p e`
  have hmodp : t ^ (p - 1) ≡ 1 [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    exact ZMod.pow_card_sub_one_eq_one hγ0
  have hmode : t ^ (p - 1) ≡ 1 [MOD e] := by
    simpa using hte'.pow (p - 1)
  have hmod : t ^ (p - 1) ≡ 1 [MOD p * e] := (Nat.modEq_and_modEq_iff_modEq_mul co).1 ⟨hmodp, hmode⟩
  have hpe1 : 1 < p * e := by nlinarith [hp.two_le, he.two_le]
  have htm : t ^ (p - 1) % (p * e) = 1 := by
    have h : t ^ (p - 1) % (p * e) = 1 % (p * e) := hmod
    rwa [Nat.mod_eq_of_lt hpe1] at h
  -- `w = (t − 1)⁻¹ mod p`
  set w : ℕ := (((t - 1 : ℕ) : ZMod p))⁻¹.val with hw
  have htw : (t - 1) * w % p = 1 := by
    have hne : ((t - 1 : ℕ) : ZMod p) ≠ 0 := by
      rw [Nat.cast_sub ht1, Nat.cast_one]
      exact sub_ne_zero.2 hγ1
    have h : (((t - 1) * w : ℕ) : ZMod p) = 1 := by
      rw [Nat.cast_mul, hw, ZMod.natCast_zmod_val, mul_inv_cancel₀ hne]
    rw [← ZMod.val_natCast, h, ZMod.val_one]
  exact ⟨t, w, hte, htm, htw, hgen⟩

/-- Thm. inertia (C56): for odd primes `p ≠ e`, no `f : ZMod (p e) → ℤ` has autocorrelation
`p [g = 0] + μ`. -/
theorem no_autocorr_inertia {p e : ℕ} [NeZero (p * e)] (hp : p.Prime) (he : e.Prime)
    (hp2 : p ≠ 2) (he2 : e ≠ 2) (hpe : p ≠ e) (f : ZMod (p * e) → ℤ) (μ : ℤ) :
    ¬ ∀ g, ∑ h, f h * f (h + g) = (if g = 0 then (p : ℤ) else 0) + μ := by
  intro hf
  obtain ⟨t, w, hte, htm, htw, hgen⟩ := exists_inertia_element hp he hp2 hpe
  exact InertiaDescent.false_of_inertia rfl hp he hp2 he2 hpe hf hte htm htw hgen

/-- Thm. inertia, second sentence: no SDS with `n = p` has a contraction onto `ZMod (p e)`. -/
theorem IsSDS.no_contraction_inertia {G : Type*} [AddCommGroup G] [Fintype G]
    {k : ℕ} {lam : ℤ} {D : G → SignType} (hD : IsSDS k lam D) {p e : ℕ} [NeZero (p * e)]
    (hp : p.Prime)
    (he : e.Prime) (hp2 : p ≠ 2) (he2 : e ≠ 2) (hpe : p ≠ e) (hn : (k : ℤ) - lam = p)
    (φ : G →+ ZMod (p * e)) (hφ : Function.Surjective φ) : False := by
  classical
  have hc := card_eq_fibre_mul hφ
  have h := InertiaDescent.autocorr_fibreSum (F := fun x => (D x : ℤ)) hD.autocorr φ hφ hc
  rw [hn] at h
  exact no_autocorr_inertia hp he hp2 he2 hpe _ _ h

end SignedDifferenceSets.General

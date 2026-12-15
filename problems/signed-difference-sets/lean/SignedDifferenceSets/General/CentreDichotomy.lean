module

public import SignedDifferenceSets.CentreDichotomy
public import SignedDifferenceSets.General.Confinement

/-!
# P2, general form: thm. dichotomy as printed (C84)

`CentreDichotomy.dichotomy` takes, next to the decomposition-group condition `hq`, that `t` is a
multiplier of `ℤ_r` (`hmul`: `t x = q^f x` on `ℤ_r` for each prime `q ∣ n`), which the print
derives ("so `t ∈ M(n, r)`"), and `t ≡ 1 (mod p)` as `r t = r` in `ZMod (p r)`. In the setting
(C) (`ψ : G → ℤ_p × ℤ_r` onto with fibres `c`, `p ≠ r` primes, `n > 0`, `r ∤ n`, `t` prime to
`p r`, `t ≡ 1 (mod p)`, `t ≢ 1 (mod r)`, `t` in the decomposition group modulo `p r` of every
prime `q ∣ n`: `t ≡ q^e` modulo the `q`-free part of `p r`), `dichotomy` concludes: a translate
of the contraction along `ℤ_r` is fixed by `t`, or the contraction `a_r` to `ℤ_r` is constant
mod `p` and then `p² ∣ n` (`CentreDichotomy.sq_dvd_of_const_mod`).
-/

@[expose] public section

namespace SignedDifferenceSets.General

/-- Thm. dichotomy (C84) as printed: in the setting (C), some `z` has
`a(i, t w + z) = a(i, w + z)` for all `i, w`, or `a_r` is constant mod `p` and `p² ∣ n`. -/
theorem dichotomy {p r : ℕ} [hp : Fact p.Prime] [NeZero r] {G : Type} [AddCommGroup G]
    [Fintype G] {k c : ℕ} {lam : ℤ} {D : G → SignType} (hD : IsSDS k lam D) (hr : r.Prime)
    (hpr : p ≠ r) (ψ : G →+ ZMod p × ZMod r) (hψ : Function.Surjective ψ)
    (hcard : Fintype.card G = c * (p * r)) (hn : 0 < (k : ℤ) - lam)
    (hnr : ¬ (r : ℤ) ∣ (k : ℤ) - lam) {t : ℕ} (ht : Nat.Coprime t (p * r))
    (htp : t ≡ 1 [MOD p]) (htr : ¬ t ≡ 1 [MOD r])
    (hdec : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ (k : ℤ) - lam →
      ∃ e : ℕ, t ≡ q ^ e [MOD p * r / q ^ (p * r).factorization q]) :
    (∃ z : ZMod r, ∀ a w, contract ψ D (a, (t : ZMod r) * w + z) = contract ψ D (a, w + z)) ∨
      ((∀ w, (p : ℤ) ∣ CentreDichotomy.contractV ψ D w - CentreDichotomy.contractV ψ D 0) ∧
        (p : ℤ) ^ 2 ∣ (k : ℤ) - lam) := by
  have : Fact r.Prime := ⟨hr⟩
  have hq : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ (k : ℤ) - lam →
      ∃ a e : ℕ, q ^ a ∣ p * r ∧ t % (p * r) ≡ q ^ e [MOD (p * r) / q ^ a] := by
    intro q hq hqn
    obtain ⟨e, he⟩ := hdec q hq hqn
    exact ⟨(p * r).factorization q, e, Nat.ordProj_dvd _ q,
      ((Nat.mod_modEq t (p * r)).of_dvd (Nat.div_dvd_of_dvd (Nat.ordProj_dvd _ q))).trans he⟩
  have hT : (r : ZMod (p * r)) * t = r := by
    have h := natCast_mul_eq_of_modEq (u := p * r) (e := r) (mul_comm p r) htp
    rwa [Nat.cast_one, mul_one] at h
  have ht1 : (t : ZMod r) ≠ 1 := fun h =>
    htr ((ZMod.natCast_eq_natCast_iff _ _ _).1 (by rw [h, Nat.cast_one]))
  -- `t ∈ M(n, r)`: `t ≡ q^e (mod r)`, as `r ∣` the `q`-free part of `p r`
  have hmul : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ (k : ℤ) - lam →
      ∃ f : ℕ, ∀ x : ZMod r, t • x = q ^ f • x := by
    intro q hq hqn
    obtain ⟨e, he⟩ := hdec q hq hqn
    have hqr : ¬ q ∣ r := fun h => by
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hq hr).1 h
      exact hnr hqn
    have hrd : r ∣ p * r / q ^ (p * r).factorization q :=
      Nat.dvd_ordCompl_of_dvd_not_dvd (dvd_mul_left r p) hqr
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).2 (he.of_dvd hrd)
    exact ⟨e, fun x => by rw [nsmul_eq_mul, nsmul_eq_mul, h]⟩
  rcases CentreDichotomy.dichotomy hD hr hpr ψ hψ hcard hn hnr t ht hT hq hmul ht1 with h | h
  · exact Or.inl h
  · refine Or.inr ⟨h, ?_⟩
    have hsurjV : Function.Surjective ((AddMonoidHom.snd (ZMod p) (ZMod r)).comp ψ) :=
      Prod.snd_surjective.comp hψ
    have hcardV : Fintype.card G = (c * p) * Fintype.card (ZMod r) := by
      rw [hcard, ZMod.card]; ring
    have hfib := card_fibre_eq hsurjV hcardV
    have hc1 : 1 ≤ c * p := one_le_of_card hcardV
    exact CentreDichotomy.sq_dvd_of_const_mod (p := p) hr (CentreDichotomy.contractV ψ D)
      (n := (k : ℤ) - lam) (μ := lam * (c * p : ℕ)) (fun g => by
        by_cases h0 : g = 0
        · subst h0
          simp only [add_zero, ↓reduceIte, CentreDichotomy.contractV]
          rw [hD.contract_sq, hfib 0, Nat.cast_sub hc1]
          push_cast
          ring
        · rw [CentreDichotomy.contractV, hD.contract_autocorr _ g h0, hfib]
          simp [h0]) h

end SignedDifferenceSets.General

module

public import SignedDifferenceSets.MultiplierSelfConj
public import SignedDifferenceSets.General.Ma

/-!
# P2, general form: the even power of a self-conjugate prime (cor. exempt, C25)

Turyn's parity (Lemma 3, signed form): for `a : H → ℤ` with autocorrelation `n [g = 0] + μ`,
`n ≠ 0`, on a nontrivial `H` on which `p^i x = −x` (`i > 0`), `p` divides `n` exactly to an even
power (`selfConjEven_of_autocorr`). Elementary: if `p ∣ n`, then `a` is constant mod `p`
(`congr_of_autocorr`), `a = a 0 + p a'`, and `a'` has autocorrelation `(n / p²) [g = 0] + μ'`
(`exists_descent`); induction on `|n|`. For an SDS, on a quotient (`IsSDS.selfConjEven_contract`)
or on `G` (`IsSDS.selfConjEven`).

So the clause "`p^(2j) ∥ n`" of `IsSDS.exists_translate_fixed_contract_selfConj` is automatic:
`IsSDS.exists_translate_fixed_contract_selfConj` here states cor. exempt without it.
-/

@[expose] public section

namespace SignedDifferenceSets.General

section Parity

variable {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H] {p : ℕ} [hp : Fact p.Prime]

/-- One step down: if `p ∣ n`, then `n = p² q` and `a = a 0 + p a'` with `a'` of autocorrelation
`q [g = 0] + μ'`. -/
theorem exists_descent {i : ℕ} (hi : 0 < i) (hc : ∀ h : H, p ^ i • h = -h)
    (hH : (Fintype.card H : ZMod p) ≠ 0) (hH1 : ∃ g : H, g ≠ 0) {a : H → ℤ} {n μ : ℤ}
    (ha : ∀ g, ∑ h, a h * a (h + g) = (if g = 0 then n else 0) + μ) (hpn : (p : ℤ) ∣ n) :
    ∃ (a' : H → ℤ) (q μ' : ℤ), n = (p : ℤ) ^ 2 * q ∧
      ∀ g, ∑ h, a' h * a' (h + g) = (if g = 0 then q else 0) + μ' := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  obtain ⟨q₀, hq₀⟩ := hpn
  have h1 (x : H) : (a x : ZMod p) = a 0 := by
    refine congr_of_autocorr hi hc hH a μ (fun g => ?_) x 0
    rw [ha g]
    split_ifs
    · rw [hq₀]; push_cast; simp
    · simp
  have hdiv (x : H) : (p : ℤ) ∣ a x - a 0 :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (h1 x).symm
  choose a' ha' using hdiv
  set t := a 0
  set S := ∑ x, a x
  have hshift (g : H) : ∑ x, a (x + g) = S :=
    Fintype.sum_equiv (Equiv.addRight g) _ _ (fun _ => rfl)
  have key (g : H) : (p : ℤ) ^ 2 * ∑ x, a' x * a' (x + g) =
      (if g = 0 then n else 0) + (μ - 2 * t * S + Fintype.card H * t ^ 2) := by
    have e (x : H) : (p : ℤ) ^ 2 * (a' x * a' (x + g)) =
        a x * a (x + g) - t * a (x + g) - t * a x + t ^ 2 := by
      linear_combination (-(a (x + g)) + t) * ha' x - (p * a' x) * ha' (x + g)
    rw [Finset.mul_sum, Finset.sum_congr rfl fun x _ => e x]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ha g, hshift,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  obtain ⟨g0, hg0⟩ := hH1
  set μ' := ∑ x, a' x * a' (x + g0)
  have hμ' : (p : ℤ) ^ 2 * μ' = μ - 2 * t * S + Fintype.card H * t ^ 2 := by
    rw [key g0, ite_eq_right hg0, zero_add]
  have h0 := key 0
  rw [ite_eq_left rfl, ← hμ'] at h0
  have hn : n = (p : ℤ) ^ 2 * (∑ x, a' x * a' (x + 0) - μ') := by linear_combination -h0
  refine ⟨a', _, μ', hn, fun g => ?_⟩
  have hk := key g
  rw [← hμ', hn] at hk
  apply mul_left_cancel₀ (pow_ne_zero 2 hp0)
  rw [hk]
  split_ifs <;> ring

/-- Turyn's parity: with `n ≠ 0`, `p` self-conjugate on a nontrivial `H` of order prime to `p`,
`p` divides `n` exactly to an even power. -/
theorem selfConjEven_of_autocorr {i : ℕ} (hi : 0 < i) (hc : ∀ h : H, p ^ i • h = -h)
    (hH : (Fintype.card H : ZMod p) ≠ 0) (hH1 : ∃ g : H, g ≠ 0) {a : H → ℤ} {n μ : ℤ}
    (hn0 : n ≠ 0) (ha : ∀ g, ∑ h, a h * a (h + g) = (if g = 0 then n else 0) + μ) :
    SelfConjEven H p n := by
  refine ⟨⟨i, hi, hc⟩, ?_⟩
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have key : ∀ (N : ℕ) (a : H → ℤ) (n μ : ℤ), n.natAbs = N → n ≠ 0 →
      (∀ g, ∑ h, a h * a (h + g) = (if g = 0 then n else 0) + μ) →
      ∃ j : ℕ, (p : ℤ) ^ (2 * j) ∣ n ∧ ¬ (p : ℤ) ^ (2 * j + 1) ∣ n := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro a n μ hN hn0 ha
      by_cases hpn : (p : ℤ) ∣ n
      · obtain ⟨a', q, μ', hq, ha'⟩ := exists_descent hi hc hH hH1 ha hpn
        have hq0 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact hn0 hq
        have hlt : q.natAbs < N := by
          have e : N = p ^ 2 * q.natAbs := by rw [← hN, hq]; simp [Int.natAbs_mul, Int.natAbs_pow]
          have h1 : 0 < q.natAbs := Int.natAbs_pos.2 hq0
          have h2 : 2 ≤ p := hp.out.two_le
          have h4 : 4 ≤ p ^ 2 := by nlinarith
          rw [e]
          calc q.natAbs < 4 * q.natAbs := by omega
            _ ≤ p ^ 2 * q.natAbs := Nat.mul_le_mul_right _ h4
        obtain ⟨j, hj1, hj2⟩ := ih _ hlt a' q μ' rfl hq0 ha'
        refine ⟨j + 1, ?_, fun h => hj2 ?_⟩
        · rw [hq, show 2 * (j + 1) = 2 + 2 * j by ring, pow_add]
          exact mul_dvd_mul_left _ hj1
        · rw [hq, show 2 * (j + 1) + 1 = 2 + (2 * j + 1) by ring, pow_add] at h
          exact (mul_dvd_mul_iff_left (pow_ne_zero 2 hp0)).1 h
      · exact ⟨0, by simp, by simpa using hpn⟩
  exact key _ a n μ rfl hn0 ha

end Parity

variable {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
  {k : ℕ} {lam : ℤ} {D : G → SignType}

/-- The autocorrelation of the coset sums, `n [g = 0] + λ c`. -/
theorem IsSDS.autocorr_contract_eq [DecidableEq H] (hD : IsSDS k lam D) {φ : G →+ H}
    (hφ : Function.Surjective φ) {c : ℕ} (hcard : Fintype.card G = c * Fintype.card H) (g : H) :
    ∑ h, contract φ D h * contract φ D (h + g) =
      (if g = 0 then (k : ℤ) - lam else 0) + lam * c := by
  by_cases hg : g = 0
  · subst hg
    simp only [add_zero, ite_true]
    rw [hD.contract_sq φ, card_fibre_eq hφ hcard, Nat.cast_sub (one_le_of_card hcard),
      Nat.cast_one]
    ring
  · rw [hD.contract_autocorr φ g hg, card_fibre_eq hφ hcard, ite_eq_right hg, zero_add]

/-- Turyn's parity for an SDS on a nontrivial quotient `H`: if `p` is self-conjugate on `H` and
`n = k − λ ≠ 0`, then `p^(2j) ∥ n` for some `j`. -/
theorem IsSDS.selfConjEven_contract (hD : IsSDS k lam D) {φ : G →+ H}
    (hφ : Function.Surjective φ) {c : ℕ} (hcard : Fintype.card G = c * Fintype.card H) {p i : ℕ}
    (hp : p.Prime) (hi : 0 < i) (hc : ∀ x : H, p ^ i • x = -x) (hH1 : ∃ g : H, g ≠ 0)
    (hn0 : (k : ℤ) - lam ≠ 0) : SelfConjEven H p ((k : ℤ) - lam) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hH : (Fintype.card H : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact not_dvd_card_of_selfConj hp hi hc
  exact selfConjEven_of_autocorr hi hc hH hH1 hn0 (IsSDS.autocorr_contract_eq hD hφ hcard)

/-- Turyn's parity for an SDS on a nontrivial `G`: if `p` is self-conjugate on `G` and
`n = k − λ ≠ 0`, then `p^(2j) ∥ n` for some `j`. -/
theorem IsSDS.selfConjEven (hD : IsSDS k lam D) {p i : ℕ} (hp : p.Prime)
    (hi : 0 < i) (hc : ∀ x : G, p ^ i • x = -x) (hG1 : ∃ g : G, g ≠ 0)
    (hn0 : (k : ℤ) - lam ≠ 0) : SelfConjEven G p ((k : ℤ) - lam) := by
  classical
  exact IsSDS.selfConjEven_contract hD (φ := AddMonoidHom.id G) Function.surjective_id
    (one_mul _).symm hp hi hc hG1 hn0

/-- Cor. exempt (C25) as printed: on a quotient `H` with `|H|` prime to `n = k − λ ≠ 0`, some
translate of the coset sums is fixed by every `t` prime to `|H|` such that each prime `p ∣ n`
satisfies `t x = p^f x` on `H` or is self-conjugate on `H` (the even power is automatic). -/
theorem IsSDS.exists_translate_fixed_contract_selfConj [DecidableEq H] (hD : IsSDS k lam D)
    (φ : G →+ H)
    (hφ : Function.Surjective φ) {c : ℕ} (hcard : Fintype.card G = c * Fintype.card H)
    (hn0 : (k : ℤ) - lam ≠ 0) (hcop : IsCoprime (Fintype.card H : ℤ) ((k : ℤ) - lam)) :
    ∃ b : H, ∀ t : ℕ, Nat.Coprime t (Fintype.card H) →
      (∀ p : ℕ, p.Prime → (p : ℤ) ∣ (k : ℤ) - lam →
        (∃ f : ℕ, ∀ x : H, t • x = p ^ f • x) ∨ ∃ i : ℕ, 0 < i ∧ ∀ x : H, p ^ i • x = -x) →
        ∀ h, contract φ D (t • h + b) = contract φ D (h + b) := by
  by_cases hH1 : ∃ g : H, g ≠ 0
  · obtain ⟨b, hb⟩ :=
      SignedDifferenceSets.IsSDS.exists_translate_fixed_contract_selfConj hD φ hφ hcard hn0 hcop
    refine ⟨b, fun t ht hpt => hb t ht fun p hp hpn => ?_⟩
    rcases hpt p hp hpn with h | ⟨i, hi, hc⟩
    · exact Or.inl h
    · exact Or.inr (IsSDS.selfConjEven_contract hD hφ hcard hp hi hc hH1 hn0)
  · push Not at hH1
    exact ⟨0, fun t _ _ h => by rw [hH1 h, smul_zero]⟩

end SignedDifferenceSets.General

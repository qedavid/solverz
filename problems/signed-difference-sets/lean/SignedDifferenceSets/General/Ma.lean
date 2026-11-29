module

public import SignedDifferenceSets.MaEdge
public import SignedDifferenceSets.General.Cyclo

/-!
# P2, general form: Ma's lemma (C21, C33) without condition (C)

On `H = ZMod (p^J * p) × K` (the paper's `ℤ_{p^j} × K`, `j = J + 1`, `u = p^J`) with `p^i x = −x`
on `K` (`i > 0`; this forces `p ∤ |K|`, `not_dvd_card_of_selfConj`), `p^e ∣ n` and `2b ≤ e`:

- `ma_dvd_contract_sub`: the coset sums satisfy `p^b ∣ a(h + u) − a(h)`;
- `ma_le`: `p^b ≤ 2c` if `n ≠ 0`;
- `ma_dvd_lam_mul`: `p ∣ λ c` if `b ≥ 1` and `H ≠ ZMod p` (a nonzero element of `ZMod (p^J) × K`).

They are `Ma.dvd_contract_sub`, `maRule` and `IsSDS.dvd_lam_mul_of_ma` with their hypothesis
`CycloFacts p (p^J)` discharged by `cyclo_cert` (`cycloFacts_pow`).
-/

@[expose] public section

namespace SignedDifferenceSets.General

/-- Condition (C) for `r = p^J`, from `cyclo_cert`. -/
theorem cycloFacts_pow {p : ℕ} (hp : p.Prime) (J : ℕ) : CycloFacts p (p ^ J) :=
  fun S _ x hx => cyclo_cert hp J S x hx

/-- `p^i x = −x` on `K` with `i > 0` forces `p ∤ |K|`. -/
theorem not_dvd_card_of_selfConj {K : Type*} [AddCommGroup K] [Fintype K] {p i : ℕ}
    (hp : p.Prime) (hi : 0 < i) (hc : ∀ x : K, p ^ i • x = -x) : ¬ p ∣ Fintype.card K := by
  intro hdvd
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card p hdvd
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  have h0 : p ^ (m + 1) • x = 0 := by
    rw [pow_succ, mul_smul, ← hx, addOrderOf_nsmul_eq_zero, smul_zero]
  rw [hc, neg_eq_zero] at h0
  rw [h0, addOrderOf_zero] at hx
  exact hp.one_lt.ne hx

local instance neZero_pow_mul {p J : ℕ} [hp : Fact p.Prime] : NeZero (p ^ J * p) :=
  ⟨Nat.mul_ne_zero (pow_ne_zero _ hp.out.ne_zero) hp.out.ne_zero⟩

variable {G K : Type} [AddCommGroup G] [Fintype G] [AddCommGroup K] [Fintype K]
  {p J i e b c k : ℕ} {lam : ℤ} [hp : Fact p.Prime]

/-- Thm. ma (C21's step): `p^b ∣ a(h + u) − a(h)` for the coset sums `a` on `ZMod (p^J * p) × K`,
`u = (p^J, 0)`. -/
theorem ma_dvd_contract_sub [DecidableEq K] {φ : G →+ ZMod (p ^ J * p) × K}
    (hφ : Function.Surjective φ)
    (hcard : Fintype.card G = c * Fintype.card (ZMod (p ^ J * p) × K)) (hi : 0 < i)
    (hc : ∀ x : K, p ^ i • x = -x) (hn : (p : ℤ) ^ e ∣ (k : ℤ) - lam) (hb : 2 * b ≤ e)
    {D : G → SignType} (hD : IsSDS k lam D) (x : ZMod (p ^ J * p)) (kk : K) :
    (p : ℤ) ^ b ∣
      contract φ D (x + ((p ^ J : ℕ) : ZMod (p ^ J * p)), kk) - contract φ D (x, kk) :=
  Ma.dvd_contract_sub hφ hcard (pow_pos hp.out.pos J) hi hc hn hb (cycloFacts_pow hp.out J) hD x kk

/-- Thm. ma (C21): `p^b ≤ 2c` if `n ≠ 0`. -/
theorem ma_le {φ : G →+ ZMod (p ^ J * p) × K} (hφ : Function.Surjective φ)
    (hcard : Fintype.card G = c * Fintype.card (ZMod (p ^ J * p) × K)) (hi : 0 < i)
    (hc : ∀ x : K, p ^ i • x = -x) (hn : (p : ℤ) ^ e ∣ (k : ℤ) - lam) (hk : (k : ℤ) ≠ lam)
    (hb : 2 * b ≤ e) (hsds : HasSDS G k lam) : p ^ b ≤ 2 * c := by
  classical
  by_contra hlt
  exact maRule G K p (p ^ J) i e b c k lam φ hφ hcard (pow_pos hp.out.pos J) hi hc hn hk hb
    (by omega) (cycloFacts_pow hp.out J) hsds

/-- Thm. ma (C33): `p ∣ λ c` if `b ≥ 1` and `H ≠ ZMod p`, i.e. `ZMod (p^J) × K` has an element
`g ≠ 0`. -/
theorem ma_dvd_lam_mul {φ : G →+ ZMod (p ^ J * p) × K} (hφ : Function.Surjective φ)
    (hcard : Fintype.card G = c * Fintype.card (ZMod (p ^ J * p) × K)) (hi : 0 < i)
    (hc : ∀ x : K, p ^ i • x = -x) (hn : (p : ℤ) ^ e ∣ (k : ℤ) - lam) (hb : 2 * b ≤ e)
    (hb1 : 0 < b) {D : G → SignType} (hD : IsSDS k lam D) {g : ZMod (p ^ J) × K} (hg : g ≠ 0) :
    (p : ℤ) ∣ lam * c := by
  have : NeZero (p ^ J) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  exact hD.dvd_lam_mul_of_ma hφ hcard (pow_pos hp.out.pos J) hi hc hn hb hb1
    (cycloFacts_pow hp.out J) hg

end SignedDifferenceSets.General

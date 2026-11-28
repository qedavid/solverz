module

public import SignedDifferenceSets.SylowTwo
public import SignedDifferenceSets.InertiaDescent
public import SignedDifferenceSets.General.Cyclo
public import SignedDifferenceSets.General.Card

/-!
# P2, general form: the Sylow theorem (C22)

For a quotient `φ : G → H = Grp ds = ZMod d₁ × ⋯ × ZMod d_l` with every `dᵢ` a power of `p`
dividing `p^(J+1)` (every finite abelian `p`-group is such a product), `|H| = p^t`:

- `sylow_odd` (part 1): `p` odd, `p^e ∣ n` give `p^min(t, ⌈e/2⌉) ∣ s` (`⌈e/2⌉ = (e + 1)/2`);
- `sylow_two_dvd`, `sylow_two_not_dvd` (part 2): `n = m²`, `2^w ∣ m` give `2^min(t, w) ∣ s`, and
  with `2^(w+1) ∤ m`, `w < t` also `2^(w+1) ∤ s`;
- `IsSDS.exists_sq_of_surjective_two` (part 2, `n = m²`): `n` is a square when `G` maps onto
  `ZMod 2`.

`SylowTrace.not_hasSDS_of_sylow` and `not_hasSDS_of_sylow_two` with the certificate `cyclo_cert`.
-/

@[expose] public section

namespace SignedDifferenceSets.General

open SylowTrace

variable {G : Type*} [AddCommGroup G] [Fintype G] {k : ℕ} {lam : ℤ} {D : G → SignType}

theorem pPowers_of {p J : ℕ} (hp : 0 < p) {ds : List ℕ}
    (hds : ∀ d ∈ ds, ∃ a, a ≤ J + 1 ∧ d = p ^ a) : PPowers p (p ^ J * p) ds := fun d hd => by
  obtain ⟨a, ha, rfl⟩ := hds d hd
  exact ⟨pow_pos hp a, by rw [← pow_succ]; exact pow_dvd_pow p ha, a, rfl⟩

theorem sum_sq_quot (hD : IsSDS k lam D) {H : Type*} [AddCommGroup H] [Fintype H]
    [DecidableEq H] {φ : G →+ H} (hφ : Function.Surjective φ) :
    (∑ x, (D x : ℤ)) ^ 2 = k + lam * (((fibre φ 0).card : ℕ) * Fintype.card H - 1) := by
  rw [hD.sum_sq, card_eq_fibre_mul hφ]
  push_cast
  ring

/-- Thm. sylow (1) (C22): `p` odd, `H = Grp ds` a `p`-group quotient of order `p^t`,
`p^e ∣ n`: then `p^min(t, ⌈e/2⌉) ∣ s`. -/
theorem sylow_odd (hD : IsSDS k lam D) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ds : List ℕ)
    [Fintype (Grp ds)] {J : ℕ} (hds : ∀ d ∈ ds, ∃ a, a ≤ J + 1 ∧ d = p ^ a)
    (φ : G →+ Grp ds) (hφ : Function.Surjective φ) {t e : ℕ}
    (ht : Fintype.card (Grp ds) = p ^ t) (hn : (p : ℤ) ^ e ∣ (k : ℤ) - lam) :
    (p : ℤ) ^ min t ((e + 1) / 2) ∣ ∑ x, (D x : ℤ) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ J * p) := ⟨Nat.mul_ne_zero (pow_ne_zero _ hp.ne_zero) hp.ne_zero⟩
  rcases Nat.eq_zero_or_pos e with he | he
  · subst he; simp
  by_contra hkill
  have hF : 2 ≤ (p - 1) * p ^ J := by
    have h1 : 2 ≤ p - 1 := by have := hp.two_le; omega
    have h2 : 1 ≤ p ^ J := Nat.one_le_pow _ _ hp.pos
    nlinarith
  have hq : 2 * (((e + 1) / 2 - 1) * ((p - 1) * p ^ J) + 1) ≤ e * ((p - 1) * p ^ J) := by
    rcases Nat.even_or_odd' e with ⟨c, h | h⟩ <;> subst h
    · obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
      rw [show (2 * (c' + 1) + 1) / 2 - 1 = c' by omega]
      nlinarith
    · rw [show (2 * c + 1 + 1) / 2 - 1 = c by omega]
      nlinarith
  exact not_hasSDS_of_sylow ds (p := p) (r := p ^ J) (pPowers_of hp.pos hds) φ hφ
    (card_eq_fibre_mul hφ) hn hq ht (sum_sq_quot hD hφ)
    (by rwa [show (e + 1) / 2 - 1 + 1 = (e + 1) / 2 by omega])
    (fun S _ x hx => cyclo_cert hp J S x hx) ⟨D, hD⟩

/-- Thm. sylow (2), divisibility (C22): `p = 2`, `n = m²`, `2^w ∣ m`: `2^min(t, w) ∣ s`. -/
theorem sylow_two_dvd (hD : IsSDS k lam D) (ds : List ℕ) [Fintype (Grp ds)] {J : ℕ}
    (hds : ∀ d ∈ ds, ∃ a, a ≤ J + 1 ∧ d = 2 ^ a) (φ : G →+ Grp ds)
    (hφ : Function.Surjective φ) {t : ℕ} (ht : Fintype.card (Grp ds) = 2 ^ t) {m : ℤ}
    (hm : (k : ℤ) - lam = m ^ 2) {w : ℕ} (hw : (2 : ℤ) ^ w ∣ m) :
    (2 : ℤ) ^ min t w ∣ ∑ x, (D x : ℤ) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : NeZero (2 ^ J * 2) := ⟨by positivity⟩
  rcases Nat.eq_zero_or_pos w with hw0 | hw0
  · subst hw0; simp
  by_contra hkill
  have hn : ((2 : ℕ) : ℤ) ^ (2 * w) ∣ (k : ℤ) - lam := by
    rw [hm, pow_mul', Nat.cast_ofNat]; exact pow_dvd_pow_of_dvd hw 2
  have hF : 1 ≤ (2 - 1) * 2 ^ J := by
    have := Nat.one_le_pow J 2 (by norm_num); omega
  have hq : 2 * ((w - 1) * ((2 - 1) * 2 ^ J) + 1) ≤ 2 * w * ((2 - 1) * 2 ^ J) := by
    obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
    rw [show w' + 1 - 1 = w' by omega]
    nlinarith
  exact not_hasSDS_of_sylow ds (p := 2) (r := 2 ^ J) (pPowers_of (by norm_num) hds) φ hφ
    (card_eq_fibre_mul hφ) hn hq ht (sum_sq_quot hD hφ)
    (by rwa [show w - 1 + 1 = w by omega, Nat.cast_ofNat])
    (fun S _ x hx => cyclo_cert Nat.prime_two J S x hx) ⟨D, hD⟩

/-- Thm. sylow (2), the equality (C22): `p = 2`, `n = m²`, `w = v₂(m) < t`: `2^(w+1) ∤ s`. -/
theorem sylow_two_not_dvd (hD : IsSDS k lam D) (ds : List ℕ) [Fintype (Grp ds)] {J : ℕ}
    (hds : ∀ d ∈ ds, ∃ a, a ≤ J + 1 ∧ d = 2 ^ a) (φ : G →+ Grp ds)
    (hφ : Function.Surjective φ) {t : ℕ} (ht : Fintype.card (Grp ds) = 2 ^ t) {m : ℤ}
    (hm : (k : ℤ) - lam = m ^ 2) {w : ℕ} (hw : (2 : ℤ) ^ w ∣ m)
    (hw1 : ¬ (2 : ℤ) ^ (w + 1) ∣ m) (hwt : w < t) :
    ¬ (2 : ℤ) ^ (w + 1) ∣ ∑ x, (D x : ℤ) := by
  classical
  have : NeZero (2 ^ J * 2) := ⟨by positivity⟩
  intro hkill
  refine not_hasSDS_of_sylow_two ds (r := 2 ^ J) (pPowers_of (by norm_num) hds) φ hφ
    (card_eq_fibre_mul hφ) hm hw hw1 hwt ht (sum_sq_quot hD hφ) hkill
    (fun S _ x hx => ?_) ⟨D, hD⟩
  obtain ⟨y, z, h1, h2⟩ := cyclo_cert Nat.prime_two J S x hx
  exact ⟨y, z, by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- Thm. sylow (2), `n = m²`: a group mapping onto `ZMod 2` has `n` a square
(`m = Y 0 − Y 1` for the contraction `Y`). -/
theorem IsSDS.exists_sq_of_surjective_two (hD : IsSDS k lam D)
    (ψ : G →+ ZMod 2) (hψ : Function.Surjective ψ) : ∃ m : ℤ, (k : ℤ) - lam = m ^ 2 := by
  classical
  have hc := card_eq_fibre_mul hψ
  have h := InertiaDescent.autocorr_fibreSum (F := fun x => (D x : ℤ)) hD.autocorr ψ hψ hc
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have h0 := h 0
  have h1 := h 1
  rw [huniv, Finset.sum_pair (by decide)] at h0 h1
  rw [ite_eq_left rfl] at h0
  rw [ite_eq_right (by decide)] at h1
  rw [show (1 : ZMod 2) + 1 = 0 by decide] at h1
  simp only [add_zero, zero_add] at h0 h1
  exact ⟨(∑ x ∈ fibre ψ 0, (D x : ℤ)) - ∑ x ∈ fibre ψ 1, (D x : ℤ), by linear_combination h1 - h0⟩

end SignedDifferenceSets.General

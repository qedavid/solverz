module

public import SignedDifferenceSets.Ramified

/-!
# P2, general form: the slice lemma, slice weights and rule R (C69, C71, C73)

`G = ZMod p × V` with `p ∤ |V|`; for `a : G → ℤ` the slices are `a_j = a (j, ·)` with sums `z_j`.

- `slice_lemma` (Thm. slice): if `a` has autocorrelation `n [g = 0] + μ` with `p ∥ n`, then
  `|V| ∑_y a_i (y + g) a_j y ≡ z_i z_j (mod p)`; `slice_lemma_twist`: the same with
  `a_i ∘ σ⁻¹` for `σ y = p^f y`.
- `slice_weights`, `slice_weight_class` (Cor. ruleW): an SDS slice with sum `z` and `κ` nonzero
  values has `|z| ≤ κ ≤ m`, `κ ≡ z (mod 2)`, `m κ ≡ z² (mod p)`, `k = ∑_j κ_j`; for one `|z|` the
  admissible `κ` lie in one class mod `2p` (`p` odd).
- `ruleR_multiplier`, `ruleR_slices_fixed` (Thm. ruleR): the ramified multiplier theorem.

All are the paper's statements; the proofs are `Slice.slice_congr`, `Ramified.slice_congr_twist`,
`Ramified.exists_multiplier_ram` and `Ramified.exists_translate_slices_fixed`.
-/

@[expose] public section

namespace SignedDifferenceSets.General

variable {p : ℕ} [hp : Fact p.Prime] {V : Type*} [AddCommGroup V] [Fintype V]

/-! ### Thm. slice -/

/-- Thm. slice (C69): `|V| ∑_y a_i (y + g) a_j y ≡ z_i z_j (mod p)` when `a` on `ZMod p × V`
has autocorrelation `n [g = 0] + μ`, `p ∣ n`, `p² ∤ n` and `p ∤ |V|`. -/
theorem slice_lemma [DecidableEq V] (hpV : ¬ p ∣ Fintype.card V)
    {a : ZMod p × V → ℤ} {n μ : ℤ}
    (ha : ∀ g, ∑ h, a h * a (h + g) = (if g = 0 then n else 0) + μ)
    (hpn : (p : ℤ) ∣ n) (hpn2 : ¬ (p : ℤ) ^ 2 ∣ n) (i j : ZMod p) (g : V) :
    (Fintype.card V : ℤ) * ∑ y, a (i, y + g) * a (j, y) ≡
      (∑ y, a (i, y)) * ∑ y, a (j, y) [ZMOD p] :=
  (Int.modEq_iff_dvd.2 (Slice.slice_congr ha hpn hpn2
    (fun h => hpV (Int.natCast_dvd_natCast.1 h)) i j g)).symm

/-- Thm. slice, second sentence: the same for `a_i ∘ σ⁻¹`, `σ` the automorphism `y ↦ p^f y`. -/
theorem slice_lemma_twist [DecidableEq V] (hpV : ¬ p ∣ Fintype.card V)
    {a : ZMod p × V → ℤ} {n μ : ℤ}
    (ha : ∀ g, ∑ h, a h * a (h + g) = (if g = 0 then n else 0) + μ)
    (hpn : (p : ℤ) ∣ n) (hpn2 : ¬ (p : ℤ) ^ 2 ∣ n) (σ : V ≃+ V) {f : ℕ}
    (hσ : ∀ y, σ y = p ^ f • y) (i j : ZMod p) (g : V) :
    (Fintype.card V : ℤ) * ∑ y, a (i, σ.symm (y + g)) * a (j, y) ≡
      (∑ y, a (i, y)) * ∑ y, a (j, y) [ZMOD p] :=
  (Int.modEq_iff_dvd.2 (Ramified.slice_congr_twist ha hpn hpn2
    (fun h => hpV (Int.natCast_dvd_natCast.1 h)) σ hσ i j g)).symm

/-! ### Cor. ruleW -/

theorem sign_mul_self (s : SignType) : (s : ℤ) * s = if s ≠ 0 then 1 else 0 := by
  cases s <;> simp

omit hp [AddCommGroup V] in
/-- The square sum of a slice of `D` is its number of nonzero values. -/
theorem sum_slice_sq (D : ZMod p × V → SignType) (j : ZMod p) :
    ∑ y, (D (j, y) : ℤ) * D (j, y) = ((Finset.univ.filter fun y => D (j, y) ≠ 0).card : ℤ) := by
  rw [Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun y _ => by rw [sign_mul_self]; split_ifs <;> simp

/-- Cor. ruleW (C71): on `ZMod p × V`, `p ∤ m = |V|`, `p ∥ n`, the slice `j` of an SDS with sum
`z_j` and `κ_j` nonzero values has `|z_j| ≤ κ_j ≤ m`, `κ_j ≡ z_j (mod 2)`, `m κ_j ≡ z_j² (mod p)`,
and `k = ∑_j κ_j`. -/
theorem slice_weights {k : ℕ} {lam : ℤ} {D : ZMod p × V → SignType} (hD : IsSDS k lam D)
    (hpV : ¬ p ∣ Fintype.card V) (hpn : (p : ℤ) ∣ k - lam) (hpn2 : ¬ (p : ℤ) ^ 2 ∣ k - lam) :
    (∀ j : ZMod p,
      let z : ℤ := ∑ y, (D (j, y) : ℤ)
      let κ : ℤ := ((Finset.univ.filter fun y => D (j, y) ≠ 0).card : ℤ)
      |z| ≤ κ ∧ κ ≤ Fintype.card V ∧ κ ≡ z [ZMOD 2] ∧
        (Fintype.card V : ℤ) * κ ≡ z ^ 2 [ZMOD p]) ∧
    (k : ℤ) = ∑ j : ZMod p, ((Finset.univ.filter fun y => D (j, y) ≠ 0).card : ℤ) := by
  classical
  refine ⟨fun j => ?_, ?_⟩
  · simp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← sum_slice_sq]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      exact Finset.sum_congr rfl fun y _ => by cases D (j, y) <;> simp
    · exact_mod_cast (Finset.card_filter_le _ _).trans (le_of_eq Finset.card_univ)
    · rw [← sum_slice_sq, Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun y _ => ?_
      cases D (j, y) <;> decide
    · have h := slice_lemma hpV hD.autocorr hpn hpn2 j j 0
      simp only [add_zero] at h
      rw [sum_slice_sq, ← sq] at h
      exact h
  · rw [← hD.1, ← Nat.cast_sum]
    congr 1
    rw [Finset.card_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun j _ => (Finset.card_filter _ _).symm

/-- Cor. ruleW, "one class": for `p` odd, `p ∤ m`, two weights admissible for the same `|z|`
(`κ ≡ z (mod 2)`, `m κ ≡ z² (mod p)`) are congruent mod `2p`. -/
theorem slice_weight_class (hp2 : p ≠ 2) {m : ℕ} (hpm : ¬ p ∣ m) {z z' κ κ' : ℤ}
    (hz : |z| = |z'|) (h2 : κ ≡ z [ZMOD 2]) (h2' : κ' ≡ z' [ZMOD 2])
    (hq : (m : ℤ) * κ ≡ z ^ 2 [ZMOD p]) (hq' : (m : ℤ) * κ' ≡ z' ^ 2 [ZMOD p]) :
    κ ≡ κ' [ZMOD 2 * p] := by
  have hsq : z ^ 2 = z' ^ 2 := by rw [← sq_abs, hz, sq_abs]
  have hz2 : z ≡ z' [ZMOD 2] := by
    rcases abs_eq_abs.1 hz with h | h
    · rw [h]
    · rw [h, Int.modEq_iff_dvd]
      exact ⟨z', by ring⟩
  have hd2 : (2 : ℤ) ∣ κ' - κ := Int.modEq_iff_dvd.1 (h2.trans (hz2.trans h2'.symm))
  have hdp : (p : ℤ) ∣ (m : ℤ) * (κ' - κ) := by
    rw [mul_sub]
    exact Int.modEq_iff_dvd.1 (hq.trans (hsq ▸ hq'.symm))
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp.out
  have hdp' : (p : ℤ) ∣ κ' - κ :=
    (hpZ.dvd_or_dvd hdp).resolve_left fun h => hpm (Int.natCast_dvd_natCast.1 h)
  have hcop : IsCoprime (2 : ℤ) p := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp.out).2 (Ne.symm hp2)
    exact_mod_cast this
  exact Int.modEq_iff_dvd.2 (hcop.mul_dvd hd2 hdp')

/-! ### Thm. ruleR -/

omit [AddCommGroup V] in
theorem card_prod_zmod : Fintype.card (ZMod p × V) = p * Fintype.card V := by
  rw [Fintype.card_prod, ZMod.card]

/-- Thm. ruleR (C73), first sentence: `a` as in Thm. slice with `n ≠ 0`, `t` prime to `p |V|`,
`t ≡ 1 (mod p)`, `t x = p^f x` on `V`, and `t x = q^(f_q) x` on `ZMod p × V` for every prime
`q ≠ p` dividing `n`, where `q ∤ p |V|`. Then `a x = a (t x − g)` for some `g`. -/
theorem ruleR_multiplier [DecidableEq V] (hpV : ¬ p ∣ Fintype.card V)
    {a : ZMod p × V → ℤ} {n μ : ℤ}
    (ha : ∀ g, ∑ h, a h * a (h + g) = (if g = 0 then n else 0) + μ)
    (hpn : (p : ℤ) ∣ n) (hpn2 : ¬ (p : ℤ) ^ 2 ∣ n) (hn0 : n ≠ 0) {t : ℕ}
    (htv : Nat.Coprime t (p * Fintype.card V)) (ht1 : t ≡ 1 [MOD p])
    (htV : ∃ f : ℕ, ∀ y : V, t • y = p ^ f • y)
    (htq : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ n → q ≠ p →
      ¬ q ∣ p * Fintype.card V ∧ ∃ f : ℕ, ∀ x : ZMod p × V, t • x = q ^ f • x) :
    ∃ g : ZMod p × V, ∀ x, a x = a (t • x - g) := by
  refine Ramified.exists_multiplier_ram ha hn0 hpn hpn2
    (fun h => hpV (Int.natCast_dvd_natCast.1 h)) (by rwa [card_prod_zmod])
    (by rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]; exact ht1) htV
    fun q hq hqn hqp => ?_
  obtain ⟨h1, h2⟩ := htq q hq hqn hqp
  refine ⟨fun h => h1 ?_, h2⟩
  rw [← card_prod_zmod]
  exact Int.natCast_dvd_natCast.1 h

/-- Thm. ruleR, second sentence: if `∑ a` is prime to `|V|`, one translate of `a` along `V` has
every slice fixed by `y ↦ t y`, for all `t` of `ruleR_multiplier` at once. -/
theorem ruleR_slices_fixed [DecidableEq V] (hpV : ¬ p ∣ Fintype.card V)
    {a : ZMod p × V → ℤ} {n μ : ℤ}
    (ha : ∀ g, ∑ h, a h * a (h + g) = (if g = 0 then n else 0) + μ)
    (hpn : (p : ℤ) ∣ n) (hpn2 : ¬ (p : ℤ) ^ 2 ∣ n) (hn0 : n ≠ 0)
    (hsV : IsCoprime (∑ x, a x) (Fintype.card V : ℤ)) :
    ∃ c : V, ∀ t : ℕ, Nat.Coprime t (p * Fintype.card V) → t ≡ 1 [MOD p] →
      (∃ f : ℕ, ∀ y : V, t • y = p ^ f • y) →
      (∀ q : ℕ, q.Prime → (q : ℤ) ∣ n → q ≠ p →
        ¬ q ∣ p * Fintype.card V ∧ ∃ f : ℕ, ∀ x : ZMod p × V, t • x = q ^ f • x) →
      ∀ j y, a (j, t • y + c) = a (j, y + c) := by
  obtain ⟨c, hc⟩ := Ramified.exists_translate_slices_fixed ha hn0 hpn hpn2
    (fun h => hpV (Int.natCast_dvd_natCast.1 h)) hsV
  refine ⟨c, fun t htv ht1 htV htq => hc t (by rwa [card_prod_zmod])
    (by rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]; exact ht1) htV
    fun q hq hqn hqp => ?_⟩
  obtain ⟨h1, h2⟩ := htq q hq hqn hqp
  refine ⟨fun h => h1 ?_, h2⟩
  rw [← card_prod_zmod]
  exact Int.natCast_dvd_natCast.1 h

end SignedDifferenceSets.General

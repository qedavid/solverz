module

public import SignedDifferenceSets.WilbrinkTwo
public import SignedDifferenceSets.MultiplierSelfConj
public import SignedDifferenceSets.DividedDescent

/-!
# W2Q: Wilbrink at p = 2 on an odd quotient (R90)

Core (`two_dvd_add_neg_sub_one`): an integer `a` on a group of odd order, fixed by doubling,
with autocorrelation `n [g = 0] + μ`, `n ≡ 2 (mod 4)`, has `a g + a (−g)` odd for `g ≠ 0`
(W2's argument; `z² ≡ z (mod 2)` holds for every integer, so no box is needed).

On a quotient `H` of odd order prime to `n`, with `2` acting as a power of every prime `p ∣ n`
or `p` self-conjugate on `H` with even valuation, C25 gives a translate of the coset sums `F`
fixed by doubling (`IsSDS.w2q`). With `ω` the number of odd coset sums
(`IsSDS.w2q_counts`): `2ω = |H| − 1 + 2δ`, `ω ≡ k (mod 2)`, `ω ≤ n + λc ≡ ω (mod 4)`, `ω ≤ k`,
and for odd `c` also `|H| − ω ≤ v − k`. `H = G` is C59 (`WilbrinkTwo`). Rows:
`not_hasSDS_of_w2qRow`.
-/

@[expose] public section

open AddMonoidAlgebra

namespace SignedDifferenceSets

namespace WilbrinkQuot

open _root_.SignedDifferenceSets.Witt WilbrinkTwo

section Core

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- `z² = z` in characteristic 2 for every integer `z`. -/
theorem intCast_sq_char_two {K : Type*} [Field K] [CharP K 2] (z : ℤ) : (z : K) ^ 2 = (z : K) := by
  have h2 : (2 : ℤ) ∣ z * (z - 1) := (Int.even_mul_pred_self z).two_dvd
  have h0 : ((z * (z - 1) : ℤ) : K) = 0 := by
    have := (CharP.intCast_eq_zero_iff K 2 _).2 (by exact_mod_cast h2)
    exact this
  push_cast at h0
  linear_combination h0

/-- W2Q's core over a perfect field `K` of characteristic 2 with enough roots of unity. -/
theorem two_dvd_add_neg_sub_one_of_field {K : Type*} [Field K] [CharP K 2] [PerfectRing K 2]
    [HasEnoughRootsOfUnity K (Monoid.exponent (Multiplicative G))] {a : G → ℤ} {n μ : ℤ}
    (ha : ∀ g, ∑ h, a h * a (h + g) = (if g = 0 then n else 0) + μ) (hn : n ≡ 2 [ZMOD 4])
    (hv : Odd (Fintype.card G)) (ha2 : ∀ x, a (2 • x) = a x) {g : G} (hg : g ≠ 0) :
    (2 : ℤ) ∣ a g + a (-g) - 1 := by
  have : Fintype (Multiplicative G →* Kˣ) := Fintype.ofFinite _
  have hcop : Nat.Coprime 2 (Fintype.card G) := Nat.coprime_two_left.2 hv
  have hbij : Function.Bijective fun x : G => 2 • x :=
    Finite.injective_iff_bijective.1 (by
      simpa only [natCast_zsmul] using
        zsmul_injective_of_isCoprime (G := G) (z := ((2 : ℕ) : ℤ))
          (Nat.isCoprime_iff_coprime.2 hcop))
  have hv1 : (Fintype.card G : K) = 1 := by
    obtain ⟨m, hm⟩ := id hv
    rw [hm, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, CharTwo.two_eq_zero (R := K), zero_mul,
      zero_add, Nat.cast_one]
  have hn' : n % 4 = 2 := by
    unfold Int.ModEq at hn
    omega
  have hn2 : (n : K) = 0 := (CharP.intCast_eq_zero_iff K 2 n).2 (by omega)
  have hn4 : ¬ (4 : ℤ) ∣ n := by
    intro h
    omega
  have hAB (ψ : Multiplicative G →* Kˣ) (hψ : ψ ≠ 1) :
      ∑ x, (a x : K) * chiVal ψ x + ∑ x, (a (-x) : K) * chiVal ψ x = 1 := by
    have e2 := congrArg (chiAlg ψ) (ofFun_mul_ofFun_neg_of_autocorr (R := K) ha)
    simp only [map_mul, map_add, map_intCast, chiAlg_ofFun, chiAlg_univSum] at e2
    rw [sum_chiVal_eq_zero hψ, mul_zero, add_zero, hn2] at e2
    refine add_eq_one_of_idem ?_ ?_ e2 (charSum_ne_zero_or ha hn4 hψ)
    · exact charSum_sq ψ (fun x => by rw [ha2]) (fun x => intCast_sq_char_two _) hbij
    · exact charSum_sq ψ (fun x => by rw [← smul_neg, ha2]) (fun x => intCast_sq_char_two _)
        hbij
  set w : G → K := fun y => (a y : K) + (a (-y) : K) - (if y = 0 then 1 else 0) - 1 with hw
  have hneg : ∑ x, (a (-x) : K) = ∑ x, (a x : K) :=
    Fintype.sum_equiv (Equiv.neg G) _ _ (fun _ => rfl)
  have hchar (ψ : Multiplicative G →* Kˣ) : ∑ y, w y * chiVal ψ y = 0 := by
    have hsplit : ∑ y, w y * chiVal ψ y = ∑ x, (a x : K) * chiVal ψ x +
        ∑ x, (a (-x) : K) * chiVal ψ x - 1 - ∑ y, chiVal ψ y := by
      simp only [hw, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, ite_mul,
        one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, chiVal_zero]
    rw [hsplit]
    by_cases hψ : ψ = 1
    · subst hψ
      simp only [chiVal_one, mul_one, hneg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one, hv1]
      rw [← two_mul, CharTwo.two_eq_zero (R := K), zero_mul, zero_sub, sub_eq_zero,
        CharTwo.neg_eq]
    · rw [hAB ψ hψ, sum_chiVal_eq_zero hψ, sub_self, sub_zero]
  have hinv := sum_dual_inversion (R := K) w g
  simp only [hchar, zero_mul, Finset.sum_const_zero, hv1, one_mul] at hinv
  have hwg := hinv.symm
  simp only [hw, ite_eq_right hg, sub_zero] at hwg
  have h2 : ((2 : ℕ) : ℤ) ∣ a g + a (-g) - 1 := (CharP.intCast_eq_zero_iff K 2 _).1 (by
    push_cast
    exact hwg)
  exact_mod_cast h2

/-- W2Q's core: an integer `a` fixed by doubling, autocorrelation `n [g = 0] + μ` with
`n ≡ 2 (mod 4)`, on a group of odd order: `a g + a (−g)` is odd for `g ≠ 0`. -/
theorem two_dvd_add_neg_sub_one {a : G → ℤ} {n μ : ℤ}
    (ha : ∀ g, ∑ h, a h * a (h + g) = (if g = 0 then n else 0) + μ) (hn : n ≡ 2 [ZMOD 4])
    (hv : Odd (Fintype.card G)) (ha2 : ∀ x, a (2 • x) = a x) {g : G} (hg : g ≠ 0) :
    (2 : ℤ) ∣ a g + a (-g) - 1 := by
  have hcop : Nat.Coprime 2 (Fintype.card G) := Nat.coprime_two_left.2 hv
  have hF : Nat.totient (Fintype.card G) ≠ 0 := (Nat.totient_pos.2 Fintype.card_pos).ne'
  have hdvd : Fintype.card G ∣ Nat.card (GaloisField 2 (Nat.totient (Fintype.card G))) - 1 := by
    rw [GaloisField.card 2 _ hF]
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ two_pos)).1 (Nat.ModEq.pow_totient hcop).symm
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_dvd hdvd
  have : NeZero (Fintype.card G) := ⟨Fintype.card_ne_zero⟩
  have : HasEnoughRootsOfUnity (GaloisField 2 (Nat.totient (Fintype.card G)))
      (Fintype.card G) := ⟨⟨_, hζ⟩, rootsOfUnity.isCyclic _ _⟩
  have : HasEnoughRootsOfUnity (GaloisField 2 (Nat.totient (Fintype.card G)))
      (Monoid.exponent (Multiplicative G)) :=
    HasEnoughRootsOfUnity.of_dvd _
      (by simpa using Group.exponent_dvd_card (G := Multiplicative G))
  exact two_dvd_add_neg_sub_one_of_field (K := GaloisField 2 (Nat.totient (Fintype.card G))) ha
    hn hv ha2 hg

omit [DecidableEq G] in
/-- The parity pattern counts the odd values: `2 Σ (a x mod 2) = |G| − 1 + 2 (a 0 mod 2)`. -/
theorem two_mul_sum_emod_two {a : G → ℤ} (hpat : ∀ g, g ≠ 0 → (2 : ℤ) ∣ a g + a (-g) - 1) :
    2 * ∑ x, a x % 2 = (Fintype.card G : ℤ) - 1 + 2 * (a 0 % 2) := by
  classical
  have hneg : ∑ x, a (-x) % 2 = ∑ x, a x % 2 :=
    Fintype.sum_equiv (Equiv.neg G) _ _ (fun _ => rfl)
  have hsum : ∑ x, (a x % 2 + a (-x) % 2) = (a 0 % 2 + a (-0) % 2) +
      ∑ x ∈ Finset.univ.erase (0 : G), (a x % 2 + a (-x) % 2) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ 0)).symm
  have herase : ∑ x ∈ Finset.univ.erase (0 : G), (a x % 2 + a (-x) % 2) =
      ∑ x ∈ Finset.univ.erase (0 : G), (1 : ℤ) :=
    Finset.sum_congr rfl fun x hx => by
      have := hpat x (Finset.ne_of_mem_erase hx)
      omega
  rw [herase, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Finset.sum_add_distrib, hneg, neg_zero, nsmul_eq_mul, mul_one] at hsum
  rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one] at hsum
  linarith

/-- `z² ≡ z mod 2 (mod 4)`. -/
theorem four_dvd_sq_sub_emod_two (z : ℤ) : (4 : ℤ) ∣ z ^ 2 - z % 2 := by
  obtain ⟨t, ht⟩ : ∃ t, z = 2 * t + z % 2 := ⟨z / 2, by omega⟩
  rcases Int.emod_two_eq_zero_or_one z with h | h
  · rw [h] at ht ⊢
    exact ⟨t ^ 2, by rw [ht]; ring⟩
  · rw [h] at ht ⊢
    exact ⟨t ^ 2 + t, by rw [ht]; ring⟩

/-- `z mod 2 ≤ |z|`. -/
theorem emod_two_le_abs (z : ℤ) : z % 2 ≤ |z| := by
  rcases Int.emod_two_eq_zero_or_one z with h | h
  · rw [h]
    exact abs_nonneg z
  · rw [h]
    rcases abs_cases z with ⟨hz, hz'⟩ | ⟨hz, hz'⟩ <;> omega

end Core

section SDS

variable {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
  [DecidableEq H] {k : ℕ} {lam : ℤ} {D : G → SignType}

/-- W2Q: on a quotient `H` of odd order prime to `n = k − λ ≡ 2 (mod 4)` with C25's multiplier
hypothesis for `t = 2`, some translate of the coset sums has `F(g + b) + F(−g + b)` odd for
every `g ≠ 0`. -/
theorem IsSDS.w2q (hD : IsSDS k lam D) (φ : G →+ H) (hφ : Function.Surjective φ) {c : ℕ}
    (hcard : Fintype.card G = c * Fintype.card H) (hodd : Odd (Fintype.card H))
    (hn : (k : ℤ) - lam ≡ 2 [ZMOD 4]) (hcop : IsCoprime (Fintype.card H : ℤ) ((k : ℤ) - lam))
    (h2 : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (k : ℤ) - lam →
      (∃ f : ℕ, ∀ x : H, 2 • x = p ^ f • x) ∨ SelfConjEven H p ((k : ℤ) - lam)) :
    ∃ b : H, ∀ g, g ≠ 0 → (2 : ℤ) ∣ contract φ D (g + b) + contract φ D (-g + b) - 1 := by
  have hn0 : (k : ℤ) - lam ≠ 0 := by
    unfold Int.ModEq at hn
    omega
  obtain ⟨b, hb⟩ := IsSDS.exists_translate_fixed_contract_selfConj hD φ hφ hcard hn0 hcop
  have hfix := hb 2 (Nat.coprime_two_left.2 hodd) h2
  refine ⟨b, fun g hg => ?_⟩
  set a : H → ℤ := fun x => contract φ D (x + b) with hadef
  have ha : ∀ g, ∑ h, a h * a (h + g) = (if g = 0 then (k : ℤ) - lam else 0) + lam * c := by
    intro g
    rw [← DividedDescent.IsSDS.contract_autocorr_ite hD φ hφ hcard g]
    exact Fintype.sum_equiv (Equiv.addRight b) _ _ (fun x => by
      simp only [hadef, Equiv.coe_addRight, add_right_comm])
  exact two_dvd_add_neg_sub_one ha hn hodd (fun x => hfix x) hg

/-- W2Q's counts, with `ω = Σ (F y mod 2)` the number of odd coset sums, `δ ∈ {0, 1}`. -/
theorem IsSDS.w2q_counts (hD : IsSDS k lam D) (φ : G →+ H) (hφ : Function.Surjective φ)
    {c : ℕ} (hcard : Fintype.card G = c * Fintype.card H) (hodd : Odd (Fintype.card H))
    (hn : (k : ℤ) - lam ≡ 2 [ZMOD 4]) (hcop : IsCoprime (Fintype.card H : ℤ) ((k : ℤ) - lam))
    (h2 : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (k : ℤ) - lam →
      (∃ f : ℕ, ∀ x : H, 2 • x = p ^ f • x) ∨ SelfConjEven H p ((k : ℤ) - lam)) :
    ∃ δ : ℤ, (δ = 0 ∨ δ = 1) ∧
      2 * ∑ y, contract φ D y % 2 = (Fintype.card H : ℤ) - 1 + 2 * δ ∧
      (2 : ℤ) ∣ ∑ y, contract φ D y % 2 - k ∧
      ∑ y, contract φ D y % 2 ≤ (k : ℤ) - lam + lam * c ∧
      (4 : ℤ) ∣ (k : ℤ) - lam + lam * c - ∑ y, contract φ D y % 2 ∧
      ∑ y, contract φ D y % 2 ≤ k ∧
      (c % 2 = 1 → (Fintype.card H : ℤ) - ∑ y, contract φ D y % 2 ≤
        (Fintype.card G : ℤ) - k) := by
  classical
  set F := contract φ D with hFdef
  set ω := ∑ y, F y % 2 with hω
  obtain ⟨b, hb⟩ := IsSDS.w2q hD φ hφ hcard hodd hn hcop h2
  have hshift : ∑ x, F (x + b) % 2 = ω :=
    Fintype.sum_equiv (Equiv.addRight b) _ _ (fun _ => rfl)
  have hcnt := two_mul_sum_emod_two (a := fun x => F (x + b)) hb
  simp only [hshift, zero_add] at hcnt
  have hsq : ∑ y, F y * F y = (k : ℤ) - lam + lam * c := by
    have := DividedDescent.IsSDS.contract_autocorr_ite hD φ hφ hcard 0
    simpa using this
  -- the sum of `F` is `s ≡ k (mod 2)`
  have hpar : (2 : ℤ) ∣ ω - k := by
    have h1 : (2 : ℤ) ∣ ∑ y, F y - ω := by
      rw [hω, ← Finset.sum_sub_distrib]
      exact Finset.dvd_sum fun y _ => by omega
    have h2' := hD.sum_abs_contract_parity φ
    have h3 : (2 : ℤ) ∣ ∑ y, |F y| - ∑ y, F y := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.dvd_sum fun y _ => by
        rcases abs_cases (F y) with ⟨h, h'⟩ | ⟨h, h'⟩ <;> omega
    rw [← hFdef] at h2'
    omega
  refine ⟨F b % 2, by omega, hcnt, hpar, ?_, ?_, ?_, fun hc => ?_⟩
  · rw [← hsq, hω]
    exact Finset.sum_le_sum fun y _ => by
      have := emod_two_le_abs (F y)
      nlinarith [abs_mul_abs_self (F y), abs_nonneg (F y)]
  · rw [← hsq, hω, ← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun y _ => by
      have := four_dvd_sq_sub_emod_two (F y)
      rwa [sq] at this
  · exact (Finset.sum_le_sum fun y _ => emod_two_le_abs (F y)).trans
      (hD.sum_abs_contract_le φ)
  · -- a fibre with an even sum and odd size has a zero
    set N : H → ℤ := fun y => ∑ x ∈ fibre φ y, |(D x : ℤ)| with hN
    have hNk : ∑ y, N y = k := by rw [hN, sum_fibre, hD.sum_abs]
    have hNc (y : H) : N y ≤ c := by
      calc N y ≤ ∑ x ∈ fibre φ y, (1 : ℤ) := Finset.sum_le_sum fun x _ => by
            rw [abs_sign_eq]; split_ifs <;> norm_num
        _ = c := by rw [Finset.sum_const, card_fibre_eq hφ hcard, nsmul_eq_mul, mul_one]
    have hNp (y : H) : (2 : ℤ) ∣ N y - F y := by
      simp only [hN, hFdef, contract, fibre]
      rw [← Finset.sum_sub_distrib]
      exact Finset.dvd_sum fun x _ => by cases D x <;> decide
    have hle (y : H) : N y ≤ c - 1 + F y % 2 := by
      have := hNc y
      have := hNp y
      omega
    have hsum := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hle y
    rw [hNk, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    rw [hcard, Nat.cast_mul]
    nlinarith

end SDS

/-! ### Rows -/

/-- W2Q's hypotheses on a row `Grp ms` onto `Grp ds` (forms `A`, preimages `P`, fibres `c`),
by trial division: `|H|` odd `> 1`, `n ≡ 2 (mod 4)` prime to `|H|`, and for every prime `p ∣ n`
either `2 ≡ p^f` on every factor of `ds` or `p^i ≡ −1` on every factor with `p^(2j) ∥ n`. -/
def W2QHyp (ms ds : List ℕ) (A P : List (List ℕ)) (c k : ℕ) (lam : ℤ) : Prop :=
  MapOk ms ds A ∧ SurjCert ms ds A P ∧ ms.prod = c * ds.prod ∧ ds.prod % 2 = 1 ∧
    ((k : ℤ) - lam) % 4 = 2 ∧ Nat.Coprime ds.prod ((k : ℤ) - lam).natAbs ∧
    ∀ p ∈ List.range (((k : ℤ) - lam).natAbs + 1), ((k : ℤ) - lam).natAbs % p = 0 →
      IsPrimeTD p → (∃ f ∈ List.range ds.prod, ∀ m ∈ ds, 2 % m = p ^ f % m) ∨
        ((∃ i ∈ List.range (ds.prod + 1), 0 < i ∧ ∀ m ∈ ds, (p ^ i + 1) % m = 0) ∧
          ∃ j ∈ List.range (((k : ℤ) - lam).natAbs + 1), ((k : ℤ) - lam) % (p : ℤ) ^ (2 * j) = 0 ∧
            ((k : ℤ) - lam) % (p : ℤ) ^ (2 * j + 1) ≠ 0)

instance (ms ds : List ℕ) (A P : List (List ℕ)) (c k : ℕ) (lam : ℤ) :
    Decidable (W2QHyp ms ds A P c k lam) := by
  unfold W2QHyp; infer_instance

/-- W2Q's counts fail: with `h = |H|`, `δ = (k + (h − 1)/2) mod 2`, `ω = (h − 1)/2 + δ`, one of
`ω ≤ n + λc`, `n + λc ≡ ω (mod 4)`, `ω ≤ k`, (`c` odd ⇒ `h − ω ≤ v − k`) is false. -/
def W2QFails (h c k : ℕ) (lam : ℤ) : Prop :=
  ¬ ((((h - 1) / 2 + (k + (h - 1) / 2) % 2 : ℕ) : ℤ) ≤ (k : ℤ) - lam + lam * c ∧
    ((k : ℤ) - lam + lam * c - (((h - 1) / 2 + (k + (h - 1) / 2) % 2 : ℕ) : ℤ)) % 4 = 0 ∧
    (h - 1) / 2 + (k + (h - 1) / 2) % 2 ≤ k ∧
    (c % 2 = 1 → h - ((h - 1) / 2 + (k + (h - 1) / 2) % 2) + k ≤ c * h))

instance (h c k : ℕ) (lam : ℤ) : Decidable (W2QFails h c k lam) := by
  unfold W2QFails; infer_instance

/-- A row meeting `W2QHyp` and `W2QFails` has no SDS. -/
theorem not_hasSDS_of_w2qRow {ms ds : List ℕ} {A P : List (List ℕ)} {c k : ℕ} {lam : ℤ}
    (h : W2QHyp ms ds A P c k lam) (hf : W2QFails ds.prod c k lam) (inst : Fintype (Grp ms))
    (inst' : Fintype (Grp ds)) : ¬ @HasSDS (Grp ms) _ inst k lam := by
  rintro ⟨D, hD⟩
  obtain ⟨hmap, hsurj, hprod, hodd, hn4, hcop, hpf⟩ := h
  have hφ : Function.Surjective (linMap ms ds A hmap) := linMap_surjective hmap hsurj
  have hcardH : Fintype.card (Grp ds) = ds.prod := Grp.card_eq ds
  have hcard : Fintype.card (Grp ms) = c * Fintype.card (Grp ds) := by
    rw [Grp.card_eq, hcardH, hprod]
  have hn0 : ((k : ℤ) - lam).natAbs ≠ 0 := by omega
  obtain ⟨δ, hδ, hcnt, hpar, ha, hb, hc1, hc2⟩ := IsSDS.w2q_counts hD (linMap ms ds A hmap) hφ
    hcard (by rw [hcardH]; exact Nat.odd_iff.2 hodd) (by unfold Int.ModEq; omega)
    (by
      rw [hcardH, Int.isCoprime_iff_gcd_eq_one]
      exact hcop)
    (fun p hp hpn => by
      have hpn' := Int.natCast_dvd.1 hpn
      rcases hpf p (List.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd
        (Nat.pos_of_ne_zero hn0) hpn'))) (Nat.mod_eq_zero_of_dvd hpn') (isPrimeTD_of_prime hp)
        with ⟨f, -, hf⟩ | ⟨⟨i, -, hi, hsc⟩, j, -, hj, hj'⟩
      · exact Or.inl ⟨f, Grp.nsmul_eq_of_mod ds hf⟩
      · refine Or.inr ⟨⟨i, hi, fun x => ?_⟩, j, Int.dvd_of_emod_eq_zero hj,
          fun hd => hj' (Int.emod_eq_zero_of_dvd hd)⟩
        have := Grp.nsmul_eq_zero (N := p ^ i + 1) ds
          (fun d hd => Nat.dvd_of_mod_eq_zero (hsc d hd)) x
        rw [add_smul, one_smul] at this
        exact eq_neg_of_add_eq_zero_left this)
  rw [hcardH] at hcnt hc2
  rw [hcard, hcardH] at hc2
  apply hf
  set ω := ∑ y, contract (linMap ms ds A hmap) D y % 2
  have hωv : ω = (((ds.prod - 1) / 2 + (k + (ds.prod - 1) / 2) % 2 : ℕ) : ℤ) := by omega
  rw [hωv] at ha hb hc1 hc2
  refine ⟨ha, Int.emod_eq_zero_of_dvd hb, by exact_mod_cast hc1, fun hc => ?_⟩
  have h3 := hc2 hc
  generalize c * ds.prod = N at h3 ⊢
  omega

end WilbrinkQuot

end SignedDifferenceSets

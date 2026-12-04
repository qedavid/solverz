module

public import SignedDifferenceSets.MultiplierWitt
public import SignedDifferenceSets.OrbitSearch

/-!
# Wilbrink at p = 2 (W2)

Let `v` be odd, `n = k − λ ≡ 2 (mod 4)` prime to `v`, and `2 ≡ p^f` on `G` for every prime
`p ∣ n`. Then `2k = v ± 1` (Wilbrink 1985 and Arasu 1987 for difference sets; R66).

Proof: C9 gives a translate `a` of `D` fixed by `x ↦ 2x`. For a character `ψ` of `G` into
`K = GaloisField 2 φ(v)` let `A = ψ(a)`, `B = ψ(a^(−1))`. Frobenius and doubling give `A² = A`,
`B² = B`; `a a^(−1) = n + λ G` with `n` even gives `A B = 0` for `ψ ≠ 1`; lifting `ψ` to
Teichmüller characters into `𝕎 K`, `A = B = 0` would make `4 ∣ n`. So `A + B = 1` for `ψ ≠ 1`,
and Fourier inversion in `K` gives `a + a^(−1) ≡ 1 + G (mod 2)`: exactly one of `g`, `−g` is
marked for each `g ≠ 0`, and `2k = v − 1 + 2 [a 0 ≠ 0]`. Rows: `not_hasSDS_of_w2Row`.
-/

@[expose] public section

open AddMonoidAlgebra

namespace SignedDifferenceSets

namespace WilbrinkTwo

open _root_.SignedDifferenceSets.Witt

section Witt

variable {K : Type*} [Field K] [CharP K 2]

/-- `2 ∣ x` in `𝕎 K` when the constant coefficient of `x` vanishes (`K` perfect). -/
theorem two_dvd_of_coeff_zero [PerfectRing K 2] {x : WittVector 2 K} (hx : x.coeff 0 = 0) :
    ((2 : ℕ) : WittVector 2 K) ∣ x := by
  rcases eq_or_ne x 0 with rfl | h0
  · exact dvd_zero _
  obtain ⟨m, b, hb, rfl⟩ := WittVector.exists_eq_pow_p_mul x h0
  cases m with
  | zero =>
    rw [pow_zero, one_mul] at hx
    exact absurd hx hb
  | succ m => exact ⟨((2 : ℕ) : WittVector 2 K) ^ m * b, by ring⟩

end Witt

section Characters

variable {G : Type*} [AddCommGroup G] [Fintype G] {K : Type*} [Field K] [CharP K 2]

/-- In characteristic 2, `ψ(c)² = ψ(c)` for `c` fixed by doubling with `c² = c`. -/
theorem charSum_sq (ψ : Multiplicative G →* Kˣ) {c : G → K} (hc : ∀ x, c (2 • x) = c x)
    (hc2 : ∀ x, c x ^ 2 = c x) (hbij : Function.Bijective fun x : G => 2 • x) :
    (∑ x, c x * chiVal ψ x) ^ 2 = ∑ x, c x * chiVal ψ x := by
  rw [sum_pow_char 2]
  calc ∑ x, (c x * chiVal ψ x) ^ 2 = ∑ x, c (2 • x) * chiVal ψ (2 • x) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [mul_pow, hc2, hc, chiVal_nsmul]
    _ = ∑ x, c x * chiVal ψ x := hbij.sum_comp (fun y => c y * chiVal ψ y)

/-- The Witt step: for `a a^(−1) = n + μ G` with `4 ∤ n` and a character `ψ ≠ 1` into a
perfect field of characteristic 2, `ψ(a)` and `ψ(a^(−1))` are not both `0`. -/
theorem charSum_ne_zero_or [PerfectRing K 2] [DecidableEq G] {a : G → ℤ} {n μ : ℤ}
    (ha : ∀ g, ∑ h, a h * a (h + g) = (if g = 0 then n else 0) + μ) (hn : ¬ (4 : ℤ) ∣ n)
    {ψ : Multiplicative G →* Kˣ} (hψ : ψ ≠ 1) :
    ∑ x, (a x : K) * chiVal ψ x ≠ 0 ∨ ∑ x, (a (-x) : K) * chiVal ψ x ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨hA, hB⟩ := h
  let χ : Multiplicative G →* (WittVector 2 K)ˣ :=
    (Units.map (WittVector.teichmuller 2 : K →* WittVector 2 K)).comp ψ
  have hχv (x : G) : chiVal χ x = WittVector.teichmuller 2 (chiVal ψ x) := rfl
  have hχ : χ ≠ 1 := by
    intro h1
    apply hψ
    ext x
    have e := hχv (Multiplicative.toAdd x)
    rw [h1, chiVal_one, ← map_one (WittVector.teichmuller 2 : K →* WittVector 2 K)] at e
    exact (teichmuller_injective e).symm
  have e2 := congrArg (chiAlg χ) (ofFun_mul_ofFun_neg_of_autocorr (R := WittVector 2 K) ha)
  simp only [map_mul, map_add, map_intCast, chiAlg_ofFun, chiAlg_univSum] at e2
  rw [sum_chiVal_eq_zero hχ, mul_zero, add_zero] at e2
  have hred (b : G → ℤ) (hb : ∑ x, (b x : K) * chiVal ψ x = 0) :
      ((2 : ℕ) : WittVector 2 K) ∣ ∑ x, ((b x : ℤ) : WittVector 2 K) * chiVal χ x := by
    refine two_dvd_of_coeff_zero ?_
    rw [← WittVector.constantCoeff_apply, map_sum]
    simp only [map_mul, map_intCast, hχv, WittVector.constantCoeff_apply,
      WittVector.teichmuller_coeff_zero]
    exact hb
  obtain ⟨y, hy⟩ := hred a hA
  obtain ⟨z, hz⟩ := hred (fun x => a (-x)) hB
  have h4 : ((2 : ℕ) : WittVector 2 K) ^ 2 ∣ ((n : ℤ) : WittVector 2 K) :=
    ⟨y * z, by rw [← e2, hy, hz]; ring⟩
  exact hn (by simpa using prime_pow_dvd_of_dvd_intCast h4)

omit [CharP K 2] in
/-- Two idempotents of a domain with product `0`, not both `0`, add up to `1`. -/
theorem add_eq_one_of_idem {x y : K} (hx : x ^ 2 = x) (hy : y ^ 2 = y) (hxy : x * y = 0)
    (h : x ≠ 0 ∨ y ≠ 0) : x + y = 1 := by
  have hx' : x * (x - 1) = 0 := by rw [mul_sub, mul_one, ← sq, hx, sub_self]
  have hy' : y * (y - 1) = 0 := by rw [mul_sub, mul_one, ← sq, hy, sub_self]
  rcases mul_eq_zero.1 hx' with h1 | h1 <;> rcases mul_eq_zero.1 hy' with h2 | h2
  · simp [h1, h2] at h
  · rw [h1, sub_eq_zero.1 h2, zero_add]
  · rw [h2, sub_eq_zero.1 h1, add_zero]
  · rw [sub_eq_zero.1 h1, sub_eq_zero.1 h2, one_mul] at hxy
    exact absurd hxy one_ne_zero

end Characters

section Core

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- W2's core over a perfect field `K` of characteristic 2 with enough roots of unity: `a` with
values in `{0, 1, −1}`, fixed by doubling, autocorrelation `n [g = 0] + μ` with `n ≡ 2 (mod 4)`,
on a group of odd order: for each `g ≠ 0` exactly one of `a g`, `a (−g)` is nonzero. -/
theorem sq_add_sq_neg_of_field {K : Type*} [Field K] [CharP K 2] [PerfectRing K 2]
    [HasEnoughRootsOfUnity K (Monoid.exponent (Multiplicative G))] {a : G → ℤ} {n μ : ℤ}
    (ha : ∀ g, ∑ h, a h * a (h + g) = (if g = 0 then n else 0) + μ) (hn : n ≡ 2 [ZMOD 4])
    (hv : Odd (Fintype.card G)) (ha3 : ∀ x, a x = 0 ∨ a x = 1 ∨ a x = -1)
    (ha2 : ∀ x, a (2 • x) = a x) {g : G} (hg : g ≠ 0) : a g ^ 2 + a (-g) ^ 2 = 1 := by
  have : Fintype (Multiplicative G →* Kˣ) := Fintype.ofFinite _
  have hcop : Nat.Coprime 2 (Fintype.card G) := Nat.coprime_two_left.2 hv
  -- doubling is a bijection; `a` and `a^(−1)` are fixed by it and idempotent mod 2
  have hbij : Function.Bijective fun x : G => 2 • x :=
    Finite.injective_iff_bijective.1 (by
      simpa only [natCast_zsmul] using
        zsmul_injective_of_isCoprime (G := G) (z := ((2 : ℕ) : ℤ))
          (Nat.isCoprime_iff_coprime.2 hcop))
  have hsq (z : ℤ) (hz : z = 0 ∨ z = 1 ∨ z = -1) : (z : K) ^ 2 = (z : K) := by
    rcases hz with rfl | rfl | rfl
    · simp
    · simp
    · rw [Int.cast_neg, Int.cast_one, CharTwo.neg_one_eq_one, one_pow]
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
  -- `A + B = 1` for `ψ ≠ 1`
  have hAB (ψ : Multiplicative G →* Kˣ) (hψ : ψ ≠ 1) :
      ∑ x, (a x : K) * chiVal ψ x + ∑ x, (a (-x) : K) * chiVal ψ x = 1 := by
    have e2 := congrArg (chiAlg ψ) (ofFun_mul_ofFun_neg_of_autocorr (R := K) ha)
    simp only [map_mul, map_add, map_intCast, chiAlg_ofFun, chiAlg_univSum] at e2
    rw [sum_chiVal_eq_zero hψ, mul_zero, add_zero, hn2] at e2
    refine add_eq_one_of_idem ?_ ?_ e2 (charSum_ne_zero_or ha hn4 hψ)
    · exact charSum_sq ψ (fun x => by rw [ha2]) (fun x => hsq _ (ha3 x)) hbij
    · exact charSum_sq ψ (fun x => by rw [← smul_neg, ha2]) (fun x => hsq _ (ha3 (-x))) hbij
  -- `w = a + a^(−1) − 1 − G` has every character value `0`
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
  have key : ∀ u w : ℤ, (u = 0 ∨ u = 1 ∨ u = -1) → (w = 0 ∨ w = 1 ∨ w = -1) →
      ((2 : ℕ) : ℤ) ∣ u + w - 1 → u ^ 2 + w ^ 2 = 1 := by
    rintro u w (rfl | rfl | rfl) (rfl | rfl | rfl) h <;> revert h <;> norm_num
  exact key _ _ (ha3 g) (ha3 (-g)) h2

/-- W2's core: `a` with values in `{0, 1, −1}`, fixed by doubling, autocorrelation
`n [g = 0] + μ` with `n ≡ 2 (mod 4)`, on a group of odd order: for each `g ≠ 0` exactly one of
`a g`, `a (−g)` is nonzero. Characters into `GaloisField 2 φ(v)`. -/
theorem sq_add_sq_neg {a : G → ℤ} {n μ : ℤ}
    (ha : ∀ g, ∑ h, a h * a (h + g) = (if g = 0 then n else 0) + μ) (hn : n ≡ 2 [ZMOD 4])
    (hv : Odd (Fintype.card G)) (ha3 : ∀ x, a x = 0 ∨ a x = 1 ∨ a x = -1)
    (ha2 : ∀ x, a (2 • x) = a x) {g : G} (hg : g ≠ 0) : a g ^ 2 + a (-g) ^ 2 = 1 := by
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
  exact sq_add_sq_neg_of_field (K := GaloisField 2 (Nat.totient (Fintype.card G))) ha hn hv ha3
    ha2 hg

/-- W2 for an integer vector: `2 Σ a² = v − 1 + 2 a(0)²`. -/
theorem two_mul_sum_sq {a : G → ℤ} {n μ : ℤ}
    (ha : ∀ g, ∑ h, a h * a (h + g) = (if g = 0 then n else 0) + μ) (hn : n ≡ 2 [ZMOD 4])
    (hv : Odd (Fintype.card G)) (ha3 : ∀ x, a x = 0 ∨ a x = 1 ∨ a x = -1)
    (ha2 : ∀ x, a (2 • x) = a x) :
    2 * ∑ x, a x ^ 2 = (Fintype.card G : ℤ) - 1 + 2 * a 0 ^ 2 := by
  have hneg : ∑ x, a (-x) ^ 2 = ∑ x, a x ^ 2 :=
    Fintype.sum_equiv (Equiv.neg G) _ _ (fun _ => rfl)
  have hsum : ∑ x, (a x ^ 2 + a (-x) ^ 2) = (a 0 ^ 2 + a (-0) ^ 2) +
      ∑ x ∈ Finset.univ.erase (0 : G), (a x ^ 2 + a (-x) ^ 2) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ 0)).symm
  have herase : ∑ x ∈ Finset.univ.erase (0 : G), (a x ^ 2 + a (-x) ^ 2) =
      ∑ x ∈ Finset.univ.erase (0 : G), (1 : ℤ) :=
    Finset.sum_congr rfl fun x hx => sq_add_sq_neg ha hn hv ha3 ha2 (Finset.ne_of_mem_erase hx)
  rw [herase, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Finset.sum_add_distrib, hneg, neg_zero, nsmul_eq_mul, mul_one] at hsum
  rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one] at hsum
  linarith

end Core

end WilbrinkTwo

section SDS

variable {G : Type*} [AddCommGroup G] [Fintype G] {k : ℕ} {lam : ℤ} {D : G → SignType}

/-- W2: an SDS with `v` odd, `n = k − λ ≡ 2 (mod 4)` prime to `v` and `2 ≡ p^f` on `G` for every
prime `p ∣ n` has `2k = v ± 1`. -/
theorem IsSDS.wilbrink_two (hD : IsSDS k lam D) (hv : Odd (Fintype.card G))
    (hn : (k : ℤ) - lam ≡ 2 [ZMOD 4]) (hcop : IsCoprime (Fintype.card G : ℤ) ((k : ℤ) - lam))
    (h2 : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (k : ℤ) - lam → ∃ f : ℕ, ∀ x : G, 2 • x = p ^ f • x) :
    2 * k + 1 = Fintype.card G ∨ 2 * k = Fintype.card G + 1 := by
  classical
  have hn0 : (k : ℤ) - lam ≠ 0 := by
    unfold Int.ModEq at hn
    omega
  obtain ⟨c, hc⟩ := hD.exists_translate_fixed' hn0 hcop
  have hfix := hc 2 (Nat.coprime_two_left.2 hv) h2
  set a : G → ℤ := fun x => (D (x + c) : ℤ) with ha_def
  have ha : ∀ g, ∑ h, a h * a (h + g) = (if g = 0 then (k : ℤ) - lam else 0) + lam :=
    fun g => (hD.translate c).autocorr g
  have ha3 (x : G) : a x = 0 ∨ a x = 1 ∨ a x = -1 := by
    simp only [ha_def]
    cases D (x + c) <;> decide
  have ha2 (x : G) : a (2 • x) = a x := by simp only [ha_def, hfix x]
  have hk : ∑ x, a x ^ 2 = k := by
    have := ha 0
    rw [ite_eq_left rfl, sub_add_cancel] at this
    simp only [add_zero] at this
    rw [← this]
    exact Finset.sum_congr rfl fun x _ => sq _
  have h := WilbrinkTwo.two_mul_sum_sq ha hn hv ha3 ha2
  rw [hk] at h
  rcases ha3 0 with h0 | h0 | h0 <;> rw [h0] at h <;> norm_num at h <;> omega

/-! ### Rows -/

/-- W2's hypotheses on a row `Grp ms`, `k`, `λ`, by trial division: `v` odd, `n = k − λ ≡ 2
(mod 4)` prime to `v`, and `2 ≡ p^f` on every factor for each prime `p ∣ n`. -/
def W2Hyp (ms : List ℕ) (k : ℕ) (lam : ℤ) : Prop :=
  ms.prod % 2 = 1 ∧ ((k : ℤ) - lam) % 4 = 2 ∧ Nat.Coprime ms.prod ((k : ℤ) - lam).natAbs ∧
    ∀ p ∈ List.range (((k : ℤ) - lam).natAbs + 1), ((k : ℤ) - lam).natAbs % p = 0 →
      IsPrimeTD p → ∃ f ∈ List.range ms.prod, ∀ m ∈ ms, 2 % m = p ^ f % m

instance (ms : List ℕ) (k : ℕ) (lam : ℤ) : Decidable (W2Hyp ms k lam) := by
  unfold W2Hyp; infer_instance

/-- W2 on a row meeting `W2Hyp`: `2k = v ± 1`. -/
theorem IsSDS.wilbrink_two_of_hyp {ms : List ℕ} {k : ℕ} {lam : ℤ} {inst : Fintype (Grp ms)}
    {D : Grp ms → SignType} (hD : @IsSDS (Grp ms) _ inst k lam D) (h : W2Hyp ms k lam) :
    2 * k + 1 = ms.prod ∨ 2 * k = ms.prod + 1 := by
  obtain ⟨hodd, hn4, hcop, hpf⟩ := h
  have hcard : Fintype.card (Grp ms) = ms.prod := Grp.card_eq ms
  have hn0 : ((k : ℤ) - lam).natAbs ≠ 0 := by omega
  have hw := hD.wilbrink_two (by rw [hcard]; exact Nat.odd_iff.2 hodd)
    (by unfold Int.ModEq; omega)
    (by
      rw [hcard, Int.isCoprime_iff_gcd_eq_one]
      exact hcop)
    (fun p hp hpn => by
      have hpn' := Int.natCast_dvd.1 hpn
      obtain ⟨f, -, hf⟩ := hpf p (List.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd
        (Nat.pos_of_ne_zero hn0) hpn'))) (Nat.mod_eq_zero_of_dvd hpn') (isPrimeTD_of_prime hp)
      exact ⟨f, Grp.nsmul_eq_of_mod ms hf⟩)
  rwa [hcard] at hw

/-- A row `Grp ms`, `k`, `λ` meets W2's hypotheses (`W2Hyp`) and `2k ≠ v ± 1`. -/
def W2Row (ms : List ℕ) (k : ℕ) (lam : ℤ) : Prop :=
  W2Hyp ms k lam ∧ 2 * k + 1 ≠ ms.prod ∧ 2 * k ≠ ms.prod + 1

instance (ms : List ℕ) (k : ℕ) (lam : ℤ) : Decidable (W2Row ms k lam) := by
  unfold W2Row; infer_instance

/-- A row meeting `W2Row` has no SDS. -/
theorem not_hasSDS_of_w2Row {ms : List ℕ} {k : ℕ} {lam : ℤ} (h : W2Row ms k lam)
    (inst : Fintype (Grp ms)) : ¬ @HasSDS (Grp ms) _ inst k lam := by
  rintro ⟨D, hD⟩
  rcases hD.wilbrink_two_of_hyp h.1 with h1 | h1
  · exact h.2.1 h1
  · exact h.2.2 h1

end SDS

end SignedDifferenceSets

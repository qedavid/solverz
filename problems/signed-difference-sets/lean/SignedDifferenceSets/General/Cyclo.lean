module

public import Mathlib

/-!
# `(p) = (x − 1)^φ` at a primitive `p^(J+1)`-th root of unity (the Sylow certificate, in general)

`SylowTrace.not_hasSDS_of_sylow` assumes, for `r = p^J` and `φ = (p − 1) r`, that in every
commutative ring with `∑_{l < p} (x^r)^l = 0` there are `y, z` with `p = (x − 1)^φ y` and
`(x − 1)^φ = p z` (proved per case by a polynomial certificate). `cyclo_cert` proves it for all
`p, J`: with `ζ` a primitive `p^(J+1)`-th root of unity in `ℂ`, `p = Φ(1) = ∏_k (1 − ζ^k)` over
the units `k`, `1 − ζ^k = (1 − ζ) c_k(ζ)` with `c_k = ∑_{i<k} X^i`, and `c_k(ζ) d_k(ζ) = 1` with
`d_k = ∑_{i < k^(φ−1)} X^(k i)`. Integer polynomials vanishing at `ζ` are multiples of `Φ`
(`cyclotomic_eq_minpoly`), so the identities hold at every `x` with `Φ(x) = 0`
(`aeval_eq_zero_of_aeval_zeta`).
-/

@[expose] public section

open Polynomial Finset

namespace SignedDifferenceSets.General

variable {p : ℕ}

/-- An integer polynomial vanishing at a primitive `p^(J+1)`-th root of unity in `ℂ` vanishes at
every root of `∑_{l<p} (X^(p^J))^l`. -/
theorem aeval_eq_zero_of_aeval_zeta (hp : p.Prime) {J : ℕ} {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (p ^ (J + 1))) {P : ℤ[X]} (hP : aeval ζ P = 0)
    {S : Type*} [CommRing S] {x : S} (hx : ∑ l ∈ range p, (x ^ p ^ J) ^ l = 0) :
    aeval x P = 0 := by
  have hn : 0 < p ^ (J + 1) := pow_pos hp.pos _
  have hmin : minpoly ℤ ζ ∣ P := minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hn) hP
  rw [← cyclotomic_eq_minpoly hζ hn] at hmin
  obtain ⟨Q, rfl⟩ := hmin
  rw [map_mul, cyclotomic_prime_pow_eq_geom_sum hp]
  simp only [map_sum, map_pow, aeval_X, hx, zero_mul]

/-- `c_k = ∑_{i<k} X^i`. -/
noncomputable def geomPoly (k : ℕ) : ℤ[X] := ∑ i ∈ range k, X ^ i

/-- `d_k = ∑_{i < k^(φ−1)} (X^k)^i`. -/
noncomputable def invPoly (φ k : ℕ) : ℤ[X] := ∑ i ∈ range (k ^ (φ - 1)), (X ^ k) ^ i

theorem aeval_geomPoly {S : Type*} [CommRing S] (x : S) (k : ℕ) :
    aeval x (geomPoly k) = ∑ i ∈ range k, x ^ i := by
  simp [geomPoly, map_sum]

theorem aeval_invPoly {S : Type*} [CommRing S] (x : S) (φ k : ℕ) :
    aeval x (invPoly φ k) = ∑ i ∈ range (k ^ (φ - 1)), (x ^ k) ^ i := by
  simp [invPoly, map_sum]

/-- The Sylow certificate for every `p` and `J`: `p = (x − 1)^φ y` and `(x − 1)^φ = p z` when
`∑_{l<p} (x^(p^J))^l = 0`, `φ = (p − 1) p^J`. -/
theorem cyclo_cert (hp : p.Prime) (J : ℕ) (S : Type*) [CommRing S] (x : S)
    (hx : ∑ l ∈ range p, (x ^ p ^ J) ^ l = 0) :
    ∃ y z : S, (p : S) = (x - 1) ^ ((p - 1) * p ^ J) * y ∧
      (x - 1) ^ ((p - 1) * p ^ J) = p * z := by
  have : Fact p.Prime := ⟨hp⟩
  set n := p ^ (J + 1) with hn
  set φ := (p - 1) * p ^ J with hφ
  have hn1 : 1 < n := Nat.one_lt_pow (by omega) hp.one_lt
  have : NeZero n := ⟨by omega⟩
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n (by omega)
  set U := (range n).filter (Nat.Coprime n) with hU
  have hUcard : U.card = φ := by
    rw [hU, ← Nat.totient_eq_card_coprime, hn, Nat.totient_prime_pow_succ hp, mul_comm]
  -- `p = ∏_{k ∈ U} (1 − ζ^k)`
  have hprod : (p : ℂ) = ∏ k ∈ U, (1 - ζ ^ k) := by
    have h1 := eval_one_cyclotomic_prime_pow (R := ℂ) (p := p) J
    try rw [← hn] at h1
    rw [cyclotomic_eq_prod_X_sub_primitiveRoots hζ, eval_prod] at h1
    simp only [eval_sub, eval_X, eval_C] at h1
    rw [← h1]
    symm
    refine prod_bij (fun k _ => ζ ^ k) (fun k hk => ?_) (fun a ha b hb hab => ?_)
      (fun μ hμ => ?_) (fun k _ => rfl)
    · rw [mem_primitiveRoots (by omega)]
      exact hζ.pow_of_coprime k ((Finset.mem_filter.1 hk).2.symm)
    · exact hζ.pow_inj (Finset.mem_range.1 (Finset.mem_filter.1 ha).1)
        (Finset.mem_range.1 (Finset.mem_filter.1 hb).1) hab
    · rw [mem_primitiveRoots (by omega)] at hμ
      obtain ⟨i, hi, rfl⟩ := hζ.eq_pow_of_pow_eq_one hμ.pow_eq_one
      refine ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, ?_⟩, rfl⟩
      exact ((hζ.pow_iff_coprime (by omega) i).1 hμ).symm
  have hgeom (k : ℕ) : 1 - ζ ^ k = (1 - ζ) * ∑ i ∈ range k, ζ ^ i := (mul_neg_geom_sum ζ k).symm
  have hsign : (1 - ζ) ^ φ = (-1) ^ φ * (ζ - 1) ^ φ := by
    rw [← mul_pow]; congr 1; ring
  have hpζ : (p : ℂ) = (ζ - 1) ^ φ * ((-1) ^ φ * ∏ k ∈ U, ∑ i ∈ range k, ζ ^ i) := by
    rw [hprod, prod_congr rfl fun k _ => hgeom k, prod_mul_distrib, prod_const, hUcard, hsign]
    ring
  -- `c_k(ζ) d_k(ζ) = 1` on the units
  have hζ1 : (1 : ℂ) - ζ ≠ 0 := sub_ne_zero.2 (hζ.ne_one hn1).symm
  have hφ1 : 1 ≤ φ := by
    rw [hφ]
    exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by have := hp.two_le; omega)
      (pow_ne_zero _ hp.ne_zero))
  have hinv (k : ℕ) (hk : k ∈ U) :
      (∑ i ∈ range k, ζ ^ i) * ∑ i ∈ range (k ^ (φ - 1)), (ζ ^ k) ^ i = 1 := by
    have hcop : Nat.Coprime k n := (Finset.mem_filter.1 hk).2.symm
    have hE : k ^ φ ≡ 1 [MOD n] := by
      have := Nat.ModEq.pow_totient hcop
      rwa [hn, Nat.totient_prime_pow_succ hp, mul_comm, ← hφ] at this
    have hE' : k ^ φ % n = 1 := by
      have h := hE
      unfold Nat.ModEq at h
      rw [h, Nat.mod_eq_of_lt hn1]
    have hpow : ζ ^ (k ^ φ) = ζ := by
      rw [← Nat.mod_add_div (k ^ φ) n, hE', pow_add, pow_mul,
        hζ.pow_eq_one, one_pow, mul_one, pow_one]
    have h2 : (1 - ζ ^ k) * ∑ i ∈ range (k ^ (φ - 1)), (ζ ^ k) ^ i = 1 - ζ := by
      rw [mul_neg_geom_sum, ← pow_mul, ← pow_succ', Nat.sub_add_cancel hφ1, hpow]
    refine mul_left_cancel₀ hζ1 ?_
    rw [← mul_assoc, ← hgeom, h2, mul_one]
  -- the two integer identities at `ζ`, then at `x`
  set c : ℤ[X] := (-1) ^ φ * ∏ k ∈ U, geomPoly k with hc
  set d : ℤ[X] := (-1) ^ φ * ∏ k ∈ U, invPoly φ k with hd
  have hcζ : aeval ζ c = (-1) ^ φ * ∏ k ∈ U, ∑ i ∈ range k, ζ ^ i := by
    simp only [hc, map_mul, map_pow, map_neg, map_one, map_prod, aeval_geomPoly]
  have hdζ : aeval ζ d = (-1) ^ φ * ∏ k ∈ U, ∑ i ∈ range (k ^ (φ - 1)), (ζ ^ k) ^ i := by
    simp only [hd, map_mul, map_pow, map_neg, map_one, map_prod, aeval_invPoly]
  have hP1 : aeval ζ (C (p : ℤ) - (X - 1) ^ φ * c) = 0 := by
    simp only [map_sub, map_mul, map_pow, aeval_X, map_one, map_natCast]
    rw [hcζ, hpζ, sub_self]
  have hP2 : aeval ζ ((X - 1) ^ φ - C (p : ℤ) * d) = 0 := by
    simp only [map_sub, map_mul, map_pow, aeval_X, map_one, map_natCast]
    rw [hdζ, hpζ]
    have hcd : (∏ k ∈ U, ∑ i ∈ range k, ζ ^ i) *
        ∏ k ∈ U, ∑ i ∈ range (k ^ (φ - 1)), (ζ ^ k) ^ i = 1 := by
      rw [← prod_mul_distrib]
      exact prod_eq_one fun k hk => hinv k hk
    have h11 : ((-1 : ℂ) ^ φ) * (-1) ^ φ = 1 := by rw [← mul_pow]; norm_num
    linear_combination (-(ζ - 1) ^ φ) * hcd - (ζ - 1) ^ φ *
      (∏ k ∈ U, ∑ i ∈ range k, ζ ^ i) * (∏ k ∈ U, ∑ i ∈ range (k ^ (φ - 1)), (ζ ^ k) ^ i) * h11
  have hx1 := aeval_eq_zero_of_aeval_zeta hp hζ hP1 hx
  have hx2 := aeval_eq_zero_of_aeval_zeta hp hζ hP2 hx
  simp only [map_sub, map_mul, map_pow, aeval_X, map_one, map_natCast] at hx1 hx2
  exact ⟨aeval x c, aeval x d, by linear_combination hx1, by linear_combination hx2⟩

end SignedDifferenceSets.General

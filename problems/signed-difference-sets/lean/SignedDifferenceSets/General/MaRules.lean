module

public import SignedDifferenceSets.MaComb
public import SignedDifferenceSets.FibreRules
public import SignedDifferenceSets.General.Ma

/-!
# P2, general form: prop. macomb, cor. mod8 and thm. block without condition (C)

On `H = ZMod (p^J * p) × K` (the paper's `ℤ_{p^j} × K`, `j = J + 1`) with `p^i x = −x` on `K`
(`i > 0`), a quotient of `G` with fibres of size `c`:

- `ma_comb` (prop. macomb, C29): if `p^(2b) ∣ n ≠ 0` and `q ∈ qs` are distinct primes `q ∤ |H|`,
  self-conjugate on `H`, with `q^(2 j_q) ∣ n`, then `p^b ∏ q^(j_q) ≤ 2c`;
- `ma_mod8` (cor. mod8, C26): if `p = 2` and `4 ∣ n`, then `8 ∣ 2s − (k + λ(2c − 1))`, `s = Σ D`;
- `block` (thm. block, C57): if `n = p^(2a)`, then `p a − S = η p^a (P − p)[h₀]`, `S` the sums
  over the cosets of `P = ⟨(p^J, 0)⟩` (the `z` with `p z = 0`, as `K` has no `p`-torsion).

They are `maCombRule`, `not_hasSDS_of_maDescent` and `FibreBlock.block` with `CycloFacts p (p^J)`
discharged by `cycloFacts_pow`.
-/

@[expose] public section

namespace SignedDifferenceSets.General

local instance neZero_pow_mul_mr {p J : ℕ} [hp : Fact p.Prime] : NeZero (p ^ J * p) :=
  ⟨Nat.mul_ne_zero (pow_ne_zero _ hp.out.ne_zero) hp.out.ne_zero⟩

local instance neZero_two_pow_mul_mr {J : ℕ} : NeZero (2 ^ J * 2) :=
  ⟨Nat.mul_ne_zero (pow_ne_zero _ two_ne_zero) two_ne_zero⟩

variable {G K : Type} [AddCommGroup G] [Fintype G] [AddCommGroup K]
  {p J i b c k : ℕ} {lam : ℤ}

/-- Prop. macomb (C29): in the setting (M) with `n ≠ 0`, distinct primes `q ∈ qs` with
`q ∤ |H|`, `q` self-conjugate modulo `exp H` and `q^(2 j_q) ∣ n` give `p^b ∏ q^(j_q) ≤ 2c`. -/
theorem ma_comb [Fintype K] [hp : Fact p.Prime] {φ : G →+ ZMod (p ^ J * p) × K}
    (hφ : Function.Surjective φ)
    (hcard : Fintype.card G = c * Fintype.card (ZMod (p ^ J * p) × K)) (hi : 0 < i)
    (hc : ∀ x : K, p ^ i • x = -x) (hn : (p : ℤ) ^ (2 * b) ∣ (k : ℤ) - lam) (hk : (k : ℤ) ≠ lam)
    {D : G → SignType} (hD : IsSDS k lam D) (qs : Finset ℕ) (j : ℕ → ℕ)
    (hqs : ∀ q ∈ qs, q.Prime ∧ ¬ q ∣ Fintype.card (ZMod (p ^ J * p) × K) ∧
      (∃ iq, 0 < iq ∧ ∀ x : ZMod (p ^ J * p) × K, q ^ iq • x = -x) ∧
      (q : ℤ) ^ (2 * j q) ∣ (k : ℤ) - lam) :
    p ^ b * ∏ q ∈ qs, q ^ j q ≤ 2 * c := by
  classical
  choose! iq hiq using fun q hq => (hqs q hq).2.2.1
  by_contra hlt
  refine maCombRule G K p (p ^ J) i (2 * b) b c k lam (qs.toList.map fun q => (q, iq q, j q)) φ
    hφ hcard (pow_pos hp.out.pos J) hi hc hn hk le_rfl ?_ ?_ ?_ (cycloFacts_pow hp.out J) ⟨D, hD⟩
  · simpa [List.map_map, Function.comp_def] using qs.nodup_toList
  · intro t ht
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ht
    have hq' := Finset.mem_toList.1 hq
    obtain ⟨hqp, hqd, -, hqn⟩ := hqs q hq'
    refine ⟨hqp, ?_, (hiq q hq').1, (hiq q hq').2, hqn⟩
    rwa [Fintype.card_prod, ZMod.card] at hqd
  · rw [List.map_map, Finset.prod_map_toList]
    exact Nat.lt_of_not_le hlt

/-- Cor. mod8 (C26): in the setting (M) with `p = 2` and `4 ∣ n`,
`8 ∣ 2s − (k + λ(2c − 1))` for `s = Σ D`. -/
theorem ma_mod8 [Fintype K] {φ : G →+ ZMod (2 ^ J * 2) × K} (hφ : Function.Surjective φ)
    (hcard : Fintype.card G = c * Fintype.card (ZMod (2 ^ J * 2) × K)) (hi : 0 < i)
    (hc : ∀ x : K, 2 ^ i • x = -x) (hn : (4 : ℤ) ∣ (k : ℤ) - lam) {D : G → SignType}
    (hD : IsSDS k lam D) :
    (8 : ℤ) ∣ 2 * ∑ x, (D x : ℤ) - (k + lam * (2 * (c : ℤ) - 1)) := by
  classical
  have hs := hD.sum_sq
  set s := ∑ x, (D x : ℤ)
  -- `s² = n + λ v` with `4 ∣ n` and `2 ∣ v`, so `s` is even
  have hv : (2 : ℤ) ∣ Fintype.card G := by
    rw [hcard, Fintype.card_prod, ZMod.card]
    exact ⟨c * 2 ^ J * Fintype.card K, by push_cast; ring⟩
  have hs2 : (2 : ℤ) ∣ s := by
    refine Int.prime_two.dvd_of_dvd_pow (n := 2) ?_
    obtain ⟨m, hm⟩ := hn
    obtain ⟨w, hw⟩ := hv
    exact ⟨2 * m + lam * w, by rw [hs]; linear_combination hm + lam * hw⟩
  by_contra h8
  refine not_hasSDS_of_maDescent hφ hcard (pow_pos two_pos J) hi hc (by norm_num [hn])
    (cycloFacts_pow Nat.prime_two J) hs ⟨h8, fun h => h8 ?_⟩ ⟨D, hD⟩
  obtain ⟨t, ht⟩ := hs2
  have e : 2 * s - (k + lam * (2 * (c : ℤ) - 1)) =
      -2 * s - (k + lam * (2 * (c : ℤ) - 1)) + 8 * t := by rw [ht]; ring
  rw [e]
  exact dvd_add h (dvd_mul_right 8 t)

/-- Thm. block (C57): if `n = p^(2a)`, the contraction `a` to `H` satisfies
`p a(z) − S(z) = p^a η (1 − p [z = h₀])` on the coset `h₀ + P` and `0` off it, that is
`p a − S = η p^a (P − p)[h₀]`, with `S(z) = Σ_{t < p} a(z + t (p^J, 0))`. -/
theorem block [Finite K] [Fact p.Prime] [DecidableEq K] {a : ℕ} {φ : G →+ ZMod (p ^ J * p) × K}
    (hφ : Function.Surjective φ) (hi : 0 < i) (hc : ∀ x : K, p ^ i • x = -x)
    (hn : (k : ℤ) - lam = (p : ℤ) ^ (2 * a)) {D : G → SignType} (hD : IsSDS k lam D) :
    ∃ h₀ : ZMod (p ^ J * p) × K, ∃ η : ℤ, (η = 1 ∨ η = -1) ∧ ∀ z,
      (p : ℤ) * contract φ D z -
          ∑ t ∈ Finset.range p, contract φ D (z + t • (((p ^ J : ℕ) : ZMod (p ^ J * p)), 0)) =
        (p : ℤ) ^ a * if p • (z - h₀) = 0 then η * (1 - p * if z = h₀ then 1 else 0) else 0 := by
  have hp : p.Prime := Fact.out
  have : Fintype K := Fintype.ofFinite K
  exact FibreBlock.block (pow_pos hp.pos J) hi hc (cycloFacts_pow hp J) fun g => by
    have := FibreBlock.IsSDS.autocorr_contract hD hφ g
    rw [hn] at this
    exact this

end SignedDifferenceSets.General

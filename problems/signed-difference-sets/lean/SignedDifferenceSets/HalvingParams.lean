module

public import SignedDifferenceSets.EdgeSplit
public import SignedDifferenceSets.Doubling

/-!
# Halving's parameters exist (rem:halving)

`hasSDS_half_of_parity` and `halves_of_isSDS` take `k' ≥ 0`, `λ'`, `k'' ≥ 0` with `4k' = k + λ`,
`2λ' = λ`, `4k'' = k − λ` as hypotheses. They always exist: for `h` of order 2, `λ = ∑ D(x)D(x + h)`
is even since its terms are `h`-invariant; with `D(x + h) ≡ D(x)` mod 2,
`(D(x) + D(x + h))² ∈ {0, 4}` is `h`-invariant and sums to `2(k + λ)`, so `8 ∣ 2(k + λ)`
(`IsSDS.exists_halving_params`). In the second part `4 ∣ k − λ` is a hypothesis and `λ ≤ k`
(`IsSDS.lam_le`) (`exists_halves_params`).
-/

@[expose] public section

namespace SignedDifferenceSets

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- A sum invariant under `x ↦ x + h`, `h` of order 2, is even. -/
theorem two_dvd_sum_of_add_invariant {h : G} (hh0 : h ≠ 0) (hh2 : h + h = 0) (f : G → ℤ)
    (hf : ∀ x, f (x + h) = f x) : (2 : ℤ) ∣ ∑ x, f x := by
  have e := (ZMod.intCast_zmod_eq_zero_iff_dvd (∑ x, f x) 2).1
  push_cast at e
  refine e (Finset.sum_involution (fun x _ => x + h) (fun x _ => ?_) (fun x _ _ => ?_)
    (fun x _ => Finset.mem_univ _) (fun x _ => ?_))
  · rw [hf]
    exact CharTwo.add_self_eq_zero _
  · exact fun e => hh0 (by simpa using e)
  · rw [add_assoc, hh2, add_zero]

theorem sq_sign_eq_abs (s : SignType) : (s : ℤ) ^ 2 = |(s : ℤ)| := by
  cases s <;> simp

/-- `∑ D(x)² = k`. -/
theorem IsSDS.sum_sq_val {k : ℕ} {lam : ℤ} {D : G → SignType} (hD : IsSDS k lam D) :
    ∑ x, (D x : ℤ) ^ 2 = k := by
  rw [← hD.sum_abs]
  exact Finset.sum_congr rfl fun x _ => sq_sign_eq_abs _

/-- `∑ (D(x) ± D(x + g))² = 2k ± 2λ` for `g ≠ 0`. -/
theorem IsSDS.sum_sq_add {k : ℕ} {lam : ℤ} {D : G → SignType} (hD : IsSDS k lam D) {g : G}
    (hg : g ≠ 0) (ε : ℤ) :
    ∑ x, ((D x : ℤ) + ε * D (x + g)) ^ 2 = k + ε ^ 2 * k + 2 * ε * lam := by
  have hsh : ∑ x, (D (x + g) : ℤ) ^ 2 = ∑ x, (D x : ℤ) ^ 2 :=
    Fintype.sum_equiv (Equiv.addRight g) _ _ (fun _ => rfl)
  have e : ∀ x, ((D x : ℤ) + ε * D (x + g)) ^ 2 =
      (D x : ℤ) ^ 2 + ε ^ 2 * (D (x + g) : ℤ) ^ 2 + 2 * ε * ((D x : ℤ) * D (x + g)) :=
    fun x => by ring
  rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hsh, hD.sum_sq_val, hD.2 g hg]

/-- `λ ≤ k` when `G` is nontrivial: `0 ≤ ∑ (D(x) − D(x + g))² = 2k − 2λ`. -/
theorem IsSDS.lam_le {k : ℕ} {lam : ℤ} {D : G → SignType} (hD : IsSDS k lam D) {g : G}
    (hg : g ≠ 0) : lam ≤ k := by
  have h := hD.sum_sq_add hg (-1)
  have h0 : 0 ≤ ∑ x, ((D x : ℤ) + -1 * D (x + g)) ^ 2 :=
    Finset.sum_nonneg fun x _ => sq_nonneg _
  rw [h] at h0
  linarith

/-- rem:halving, first part: under thm:halving's hypotheses (`h` of order 2,
`D(x + h) ≡ D(x)` mod 2) there are integers `k' ≥ 0` and `λ'` with `4k' = k + λ` and `2λ' = λ`. -/
theorem IsSDS.exists_halving_params {k : ℕ} {lam : ℤ} {D : G → SignType} (hD : IsSDS k lam D)
    {h : G} (hh0 : h ≠ 0) (hh2 : h + h = 0) (hpar : ∀ x, (2 : ℤ) ∣ D (x + h) - D x) :
    ∃ (k' : ℕ) (lam' : ℤ), 4 * (k' : ℤ) = k + lam ∧ 2 * lam' = lam := by
  have hsh : ∀ x, x + h + h = x := fun x => by rw [add_assoc, hh2, add_zero]
  obtain ⟨lam', hlam'⟩ : (2 : ℤ) ∣ lam := by
    rw [← hD.2 h hh0]
    exact two_dvd_sum_of_add_invariant hh0 hh2 _ fun x => by rw [hsh, mul_comm]
  set r : G → ℤ := fun x => if (D x : ℤ) + D (x + h) = 0 then 0 else 1 with hr
  have hsq : ∀ x, ((D x : ℤ) + 1 * D (x + h)) ^ 2 = 4 * r x := by
    intro x
    have hp := hpar x
    simp only [hr, one_mul]
    generalize D x = a at hp ⊢
    generalize D (x + h) = b at hp ⊢
    revert hp
    cases a <;> cases b <;> decide
  obtain ⟨m, hm⟩ := two_dvd_sum_of_add_invariant hh0 hh2 r fun x => by
    simp only [hr, hsh, add_comm (D (x + h) : ℤ)]
  have hsum := hD.sum_sq_add hh0 1
  rw [Finset.sum_congr rfl fun x _ => hsq x, ← Finset.mul_sum, hm] at hsum
  have hm0 : 0 ≤ m := by
    have : 0 ≤ ∑ x, r x := Finset.sum_nonneg fun x _ => by simp only [hr]; split_ifs <;> norm_num
    omega
  exact ⟨m.toNat, lam', by rw [Int.toNat_of_nonneg hm0]; linarith, hlam'.symm⟩

theorem zmod_two_eq_zero_or_one : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide

/-- rem:halving, both parts: under `halves_of_isSDS`'s hypotheses (`G = ℤ₂ × K`, `4 ∣ n`, `2`
self-conjugate mod `exp K`) there are integers `k', k'' ≥ 0` and `λ'` with `4k' = k + λ`,
`2λ' = λ` and `4k'' = k − λ`. -/
theorem exists_halves_params {K : Type} [AddCommGroup K] [Fintype K] {i k : ℕ} {lam : ℤ}
    (hi : 0 < i) (hc : ∀ x : K, 2 ^ i • x = -x) (hn : (2 : ℤ) ^ 2 ∣ (k : ℤ) - lam)
    {D : ZMod 2 × K → SignType} (hD : IsSDS k lam D) :
    ∃ (k' k'' : ℕ) (lam' : ℤ),
      4 * (k' : ℤ) = k + lam ∧ 2 * lam' = lam ∧ 4 * (k'' : ℤ) = k - lam := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpar0 : ∀ y : K, (2 : ℤ) ∣ (D (1, y) : ℤ) - D (0, y) := by
    intro y
    have h := Ma.dvd_contract_sub (G := ZMod 2 × K) (K := K) (p := 2) (r := 1) (b := 1) (e := 2)
      (c := 1) (φ := AddMonoidHom.id (ZMod 2 × K)) (fun x => ⟨x, rfl⟩) (by simp) one_pos hi hc hn
      (by norm_num) (MaRows.cycloFacts_of_mem_maPairs (pr := (2, 1)) (by decide)) hD 0 y
    simpa [contract_id] using h
  have hh0 : ((1, 0) : ZMod 2 × K) ≠ 0 := fun e => one_ne_zero (congrArg Prod.fst e)
  have hh2 : ((1, 0) : ZMod 2 × K) + (1, 0) = 0 := by
    ext
    · rfl
    · simp
  have hpar : ∀ x, (2 : ℤ) ∣ D (x + (1, 0)) - D x := by
    rintro ⟨a, y⟩
    obtain rfl | rfl := zmod_two_eq_zero_or_one a
    · have e : ((0 : ZMod 2), y) + (1, 0) = (1, y) := by
        ext
        · rfl
        · simp
      rw [e]
      exact hpar0 y
    · have e : ((1 : ZMod 2), y) + (1, 0) = (0, y) := by
        ext
        · rfl
        · simp
      rw [e]
      exact (dvd_neg.2 (hpar0 y)).trans (by rw [neg_sub])
  obtain ⟨k', lam', hk', hl'⟩ := hD.exists_halving_params hh0 hh2 hpar
  obtain ⟨m, hm⟩ := hn
  have hle := hD.lam_le hh0
  refine ⟨k', m.toNat, lam', hk', hl', ?_⟩
  rw [Int.toNat_of_nonneg (by omega)]
  linarith

end SignedDifferenceSets

module

public import SignedDifferenceSets.MultiplierPartial

/-!
# McFarland's multiplier theorem in its general form (P2 §7, the `M′` paragraph)

Let `D` be an SDS in `G` with `n = n₁ n₂ ≠ 0`, `n₁ > 0`, `gcd(v, n) = 1`, and suppose every
`X ∈ ℤ[G]` with `X X^(−1) = n₂²` is `±n₂ [g]` (`TrivialSolutions G n₂`; McFarland's theorem
gives it when `gcd(v, M′(n₂)) = 1`, which is not formalized here). Then one translate of `D` is
fixed by every `t` prime to `v` that is a power of each prime of `n₁` on `G`
(`IsSDS.exists_translate_fixed_general`): Cor. `thm:partial` (`MF.exists_multiplier_of_partial`)
with its hypothesis (b) from `TrivialSolutions` and (a) for large `L`, and the centroid argument
of Cor. `thm:mcfarland` (`exists_translate_fixed_of_forall`).
-/

@[expose] public section

namespace SignedDifferenceSets

namespace MF

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Every `X ∈ ℤ[G]` with `X X^(−1) = m²` is `±m [g]`. -/
def TrivialSolutions (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (m : ℤ) : Prop :=
  ∀ X : G → ℤ, (∀ g, ∑ y, X y * X (y + g) = if g = 0 then m * m else 0) →
    ∃ g : G, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ y, X y = if y = g then ε * m else 0

/-- `TrivialSolutions` gives `PointMass` for every bound `L`. -/
theorem TrivialSolutions.pointMass {m : ℤ} (hm : m ≠ 0) (hX : TrivialSolutions G m) (L : ℤ) :
    PointMass G m L := by
  intro u hu hsum _
  obtain ⟨g, ε, hε, hX'⟩ := hX u fun g' => by simpa using hu g'
  have hs : ε * m = m := by
    have h := hsum
    rw [Finset.sum_congr rfl fun y _ => hX' y, Finset.sum_ite_eq'] at h
    simpa only [Finset.mem_univ, ↓reduceIte] using h
  have hε1 : ε = 1 := by
    rcases hε with h | h
    · exact h
    · subst h
      exfalso
      exact hm (by linarith)
  exact ⟨g, fun y => by rw [hX' y, hε1, one_mul]⟩

omit [DecidableEq G] in
/-- The centroid argument of Cor. `thm:mcfarland`: if `Σ a = s` is prime to `|G|` and every
translate of `a` is fixed by each `t` with `P t` up to a translation, then one translate is
fixed by all of them. -/
theorem exists_translate_fixed_of_forall {a : G → ℤ} {s : ℤ} (hs : ∑ x, a x = s)
    (hsv : IsCoprime s (Fintype.card G : ℤ)) (P : ℕ → Prop)
    (hP : ∀ c : G, ∀ t : ℕ, Nat.Coprime t (Fintype.card G) → P t →
      ∃ g : G, ∀ x, a (x + c) = a (t • x - g + c)) :
    ∃ c : G, ∀ t : ℕ, Nat.Coprime t (Fintype.card G) → P t →
      ∀ x, a (t • x + c) = a (x + c) := by
  have hsinj := zsmul_injective_of_isCoprime hsv
  obtain ⟨α, β, hαβ⟩ := hsv
  have hv (y : G) : (Fintype.card G : ℤ) • y = 0 := by rw [natCast_zsmul, card_nsmul_eq_zero]
  refine ⟨α • ∑ x, a x • x, fun t htv ht x => ?_⟩
  set c := α • ∑ x, a x • x with hc
  obtain ⟨g, hg⟩ := hP c t htv ht
  have hsum : ∑ x, a (x + c) = s := by
    rw [← hs]; exact Fintype.sum_equiv (Equiv.addRight c) _ _ (fun _ => rfl)
  have hcen : ∑ x, a (x + c) • x = 0 := by
    calc ∑ x, a (x + c) • x = ∑ y, a y • (y - c) :=
          Fintype.sum_equiv (Equiv.addRight c) _ _ (fun x => by simp)
      _ = ∑ y, a y • y - s • c := by
          simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hs]
      _ = 0 := by
          rw [sub_eq_zero, hc, smul_smul]
          calc ∑ y, a y • y = (α * s + β * Fintype.card G) • ∑ y, a y • y := by
                rw [hαβ, one_smul]
            _ = (s * α) • ∑ y, a y • y := by
                rw [add_smul, mul_smul β, hv, smul_zero, add_zero, mul_comm]
  have hbij : Function.Bijective fun x : G => t • x :=
    Finite.injective_iff_bijective.1 (by
      simpa only [natCast_zsmul] using
        zsmul_injective_of_isCoprime (G := G) (z := t) (Nat.isCoprime_iff_coprime.2 htv))
  have hsg : s • g = s • (0 : G) := by
    rw [smul_zero]
    calc s • g = ∑ y, a (y - g + c) • y - ∑ y, a (y + c) • y := by
          rw [hcen, sub_zero]
          calc s • g = ∑ z, a (z + c) • (z + g) := by
                simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hsum, hcen,
                  zero_add]
            _ = ∑ y, a (y - g + c) • y :=
                Fintype.sum_equiv (Equiv.addRight g) _ _ (fun z => by simp)
      _ = ∑ x, a (t • x - g + c) • (t • x) - ∑ y, a (y + c) • y := by
          rw [hbij.sum_comp (fun y => a (y - g + c) • y)]
      _ = t • ∑ x, a (x + c) • x - ∑ y, a (y + c) • y := by
          rw [Finset.smul_sum]
          congr 1
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← hg x, smul_comm]
      _ = 0 := by rw [hcen, smul_zero, sub_zero]
  have hg0 : g = 0 := hsinj hsg
  rw [hg x, hg0, sub_zero]

variable {k : ℕ} {lam : ℤ} {D : G → SignType}

/-- McFarland's multiplier theorem in its general form for an SDS: with `n = k − λ = n₁ n₂ ≠ 0`,
`n₁ > 0`, `gcd(v, n) = 1` and only trivial solutions of `X X^(−1) = n₂²` in `ℤ[G]`, some
translate `x ↦ D (x + a)` is fixed by every `t` prime to `v` with `t x = p^f x` on `G` for each
prime `p ∣ n₁`. -/
theorem IsSDS.exists_translate_fixed_general (hD : IsSDS k lam D) (hn0 : (k : ℤ) - lam ≠ 0)
    (hcop : IsCoprime (Fintype.card G : ℤ) ((k : ℤ) - lam)) {n₁ n₂ : ℤ}
    (hnm : (k : ℤ) - lam = n₁ * n₂) (hn₁ : 0 < n₁) (hX : TrivialSolutions G n₂) :
    ∃ a : G, ∀ t : ℕ, Nat.Coprime t (Fintype.card G) →
      (∀ p : ℕ, p.Prime → (p : ℤ) ∣ n₁ → ∃ f : ℕ, ∀ x : G, t • x = p ^ f • x) →
        ∀ x, D (t • x + a) = D (x + a) := by
  have ha := hD.autocorr
  obtain ⟨s, hs⟩ : ∃ s, ∑ x, (D x : ℤ) = s := ⟨_, rfl⟩
  have hs2 := sum_sq_of_autocorr ha
  rw [hs] at hs2
  have hsv : IsCoprime s (Fintype.card G : ℤ) := by
    rw [← IsCoprime.pow_left_iff (m := 2) two_pos, hs2]
    exact hcop.symm.add_mul_right_left lam
  have hn₂ : n₂ ≠ 0 := fun h => hn0 (by rw [hnm, h, mul_zero])
  set L : ℤ := |(1 : ℤ) * 1 * Fintype.card G - 2 * 1 * s + lam| with hLdef
  have hL : ((1 : ℕ) : ℤ) * (1 : ℕ) * Fintype.card G - 2 * (1 : ℕ) * s + lam < n₁ * (L + 1) := by
    have h1 := le_abs_self ((1 : ℤ) * 1 * Fintype.card G - 2 * 1 * s + lam)
    have h2 := abs_nonneg ((1 : ℤ) * 1 * Fintype.card G - 2 * 1 * s + lam)
    rw [← hLdef] at h1 h2
    push_cast
    nlinarith
  obtain ⟨c, hc⟩ := exists_translate_fixed_of_forall hs hsv
    (fun t => ∀ p : ℕ, p.Prime → (p : ℤ) ∣ n₁ → ∃ f : ℕ, ∀ x : G, t • x = p ^ f • x)
    (fun c t htv ht => exists_multiplier_of_partial (a := fun x => (D (x + c) : ℤ))
      (autocorr_translate ha c) hn0 hcop hnm hn₁ (c := 1)
      (fun x => by rcases D (x + c) with _ | _ | _ <;> simp)
      (by rw [← hs]; exact Fintype.sum_equiv (Equiv.addRight c) _ _ (fun _ => rfl)) hL
      (hX.pointMass hn₂ L) htv ht)
  exact ⟨c, fun t htv ht x => sign_eq_of_cast_eq (hc t htv ht x)⟩

end MF

end SignedDifferenceSets

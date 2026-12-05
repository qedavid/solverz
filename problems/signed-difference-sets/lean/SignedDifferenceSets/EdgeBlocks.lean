module

public import SignedDifferenceSets.EdgeSplit
public import SignedDifferenceSets.FibreBlock
public import SignedDifferenceSets.Doubling

/-!
# G6 angle A, E4c: zero cells of the halved set at `n = 4^a` (R76)

At Ma's edge with `k − λ = 4^b` exactly and `m = 2^(b−1)` maps `φ_W` (A1 as in `EdgeSplit`), the
block lemma (`FibreBlock.block`, `p = 2`) on each quotient gives
`Y_W(z) − Y_W(z + u) = 2^b g_W(z)` with `g_W = ±1` exactly on one pair `{h_W, h_W + u}`. Summed
with A1, `D(x) − D(x + h) = 2 T(x)`, `T = Σ_W g_W ∘ φ_W`. Now `Σ T² = (k − λ)/2 = 2m²` equals
`Σ_x Σ_W |g_W(φ_W x)| = 2m²`, and `T² ≤ |T| ≤ Σ_W |g_W|` pointwise, so the `m` sets
`φ_W⁻¹{h_W, h_W + u}` are disjoint and `D(x) + D(x + h) = 0` on them. When every
`W ∪ (W + h)` is the kernel `S` of one map `χ : G → H` (`U = Z_(2^j) × Z_2^r`), these sets are
`m` distinct cosets of `S` where the coset sums vanish, and Cauchy–Schwarz on the coset sums gives
`k + λ(v − 1) ≤ (|H| − m)(k + λ(2m − 1))` (`not_hasSDS_of_blocks`). `BlockCert` checks a row.
-/

@[expose] public section

namespace SignedDifferenceSets

open Ma FibreBlock

namespace EdgeBlocks

variable {G K : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup K]
  [DecidableEq K]

/-- A1 summed against `D`: `Σ_W (Y_W(φ_W x) − Y_W(φ_W x + φ_W h)) = m (D(x) − D(x + h))`. -/
theorem sum_contract_sub {r n m : ℕ} (φ : Fin n → G →+ ZMod (r * 2) × K) (h : G)
    (hid : ∀ t, ∑ w, ((if φ w t = 0 then 1 else 0) - (if φ w (t - h) = 0 then 1 else 0) : ℤ) =
      m * ((if t = 0 then 1 else 0) - (if t = h then 1 else 0)))
    (D : G → SignType) (x : G) :
    ∑ w, (contract (φ w) D (φ w x) - contract (φ w) D (φ w x + φ w h)) =
      (m : ℤ) * ((D x : ℤ) - D (x + h)) := by
  have hY : ∀ w z, contract (φ w) D z = ∑ y, if φ w y = z then (D y : ℤ) else 0 := by
    intro w z
    rw [contract, Finset.sum_filter]
  have e2 : ∀ w, contract (φ w) D (φ w x) - contract (φ w) D (φ w x + φ w h) =
      ∑ y, (D y : ℤ) * ((if φ w (y - x) = 0 then 1 else 0) -
        (if φ w (y - x - h) = 0 then 1 else 0)) := by
    intro w
    rw [hY, hY, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    have i1 : (φ w y = φ w x + φ w h) ↔ φ w (y - x - h) = 0 := by
      rw [map_sub, map_sub, sub_sub, sub_eq_zero]
    have i2 : (φ w y = φ w x) ↔ φ w (y - x) = 0 := by
      rw [map_sub, sub_eq_zero]
    by_cases a1 : φ w (y - x - h) = 0 <;> by_cases a2 : φ w (y - x) = 0
    · rw [ite_eq_left (i1.2 a1), ite_eq_left (i2.2 a2), ite_eq_left a1, ite_eq_left a2]
      ring
    · rw [ite_eq_left (i1.2 a1), ite_eq_right (mt i2.1 a2), ite_eq_left a1, ite_eq_right a2]
      ring
    · rw [ite_eq_right (mt i1.1 a1), ite_eq_left (i2.2 a2), ite_eq_right a1, ite_eq_left a2]
      ring
    · rw [ite_eq_right (mt i1.1 a1), ite_eq_right (mt i2.1 a2), ite_eq_right a1,
        ite_eq_right a2]
      ring
  rw [Finset.sum_congr rfl fun w _ => e2 w, Finset.sum_comm]
  have e3 : ∀ y, ∑ w, (D y : ℤ) * ((if φ w (y - x) = 0 then 1 else 0) -
      (if φ w (y - x - h) = 0 then 1 else 0)) =
      m * ((if y = x then (D y : ℤ) else 0) - (if y = x + h then (D y : ℤ) else 0)) := by
    intro y
    rw [← Finset.mul_sum, hid (y - x)]
    by_cases b1 : y = x <;> by_cases b2 : y = x + h
    · rw [ite_eq_left (sub_eq_zero.2 b1), ite_eq_left (sub_eq_iff_eq_add'.2 b2),
        ite_eq_left b1, ite_eq_left b2]
      ring
    · rw [ite_eq_left (sub_eq_zero.2 b1), ite_eq_right (mt sub_eq_iff_eq_add'.1 b2),
        ite_eq_left b1, ite_eq_right b2]
      ring
    · rw [ite_eq_right (mt sub_eq_zero.1 b1), ite_eq_left (sub_eq_iff_eq_add'.2 b2),
        ite_eq_right b1, ite_eq_left b2]
      ring
    · rw [ite_eq_right (mt sub_eq_zero.1 b1), ite_eq_right (mt sub_eq_iff_eq_add'.1 b2),
        ite_eq_right b1, ite_eq_right b2]
      ring
  rw [Finset.sum_congr rfl fun y _ => e3 y, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _),
    ite_eq_left (Finset.mem_univ _)]

omit [DecidableEq G] [DecidableEq K] in
/-- A sum through a surjection with fibres of size `c`. -/
theorem sum_comp {H : Type} [AddCommGroup H] [Fintype H] {φ : G →+ H}
    (hφ : Function.Surjective φ) {c : ℕ} (hcard : Fintype.card G = c * Fintype.card H)
    (F : H → ℤ) : ∑ x, F (φ x) = c * ∑ z, F z := by
  classical
  rw [← sum_fibre φ (fun x => F (φ x)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2], Finset.sum_const,
    card_fibre_eq hφ hcard, nsmul_eq_mul]

/-- E4c: no SDS when the coset sums along `χ` cannot vanish on `m` cells. -/
theorem not_hasSDS_of_blocks [Fintype K] {r i b n k : ℕ} {lam : ℤ} [NeZero (r * 2)]
    (φ : Fin n → G →+ ZMod (r * 2) × K) (hφ : ∀ w, Function.Surjective (φ w))
    (hcard : Fintype.card G = n * Fintype.card (ZMod (r * 2) × K)) (hr : 0 < r) (hi : 0 < i)
    (hc : ∀ x : K, 2 ^ i • x = -x) (hn : (k : ℤ) - lam = 2 ^ (2 * b))
    (hcert : CycloFacts 2 r) (h : G) (hh0 : h ≠ 0) (hh : ∀ w, φ w h = pgen r 2)
    (hm : 2 ^ b = 2 * n)
    (hid : ∀ t, ∑ w, ((if φ w t = 0 then 1 else 0) - (if φ w (t - h) = 0 then 1 else 0) : ℤ) =
      n * ((if t = 0 then 1 else 0) - (if t = h then 1 else 0)))
    {H : Type} [AddCommGroup H] [Fintype H] (χ : G →+ H)
    (hχ : Function.Surjective χ) (hcardH : Fintype.card G = (2 * n) * Fintype.card H)
    (hker : ∀ w y, χ y = 0 ↔ (φ w y = 0 ∨ φ w y = pgen r 2))
    (hkill : ((Fintype.card H : ℤ) - n) * (k + lam * (2 * n - 1)) <
      k + lam * (Fintype.card G - 1)) :
    ¬ HasSDS G k lam := by
  classical
  rintro ⟨D, hD⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0, mul_zero] at hm
      exact absurd hm (pow_pos two_pos b).ne'
    · exact h0
  have htf : ∀ x : K, 2 • x = 0 → x = 0 := fun x hx => by
    have h1 := hc x
    obtain ⟨j, hj⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [hj, pow_succ, mul_smul, hx, smul_zero] at h1
    exact neg_eq_zero.1 h1.symm
  -- the block lemma on each quotient
  have hYw : ∀ w g, ∑ z, contract (φ w) D z * contract (φ w) D (z + g) =
      (if g = 0 then ((2 : ℕ) : ℤ) ^ (2 * b) else 0) + lam * n := by
    intro w g
    by_cases hg : g = 0
    · subst hg
      rw [ite_eq_left rfl]
      simp only [add_zero]
      rw [hD.contract_sq, card_fibre_eq (hφ w) hcard, Nat.cast_sub (by omega), Nat.cast_one]
      push_cast
      linear_combination hn
    · rw [hD.contract_autocorr _ g hg, card_fibre_eq (hφ w) hcard, ite_eq_right hg, zero_add]
  have hblock := fun w => block (p := 2) (a := b) hr hi hc hcert (hYw w)
  choose h₀ η hη hprim using hblock
  set g : Fin n → ZMod (r * 2) × K → ℤ := fun w z =>
    if 2 • (z - h₀ w) = 0 then η w * (1 - 2 * if z = h₀ w then 1 else 0) else 0 with hgdef
  have hprim' : ∀ w z, contract (φ w) D z - contract (φ w) D (z + pgen r 2) = 2 * n * g w z := by
    intro w z
    have e := hprim w z
    unfold prim cosetSum at e
    rw [Finset.sum_range_succ, Finset.sum_range_one, zero_nsmul, add_zero, one_nsmul] at e
    push_cast at e
    have h2b : (2 : ℤ) ^ b = 2 * n := by exact_mod_cast hm
    rw [← h2b]
    simp only [hgdef]
    linear_combination e
  -- `D(x) − D(x + h) = 2 T(x)`
  set T : G → ℤ := fun x => ∑ w, g w (φ w x) with hTdef
  have hT : ∀ x, (D x : ℤ) - D (x + h) = 2 * T x := by
    intro x
    have e := sum_contract_sub φ h hid D x
    simp only [hh, hprim'] at e
    rw [← Finset.mul_sum] at e
    have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn0.ne'
    apply mul_left_cancel₀ hn'
    rw [← e]
    ring
  have hDb : ∀ y, -1 ≤ (D y : ℤ) ∧ (D y : ℤ) ≤ 1 := fun y => by cases D y <;> simp
  have hTb : ∀ x, T x = -1 ∨ T x = 0 ∨ T x = 1 := by
    intro x
    have e := hT x
    have := hDb x
    have := hDb (x + h)
    omega
  have habs_g : ∀ w z, |g w z| = if 2 • (z - h₀ w) = 0 then 1 else 0 := by
    intro w z
    simp only [hgdef]
    by_cases hz : 2 • (z - h₀ w) = 0
    · rw [ite_eq_left hz, ite_eq_left hz]
      rcases hη w with he | he <;> by_cases hz0 : z = h₀ w <;> simp [he, hz0]
    · rw [ite_eq_right hz, ite_eq_right hz, abs_zero]
  -- the two sums
  have hsumT : ∑ x, T x ^ 2 = 2 * n ^ 2 := by
    have hk : ∑ x, (D x : ℤ) * D x = k := by rw [← card_ne_zero_eq_sum_sq, hD.1]
    have hk' : ∑ x, (D (x + h) : ℤ) * D (x + h) = k :=
      (Fintype.sum_equiv (Equiv.addRight h) _ (fun x => (D x : ℤ) * D x) fun _ => rfl).trans hk
    have hl := hD.2 h hh0
    have e : ∑ x, ((D x : ℤ) - D (x + h)) ^ 2 = 4 * ∑ x, T x ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [hT x]; ring
    have e2 : ∑ x, ((D x : ℤ) - D (x + h)) ^ 2 = 2 * k - 2 * lam := by
      have : ∀ x, ((D x : ℤ) - D (x + h)) ^ 2 =
          (D x : ℤ) * D x + (D (x + h) : ℤ) * D (x + h) - 2 * ((D x : ℤ) * D (x + h)) :=
        fun x => by ring
      rw [Finset.sum_congr rfl fun x _ => this x, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, hk, hk', hl]
      ring
    have h4 : (k : ℤ) - lam = 4 * n ^ 2 := by
      rw [hn, pow_mul', show (2 : ℤ) ^ b = 2 * n by exact_mod_cast hm]
      ring
    linarith
  have hsumG : ∑ x, ∑ w, |g w (φ w x)| = 2 * n ^ 2 := by
    rw [Finset.sum_comm]
    have hw : ∀ w, ∑ x, |g w (φ w x)| = 2 * n := by
      intro w
      rw [sum_comp (hφ w) hcard (fun z => |g w z|)]
      have h2 : ∑ z, |g w z| = 2 := by
        simp only [habs_g]
        rw [Finset.sum_congr rfl fun z _ =>
          (sum_ite_coset hr two_pos htf (h₀ w) z (1 : ℤ)).symm, Finset.sum_comm]
        simp
      rw [h2]
      ring
    rw [Finset.sum_congr rfl fun w _ => hw w, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have hpt : ∀ x, T x ^ 2 = ∑ w, |g w (φ w x)| := by
    have hle : ∀ x, T x ^ 2 ≤ ∑ w, |g w (φ w x)| := by
      intro x
      have h1 : |T x| ≤ ∑ w, |g w (φ w x)| := Finset.abs_sum_le_sum_abs _ _
      rcases hTb x with h' | h' | h' <;> rw [h'] at h1 ⊢ <;> norm_num at h1 ⊢ <;> linarith
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      (f := fun x => ∑ w, |g w (φ w x)| - T x ^ 2) fun x _ => sub_nonneg.2 (hle x)).1
      (by rw [Finset.sum_sub_distrib, hsumT, hsumG, sub_self])
    intro x
    have := hz x (Finset.mem_univ _)
    linarith
  have hgne : ∀ w z, g w z ≠ 0 ↔ 2 • (z - h₀ w) = 0 := by
    intro w z
    rw [← abs_ne_zero, habs_g]
    split_ifs with hz <;> simp [hz]
  -- (a) on a block, `D(x) + D(x + h) = 0`; (b) at most one block through each point
  have hA : ∀ w x, g w (φ w x) ≠ 0 → (D x : ℤ) + D (x + h) = 0 := by
    intro w x hx
    have h1 : 1 ≤ ∑ w', |g w' (φ w' x)| := by
      have := Finset.single_le_sum (f := fun w' => |g w' (φ w' x)|)
        (fun w' _ => abs_nonneg _) (Finset.mem_univ w)
      have h2 : 1 ≤ |g w (φ w x)| := Int.one_le_abs hx
      linarith
    rw [← hpt x] at h1
    have e := hT x
    have := hDb x
    have := hDb (x + h)
    rcases hTb x with h' | h' | h' <;> rw [h'] at h1 e <;> norm_num at h1 <;> omega
  have hB : ∀ w w' x, g w (φ w x) ≠ 0 → g w' (φ w' x) ≠ 0 → w = w' := by
    intro w w' x hx hx'
    by_contra hww
    have h2 := Finset.add_le_sum (f := fun w'' => |g w'' (φ w'' x)|)
      (fun w'' _ => abs_nonneg _) (Finset.mem_univ w) (Finset.mem_univ w') hww
    rw [← hpt x] at h2
    have := Int.one_le_abs hx
    have := Int.one_le_abs hx'
    rcases hTb x with h' | h' | h' <;> rw [h'] at h2 <;> norm_num at h2 <;> linarith
  -- the `m` cells
  have hpg : (2 : ℕ) • (pgen r 2 : ZMod (r * 2) × K) = 0 := psmul_pgen r 2
  have hχh : χ h = 0 := (hker ⟨0, hn0⟩ h).2 (Or.inr (hh _))
  choose xw hxw using fun w => hφ w (h₀ w)
  have hcell : ∀ w s, χ s = 0 → g w (φ w (xw w + s)) ≠ 0 := by
    intro w s hs
    rw [hgne, map_add, hxw, add_sub_cancel_left]
    rcases (hker w s).1 hs with h' | h' <;> rw [h']
    · exact smul_zero _
    · exact hpg
  set Y := contract χ D with hYdef
  have hY0 : ∀ w, Y (χ (xw w)) = 0 := by
    intro w
    have hshift : Y (χ (xw w)) =
        ∑ y ∈ Finset.univ.filter (fun y => χ y = χ (xw w)), (D (y + h) : ℤ) := by
      refine Finset.sum_nbij' (fun y => y - h) (fun y => y + h) ?_ ?_ ?_ ?_ ?_
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        rw [map_sub, hχh, sub_zero, hy]
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        rw [map_add, hχh, add_zero, hy]
      · intro y _
        exact sub_add_cancel y h
      · intro y _
        exact add_sub_cancel_right y h
      · intro y _
        rw [sub_add_cancel]
    have h2 : 2 * Y (χ (xw w)) = 0 := by
      have e : 2 * Y (χ (xw w)) = ∑ y ∈ Finset.univ.filter (fun y => χ y = χ (xw w)),
          ((D y : ℤ) + D (y + h)) := by
        rw [Finset.sum_add_distrib, ← hshift, hYdef, contract]
        ring
      rw [e]
      refine Finset.sum_eq_zero fun y hy => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      have hs : χ (y - xw w) = 0 := by rw [map_sub, hy, sub_self]
      have := hA w y (by simpa using hcell w (y - xw w) hs)
      exact this
    linarith
  have hinj : Function.Injective fun w => χ (xw w) := by
    intro w w' he
    simp only at he
    have hs : χ (xw w' - xw w) = 0 := by rw [map_sub, he, sub_self]
    have h1 := hcell w (xw w' - xw w) hs
    rw [add_sub_cancel] at h1
    have h2 : g w' (φ w' (xw w')) ≠ 0 := by
      rw [hgne, hxw, sub_self]
      exact smul_zero _
    exact hB w w' _ h1 h2
  -- Cauchy–Schwarz off the `m` cells
  set Z0 := Finset.univ.image fun w => χ (xw w) with hZ0
  have hZ0card : Z0.card = n := by
    rw [hZ0, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hsum : ∑ y, Y y = ∑ y ∈ Finset.univ \ Z0, Y y := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_).symm
    have : y ∈ Z0 := by simpa using hy
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 this
    exact hY0 w
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ \ Z0) (f := Y)
  rw [← hsum] at hcs
  have hsq := hD.sum_contract_sq χ hχ hcardH
  rw [← hYdef] at hsq
  have hYY : ∑ y, Y y ^ 2 = k + lam * ((2 * n : ℕ) - 1 : ℤ) := by
    have := hD.contract_sq χ
    rw [← hYdef, card_fibre_eq hχ hcardH, Nat.cast_sub (by omega), Nat.cast_one] at this
    rw [← this]
    exact Finset.sum_congr rfl fun y _ => sq _
  have hsub : ∑ y ∈ Finset.univ \ Z0, Y y ^ 2 ≤ ∑ y, Y y ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ => sq_nonneg _
  have hcardsd : ((Finset.univ \ Z0).card : ℤ) = Fintype.card H - n := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hZ0card,
      Nat.cast_sub (by rw [← hZ0card]; exact Finset.card_le_univ _)]
  rw [hcardsd] at hcs
  have hHn : (0 : ℤ) ≤ Fintype.card H - n := by
    rw [← hcardsd]
    positivity
  have hfin := hcs.trans (mul_le_mul_of_nonneg_left hsub hHn)
  rw [hsq, hYY] at hfin
  rw [hcardH] at hkill
  push_cast at hfin hkill
  linarith

end EdgeBlocks

/-- An E4c certificate: the edge certificate and the map `χ` onto `Grp msH` (forms `C`,
preimages `R`) whose kernel is the list `S` of `2m` elements, `S = W ∪ (W + h)` for every map. -/
structure BlockCert where
  e : EdgeCert
  msH : List ℕ
  C : List (List ℕ)
  R : List (List ℕ)
  S : List (List ℕ)
  deriving DecidableEq

/-- The E4c certificate fits the row and the Cauchy–Schwarz bound fails. -/
def BlockCert.Ok (w : Row) (c : BlockCert) : Prop :=
  c.e.Ok w ∧ (w.k : ℤ) - w.lam = 2 ^ (2 * c.e.b) ∧ MapOk w.ms c.msH c.C ∧
    SurjCert w.ms c.msH c.C c.R ∧ w.ms.prod = 2 * c.e.maps.length * c.msH.prod ∧
    (∀ m ∈ c.msH, 0 < m) ∧ (∀ x ∈ c.S, ModEqs c.msH (evalMap w.ms x c.msH c.C) []) ∧
    c.S.length = 2 * c.e.maps.length ∧ (c.S.map (Grp.ofList w.ms)).Nodup ∧
    (∀ M ∈ c.e.maps, List.Perm (c.S.map (Grp.ofList w.ms))
      (M.L.map (Grp.ofList w.ms) ++ M.L.map fun x => Grp.ofList w.ms x + Grp.ofList w.ms c.e.h)) ∧
    ((c.msH.prod : ℤ) - c.e.maps.length) * (w.k + w.lam * (2 * c.e.maps.length - 1)) <
      w.k + w.lam * ((w.ms.prod : ℤ) - 1)

instance (w : Row) (c : BlockCert) : Decidable (c.Ok w) := by
  unfold BlockCert.Ok; infer_instance

/-- E4c on a table row. -/
theorem BlockCert.not_hasSDS {w : Row} {c : BlockCert} (hok : c.Ok w)
    (inst : Fintype (Grp w.ms)) : ¬ @HasSDS (Grp w.ms) _ inst w.k w.lam := by
  obtain ⟨hokE, hn4, hmapC, hsurjC, hprodC, hposH, hS0, hSlen, hSnd, hSW, hkill⟩ := hok
  obtain ⟨hr, hi, hne, hks, hpair, -, hm, hprod, hmaps, hA1, -, -, -, -, hh0, -, -⟩ := hokE
  obtain ⟨k₀, ks, hks0⟩ := List.exists_cons_of_ne_nil hne
  have : NeZero (c.e.r * 2) := ⟨(Nat.mul_pos hr two_pos).ne'⟩
  rw [hks0] at hks hprod hmaps
  let _ : Fintype (Grp (k₀ :: ks)) :=
    Grp.fintype _ fun d hd => Nat.pos_of_dvd_of_pos (hks d hd) (by positivity)
  let _ : Fintype (Grp c.msH) := Grp.fintype _ hposH
  set ds := c.e.r * 2 :: k₀ :: ks with hds
  have hmok : ∀ w' : Fin c.e.maps.length, c.e.maps[w'].Ok w.ms ds c.e.r c.e.maps.length c.e.h :=
    fun w' => hmaps _ (List.getElem_mem _)
  let φ : Fin c.e.maps.length → Grp w.ms →+ ZMod (c.e.r * 2) × Grp (k₀ :: ks) :=
    fun w' => linMap w.ms ds c.e.maps[w'].A (hmok w').1
  have hφ : ∀ w', Function.Surjective (φ w') := fun w' =>
    linMap_surjective (hmok w').1 (hmok w').2.1
  have hcard : Fintype.card (Grp w.ms) =
      c.e.maps.length * Fintype.card (ZMod (c.e.r * 2) × Grp (k₀ :: ks)) := by
    rw [Fintype.card_prod, ZMod.card, Grp.card_eq, Grp.card_eq, hprod, mul_assoc]
  have hconj (x : Grp (k₀ :: ks)) : 2 ^ c.e.i • x = -x := by
    have := Grp.nsmul_eq_zero (N := 2 ^ c.e.i + 1) (k₀ :: ks) hks x
    rw [add_smul, one_smul] at this
    exact eq_neg_of_add_eq_zero_left this
  set h := Grp.ofList w.ms c.e.h with hhdef
  have hh : ∀ w', φ w' h = pgen c.e.r 2 := by
    intro w'
    change linMap w.ms ds _ _ (Grp.ofList w.ms c.e.h) = _
    rw [linMap_ofList, Grp.ofList_eq_of_modEqs _ _ _ (hmok w').2.2.1]
    exact Prod.ext rfl (Grp.ofList_nil _)
  have hcnt : ∀ (w' : Fin c.e.maps.length) (t : Grp w.ms),
      (c.e.maps[w'].L.map (Grp.ofList w.ms)).count t = if φ w' t = 0 then 1 else 0 := by
    intro w' t
    refine count_kernel (hφ w') hcard (fun x hx => ?_) ?_ (hmok w').2.2.2.2.2 t
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      change linMap w.ms ds _ _ (Grp.ofList w.ms y) = 0
      rw [linMap_ofList, Grp.ofList_eq_of_modEqs _ _ _ ((hmok w').2.2.2.1 y hy)]
      exact Grp.ofList_nil ds
    · rw [List.length_map, (hmok w').2.2.2.2.1]
  have e1 : ∀ (M : EdgeMap) (t : Grp w.ms), (M.L.map fun x => Grp.ofList w.ms x + h).count t =
      (M.L.map (Grp.ofList w.ms)).count (t - h) := by
    intro M t
    have hm' : (M.L.map fun x => Grp.ofList w.ms x + h) =
        (M.L.map (Grp.ofList w.ms)).map (· + h) := by
      rw [List.map_map]
      rfl
    rw [hm']
    conv_lhs => rw [show t = (t - h) + h from (sub_add_cancel t h).symm]
    exact List.count_map_of_injective _ (· + h) (add_left_injective h) (t - h)
  have hid : ∀ t, ∑ w', ((if φ w' t = 0 then 1 else 0) -
      (if φ w' (t - h) = 0 then 1 else 0) : ℤ) =
      c.e.maps.length * ((if t = 0 then 1 else 0) - (if t = h then 1 else 0)) := by
    intro t
    have hp := hA1.count_eq t
    rw [List.count_append, List.count_append, List.count_flatMap, List.count_flatMap,
      List.count_replicate, List.count_replicate] at hp
    have hF : ∀ w' : Fin c.e.maps.length, ((if φ w' t = 0 then 1 else 0) -
        (if φ w' (t - h) = 0 then 1 else 0) : ℤ) =
        ((c.e.maps[w'].L.map (Grp.ofList w.ms)).count t : ℤ) -
          ((c.e.maps[w'].L.map fun x => Grp.ofList w.ms x + h).count t : ℤ) := by
      intro w'
      rw [e1, hcnt, hcnt]
      push_cast
      rfl
    rw [Finset.sum_congr rfl fun w' _ => hF w', Finset.sum_sub_distrib]
    simp only [Fin.getElem_fin]
    rw [Fin.sum_univ_fun_getElem c.e.maps fun M => ((M.L.map (Grp.ofList w.ms)).count t : ℤ),
      Fin.sum_univ_fun_getElem c.e.maps
        fun M => ((M.L.map fun x => Grp.ofList w.ms x + h).count t : ℤ)]
    have c1 : ∀ f : EdgeMap → List (Grp w.ms),
        (c.e.maps.map fun M => ((f M).count t : ℤ)).sum =
          (((c.e.maps.map (List.count t ∘ f)).sum : ℕ) : ℤ) := by
      intro f
      rw [Nat.cast_list_sum, List.map_map]
      rfl
    rw [c1 (fun M => M.L.map (Grp.ofList w.ms)),
      c1 (fun M => M.L.map fun x => Grp.ofList w.ms x + h)]
    simp only [beq_iff_eq] at hp
    have hp' := congrArg (Nat.cast : ℕ → ℤ) hp
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_ite, Nat.cast_ite, Nat.cast_zero] at hp'
    by_cases ht0 : t = 0 <;> by_cases hth : t = h
    · exact absurd (hth.symm.trans ht0) hh0
    · rw [ite_eq_right (fun e => hth e.symm), ite_eq_left ht0.symm] at hp'
      rw [ite_eq_left ht0, ite_eq_right hth]
      linarith
    · rw [ite_eq_left hth.symm, ite_eq_right (fun e => ht0 e.symm)] at hp'
      rw [ite_eq_right ht0, ite_eq_left hth]
      linarith
    · rw [ite_eq_right (fun e => hth e.symm), ite_eq_right (fun e => ht0 e.symm)] at hp'
      rw [ite_eq_right ht0, ite_eq_right hth]
      linarith
  -- the map `χ` and its kernel `S = W ∪ (W + h)`
  let χ : Grp w.ms →+ Grp c.msH := linMap w.ms c.msH c.C hmapC
  have hχ : Function.Surjective χ := linMap_surjective hmapC hsurjC
  have hcardH : Fintype.card (Grp w.ms) = (2 * c.e.maps.length) * Fintype.card (Grp c.msH) := by
    rw [Grp.card_eq, Grp.card_eq, hprodC]
  have hScnt : ∀ t, (c.S.map (Grp.ofList w.ms)).count t = if χ t = 0 then 1 else 0 := by
    intro t
    refine count_kernel hχ hcardH (fun x hx => ?_) (by rw [List.length_map, hSlen]) hSnd t
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    change linMap w.ms c.msH c.C hmapC (Grp.ofList w.ms y) = 0
    rw [linMap_ofList, Grp.ofList_eq_of_modEqs _ _ _ (hS0 y hy)]
    exact Grp.ofList_nil _
  have hker : ∀ w' y, χ y = 0 ↔ (φ w' y = 0 ∨ φ w' y = pgen c.e.r 2) := by
    intro w' y
    have hp := (hSW c.e.maps[w'] (List.getElem_mem _)).count_eq y
    rw [List.count_append, hScnt, e1, hcnt, hcnt] at hp
    have i2 : φ w' (y - h) = 0 ↔ φ w' y = pgen c.e.r 2 := by
      rw [map_sub, hh, sub_eq_zero]
    rw [← i2]
    by_cases a1 : χ y = 0 <;> by_cases a2 : φ w' y = 0 <;> by_cases a3 : φ w' (y - h) = 0 <;>
      simp [a1, a2, a3] at hp ⊢ <;> omega
  refine EdgeBlocks.not_hasSDS_of_blocks φ hφ hcard hr hi hconj hn4
    (MaRows.cycloFacts_of_mem_maPairs hpair) h hh0 hh hm hid χ hχ hcardH hker ?_
  rw [Grp.card_eq, Grp.card_eq]
  exact_mod_cast hkill

end SignedDifferenceSets

module

public import SignedDifferenceSets.Complement
public import SignedDifferenceSets.Parity

/-!
# H2: no (256, 246, 182) SDS on a group holding `(ZMod 2)⁴`

Let `e : V = (ZMod 2)⁴ →+ G` be injective with image `E`, `|G| = 256`, and `D` an SDS
(256, 246, 182) with sum `216` (C1, C2): `μ = 6`, `10` zeros, `15` minus points (`Complement`).
At `g ∈ E ∖ 0`, `cZ + 4 cZN + 4 cN = 6` with `cN` even, so `cN = 0`: each coset of `E` holds at
most one minus point, `15` cosets one and a coset `R` none (`Ctx.coset`), and `cZ + 4 cZN = 6`.
Summed over `E`, with `nZ x` the zeros of `x`'s coset and `w` the zeros outside `R`:
`∑_{zeros outside R} nZ = 16 w − w²`; the largest such coset count `M` leaves `w = 0` or
`w = M = 8` (`Ctx.cases`).
`w = 0` (pattern A): the `210` differences of minus points avoid `E` and repeat at most once, so
some `g ∉ E` misses them all; there `6 = 2 cZN + 2 cNZ ≤ 4` (`Ctx.not_A`).
`w = 8` (pattern B): pulled back to `V` around the coset's minus point (`S`) and `R`'s two zeros
(`0` and `v₀`), `∑ S S' + 2 [u = v₀] + 4 S u = 6` at every `u ≠ 0`; a character `χ` with
`χ v₀ = −1` gives `F² + 2F = 7` for `F = 1 + ∑ χ S` (`patternB_false`).
-/

@[expose] public section

namespace SignedDifferenceSets

open Finset

namespace TwoTorsion

/-- The model `(ZMod 2)⁴` of the subgroup. -/
abbrev V := Fin 4 → ZMod 2

theorem card_V : Fintype.card V = 16 := by simp

theorem V_add_self (v : V) : v + v = 0 := by
  funext i
  have : ∀ a : ZMod 2, a + a = 0 := by decide
  exact this (v i)

/-- The character `v ↦ (−1) ^ (v i)`. -/
def chi (i : Fin 4) (v : V) : ℤ := if v i = 0 then 1 else -1

theorem chi_add (i : Fin 4) (a b : V) : chi i (a + b) = chi i a * chi i b := by
  unfold chi
  have : ∀ x y : ZMod 2, (if x + y = 0 then (1 : ℤ) else -1) =
      (if x = 0 then 1 else -1) * (if y = 0 then 1 else -1) := by decide
  exact this (a i) (b i)

theorem chi_mul_self (i : Fin 4) (a : V) : chi i a * chi i a = 1 := by
  unfold chi; split_ifs <;> norm_num

theorem chi_zero (i : Fin 4) : chi i 0 = 1 := by simp [chi]

theorem sum_chi (i : Fin 4) : ∑ v, chi i v = 0 := by
  have h : ∑ v, chi i (v + Pi.single i 1) = ∑ v, chi i v :=
    Fintype.sum_equiv (Equiv.addRight (Pi.single i 1)) _ _ fun _ => rfl
  have h1 : chi i (Pi.single i 1) = -1 := by
    have : (1 : ZMod 2) ≠ 0 := by decide
    simp [chi, this]
  simp only [chi_add, h1, mul_neg, mul_one, sum_neg_distrib] at h
  linarith

/-- Two distinct points of `s` weigh at most the sum over `s`. -/
theorem add_le_sum_of_ne {ι : Type*} {s : Finset ι} {f : ι → ℤ}
    (hf : ∀ i ∈ s, 0 ≤ f i) {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) :
    f i + f j ≤ ∑ k ∈ s, f k := by
  classical
  rw [← sum_pair hij]
  exact sum_le_sum_of_subset_of_nonneg (by simp [insert_subset_iff, hi, hj]) fun k hk _ => hf k hk

/-- A sum of idempotents that pairwise multiply to `0` is `0` or `1`. -/
theorem sum_zero_or_one {ι : Type*} [Fintype ι] (a : ι → ℤ)
    (h1 : ∀ i, a i * a i = a i) (h2 : ∀ i j, i ≠ j → a i * a j = 0) :
    ∑ i, a i = 0 ∨ ∑ i, a i = 1 := by
  classical
  have hsq : (∑ i, a i) * (∑ i, a i) = ∑ i, a i := by
    rw [sum_mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single i (fun j _ hj => h2 i j (Ne.symm hj)) (by simp), h1]
  have : (∑ i, a i) * ((∑ i, a i) - 1) = 0 := by rw [mul_sub, hsq]; ring
  rcases mul_eq_zero.1 this with h | h
  · exact Or.inl h
  · exact Or.inr (by linarith)

/-- Pattern B has no solution: no `S ⊆ V ∖ 0` with `|S| = 8` and `v₀ ≠ 0` meet
`∑_v S v S (v + u) + 2 [u = v₀] + 4 S u = 6` at every `u ≠ 0`. -/
theorem patternB_false (S : V → ℤ) (hS : ∀ v, S v * S v = S v) (hS0 : S 0 = 0)
    (hcard : ∑ v, S v = 8) {v₀ : V} (hv₀ : v₀ ≠ 0)
    (h : ∀ u, u ≠ 0 → ∑ v, S v * S (v + u) + 2 * (if u = v₀ then 1 else 0) + 4 * S u = 6) :
    False := by
  obtain ⟨i, hi⟩ : ∃ i, v₀ i ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hv₀ (funext hc)
  have hχ0 : chi i v₀ = -1 := by simp [chi, hi]
  let T : V → ℤ := fun v => S v + if v = 0 then 1 else 0
  have hneg : ∀ u v : V, (v + u = 0 ↔ v = u) := fun u v =>
    ⟨fun h' => by
      have := congrArg (· + u) h'
      simpa [add_assoc, V_add_self] using this, fun h' => by rw [h', V_add_self]⟩
  -- the autocorrelation of `T = S + δ₀`
  have hG : ∀ u, ∑ v, T v * T (v + u) = 6 - 2 * S u - 2 * (if u = v₀ then 1 else 0) +
      3 * (if u = 0 then 1 else 0) := by
    intro u
    have e1 : ∑ v, T v * T (v + u) = ∑ v, S v * S (v + u) + S u + S u +
        (if u = 0 then 1 else 0) := by
      have : ∀ v, T v * T (v + u) = S v * S (v + u) + S v * (if v = u then 1 else 0) +
          (if v = 0 then 1 else 0) * S (v + u) +
          (if v = 0 then 1 else 0) * (if v = u then 1 else 0) := fun v => by
        simp only [T, ← hneg u v]; ring
      simp only [this, sum_add_distrib, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
        sum_ite_eq', mem_univ, ite_true, zero_add]
    rw [e1]
    by_cases hu : u = 0
    · subst hu
      norm_num [hS, hcard, hS0, Ne.symm hv₀]
    · have := h u hu
      simp only [hu, ↓reduceIte]
      linarith
  -- `F = ∑ χ T` squares to `∑ χ u (T ⋆ T) u`
  have hF : (∑ v, T v * chi i v) * (∑ v, T v * chi i v) =
      ∑ u, chi i u * ∑ v, T v * T (v + u) := by
    rw [sum_mul_sum]
    have : ∀ v, ∑ w, T v * chi i v * (T w * chi i w) = ∑ u, T v * T (v + u) * chi i u := by
      intro v
      rw [← Fintype.sum_equiv (Equiv.addLeft v) (fun u => T v * chi i v * (T (v + u) *
        chi i (v + u))) (fun w => T v * chi i v * (T w * chi i w)) fun _ => rfl]
      refine sum_congr rfl fun u _ => ?_
      rw [chi_add]
      have := chi_mul_self i v
      linear_combination (T v * T (v + u) * chi i u) * this
    rw [sum_congr rfl fun v _ => this v, sum_comm]
    exact sum_congr rfl fun u _ => by rw [mul_sum]; exact sum_congr rfl fun v _ => by ring
  have hFT : ∑ v, T v * chi i v = ∑ v, S v * chi i v + 1 := by
    simp only [T, add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ,
      ite_true, chi_zero]
  have hR : ∀ u, chi i u * ∑ v, T v * T (v + u) = 6 * chi i u - 2 * (S u * chi i u) -
      2 * (if u = v₀ then chi i u else 0) + 3 * (if u = 0 then chi i u else 0) := fun u => by
    rw [hG u]; split_ifs <;> ring
  rw [sum_congr rfl fun u _ => hR u] at hF
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_ite_eq', mem_univ, ite_true,
    sum_chi, chi_zero, hχ0, hFT] at hF
  generalize ∑ v, S v * chi i v = F at hF
  have hF2 : (F + 2) * (F + 2) = 8 := by nlinarith
  have : F + 2 ≤ -3 ∨ (-2 ≤ F + 2 ∧ F + 2 ≤ 2) ∨ 3 ≤ F + 2 := by omega
  rcases this with h' | ⟨h1, h2⟩ | h' <;> nlinarith

section Pointwise

variable {G : Type*}

theorem zInd_mul_self (D : G → SignType) (x : G) : zInd D x * zInd D x = zInd D x := by
  unfold zInd; split_ifs <;> norm_num

theorem zInd_mul_nInd (D : G → SignType) (x : G) : zInd D x * nInd D x = 0 := by
  unfold zInd nInd; cases D x <;> simp

theorem zInd_zero_or_one (D : G → SignType) (x : G) : zInd D x = 0 ∨ zInd D x = 1 := by
  unfold zInd; split_ifs <;> simp

theorem nInd_zero_or_one (D : G → SignType) (x : G) : nInd D x = 0 ∨ nInd D x = 1 := by
  unfold nInd; split_ifs <;> simp

end Pointwise

section Coset

variable {G : Type*} [AddCommGroup G] (e : V →+ G)

theorem e_two (u : V) : e u + e u = 0 := by rw [← map_add, V_add_self, map_zero]

/-- The weight of `a` on the coset `x + E`. -/
def ccount (a : G → ℤ) (x : G) : ℤ := ∑ v, a (x + e v)

theorem ccount_shift (a : G → ℤ) (x : G) (u : V) : ccount e a (x + e u) = ccount e a x :=
  Fintype.sum_equiv (Equiv.addLeft u) _ _ fun v => by simp [add_assoc, map_add]

theorem sum_image_coset [DecidableEq G] {e : V →+ G} (he : Function.Injective e) (x : G)
    (f : G → ℤ) : ∑ y ∈ univ.image (fun v => x + e v), f y = ∑ v, f (x + e v) :=
  sum_image fun _ _ _ _ h => he (add_left_cancel h)

variable [Fintype G]

theorem sum_mul_ccount (a b : G → ℤ) : ∑ x, a x * ccount e b x = ∑ v, pairCount a b (e v) := by
  simp only [ccount, pairCount, mul_sum]
  exact sum_comm

/-- A function vanishing off the coset `x + E` sums to its sum over the coset. -/
theorem sum_eq_coset {e : V →+ G} (he : Function.Injective e) (x : G) (f : G → ℤ)
    (h : ∀ y, (∀ v, x + e v ≠ y) → f y = 0) : ∑ y, f y = ∑ v, f (x + e v) := by
  classical
  rw [← sum_image_coset he x f]
  exact (sum_subset (subset_univ _) fun y _ hy =>
    h y fun v hv => hy (mem_image.2 ⟨v, mem_univ _, hv⟩)).symm

/-- A nonnegative `f` weighs at most its total on a coset. -/
theorem sum_coset_le {e : V →+ G} (he : Function.Injective e) (x : G) {f : G → ℤ}
    (hf : ∀ y, 0 ≤ f y) : ∑ v, f (x + e v) ≤ ∑ y, f y := by
  classical
  rw [← sum_image_coset he x f]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => hf y

end Coset

/-! ### The counting -/

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The zeros of `D` inside the minus-free coset. -/
def zin (e : V →+ G) (D : G → SignType) (x : G) : ℤ := zInd D x * (1 - ccount e (nInd D) x)

/-- The zeros of `D` in cosets with a minus point. -/
def zout (e : V →+ G) (D : G → SignType) (x : G) : ℤ := zInd D x * ccount e (nInd D) x

/-- The setting: `e` injective, `|G| = 256`, `D` an SDS (256, 246, 182) with sum `216`. -/
structure Ctx (e : V →+ G) (D : G → SignType) : Prop where
  inj : Function.Injective e
  card : Fintype.card G = 256
  sds : IsSDS 246 182 D
  sum : ∑ x, (D x : ℤ) = 216

namespace Ctx

variable {e : V →+ G} {D : G → SignType}

theorem sum_z (c : Ctx e D) : ∑ x, zInd D x = 10 := by
  have h := c.sds.card_zeros
  rw [c.card] at h
  have : ∑ x, zInd D x = ((zeros D).card : ℤ) := by
    simp only [zInd, zeros]
    rw [sum_boole]
  rw [this, h]
  norm_num

theorem sum_n (c : Ctx e D) : ∑ x, nInd D x = 15 := by
  have := c.sds.two_sum_nInd
  rw [c.sum] at this
  push_cast at this
  omega

theorem six (c : Ctx e D) {g : G} (hg : g ≠ 0) :
    pairCount (zInd D) (zInd D) g + 2 * pairCount (zInd D) (nInd D) g +
      2 * pairCount (nInd D) (zInd D) g + 4 * pairCount (nInd D) (nInd D) g = 6 := by
  rw [← pairCount_compl_eq, c.sds.pairCount_compl hg, c.card, c.sum]
  norm_num

theorem e_ne (c : Ctx e D) {u : V} (hu : u ≠ 0) : e u ≠ 0 :=
  fun h => hu (c.inj (by rw [h, map_zero]))

theorem cN_zero (c : Ctx e D) {u : V} (hu : u ≠ 0) :
    pairCount (nInd D) (nInd D) (e u) = 0 := by
  have h := c.six (c.e_ne hu)
  have h1 := pairCount_nonneg (zInd_nonneg D) (zInd_nonneg D) (e u)
  have h2 := pairCount_nonneg (zInd_nonneg D) (nInd_nonneg D) (e u)
  have h3 := pairCount_nonneg (nInd_nonneg D) (zInd_nonneg D) (e u)
  have h4 := pairCount_nonneg (nInd_nonneg D) (nInd_nonneg D) (e u)
  obtain ⟨r, hr⟩ := even_pairCount (nInd D) (c.e_ne hu) (e_two e u)
  omega

/-- No two minus points in one coset of `E`. -/
theorem nn (c : Ctx e D) (x : G) {u : V} (hu : u ≠ 0) : nInd D x * nInd D (x + e u) = 0 :=
  (sum_eq_zero_iff_of_nonneg fun y _ => mul_nonneg (nInd_nonneg D y) (nInd_nonneg D _)).1
    (c.cN_zero hu) x (mem_univ x)

theorem nz_eq_zn (u : V) :
    pairCount (nInd D) (zInd D) (e u) = pairCount (zInd D) (nInd D) (e u) := by
  unfold pairCount
  refine Fintype.sum_equiv (Equiv.addRight (e u)) _ _ fun x => ?_
  simp only [Equiv.coe_addRight]
  rw [add_assoc, e_two, add_zero, mul_comm]

theorem inv6 (c : Ctx e D) {u : V} (hu : u ≠ 0) :
    pairCount (zInd D) (zInd D) (e u) + 4 * pairCount (zInd D) (nInd D) (e u) = 6 := by
  have h := c.six (c.e_ne hu)
  rw [nz_eq_zn, c.cN_zero hu] at h
  linarith

theorem nN01 (c : Ctx e D) (x : G) : ccount e (nInd D) x = 0 ∨ ccount e (nInd D) x = 1 :=
  sum_zero_or_one _ (fun v => nInd_mul_self D _) fun v w hvw => by
    have h := c.nn (x + e v) (sub_ne_zero.2 (Ne.symm hvw))
    have e1 : v + (w - v) = w := by abel
    rwa [add_assoc, ← map_add, e1] at h

omit [Fintype G] in
theorem nInd_le_ccount (x : G) : nInd D x ≤ ccount e (nInd D) x := by
  have := single_le_sum (f := fun v => nInd D (x + e v)) (fun v _ => nInd_nonneg D _)
    (mem_univ (0 : V))
  simpa [ccount] using this

theorem sum_nN (c : Ctx e D) : ∑ x, ccount e (nInd D) x = 240 := by
  simp only [ccount]
  rw [sum_comm, sum_congr rfl fun v _ => sum_add_right (nInd D) (e v), c.sum_n, sum_const,
    card_univ, card_V]
  norm_num

/-- The minus-free cosets form one coset `R`. -/
theorem coset (c : Ctx e D) {x y : G} (hx : ccount e (nInd D) x = 0)
    (hy : ccount e (nInd D) y = 0) : ∃ v, x + e v = y := by
  classical
  by_contra hne
  push Not at hne
  have hr : ∀ z, 0 ≤ 1 - ccount e (nInd D) z := fun z => by
    rcases c.nN01 z with h | h <;> rw [h] <;> norm_num
  have hsum : ∑ z, (1 - ccount e (nInd D) z) = 16 := by
    rw [sum_sub_distrib, c.sum_nN]
    simp [c.card]
  have himg : ∑ v, (1 - ccount e (nInd D) (x + e v)) = 16 := by
    simp only [ccount_shift, hx, sub_zero, sum_const, card_univ, card_V]
    norm_num
  have hyI : y ∉ univ.image (fun v => x + e v) := by simp [hne]
  have := sum_le_sum_of_subset_of_nonneg (subset_univ (insert y (univ.image fun v => x + e v)))
    fun z _ _ => hr z
  rw [sum_insert hyI, sum_image_coset c.inj x (fun z => 1 - ccount e (nInd D) z), himg, hy,
    hsum] at this
  norm_num at this

omit [Fintype G] in
theorem zin_add_zout (x : G) : zin e D x + zout e D x = zInd D x := by
  unfold zin zout; ring

theorem zout_zero_or_one (c : Ctx e D) (x : G) : zout e D x = 0 ∨ zout e D x = 1 := by
  unfold zout
  rcases zInd_zero_or_one D x with h | h <;> rcases c.nN01 x with h' | h' <;> simp [h, h']

theorem zout_nonneg (c : Ctx e D) (x : G) : 0 ≤ zout e D x := by
  rcases c.zout_zero_or_one x with h | h <;> simp [h]

theorem zin_nonneg (c : Ctx e D) (x : G) : 0 ≤ zin e D x := by
  unfold zin
  rcases zInd_zero_or_one D x with h | h <;> rcases c.nN01 x with h' | h' <;> simp [h, h']

/-- `zin` lives on the minus-free coset. -/
theorem zin_ne (c : Ctx e D) {x : G} (h : zin e D x ≠ 0) : ccount e (nInd D) x = 0 := by
  rcases c.nN01 x with h' | h'
  · exact h'
  · exact absurd (by simp [zin, h']) h

/-- On the minus-free coset, the coset count of zeros is the total `∑ zin`. -/
theorem zin_nZ (c : Ctx e D) {x : G} (hx : ccount e (nInd D) x = 0) :
    ccount e (zInd D) x = ∑ y, zin e D y := by
  classical
  rw [sum_eq_coset c.inj x (zin e D) fun y hy => by
    by_contra h
    exact hy _ (c.coset hx (c.zin_ne h)).choose_spec |>.elim]
  refine sum_congr rfl fun v _ => ?_
  rw [zin, ccount_shift, hx]
  ring

/-- `∑_{zeros} nZ = 100 − 4 w`. -/
theorem sum_z_nZ (c : Ctx e D) :
    ∑ x, zInd D x * ccount e (zInd D) x = 100 - 4 * ∑ x, zout e D x := by
  have hw : ∑ x, zout e D x = ∑ v, pairCount (zInd D) (nInd D) (e v) :=
    sum_mul_ccount e (zInd D) (nInd D)
  rw [sum_mul_ccount, hw, ← add_sum_erase _ _ (mem_univ (0 : V)),
    ← add_sum_erase _ _ (mem_univ (0 : V))]
  have h0 : pairCount (zInd D) (zInd D) (e 0) = 10 := by
    rw [map_zero]
    simp only [pairCount, add_zero, zInd_mul_self]
    exact c.sum_z
  have h0' : pairCount (zInd D) (nInd D) (e 0) = 0 := by
    rw [map_zero]
    simp only [pairCount, add_zero, zInd_mul_nInd, sum_const_zero]
  have h15 : (((univ : Finset V).erase 0).card : ℤ) = 15 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, card_V]
    norm_num
  rw [h0, h0', sum_congr rfl fun u hu => (by linarith [c.inv6 (ne_of_mem_erase hu)] :
    pairCount (zInd D) (zInd D) (e u) = 6 - 4 * pairCount (zInd D) (nInd D) (e u)),
    sum_sub_distrib, sum_const, nsmul_eq_mul, h15, ← mul_sum]
  ring

theorem sum_zin_add (c : Ctx e D) : ∑ x, zin e D x + ∑ x, zout e D x = 10 := by
  rw [← sum_add_distrib, sum_congr rfl fun x _ => zin_add_zout x, c.sum_z]

/-- The zeros outside `R` weigh `T = ∑ zout · nZ = 100 − 4 w − (10 − w)²`. -/
theorem T_eq (c : Ctx e D) :
    ∑ x, zout e D x * ccount e (zInd D) x =
      100 - 4 * ∑ x, zout e D x - (∑ x, zin e D x) * ∑ x, zin e D x := by
  classical
  have h1 : ∑ x, zInd D x * ccount e (zInd D) x =
      ∑ x, zin e D x * ccount e (zInd D) x + ∑ x, zout e D x * ccount e (zInd D) x := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => by rw [← add_mul, zin_add_zout]
  have h2 : ∑ x, zin e D x * ccount e (zInd D) x = ∑ x, zin e D x * ∑ y, zin e D y :=
    sum_congr rfl fun x _ => by
      by_cases h : zin e D x = 0
      · rw [h, zero_mul, zero_mul]
      · rw [c.zin_nZ (c.zin_ne h)]
  rw [h2, ← sum_mul, c.sum_z_nZ] at h1
  linarith

/-- The zero patterns: `w = 0`, or `8` zeros fill one coset with a minus point. -/
theorem cases (c : Ctx e D) : ∑ x, zout e D x = 0 ∨ ∃ xs, zout e D xs = 1 ∧
    ccount e (zInd D) xs = 8 ∧ ∑ x, zout e D x = 8 ∧
    ∀ y, (∀ v, xs + e v ≠ y) → zout e D y = 0 := by
  classical
  by_cases hW : ∑ x, zout e D x = 0
  · exact Or.inl hW
  right
  obtain ⟨x0, -, hx0⟩ := exists_ne_zero_of_sum_ne_zero hW
  have hne : (univ.filter fun x => zout e D x = 1).Nonempty :=
    ⟨x0, mem_filter.2 ⟨mem_univ _, (c.zout_zero_or_one x0).resolve_left hx0⟩⟩
  obtain ⟨xs, hxs, hmax⟩ := exists_max_image _ (ccount e (zInd D)) hne
  have hxs1 : zout e D xs = 1 := (mem_filter.1 hxs).2
  have hxsn : ccount e (nInd D) xs = 1 := by
    rcases c.nN01 xs with h | h
    · simp [zout, h] at hxs1
    · exact h
  -- on the coset of `xs`, `zout = zInd`; `off` is `zout` off that coset
  have hon : ∀ v, zout e D (xs + e v) = zInd D (xs + e v) := fun v => by
    rw [zout, ccount_shift, hxsn, mul_one]
  let off : G → ℤ := fun y => if ∃ v, xs + e v = y then 0 else zout e D y
  have hoff_nonneg : ∀ y, 0 ≤ off y := fun y => by
    simp only [off]
    split_ifs
    · exact le_rfl
    · exact c.zout_nonneg y
  have hsplit : ∀ F : G → ℤ, ∑ x, zout e D x * F x =
      ∑ v, zInd D (xs + e v) * F (xs + e v) + ∑ x, off x * F x := fun F => by
    have : ∀ x, zout e D x * F x = (zout e D x - off x) * F x + off x * F x := fun x => by ring
    rw [sum_congr rfl fun x _ => this x, sum_add_distrib]
    congr 1
    rw [sum_eq_coset c.inj xs (fun x => (zout e D x - off x) * F x) fun y hy => by
      simp [off, not_exists.2 hy]]
    refine sum_congr rfl fun v _ => ?_
    have hin : ∃ w, xs + e w = xs + e v := ⟨v, rfl⟩
    simp only [off, hin, ite_true, hon, sub_zero]
  have hWsplit : ∑ x, zout e D x = ccount e (zInd D) xs + ∑ x, off x := by
    have := hsplit fun _ => 1
    simp only [mul_one] at this
    exact this
  -- each coset off `xs + E` with a minus point has at most `∑ off` zeros
  have hle : ∀ x, off x * ccount e (zInd D) x ≤ off x * ∑ y, off y := fun x => by
    by_cases h : ∃ v, xs + e v = x
    · simp [off, h]
    have hx : off x = zout e D x := by simp [off, h]
    rcases c.zout_zero_or_one x with h0 | h1
    · rw [hx, h0, zero_mul, zero_mul]
    rw [hx, h1, one_mul, one_mul]
    have hxn : ccount e (nInd D) x = 1 := by
      rcases c.nN01 x with h' | h'
      · simp [zout, h'] at h1
      · exact h'
    have : ccount e (zInd D) x = ∑ v, off (x + e v) := by
      refine sum_congr rfl fun v _ => ?_
      have hv : ¬ ∃ w, xs + e w = x + e v := fun ⟨w, hw⟩ =>
        h ⟨w - v, by rw [map_sub, ← add_sub_assoc, hw, add_sub_cancel_right]⟩
      simp only [off, hv, ite_false, zout, ccount_shift, hxn, mul_one]
    rw [this]
    exact sum_coset_le c.inj x hoff_nonneg
  have hT : ∑ x, zout e D x * ccount e (zInd D) x =
      ccount e (zInd D) xs * ccount e (zInd D) xs + ∑ x, off x * ccount e (zInd D) x := by
    rw [hsplit]
    congr 1
    simp only [ccount_shift]
    rw [← sum_mul]
    rfl
  have hoffle : ∑ x, off x * ccount e (zInd D) x ≤ (∑ y, off y) * ∑ y, off y := by
    have := sum_le_sum fun x (_ : x ∈ univ) => hle x
    rwa [← sum_mul] at this
  have hoffge : 0 ≤ ∑ x, off x * ccount e (zInd D) x := sum_nonneg fun x _ =>
    mul_nonneg (hoff_nonneg x) (sum_nonneg fun v _ => zInd_nonneg D _)
  have hWM : ∑ x, zout e D x * ccount e (zInd D) x ≤
      (∑ x, zout e D x) * ccount e (zInd D) xs := by
    have : ∀ x, zout e D x * ccount e (zInd D) x ≤ zout e D x * ccount e (zInd D) xs :=
      fun x => by
        rcases c.zout_zero_or_one x with h | h
        · simp [h]
        · rw [h, one_mul, one_mul]
          exact hmax x (mem_filter.2 ⟨mem_univ _, h⟩)
    have := sum_le_sum fun x (_ : x ∈ univ) => this x
    rwa [← sum_mul] at this
  have hTe := c.T_eq
  have hZ := c.sum_zin_add
  have hoff0 : 0 ≤ ∑ x, off x := sum_nonneg fun x _ => hoff_nonneg x
  have hM0 : 0 ≤ ccount e (zInd D) xs := sum_nonneg fun v _ => zInd_nonneg D _
  have hZ0 : 0 ≤ ∑ x, zin e D x := sum_nonneg fun x _ => c.zin_nonneg x
  have hW1 : 1 ≤ ∑ x, zout e D x := by
    have := sum_nonneg fun x (_ : x ∈ univ) => c.zout_nonneg x
    omega
  -- the arithmetic: `W = M = 8`, `∑ off = 0`
  have key : ccount e (zInd D) xs = 8 ∧ ∑ x, zout e D x = 8 ∧ ∑ x, off x = 0 := by
    generalize ∑ x, off x * ccount e (zInd D) x = t at hT hoffle hoffge
    generalize ∑ x, zout e D x * ccount e (zInd D) x = T at hT hWM hTe
    generalize ∑ x, off x = O at hWsplit hoffle hoff0 ⊢
    generalize ccount e (zInd D) xs = M at hWsplit hT hWM hM0 ⊢
    generalize ∑ x, zin e D x = Z at hTe hZ hZ0
    generalize ∑ x, zout e D x = W at hWsplit hWM hTe hZ hW1 ⊢
    have hO : O = W - M := by linarith
    have hZ' : Z = 10 - W := by linarith
    subst hO hZ'
    have hW10 : W ≤ 10 := by linarith
    have hMW : M ≤ W := by linarith
    interval_cases W <;> interval_cases M <;> omega
  refine ⟨xs, hxs1, key.1, key.2.1, fun y hy => ?_⟩
  have := (sum_eq_zero_iff_of_nonneg fun x _ => hoff_nonneg x).1 key.2.2 y (mem_univ y)
  simpa [off, not_exists.2 hy] using this

/-- Pattern A: all zeros in the minus-free coset is impossible. -/
theorem not_A (c : Ctx e D) (hW : ∑ x, zout e D x = 0) : False := by
  classical
  have hz_in : ∀ x, zInd D x = 1 → ccount e (nInd D) x = 0 := fun x hx => by
    have := (sum_eq_zero_iff_of_nonneg fun y _ => c.zout_nonneg y).1 hW x (mem_univ x)
    simpa [zout, hx] using this
  let Eimg := univ.image e
  have hEc : Eimg.card = 16 := by rw [card_image_of_injective _ c.inj, card_univ, card_V]
  have hsumN : ∑ g, pairCount (nInd D) (nInd D) g = 225 := by
    rw [sum_pairCount, c.sum_n]; norm_num
  have hEN : ∑ g ∈ Eimg, pairCount (nInd D) (nInd D) g = 15 := by
    rw [sum_image fun a _ b _ h => c.inj h, ← add_sum_erase _ _ (mem_univ (0 : V)),
      sum_eq_zero fun u hu => c.cN_zero (ne_of_mem_erase hu), map_zero, pairCount_nInd_zero,
      c.sum_n, add_zero]
  have hout : ∑ g ∈ univ \ Eimg, pairCount (nInd D) (nInd D) g = 210 := by
    have := sum_sdiff (f := pairCount (nInd D) (nInd D)) (subset_univ Eimg)
    linarith
  have hle1 : ∀ g, g ≠ 0 → pairCount (nInd D) (nInd D) g ≤ 1 := fun g hg => by
    have h := c.six hg
    have h1 := pairCount_nonneg (zInd_nonneg D) (zInd_nonneg D) g
    have h2 := pairCount_nonneg (zInd_nonneg D) (nInd_nonneg D) g
    have h3 := pairCount_nonneg (nInd_nonneg D) (zInd_nonneg D) g
    omega
  have hgE : ∀ g ∈ univ \ Eimg, ∀ v, e v ≠ g := fun g hg v hv =>
    (mem_sdiff.1 hg).2 (mem_image.2 ⟨v, mem_univ _, hv⟩)
  obtain ⟨g, hg, hcg⟩ : ∃ g ∈ univ \ Eimg, pairCount (nInd D) (nInd D) g = 0 := by
    by_contra h
    push Not at h
    have : ∑ g ∈ univ \ Eimg, (1 : ℤ) ≤ ∑ g ∈ univ \ Eimg, pairCount (nInd D) (nInd D) g :=
      sum_le_sum fun g hg' => by
        have := pairCount_nonneg (nInd_nonneg D) (nInd_nonneg D) g
        have := h g hg'
        omega
    rw [sum_const, card_sdiff_of_subset (subset_univ _), card_univ, c.card, hEc, hout] at this
    norm_num at this
  have hg0 : g ≠ 0 := fun h => hgE g hg 0 (by rw [h, map_zero])
  -- no zero pair at `g`
  have hZ : pairCount (zInd D) (zInd D) g = 0 := sum_eq_zero fun x _ => by
    rcases zInd_zero_or_one D x with h | h
    · rw [h, zero_mul]
    rcases zInd_zero_or_one D (x + g) with h' | h'
    · rw [h', mul_zero]
    obtain ⟨v, hv⟩ := c.coset (hz_in x h) (hz_in _ h')
    exact absurd (add_left_cancel hv) (hgE g hg v)
  -- zero–minus pairs at `g`: at most one each way
  have hZN : pairCount (zInd D) (nInd D) g = 0 ∨ pairCount (zInd D) (nInd D) g = 1 :=
    sum_zero_or_one (fun x => zInd D x * nInd D (x + g))
      (fun x => by
        rw [mul_mul_mul_comm, zInd_mul_self, nInd_mul_self])
      (fun x y hxy => by
        rcases zInd_zero_or_one D x with h | h
        · simp [h]
        rcases zInd_zero_or_one D y with h' | h'
        · simp [h']
        obtain ⟨v, hv⟩ := c.coset (hz_in x h) (hz_in y h')
        have hv0 : v ≠ 0 := fun h0 => hxy (by rw [← hv, h0, map_zero, add_zero])
        have := c.nn (x + g) hv0
        rw [add_right_comm, hv] at this
        rw [h, h', one_mul, one_mul, this])
  have hNZ : pairCount (nInd D) (zInd D) g = 0 ∨ pairCount (nInd D) (zInd D) g = 1 :=
    sum_zero_or_one (fun x => nInd D x * zInd D (x + g))
      (fun x => by
        rw [mul_mul_mul_comm, zInd_mul_self, nInd_mul_self])
      (fun x y hxy => by
        rcases zInd_zero_or_one D (x + g) with h | h
        · simp [h]
        rcases zInd_zero_or_one D (y + g) with h' | h'
        · simp [h']
        obtain ⟨v, hv⟩ := c.coset (hz_in _ h) (hz_in _ h')
        have hv' : x + e v = y := by
          rw [add_right_comm] at hv
          exact add_right_cancel hv
        have hv0 : v ≠ 0 := fun h0 => hxy (by rw [← hv', h0, map_zero, add_zero])
        have := c.nn x hv0
        rw [hv'] at this
        rw [h, h', mul_one, mul_one]
        exact this)
  have := c.six hg0
  rw [hZ, hcg] at this
  rcases hZN with h1 | h1 <;> rcases hNZ with h2 | h2 <;> omega

/-- Pattern B: two zeros in the minus-free coset, eight in one other, is impossible. -/
theorem not_B (c : Ctx e D) {xs : G} (hxs : zout e D xs = 1)
    (hM : ccount e (zInd D) xs = 8) (hW : ∑ x, zout e D x = 8)
    (hout : ∀ y, (∀ v, xs + e v ≠ y) → zout e D y = 0) : False := by
  classical
  have hxsn : ccount e (nInd D) xs = 1 := by
    rcases c.nN01 xs with h | h
    · simp [zout, h] at hxs
    · exact h
  -- the minus point `ys` of the coset
  obtain ⟨v1, -, hv1⟩ := exists_ne_zero_of_sum_ne_zero
    (show ∑ v, nInd D (xs + e v) ≠ 0 by rw [show ∑ v, nInd D (xs + e v) = 1 from hxsn]; simp)
  set ys := xs + e v1 with hys
  have hn1 : nInd D ys = 1 := (nInd_zero_or_one D ys).resolve_left hv1
  have hnoff : ∀ w : V, nInd D (ys + e w) = if w = 0 then 1 else 0 := fun w => by
    split_ifs with hw
    · rw [hw, map_zero, add_zero, hn1]
    · have := c.nn ys hw
      rwa [hn1, one_mul] at this
  have hz0 : zInd D ys = 0 := by
    have := zInd_mul_nInd D ys
    rwa [hn1, mul_one] at this
  have hysn : ccount e (nInd D) ys = 1 := by rw [hys, ccount_shift, hxsn]
  -- `S`: the zeros of the coset around `ys`
  let S : V → ℤ := fun v => zInd D (ys + e v)
  have hS : ∀ v, S v * S v = S v := fun v => zInd_mul_self D _
  have hS0 : S 0 = 0 := by simp only [S, map_zero, add_zero, hz0]
  have hS8 : ∑ v, S v = 8 := by
    change ccount e (zInd D) ys = 8
    rw [hys, ccount_shift, hM]
  -- `R`'s two zeros
  have hZ0 : ∑ x, zin e D x = 2 := by linarith [c.sum_zin_add]
  obtain ⟨x1, -, hx1⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ x, zin e D x ≠ 0 by rw [hZ0]; simp)
  have hx1n := c.zin_ne hx1
  have hx1z : zInd D x1 = 1 := by
    rcases zInd_zero_or_one D x1 with h | h
    · simp [zin, h] at hx1
    · exact h
  let Q : V → ℤ := fun v => zInd D (x1 + e v)
  have hQ2 : ∑ v, Q v = 2 := by
    change ccount e (zInd D) x1 = 2
    rw [c.zin_nZ hx1n, hZ0]
  have hQ0 : Q 0 = 1 := by simp only [Q, map_zero, add_zero, hx1z]
  have hQ1 : ∑ v ∈ univ.erase 0, Q v = 1 := by
    rw [← add_sum_erase _ _ (mem_univ (0 : V)), hQ0] at hQ2
    linarith
  obtain ⟨v₀, hv₀mem, hv₀⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ v ∈ univ.erase 0, Q v ≠ 0 by
    rw [hQ1]; simp)
  have hv₀0 := ne_of_mem_erase hv₀mem
  have hQv₀ : Q v₀ = 1 := (zInd_zero_or_one D _).resolve_left hv₀
  have hQ : ∀ v, Q v = (if v = 0 then 1 else 0) + (if v = v₀ then 1 else 0) := fun v => by
    by_cases h0 : v = 0
    · subst h0
      simp [hQ0, Ne.symm hv₀0]
    by_cases h1 : v = v₀
    · subst h1
      simp [hQv₀, hv₀0]
    simp only [h0, h1, ↓reduceIte]
    have := add_le_sum_of_ne (fun w _ => zInd_nonneg D (x1 + e w)) hv₀mem
      (mem_erase.2 ⟨h0, mem_univ v⟩) (Ne.symm h1)
    have hnn := zInd_nonneg D (x1 + e v)
    change zInd D (x1 + e v) = 0 + 0
    have : Q v₀ + Q v ≤ 1 := by rw [← hQ1]; exact this
    simp only [Q] at this hQv₀
    linarith
  -- the pair counts at `e u`, split into `R` and the coset of `ys`
  have hsplit : ∀ F : G → ℤ, ∑ x, zInd D x * F x =
      ∑ v, Q v * F (x1 + e v) + ∑ v, S v * F (ys + e v) := fun F => by
    have hza : ∀ x, zInd D x * F x = zin e D x * F x + zout e D x * F x := fun x => by
      rw [← add_mul, zin_add_zout]
    rw [sum_congr rfl fun x _ => hza x, sum_add_distrib]
    congr 1
    · rw [sum_eq_coset c.inj x1 (fun x => zin e D x * F x) fun y hy => by
        by_contra h
        have h' : zin e D y ≠ 0 := left_ne_zero_of_mul h
        exact hy _ (c.coset hx1n (c.zin_ne h')).choose_spec]
      refine sum_congr rfl fun v _ => ?_
      simp only [zin, ccount_shift, hx1n, sub_zero, mul_one, Q]
    · rw [sum_eq_coset c.inj xs (fun x => zout e D x * F x) fun y hy => by
        rw [hout y hy, zero_mul]]
      rw [show ∑ v, zout e D (xs + e v) * F (xs + e v) =
          ∑ v, zout e D (ys + e v) * F (ys + e v) from
        (Fintype.sum_equiv (Equiv.addLeft v1) _ _ fun v => by
          simp [hys, add_assoc, map_add]).symm]
      refine sum_congr rfl fun v _ => ?_
      simp only [zout, ccount_shift, hysn, mul_one, S]
  have hident : ∀ u, u ≠ 0 → ∑ v, S v * S (v + u) + 2 * (if u = v₀ then 1 else 0) +
      4 * S u = 6 := fun u hu => by
    have h6 := c.inv6 hu
    have hZZ : ∑ x, zInd D x * zInd D (x + e u) = ∑ v, Q v * zInd D (x1 + e v + e u) +
        ∑ v, S v * zInd D (ys + e v + e u) := hsplit _
    have hZN : ∑ x, zInd D x * nInd D (x + e u) = ∑ v, Q v * nInd D (x1 + e v + e u) +
        ∑ v, S v * nInd D (ys + e v + e u) := hsplit _
    have hRZ : ∑ v, Q v * zInd D (x1 + e v + e u) = 2 * (if u = v₀ then 1 else 0) := by
      have : ∀ v, Q v * zInd D (x1 + e v + e u) = Q v * Q (v + u) := fun v => by
        simp only [Q, add_assoc, map_add]
      rw [sum_congr rfl fun v _ => this v]
      simp only [hQ, add_mul, ite_mul, one_mul, zero_mul, sum_add_distrib, sum_ite_eq',
        mem_univ, ite_true, zero_add]
      have hvu : (v₀ + u = 0 ↔ u = v₀) := ⟨fun h => by
        have := congrArg (v₀ + ·) h
        simpa [← add_assoc, V_add_self] using this, fun h => by rw [h, V_add_self]⟩
      have hvu' : (v₀ + u = v₀ ↔ u = 0) := by simp
      simp only [hvu, hvu', hu, ↓reduceIte]
      split_ifs <;> norm_num
    have hSZ : ∑ v, S v * zInd D (ys + e v + e u) = ∑ v, S v * S (v + u) :=
      sum_congr rfl fun v _ => by simp only [S, add_assoc, map_add]
    have hRN : ∑ v, Q v * nInd D (x1 + e v + e u) = 0 := sum_eq_zero fun v _ => by
      have h0 : ccount e (nInd D) (x1 + e v + e u) = 0 := by rw [ccount_shift, ccount_shift, hx1n]
      have := nInd_le_ccount (e := e) (D := D) (x1 + e v + e u)
      have := nInd_nonneg D (x1 + e v + e u)
      have : nInd D (x1 + e v + e u) = 0 := by omega
      rw [this, mul_zero]
    have hSN : ∑ v, S v * nInd D (ys + e v + e u) = S u := by
      have : ∀ v, S v * nInd D (ys + e v + e u) = if v = u then S v else 0 := fun v => by
        rw [add_assoc, ← map_add, hnoff]
        have : v + u = 0 ↔ v = u := ⟨fun h => by
          have := congrArg (· + u) h
          simpa [add_assoc, V_add_self] using this, fun h => by rw [h, V_add_self]⟩
        simp only [this]
        split_ifs <;> ring
      rw [sum_congr rfl fun v _ => this v, sum_ite_eq']
      simp
    simp only [pairCount] at h6
    rw [hZZ, hZN, hRZ, hSZ, hRN, hSN] at h6
    linarith
  exact patternB_false S hS hS0 hS8 hv₀0 hident

/-- H2 for an SDS with sum `216`. -/
theorem elim (c : Ctx e D) : False := by
  classical
  rcases c.cases with hW | ⟨xs, hxs, hM, hW, hout⟩
  · exact c.not_A hW
  · exact c.not_B hxs hM hW hout

end Ctx

/-- H2: no SDS (256, 246, 182) on a group of order 256 into which `(ZMod 2)⁴` embeds. -/
theorem not_hasSDS {e : V →+ G} (he : Function.Injective e) (hG : Fintype.card G = 256) :
    ¬ HasSDS G 246 182 := by
  classical
  rintro ⟨D, hD⟩
  have hsq := hD.sum_sq
  rw [hG] at hsq
  have hσ : (∑ x, (D x : ℤ)) = 216 ∨ (∑ x, (D x : ℤ)) = -216 := by
    apply sq_eq_sq_iff_eq_or_eq_neg.1
    rw [hsq]
    norm_num
  rcases hσ with hσ | hσ
  · exact Ctx.elim ⟨he, hG, hD, hσ⟩
  · refine Ctx.elim (D := fun x => -D x) ⟨he, hG, hD.neg, ?_⟩
    simp only [SignType.coe_neg, sum_neg_distrib, hσ, neg_neg]

/-- The embedding of `(ZMod 2)⁴` with images `b i` of the unit vectors. -/
def basisHom (b : Fin 4 → G) (hb : ∀ i, b i + b i = 0) : V →+ G where
  toFun v := ∑ i, if v i = 0 then 0 else b i
  map_zero' := by simp
  map_add' u v := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    have h11 : (1 + 1 : ZMod 2) = 0 := by decide
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    change (if u i + v i = 0 then 0 else b i) = _
    rcases h01 (u i) with hu | hu <;> rcases h01 (v i) with hv | hv <;>
      simp [hu, hv, h11, h10, hb i]

/-- H2 per row: four involutions whose nonempty subset sums are nonzero. -/
theorem not_hasSDS_of_basis (b : Fin 4 → G) (hb : ∀ i, b i + b i = 0)
    (hind : ∀ v : V, (∑ i, if v i = 0 then 0 else b i) = 0 → v = 0)
    (hG : Fintype.card G = 256) : ¬ HasSDS G 246 182 :=
  not_hasSDS (e := basisHom b hb) ((injective_iff_map_eq_zero _).2 hind) hG

end TwoTorsion

end SignedDifferenceSets

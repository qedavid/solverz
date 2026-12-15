module

public import SignedDifferenceSets.Transfer.Basic

/-!
# A cross-constant subgroup is large: `n ≤ |N|²`

For an SDS `D` (v, k, λ) on `G` and a subgroup `N ≠ 0` over which `D` is cross-constant,
`k − λ ≤ |N|²` (`sub_le_card_sq`). In character terms every nontrivial character of `N` is nonzero
on exactly one coset piece, with `|χ(A_t)|² = n ≤ |N|²`; here without characters. The centred
pieces `g_x(a) = |N| D(x + a) − σ(x)` (`centred`) have vanishing cross-correlations between
distinct cosets (`centredCorr_eq_zero`). So their autocorrelations `R_x` are orthogonal across
cosets, and `W = ∑ₓ R_x = |N|³ A − c` (`A` the autocorrelation of `D` on `N`) satisfies
`∑_{m ∈ N} W(m)² = |N| ∑ₓ ∑_m R_x(m)² ≤ |N|⁵ W(0)` and `∑_m W(m) = 0`, which gives the bound.
-/

@[expose] public section

namespace SignedDifferenceSets
namespace Transfer

open Finset

variable {G : Type*} [AddCommGroup G] [Fintype G] {N : AddSubgroup G} [DecidablePred (· ∈ N)]

variable (N) in
/-- The centred piece `g_x(a) = |N| D(x + a) − σ(x)`. -/
def centred (D : G → SignType) (x a : G) : ℤ :=
  (Fintype.card N : ℤ) * D (x + a) - cosetSum N D x

variable (N) in
/-- The cross-correlation of centred pieces, `∑_{a ∈ N} g_x(a) g_y(a + m)`. -/
def centredCorr (D : G → SignType) (x y m : G) : ℤ :=
  ∑ a : N, centred N D x a * centred N D y (a + m)

theorem sum_add_left_mem (f : G → ℤ) {b : G} (hb : b ∈ N) :
    ∑ a : N, f (b + a) = ∑ a : N, f a :=
  Fintype.sum_equiv (Equiv.addLeft (⟨b, hb⟩ : N)) _ _ (fun a => by simp)

theorem sum_centred (D : G → SignType) (x : G) {b : G} (hb : b ∈ N) :
    ∑ a : N, centred N D x (b + a) = 0 := by
  rw [sum_add_left_mem (fun a => centred N D x a) hb]
  have hx : ∑ a : N, (D (x + a) : ℤ) = cosetSum N D x := rfl
  simp only [centred, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, hx]
  ring

theorem centred_add (D : G → SignType) (x : G) {b : G} (hb : b ∈ N) (a : G) :
    centred N D (x + b) a = centred N D x (b + a) := by
  rw [centred, centred, cosetSum_add D x hb, add_assoc]

/-- On `N`, `∑_a g_x(a) g_y(a + m) = |N|² ∑_a D(x + a) D(y + a + m) − |N| σ(x) σ(y)`. -/
theorem centredCorr_eq (D : G → SignType) (x y : G) {m : G} (hm : m ∈ N) :
    centredCorr N D x y m = (Fintype.card N : ℤ) ^ 2 * ∑ a : N, (D (x + a) : ℤ) * D (y + a + m) -
      (Fintype.card N : ℤ) * cosetSum N D x * cosetSum N D y := by
  have hx : ∑ a : N, (D (x + a) : ℤ) = cosetSum N D x := rfl
  have hy : ∑ a : N, (D (y + a + m) : ℤ) = cosetSum N D y := by
    rw [← cosetSum_add D y hm, cosetSum]
    exact Finset.sum_congr rfl fun a _ => by rw [add_right_comm]
  have e : ∀ a : N, centred N D x a * centred N D y (a + m) =
      (Fintype.card N : ℤ) ^ 2 * ((D (x + a) : ℤ) * D (y + a + m)) -
        (Fintype.card N : ℤ) * cosetSum N D y * D (x + a) -
        (Fintype.card N : ℤ) * cosetSum N D x * D (y + a + m) +
        cosetSum N D x * cosetSum N D y := by
    intro a
    simp only [centred, ← add_assoc]
    ring
  rw [centredCorr, Finset.sum_congr rfl fun a _ => e a]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, hx, hy]
  ring

theorem sum_centredCorr (D : G → SignType) (x y : G) :
    ∑ m : N, centredCorr N D x y m = 0 := by
  simp only [centredCorr]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [← Finset.mul_sum, sum_centred D y a.2, mul_zero]

/-- Between distinct cosets the centred pieces are uncorrelated. -/
theorem centredCorr_eq_zero {D : G → SignType} (hC : CrossConst N D) {x y : G} (hxy : y - x ∉ N)
    {m : G} (hm : m ∈ N) : centredCorr N D x y m = 0 := by
  have hconst : ∀ m' : N, centredCorr N D x y m' = centredCorr N D x y 0 := by
    intro m'
    rw [centredCorr_eq D x y m'.2, centredCorr_eq D x y N.zero_mem, hC x y hxy m' m'.2]
    simp only [add_zero]
  have hcard : (0 : ℤ) < Fintype.card N := by exact_mod_cast Fintype.card_pos
  have h0 : (Fintype.card N : ℤ) * centredCorr N D x y 0 = 0 := by
    rw [← sum_centredCorr D x y (N := N)]
    simp only [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h00 : centredCorr N D x y 0 = 0 :=
    (mul_eq_zero.1 h0).resolve_left hcard.ne'
  rw [← h00, ← hconst ⟨m, hm⟩]

theorem centredCorr_add_self (D : G → SignType) (x : G) {b : G} (hb : b ∈ N) (m : G) :
    centredCorr N D (x + b) (x + b) m = centredCorr N D x x m := by
  simp only [centredCorr, centred_add D x hb]
  have := sum_add_left_mem (fun a => centred N D x a * centred N D x (a + m)) hb
  beta_reduce at this
  rw [← this]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [add_assoc]

/-- The autocorrelations of centred pieces on distinct cosets are orthogonal. -/
theorem sum_centredCorr_mul_eq_zero {D : G → SignType} (hC : CrossConst N D) {x y : G}
    (hxy : y - x ∉ N) :
    ∑ m : N, centredCorr N D x x m * centredCorr N D y y m = 0 := by
  have hz : ∀ a b : N,
      ∑ m : N, centred N D x (a + m) * centred N D y (b + m) = 0 := by
    intro a b
    rw [← centredCorr_eq_zero hC hxy (N.sub_mem b.2 a.2), centredCorr]
    refine Fintype.sum_equiv (Equiv.addLeft a) _ _ (fun m => ?_)
    simp only [Equiv.coe_addLeft, AddSubgroup.coe_add]
    congr 2
    abel
  simp only [centredCorr, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun b _ => ?_
  have : ∑ m : N, centred N D x a * centred N D x (a + m) *
      (centred N D y b * centred N D y (b + m)) =
      centred N D x a * centred N D y b *
        ∑ m : N, centred N D x (a + m) * centred N D y (b + m) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [this, hz a b, mul_zero]

/-- `∑_{m ∈ N} W(m)² = |N| ∑ₓ ∑_m R_x(m)²`. -/
theorem sum_sq_sum_centredCorr {D : G → SignType} (hC : CrossConst N D) :
    ∑ m : N, (∑ x, centredCorr N D x x m) ^ 2 =
      (Fintype.card N : ℤ) * ∑ x, ∑ m : N, centredCorr N D x x m ^ 2 := by
  classical
  have hx : ∀ x, ∑ y, ∑ m : N, centredCorr N D x x m * centredCorr N D y y m =
      (Fintype.card N : ℤ) * ∑ m : N, centredCorr N D x x m ^ 2 := by
    intro x
    rw [← Fintype.sum_equiv (Equiv.addLeft x) (fun b => ∑ m : N,
      centredCorr N D x x m * centredCorr N D (x + b) (x + b) m) _ (fun b => rfl)]
    have hb : ∀ b, ∑ m : N, centredCorr N D x x m * centredCorr N D (x + b) (x + b) m =
        if b ∈ N then ∑ m : N, centredCorr N D x x m ^ 2 else 0 := by
      intro b
      split_ifs with h
      · simp only [centredCorr_add_self D x h, sq]
      · exact sum_centredCorr_mul_eq_zero hC (by simpa using h)
    simp only [hb]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    congr 1
    rw [Fintype.card_subtype]
  simp only [sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm, hx x]
  simp only [sq]

theorem sum_sq_sign_le (D : G → SignType) (x : G) :
    ∑ a : N, (D (x + a) : ℤ) * D (x + a) ≤ Fintype.card N := by
  calc ∑ a : N, (D (x + a) : ℤ) * D (x + a) ≤ ∑ _a : N, (1 : ℤ) :=
        Finset.sum_le_sum fun a _ => by cases D (x + a) <;> simp
    _ = Fintype.card N := by simp

theorem centredCorr_zero_nonneg (D : G → SignType) (x : G) : 0 ≤ centredCorr N D x x 0 := by
  simp only [centredCorr, add_zero]
  exact Finset.sum_nonneg fun a _ => mul_self_nonneg _

theorem centredCorr_zero_le (D : G → SignType) (x : G) :
    centredCorr N D x x 0 ≤ (Fintype.card N : ℤ) ^ 3 := by
  rw [centredCorr_eq D x x N.zero_mem]
  simp only [add_zero]
  have h1 := sum_sq_sign_le (N := N) D x
  have h2 : 0 ≤ (Fintype.card N : ℤ) * cosetSum N D x * cosetSum N D x := by
    rw [mul_assoc]; exact mul_nonneg (by positivity) (mul_self_nonneg _)
  have h3 : (0 : ℤ) ≤ (Fintype.card N : ℤ) ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 h3]

theorem abs_centredCorr_le (D : G → SignType) (x : G) {m : G} (hm : m ∈ N) :
    |centredCorr N D x x m| ≤ centredCorr N D x x 0 := by
  have hs : ∑ a : N, centred N D x (a + m) * centred N D x (a + m) =
      ∑ a : N, centred N D x a * centred N D x a := by
    rw [← sum_add_left_mem (fun a => centred N D x a * centred N D x a) hm]
    exact Finset.sum_congr rfl fun a _ => by rw [add_comm]
  have h0 : centredCorr N D x x 0 = ∑ a : N, centred N D x a * centred N D x a := by
    simp only [centredCorr, add_zero]
  rw [abs_le, h0]
  constructor
  · have : ∑ a : N, -(centred N D x a * centred N D x (a + m)) * 2 ≤
        ∑ a : N, (centred N D x a * centred N D x a +
          centred N D x (a + m) * centred N D x (a + m)) :=
      Finset.sum_le_sum fun a _ => by
        nlinarith [sq_nonneg (centred N D x a + centred N D x (a + m))]
    rw [Finset.sum_add_distrib, hs, ← Finset.sum_mul, Finset.sum_neg_distrib] at this
    simp only [centredCorr]
    linarith
  · have : ∑ a : N, centred N D x a * centred N D x (a + m) * 2 ≤
        ∑ a : N, (centred N D x a * centred N D x a +
          centred N D x (a + m) * centred N D x (a + m)) :=
      Finset.sum_le_sum fun a _ => by
        nlinarith [sq_nonneg (centred N D x a - centred N D x (a + m))]
    rw [Finset.sum_add_distrib, hs, ← Finset.sum_mul] at this
    simp only [centredCorr]
    linarith

/-- `∑ₓ R_x(m) = |N|³ A(m) − |N| ∑ₓ σ(x)²` on `N`. -/
theorem sum_centredCorr_self (D : G → SignType) {m : G} (hm : m ∈ N) :
    ∑ x, centredCorr N D x x m = (Fintype.card N : ℤ) ^ 3 * ∑ x, (D x : ℤ) * D (x + m) -
      (Fintype.card N : ℤ) * ∑ x, cosetSum N D x * cosetSum N D x := by
  simp only [centredCorr_eq D _ _ hm, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_assoc]
  rw [sum_sum_add (N := N) (fun x => (D x : ℤ) * D (x + m))]
  ring

theorem sum_mul_self_eq {K : Type*} [Fintype K] (D : K → SignType) :
    ∑ x, (D x : ℤ) * D x = ((univ.filter fun x => D x ≠ 0).card : ℤ) := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  exact Finset.sum_congr rfl fun x _ => by cases D x <;> simp

/-- **`n ≤ |N|²`.** An SDS (v, k, λ) cross-constant over a subgroup `N ≠ 0` has
`k − λ ≤ |N|²`. -/
theorem sub_le_card_sq {k : ℕ} {lam : ℤ} {D : G → SignType} (hD : IsSDS k lam D)
    (hC : CrossConst N D) (hN : N ≠ ⊥) : (k : ℤ) - lam ≤ (Fintype.card N : ℤ) ^ 2 := by
  classical
  set c : ℤ := (Fintype.card N : ℤ) with hc
  have hc2 : 2 ≤ c := by
    have := (AddSubgroup.one_lt_card_iff_ne_bot N).2 hN
    rw [Nat.card_eq_fintype_card] at this
    omega
  set n : ℤ := (k : ℤ) - lam
  set s : ℤ := ∑ x, cosetSum N D x * cosetSum N D x
  set W : G → ℤ := fun m => ∑ x, centredCorr N D x x m
  have hA0 : ∑ x, (D x : ℤ) * D (x + 0) = k := by
    simp only [add_zero, sum_mul_self_eq, hD.1]
  have hW : ∀ m : N, W m = (c ^ 3 * lam - c * s) + c ^ 3 * n * (if m = 0 then 1 else 0) := by
    intro m
    simp only [W]
    rw [sum_centredCorr_self D m.2]
    split_ifs with h
    · subst h
      simp only [AddSubgroup.coe_zero] at hA0 ⊢
      rw [hA0]; ring
    · have hm0 : (m : G) ≠ 0 := by simpa using h
      rw [hD.2 m hm0]; ring
  set α := c ^ 3 * lam - c * s
  set β := c ^ 3 * n
  have hsum : c * α + β = 0 := by
    have h := Finset.sum_congr rfl (fun m (_ : m ∈ (univ : Finset N)) => hW m)
    rw [show ∑ m : N, W m = 0 by
      simp only [W]; rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun x _ =>
        sum_centredCorr D x x] at h
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq' univ (0 : N),
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    simp only [Finset.mem_univ, ↓reduceIte, mul_one] at h
    linarith
  have hsq : ∑ m : N, W m ^ 2 = c * α ^ 2 + 2 * α * β + β ^ 2 := by
    have e : ∀ m : N, W m ^ 2 =
        α ^ 2 + (2 * α * β + β ^ 2) * (if m = 0 then 1 else 0) := by
      intro m
      rw [hW m]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun m _ => e m, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq' univ (0 : N), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [Finset.mem_univ, ↓reduceIte, mul_one, ← hc]
    ring
  have hle : ∑ m : N, W m ^ 2 ≤ c ^ 5 * W 0 := by
    simp only [W]
    rw [sum_sq_sum_centredCorr hC, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have hR0 := centredCorr_zero_nonneg (N := N) D x
    have hR3 := centredCorr_zero_le (N := N) D x
    have hm : ∀ m : N, centredCorr N D x x m ^ 2 ≤ c ^ 3 * centredCorr N D x x 0 := by
      intro m
      have h := abs_le.1 (abs_centredCorr_le (N := N) D x m.2)
      nlinarith [mul_le_mul_of_nonneg_right hR3 hR0]
    calc c * ∑ m : N, centredCorr N D x x m ^ 2
        ≤ c * ∑ _m : N, c ^ 3 * centredCorr N D x x 0 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => hm m) (by positivity)
      _ = c ^ 5 * centredCorr N D x x 0 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hc]; ring
  have hW0 : W 0 = α + β := by
    have := hW 0
    simp only [↓reduceIte, mul_one, AddSubgroup.coe_zero] at this
    exact this
  rw [hsq, hW0] at hle
  have hα : α = -(c ^ 2 * n) := by
    have : c * (α + c ^ 2 * n) = 0 := by rw [← hsum]; ring
    have := (mul_eq_zero.1 this).resolve_left (by omega)
    linarith
  rw [hα] at hle
  have key : c ^ 5 * (c - 1) * n * (n - c ^ 2) ≤ 0 := by nlinarith [hle]
  by_contra hcon
  push Not at hcon
  have hn : 0 < n := by nlinarith
  have : 0 < c ^ 5 * (c - 1) * n * (n - c ^ 2) := by
    apply mul_pos (mul_pos (mul_pos (by positivity) (by linarith)) hn) (by linarith)
  linarith

end Transfer
end SignedDifferenceSets

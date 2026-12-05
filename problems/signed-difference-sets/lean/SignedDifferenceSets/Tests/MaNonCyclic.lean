module

public import SignedDifferenceSets.Tests.Statement
public import SignedDifferenceSets.Contraction

/-!
# Ma's lemma needs a cyclic Sylow subgroup (C110)

The `(9, 8, −1)` SDS `sds981` on `ℤ₃²` has `n = 9 = 3²` (`b = 1`) and `χ(D) = ±3ω^i` for every
nontrivial character (`sds981_chi`), so `3 ∣ χ(D)`. Yet the conclusion of Ma's lemma
(`General.ma_dvd_contract_sub`) with the non-cyclic `H = G = ℤ₃²` in place of `ℤ_{p^j} × K` fails:
for every `u ≠ 0` (each of the four subgroups of order 3) some `h` has `3 ∤ a(h + u) − a(h)`
(`sds981_ma_noncyclic_fails`), and every coset of `⟨u⟩` carries values not congruent mod 3
(`sds981_not_modEq_on_coset`). It is still of Ma and Schmidt's summed form: a signed sum of
shifted indicators of the four subgroups (`sds981_eq_subgroup_sum`).
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.MaNonCyclic

/-- `n = k − λ = 9` is divisible by `3²`: Ma's hypothesis with `p = 3`, `b = 1`. -/
theorem sds981_sq_dvd : (3 : ℤ) ^ 2 ∣ (8 : ℤ) - (-1) := by decide

/-- The coset sums of `sds981` on `H = G` (fibres of size 1) are its values. -/
theorem contract_id_sds981 (h : ZMod 3 × ZMod 3) :
    contract (AddMonoidHom.id _) sds981 h = (sds981 h : ℤ) := by
  simp [contract, Finset.filter_eq']

/-- Ma's conclusion `3^b ∣ a(h + u) − a(h)` (`b = 1`, `a` the coset sums on `H = G = ℤ₃²`) fails for
every `u ≠ 0`. -/
theorem sds981_ma_noncyclic_fails (u : ZMod 3 × ZMod 3) (hu : u ≠ 0) :
    ¬ ∀ h, (3 : ℤ) ^ 1 ∣
      contract (AddMonoidHom.id _) sds981 (h + u) - contract (AddMonoidHom.id _) sds981 h := by
  simp only [contract_id_sds981]
  revert u
  decide +kernel

/-- `P = ⟨(1, 0)⟩`: some `x` has `D(x + u) ≢ D(x) (mod 3)`. -/
theorem sds981_exists_not_modEq_10 :
    ∃ x, ¬ (sds981 (x + (1, 0)) : ℤ) ≡ sds981 x [ZMOD 3] := by decide +kernel

/-- `P = ⟨(0, 1)⟩`. -/
theorem sds981_exists_not_modEq_01 :
    ∃ x, ¬ (sds981 (x + (0, 1)) : ℤ) ≡ sds981 x [ZMOD 3] := by decide +kernel

/-- `P = ⟨(1, 1)⟩`. -/
theorem sds981_exists_not_modEq_11 :
    ∃ x, ¬ (sds981 (x + (1, 1)) : ℤ) ≡ sds981 x [ZMOD 3] := by decide +kernel

/-- `P = ⟨(1, 2)⟩`. -/
theorem sds981_exists_not_modEq_12 :
    ∃ x, ¬ (sds981 (x + (1, 2)) : ℤ) ≡ sds981 x [ZMOD 3] := by decide +kernel

/-- Every coset `x + ⟨u⟩` of every subgroup of order 3 carries a value not congruent to `D(x)`
mod 3, so no form `D = 3X₁ + PX₂` exists. -/
theorem sds981_not_modEq_on_coset :
    ∀ u : ZMod 3 × ZMod 3, u ≠ 0 → ∀ x, ∃ m : ZMod 3,
      ¬ (sds981 (x + m • u) : ℤ) ≡ sds981 x [ZMOD 3] := by
  decide +kernel

/-- The group-ring element `⟨u⟩ · [x]`: the indicator of the coset `x + ⟨u⟩ = {x + m • u}`. -/
def shiftedSubgroup (u x : ZMod 3 × ZMod 3) (y : ZMod 3 × ZMod 3) : ℤ :=
  if ∃ m : ZMod 3, y = x + m • u then 1 else 0

/-- Ma and Schmidt's form holds for `sds981`:
`D = ⟨(0,1)⟩[(2,0)] + ⟨(1,0)⟩[(0,2)] − ⟨(1,1)⟩[(2,2)] − ⟨(1,2)⟩[(2,2)]`. -/
theorem sds981_eq_subgroup_sum (y : ZMod 3 × ZMod 3) :
    (sds981 y : ℤ) = shiftedSubgroup (0, 1) (2, 0) y + shiftedSubgroup (1, 0) (0, 2) y -
      shiftedSubgroup (1, 1) (2, 2) y - shiftedSubgroup (1, 2) (2, 2) y := by
  revert y
  decide +kernel

/-! ## `χ(D) = ±3ω^i`

Characters of `ℤ₃²` into a commutative ring `R` with `ω² + ω + 1 = 0`; `ω^r` is reduced to
`cA r + cB r · ω`, so `χ(f)` has integer coordinates `chiA`, `chiB`, which `decide` evaluates. -/

/-- The character `x ↦ ω^(s₁x₁ + s₂x₂)` of `ℤ₃²` applied to `f`. -/
def chi {R : Type*} [CommRing R] (ω : R) (s : ZMod 3 × ZMod 3) (f : ZMod 3 × ZMod 3 → ℤ) : R :=
  ∑ x, (f x : R) * ω ^ (s.1.val * x.1.val + s.2.val * x.2.val)

/-- The `1`-coordinate of `ω^r` in the basis `1, ω`. -/
def cA (r : ℕ) : ℤ := if r % 3 = 0 then 1 else if r % 3 = 1 then 0 else -1

/-- The `ω`-coordinate of `ω^r`. -/
def cB (r : ℕ) : ℤ := if r % 3 = 0 then 0 else if r % 3 = 1 then 1 else -1

/-- The `1`-coordinate of `chi ω s f`. -/
def chiA (s : ZMod 3 × ZMod 3) (f : ZMod 3 × ZMod 3 → ℤ) : ℤ :=
  ∑ x, f x * cA (s.1.val * x.1.val + s.2.val * x.2.val)

/-- The `ω`-coordinate of `chi ω s f`. -/
def chiB (s : ZMod 3 × ZMod 3) (f : ZMod 3 × ZMod 3 → ℤ) : ℤ :=
  ∑ x, f x * cB (s.1.val * x.1.val + s.2.val * x.2.val)

theorem pow_eq_cA_add_cB {R : Type*} [CommRing R] {ω : R} (hω : ω ^ 2 + ω + 1 = 0) (r : ℕ) :
    ω ^ r = (cA r : R) + (cB r : R) * ω := by
  have h3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have hr : ω ^ r = ω ^ (r % 3) := by
    conv_lhs => rw [← Nat.div_add_mod r 3]
    rw [pow_add, pow_mul, h3, one_pow, one_mul]
  rw [hr, cA, cB]
  obtain h | h | h : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
  all_goals rw [h]; norm_num
  linear_combination hω

theorem chi_eq {R : Type*} [CommRing R] {ω : R} (hω : ω ^ 2 + ω + 1 = 0)
    (s : ZMod 3 × ZMod 3) (f : ZMod 3 × ZMod 3 → ℤ) :
    chi ω s f = (chiA s f : R) + (chiB s f : R) * ω := by
  rw [chi, chiA, chiB]
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [pow_eq_cA_add_cB hω]
  ring

/-- The coordinates of `χ(D)`: `±3` times those of some `ω^i`. -/
theorem sds981_chiAB : ∀ s : ZMod 3 × ZMod 3, s ≠ 0 → ∃ i : Fin 3,
    (chiA s (fun x => sds981 x) = 3 * cA i ∧ chiB s (fun x => sds981 x) = 3 * cB i) ∨
      (chiA s (fun x => sds981 x) = -(3 * cA i) ∧ chiB s (fun x => sds981 x) = -(3 * cB i)) := by
  decide +kernel

/-- `χ(D) = ±3ω^i` for every nontrivial character `χ` of `ℤ₃²`, in any commutative ring with
`ω² + ω + 1 = 0`. -/
theorem sds981_chi {R : Type*} [CommRing R] {ω : R} (hω : ω ^ 2 + ω + 1 = 0)
    (s : ZMod 3 × ZMod 3) (hs : s ≠ 0) : ∃ i : ℕ, i < 3 ∧
      (chi ω s (fun x => sds981 x) = 3 * ω ^ i ∨ chi ω s (fun x => sds981 x) = -(3 * ω ^ i)) := by
  obtain ⟨i, h | h⟩ := sds981_chiAB s hs
  · refine ⟨i, i.isLt, Or.inl ?_⟩
    rw [chi_eq hω, pow_eq_cA_add_cB hω, h.1, h.2]
    push_cast
    ring
  · refine ⟨i, i.isLt, Or.inr ?_⟩
    rw [chi_eq hω, pow_eq_cA_add_cB hω, h.1, h.2]
    push_cast
    ring

/-- `3 ∣ χ(D)` for every nontrivial `χ`: the quotient `±ω^i` lies in `ℤ[ω]`. -/
theorem sds981_three_dvd_chi {R : Type*} [CommRing R] {ω : R} (hω : ω ^ 2 + ω + 1 = 0)
    (s : ZMod 3 × ZMod 3) (hs : s ≠ 0) :
    ∃ i : ℕ, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ chi ω s (fun x => sds981 x) = 3 * ((ε : R) * ω ^ i) := by
  obtain ⟨i, -, h | h⟩ := sds981_chi hω s hs
  · exact ⟨i, 1, Or.inl rfl, by rw [h]; push_cast; ring⟩
  · exact ⟨i, -1, Or.inr rfl, by rw [h]; push_cast; ring⟩

end SignedDifferenceSets.Tests.MaNonCyclic

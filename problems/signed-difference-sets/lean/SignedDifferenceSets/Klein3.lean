module

public import SignedDifferenceSets.KleinJoin

/-!
# The real level on a `C₂³ × V` quotient (G2 round 3, Angle 3 on `Z2³`, R87)

`KleinJoin` with three characters: `ψ : G →+ H` with fibres of size `8c` and
`ε₁, ε₂, ε₃ : G →+ ZMod 2`, independent on `ker ψ`. The contraction `X₀` and the seven twists
`X_τ` (by `ch τ = Σ τᵢ εᵢ`, `τ = 1, …, 7` in binary) give the coset sums of
`Φ = (ε₁, ε₂, ε₃, ψ)`: `Σ_τ (−1)^{τ·e} X_τ = 8 · contract Φ D (e, ·)` (`combo8_eq`), so each of
the eight combinations is `≡ 0 (mod 8)` and at most `8c` in size (`full8_channels`). Each `X_τ`
is, up to sign, a translate of an entry of the lists `KleinJoin` uses (C10;
`exists_translate_fixed_twist`). `join3` runs over the signed translates, pruned by the Klein
subgroups `{0, 1, 2, 3}`, `{0, 1, 4, 5}`, `{0, 2, 4, 6}`, `{0, 3, 4, 7}` (`KleinJoin.fullPt` at
`2c`, buckets by residues mod 4); when it finds no choice there is no SDS
(`false_of_klein3`; rows `not_hasSDS_of_klein3Row`).
-/

@[expose] public section

namespace SignedDifferenceSets

namespace Klein3

open CosetSearch OrbitSearch KleinTomography KleinJoin

/-! ### Points -/

/-- The eight combinations `Σ_τ (−1)^{τ·e} x_τ` are `≡ 0 (mod 8)` and in `[−8C, 8C]`. -/
def full8 (C x0 x1 x2 x3 x4 x5 x6 x7 : ℤ) : Bool :=
  decide (
    (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7) % 8 = 0 ∧
    (x0 - x1 + x2 - x3 + x4 - x5 + x6 - x7) % 8 = 0 ∧
    (x0 + x1 - x2 - x3 + x4 + x5 - x6 - x7) % 8 = 0 ∧
    (x0 - x1 - x2 + x3 + x4 - x5 - x6 + x7) % 8 = 0 ∧
    (x0 + x1 + x2 + x3 - x4 - x5 - x6 - x7) % 8 = 0 ∧
    (x0 - x1 + x2 - x3 - x4 + x5 - x6 + x7) % 8 = 0 ∧
    (x0 + x1 - x2 - x3 - x4 - x5 + x6 + x7) % 8 = 0 ∧
    (x0 - x1 - x2 + x3 - x4 + x5 + x6 - x7) % 8 = 0 ∧
    -(8 * C) ≤ x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 ∧
    x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 ≤ 8 * C ∧
    -(8 * C) ≤ x0 - x1 + x2 - x3 + x4 - x5 + x6 - x7 ∧
    x0 - x1 + x2 - x3 + x4 - x5 + x6 - x7 ≤ 8 * C ∧
    -(8 * C) ≤ x0 + x1 - x2 - x3 + x4 + x5 - x6 - x7 ∧
    x0 + x1 - x2 - x3 + x4 + x5 - x6 - x7 ≤ 8 * C ∧
    -(8 * C) ≤ x0 - x1 - x2 + x3 + x4 - x5 - x6 + x7 ∧
    x0 - x1 - x2 + x3 + x4 - x5 - x6 + x7 ≤ 8 * C ∧
    -(8 * C) ≤ x0 + x1 + x2 + x3 - x4 - x5 - x6 - x7 ∧
    x0 + x1 + x2 + x3 - x4 - x5 - x6 - x7 ≤ 8 * C ∧
    -(8 * C) ≤ x0 - x1 + x2 - x3 - x4 + x5 - x6 + x7 ∧
    x0 - x1 + x2 - x3 - x4 + x5 - x6 + x7 ≤ 8 * C ∧
    -(8 * C) ≤ x0 + x1 - x2 - x3 - x4 - x5 + x6 + x7 ∧
    x0 + x1 - x2 - x3 - x4 - x5 + x6 + x7 ≤ 8 * C ∧
    -(8 * C) ≤ x0 - x1 - x2 + x3 - x4 + x5 + x6 - x7 ∧
    x0 - x1 - x2 + x3 - x4 + x5 + x6 - x7 ≤ 8 * C)

/-- The four Klein subgroups the search uses, from `full8`. -/
theorem klein_of_full8 {C x0 x1 x2 x3 x4 x5 x6 x7 : ℤ}
    (h : full8 C x0 x1 x2 x3 x4 x5 x6 x7 = true) :
    fullPt (2 * C) x0 x1 x2 x3 = true ∧ fullPt (2 * C) x0 x1 x4 x5 = true ∧
      fullPt (2 * C) x0 x2 x4 x6 = true ∧ fullPt (2 * C) x0 x3 x4 x7 = true := by
  simp only [full8, fullPt, decide_eq_true_eq] at h ⊢
  omega

theorem full8_sign {C x0 x1 x2 x3 x4 x5 x6 x7 σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    full8 C (σ * x0) (σ * x1) (σ * x2) (σ * x3) (σ * x4) (σ * x5) (σ * x6) (σ * x7) =
      full8 C x0 x1 x2 x3 x4 x5 x6 x7 := by
  rcases hσ with rfl | rfl
  · simp only [one_mul]
  · simp only [full8, neg_one_mul]
    exact decide_eq_decide.2 (by omega)

/-! ### The search -/

/-- `fullPt` at every point `0, …, v − 1` of four vectors. -/
def kl (C : ℤ) (v : ℕ) (a b c d : List ℤ) : Bool :=
  (List.range v).all fun y => fullPt C (a.getD y 0) (b.getD y 0) (c.getD y 0) (d.getD y 0)

/-- `full8` at every point of eight vectors. -/
def f8 (C : ℤ) (v : ℕ) (x0 x1 x2 x3 x4 x5 x6 x7 : List ℤ) : Bool :=
  (List.range v).all fun y => full8 C (x0.getD y 0) (x1.getD y 0) (x2.getD y 0) (x3.getD y 0)
    (x4.getD y 0) (x5.getD y 0) (x6.getD y 0) (x7.getD y 0)

/-- The residues mod 4 of a vector. -/
def keyV (v : ℕ) (d : List ℤ) : List ℤ := (List.range v).map fun y => d.getD y 0 % 4

/-- The residues the fourth vector of a Klein subgroup needs. -/
def needV (v : ℕ) (e a b : List ℤ) : List ℤ :=
  (List.range v).map fun y => (-(e.getD y 0 + a.getD y 0 + b.getD y 0)) % 4

theorem keyV_eq_needV {C : ℤ} {v : ℕ} {e a b d : List ℤ} (h : kl C v e a b d = true) :
    keyV v d = needV v e a b := by
  simp only [kl, List.all_eq_true, List.mem_range] at h
  refine List.map_congr_left fun y hy => ?_
  have := h y (List.mem_range.1 hy)
  simp only [fullPt, decide_eq_true_eq] at this
  omega

/-- A residue vector as one number (base 4), for cheap bucket lookups. -/
def code (l : List ℤ) : ℕ := l.foldr (fun x acc => x.toNat + 4 * acc) 0

/-- The bucket of the residue code `r`. -/
def bucketN (Bk : List (ℕ × List (List ℤ))) (r : ℕ) : List (List ℤ) := (Bk.lookup r).getD []

/-- Every element of `A` is in the bucket of its residues. -/
def bucketsOK (v : ℕ) (A : List (List ℤ)) (Bk : List (ℕ × List (List ℤ))) : Bool :=
  A.all fun a => (bucketN Bk (code (keyV v a))).contains a

/-- The join for one contraction vector `E₀`, the first candidate running over `O`. -/
def join3O (c : ℤ) (v : ℕ) (E₀ : List ℤ) (O A : List (List ℤ))
    (Bk : List (ℕ × List (List ℤ))) : Bool :=
  O.all fun a₁ => A.all fun a₂ =>
    (bucketN Bk (code (needV v E₀ a₁ a₂))).all fun a₃ => !kl (2 * c) v E₀ a₁ a₂ a₃ ||
      A.all fun a₄ =>
        (bucketN Bk (code (needV v E₀ a₁ a₄))).all fun a₅ => !kl (2 * c) v E₀ a₁ a₄ a₅ ||
          (bucketN Bk (code (needV v E₀ a₂ a₄))).all fun a₆ => !kl (2 * c) v E₀ a₂ a₄ a₆ ||
            (bucketN Bk (code (needV v E₀ a₃ a₄))).all fun a₇ => !kl (2 * c) v E₀ a₃ a₄ a₇ ||
              !f8 c v E₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇

theorem join3O_drop_step {c : ℤ} {v : ℕ} {E₀ : List ℤ} {O A : List (List ℤ)}
    {Bk : List (ℕ × List (List ℤ))} {n w : ℕ}
    (h1 : join3O c v E₀ ((O.drop n).take w) A Bk = true)
    (h2 : join3O c v E₀ (O.drop (n + w)) A Bk = true) : join3O c v E₀ (O.drop n) A Bk = true := by
  have e : (O.drop n).drop w = O.drop (n + w) := by simp [List.drop_drop]
  rw [← List.take_append_drop w (O.drop n), e]
  simp only [join3O, List.all_append, Bool.and_eq_true] at h1 h2 ⊢
  exact ⟨h1, h2⟩

/-- The whole check for one contraction vector. -/
def join3 (c : ℤ) (v : ℕ) (E₀ : List ℤ) (A : List (List ℤ))
    (Bk : List (ℕ × List (List ℤ))) : Bool :=
  bucketsOK v A Bk && join3O c v E₀ (A.drop 0) A Bk

/-- `join3` is sound: no choice in `A` meets `full8` at every point. -/
theorem false_of_join3 {c : ℤ} {v : ℕ} {E₀ : List ℤ} {A : List (List ℤ)}
    {Bk : List (ℕ × List (List ℤ))} (hj : join3 c v E₀ A Bk = true)
    {a₁ a₂ a₃ a₄ a₅ a₆ a₇ : List ℤ} (h₁ : a₁ ∈ A) (h₂ : a₂ ∈ A) (h₃ : a₃ ∈ A) (h₄ : a₄ ∈ A)
    (h₅ : a₅ ∈ A) (h₆ : a₆ ∈ A) (h₇ : a₇ ∈ A) (hf : f8 c v E₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ = true) :
    False := by
  simp only [join3, Bool.and_eq_true, List.drop_zero] at hj
  obtain ⟨hb, hj⟩ := hj
  simp only [bucketsOK, List.all_eq_true, List.contains_iff_mem] at hb
  have hk : kl (2 * c) v E₀ a₁ a₂ a₃ = true ∧ kl (2 * c) v E₀ a₁ a₄ a₅ = true ∧
      kl (2 * c) v E₀ a₂ a₄ a₆ = true ∧ kl (2 * c) v E₀ a₃ a₄ a₇ = true := by
    simp only [f8, List.all_eq_true] at hf
    simp only [kl, List.all_eq_true]
    exact ⟨fun y hy => (klein_of_full8 (hf y hy)).1, fun y hy => (klein_of_full8 (hf y hy)).2.1,
      fun y hy => (klein_of_full8 (hf y hy)).2.2.1, fun y hy => (klein_of_full8 (hf y hy)).2.2.2⟩
  obtain ⟨k₃, k₅, k₆, k₇⟩ := hk
  have m₃ := congrArg code (keyV_eq_needV k₃) ▸ hb a₃ h₃
  have m₅ := congrArg code (keyV_eq_needV k₅) ▸ hb a₅ h₅
  have m₆ := congrArg code (keyV_eq_needV k₆) ▸ hb a₆ h₆
  have m₇ := congrArg code (keyV_eq_needV k₇) ▸ hb a₇ h₇
  simp only [join3O, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hj
  rcases hj a₁ h₁ a₂ h₂ a₃ m₃ with h | h
  · rw [k₃] at h; exact absurd h (by decide)
  rcases h a₄ h₄ a₅ m₅ with h | h
  · rw [k₅] at h; exact absurd h (by decide)
  rcases h a₆ m₆ with h | h
  · rw [k₆] at h; exact absurd h (by decide)
  rcases h a₇ m₇ with h | h
  · rw [k₇] at h; exact absurd h (by decide)
  · rw [hf] at h; exact absurd h (by decide)

/-! ### The coset sums of `Φ = (ε₁, ε₂, ε₃, ψ)` -/

section Group

variable {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
  [DecidableEq H]

/-- The character `Σ τᵢ εᵢ` for `τ = 1, …, 7` in binary. -/
def ch (ε₁ ε₂ ε₃ : G →+ ZMod 2) : ℕ → G →+ ZMod 2
  | 1 => ε₁
  | 2 => ε₂
  | 3 => ε₁ + ε₂
  | 4 => ε₃
  | 5 => ε₁ + ε₃
  | 6 => ε₂ + ε₃
  | _ => ε₁ + ε₂ + ε₃

theorem weight8_eq (e₁ e₂ e₃ a b c : ZMod 2) :
    1 + bitSign e₁ * bitSign a + bitSign e₂ * bitSign b + bitSign (e₁ + e₂) * bitSign (a + b) +
      bitSign e₃ * bitSign c + bitSign (e₁ + e₃) * bitSign (a + c) +
      bitSign (e₂ + e₃) * bitSign (b + c) + bitSign (e₁ + e₂ + e₃) * bitSign (a + b + c) =
      if a = e₁ ∧ b = e₂ ∧ c = e₃ then 8 else 0 := by
  revert e₁ e₂ e₃ a b c
  decide

/-- The contraction of `Φ`. -/
abbrev phi (ε₁ ε₂ ε₃ : G →+ ZMod 2) (ψ : G →+ H) : G →+ ZMod 2 × ZMod 2 × ZMod 2 × H :=
  ε₁.prod (ε₂.prod (ε₃.prod ψ))

omit [Fintype H] in
/-- `Σ_τ (−1)^{τ·e} X_τ = 8 · contract Φ D (e, z)`. -/
theorem combo8_eq (ε₁ ε₂ ε₃ : G →+ ZMod 2) (ψ : G →+ H) (D : G → SignType) (z : H)
    (e₁ e₂ e₃ : ZMod 2) :
    contract ψ D z + bitSign e₁ * twist (ch ε₁ ε₂ ε₃ 1) ψ D z +
        bitSign e₂ * twist (ch ε₁ ε₂ ε₃ 2) ψ D z +
        bitSign (e₁ + e₂) * twist (ch ε₁ ε₂ ε₃ 3) ψ D z +
        bitSign e₃ * twist (ch ε₁ ε₂ ε₃ 4) ψ D z +
        bitSign (e₁ + e₃) * twist (ch ε₁ ε₂ ε₃ 5) ψ D z +
        bitSign (e₂ + e₃) * twist (ch ε₁ ε₂ ε₃ 6) ψ D z +
        bitSign (e₁ + e₂ + e₃) * twist (ch ε₁ ε₂ ε₃ 7) ψ D z =
      8 * contract (phi ε₁ ε₂ ε₃ ψ) D (e₁, e₂, e₃, z) := by
  classical
  have e : contract ψ D z + bitSign e₁ * twist (ch ε₁ ε₂ ε₃ 1) ψ D z +
        bitSign e₂ * twist (ch ε₁ ε₂ ε₃ 2) ψ D z +
        bitSign (e₁ + e₂) * twist (ch ε₁ ε₂ ε₃ 3) ψ D z +
        bitSign e₃ * twist (ch ε₁ ε₂ ε₃ 4) ψ D z +
        bitSign (e₁ + e₃) * twist (ch ε₁ ε₂ ε₃ 5) ψ D z +
        bitSign (e₂ + e₃) * twist (ch ε₁ ε₂ ε₃ 6) ψ D z +
        bitSign (e₁ + e₂ + e₃) * twist (ch ε₁ ε₂ ε₃ 7) ψ D z =
      ∑ x ∈ fibre ψ z, (1 + bitSign e₁ * bitSign (ε₁ x) + bitSign e₂ * bitSign (ε₂ x) +
        bitSign (e₁ + e₂) * bitSign (ε₁ x + ε₂ x) + bitSign e₃ * bitSign (ε₃ x) +
        bitSign (e₁ + e₃) * bitSign (ε₁ x + ε₃ x) + bitSign (e₂ + e₃) * bitSign (ε₂ x + ε₃ x) +
        bitSign (e₁ + e₂ + e₃) * bitSign (ε₁ x + ε₂ x + ε₃ x)) * (D x : ℤ) := by
    simp only [ch, twist, contract, fibre, AddMonoidHom.add_apply, Finset.mul_sum, add_mul,
      one_mul, Finset.sum_add_distrib, mul_assoc]
  rw [e]
  simp only [weight8_eq, ite_mul, zero_mul]
  rw [← Finset.sum_filter, contract, Finset.mul_sum]
  refine Finset.sum_congr ?_ fun x _ => rfl
  ext x
  simp only [fibre, Finset.mem_filter, Finset.mem_univ, true_and, AddMonoidHom.prod_apply,
    Prod.mk.injEq]
  tauto

/-- At every point the contraction and the seven twists meet `full8` with `C = c`, the size of
`Φ`'s fibres. -/
theorem full8_channels (ε₁ ε₂ ε₃ : G →+ ZMod 2) (ψ : G →+ H) (D : G → SignType) {c : ℕ}
    (hΦ : Function.Surjective (phi ε₁ ε₂ ε₃ ψ))
    (hcard : Fintype.card G = c * Fintype.card (ZMod 2 × ZMod 2 × ZMod 2 × H)) (z : H) :
    full8 c (contract ψ D z) (twist (ch ε₁ ε₂ ε₃ 1) ψ D z) (twist (ch ε₁ ε₂ ε₃ 2) ψ D z)
      (twist (ch ε₁ ε₂ ε₃ 3) ψ D z) (twist (ch ε₁ ε₂ ε₃ 4) ψ D z)
      (twist (ch ε₁ ε₂ ε₃ 5) ψ D z) (twist (ch ε₁ ε₂ ε₃ 6) ψ D z)
      (twist (ch ε₁ ε₂ ε₃ 7) ψ D z) = true := by
  have hb (e₁ e₂ e₃ : ZMod 2) := abs_le.1 (abs_contract_le (phi ε₁ ε₂ ε₃ ψ) D (e₁, e₂, e₃, z))
  have hc (e₁ e₂ e₃ : ZMod 2) := combo8_eq ε₁ ε₂ ε₃ ψ D z e₁ e₂ e₃
  simp only [card_fibre_eq hΦ hcard] at hb
  have s0 : bitSign 0 = 1 := rfl
  have s1 : bitSign 1 = -1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have c000 := hc 0 0 0
  have c100 := hc 1 0 0
  have c010 := hc 0 1 0
  have c110 := hc 1 1 0
  have c001 := hc 0 0 1
  have c101 := hc 1 0 1
  have c011 := hc 0 1 1
  have c111 := hc 1 1 1
  have b000 := hb 0 0 0
  have b100 := hb 1 0 0
  have b010 := hb 0 1 0
  have b110 := hb 1 1 0
  have b001 := hb 0 0 1
  have b101 := hb 1 0 1
  have b011 := hb 0 1 1
  have b111 := hb 1 1 1
  simp only [add_zero, zero_add, h11, s0, s1, one_mul, neg_one_mul] at c000 c100 c010 c110
  simp only [add_zero, zero_add, h11, s0, s1, one_mul, neg_one_mul] at c001 c101 c011 c111
  simp only [full8, decide_eq_true_eq]
  omega

end Group

/-! ### The join on a group -/

section Join

variable {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
  [DecidableEq H] [Indexed H] {k : ℕ} {lam : ℤ} {D : G → SignType}

omit [Fintype H] [DecidableEq H] in
/-- A signed translate of an entry's vector, read at `x`. -/
theorem transl_val {t C : ℕ} {e : List ℕ} {F : H → ℤ} {b b₀ : H} {σ σ₀ : ℤ}
    (hσ : σ = 1 ∨ σ = -1)
    (hv : ∀ x : H, entryVal (Indexed.size H) (Indexed.addIdx H) t C e (Indexed.equiv x) =
      σ * F (x + b)) (x : H) :
    (transl (Indexed.size H) (Indexed.addIdx H) (vecOf (Indexed.size H) (Indexed.addIdx H) t C e)
      (Indexed.equiv (b₀ - b)) (σ₀ * σ)).getD (Indexed.equiv x) 0 = σ₀ * F (x + b₀) := by
  rw [getD_transl (Indexed.equiv x).isLt, getD_vecOf (addIdx_lt (Indexed.equiv x).isLt
    (Indexed.equiv _).isLt), ← Indexed.equiv_add, hv, show x + (b₀ - b) + b = x + b₀ by abel]
  rcases hσ with rfl | rfl <;> ring

omit [DecidableEq H] in
/-- No SDS when the lists of `cosetListCheck` hold every fixed contraction (sum `s`) and every
fixed channel of order 2 (sum `s₂ = √n`) up to sign, and `join3` finds no choice of signed
translates meeting `full8` (`ψ`'s fibres have `8c` elements, `ε₁`, `ε₂`, `ε₃` independent on
`ker ψ`). -/
theorem false_of_klein3 (hD : IsSDS k lam D) (ψ : G →+ H) (hψ : Function.Surjective ψ)
    {c : ℕ} (hcard : Fintype.card G = (8 * c) * Fintype.card H) (ε₁ ε₂ ε₃ : G →+ ZMod 2)
    {u₁ u₂ u₃ : G} (hu₁ : ψ u₁ = 0) (hu₂ : ψ u₂ = 0) (hu₃ : ψ u₃ = 0)
    (h₁₁ : ε₁ u₁ = 1) (h₂₁ : ε₂ u₁ = 0) (h₃₁ : ε₃ u₁ = 0)
    (h₁₂ : ε₁ u₂ = 0) (h₂₂ : ε₂ u₂ = 1) (h₃₂ : ε₃ u₂ = 0)
    (h₁₃ : ε₁ u₃ = 0) (h₂₃ : ε₂ u₃ = 0) (h₃₃ : ε₃ u₃ = 1)
    {n : ℕ} (hn : (n : ℤ) = k - lam) (hn0 : 0 < n)
    (hlam : 0 ≤ lam) (hcop : Nat.Coprime (Fintype.card H) n) {t : ℕ}
    (htH : Nat.Coprime t (Fintype.card H))
    (ht : ∀ p : ℕ, p.Prime → p ∣ n → ∃ f : ℕ, ∀ x : H, t • x = p ^ f • x) {s s₂ : ℤ}
    (hs : s * s = k + lam * ((8 * c : ℕ) * Fintype.card H - 1)) (hs₂ : s₂ * s₂ = n)
    {L0 L1 : List (List ℕ)}
    (hc : cosetListCheck (Indexed.size H) (Indexed.addIdx H) (8 * c) k lam t s L0 = true)
    (hx : cosetListCheck (Indexed.size H) (Indexed.addIdx H) (8 * c) n 0 t s₂ L1 = true)
    {VL0 VL1 : List (List ℤ)} {Bk : List (ℕ × List (List ℤ))}
    (hv0 : L0.map (vecOf (Indexed.size H) (Indexed.addIdx H) t (8 * c)) = VL0)
    (hv1 : L1.map (vecOf (Indexed.size H) (Indexed.addIdx H) t (8 * c)) = VL1)
    (hj : ∀ E₀ ∈ VL0, join3 c (Indexed.size H) E₀
      (cands (Indexed.size H) (Indexed.addIdx H) VL1) Bk = true) : False := by
  classical
  have hn0' : (k : ℤ) - lam ≠ 0 := by rw [← hn]; exact_mod_cast hn0.ne'
  have hcop' : IsCoprime (Fintype.card H : ℤ) ((k : ℤ) - lam) := by
    rw [← hn]; exact Nat.isCoprime_iff_coprime.2 hcop
  have ht' : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (k : ℤ) - lam → ∃ f : ℕ, ∀ x : H, t • x = p ^ f • x :=
    fun p hp hpn => ht p hp (by rw [← hn] at hpn; exact_mod_cast hpn)
  have hfib := card_fibre_eq hψ hcard
  -- the contraction
  have hda : Demands (8 * c) k lam (contract ψ D) :=
    { bound := fun h => by have := abs_contract_le ψ D h; rwa [hfib] at this
      sq := by
        have hc1 : 1 ≤ 8 * c := by
          rcases Nat.eq_zero_or_pos c with h0 | h0
          · have := (Fintype.card_pos : 0 < Fintype.card G)
            rw [hcard, h0] at this
            simp at this
          · omega
        rw [hD.contract_sq ψ, hfib 0, Nat.cast_sub hc1, Nat.cast_one]
      corr := fun g hg => by rw [hD.contract_autocorr ψ g hg, hfib]
      abs := hD.sum_abs_contract_le ψ
      parity := hD.sum_abs_contract_parity ψ }
  have hma : (k : ℤ) ≤ ∑ h, maxMarked ((8 * c : ℕ) : ℤ) (contract ψ D h) := by
    rw [← hD.sum_marked ψ]
    refine Finset.sum_le_sum fun h _ => marked_le_maxMarked _ D h ?_
    have := marked_le_card ψ D h
    rw [hfib] at this
    exact_mod_cast this
  obtain ⟨b₀, hb₀⟩ := hD.exists_translate_fixed_contract' ψ hψ hcard hn0' hcop'
  have hsa : (∑ h, contract ψ D h) * (∑ h, contract ψ D h) = s * s := by
    rw [← sq, hD.sum_contract_sq ψ hψ hcard, hs]
  obtain ⟨e₀, he₀, σ₀, hσ₀, hv₀⟩ := exists_entry hc hda hma (hb₀ t htH ht') hsa
  -- the channels
  have chan : ∀ (ε : G →+ ZMod 2) (u : G), ψ u = 0 → ε u = 1 →
      ∃ e ∈ L1, ∃ b : H, ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∀ x : H,
        entryVal (Indexed.size H) (Indexed.addIdx H) t (8 * c) e (Indexed.equiv x) =
          σ * twist ε ψ D (x + b) := by
    intro ε u hu hεu
    have hdx : Demands (8 * c) n 0 (twist ε ψ D) := twist_demands hD ε ψ hψ hcard hu hεu hn
    have hmx := twist_le_sum_maxMarked hD ε ψ hψ hcard hn hlam
    obtain ⟨b₁, hb₁⟩ := hD.exists_translate_fixed_twist ε ψ hu hεu hn0' hcop'
    have hsx : (∑ h, twist ε ψ D h) * (∑ h, twist ε ψ D h) = s₂ * s₂ := by
      rw [twist_sum_sq_of_isSDS hD ε ψ hu hεu, hs₂, hn]
    obtain ⟨e, he, σ, hσ, hxv⟩ := exists_entry hx hdx hmx (hb₁ t htH ht') hsx
    exact ⟨e, he, b₁, σ, hσ, hxv⟩
  set χ := ch ε₁ ε₂ ε₃ with hχ
  obtain ⟨e₁, he₁, b₁, σ₁, hσ₁, hv₁⟩ := chan (χ 1) u₁ hu₁ h₁₁
  obtain ⟨e₂, he₂, b₂, σ₂, hσ₂, hv₂⟩ := chan (χ 2) u₂ hu₂ h₂₂
  obtain ⟨e₃, he₃, b₃, σ₃, hσ₃, hv₃⟩ := chan (χ 3) u₁ hu₁ (by
    simp [hχ, ch, h₁₁, h₂₁])
  obtain ⟨e₄, he₄, b₄, σ₄, hσ₄, hv₄⟩ := chan (χ 4) u₃ hu₃ h₃₃
  obtain ⟨e₅, he₅, b₅, σ₅, hσ₅, hv₅⟩ := chan (χ 5) u₁ hu₁ (by
    simp [hχ, ch, h₁₁, h₃₁])
  obtain ⟨e₆, he₆, b₆, σ₆, hσ₆, hv₆⟩ := chan (χ 6) u₂ hu₂ (by
    simp [hχ, ch, h₂₂, h₃₂])
  obtain ⟨e₇, he₇, b₇, σ₇, hσ₇, hv₇⟩ := chan (χ 7) u₁ hu₁ (by
    simp [hχ, ch, h₁₁, h₂₁, h₃₁])
  -- `Φ`
  have hΦ : Function.Surjective (phi ε₁ ε₂ ε₃ ψ) := by
    rintro ⟨a, b, d, z⟩
    obtain ⟨g, rfl⟩ := hψ z
    set w := g + (a - ε₁ g).val • u₁ + (b - ε₂ g).val • u₂ + (d - ε₃ g).val • u₃
    have e1 : ε₁ w = a := by
      simp only [w, map_add, map_nsmul, h₁₁, h₁₂, h₁₃, smul_zero, add_zero, nsmul_eq_mul,
        mul_one, ZMod.natCast_zmod_val]
      ring
    have e2 : ε₂ w = b := by
      simp only [w, map_add, map_nsmul, h₂₁, h₂₂, h₂₃, smul_zero, add_zero, nsmul_eq_mul,
        mul_one, ZMod.natCast_zmod_val]
      ring
    have e3 : ε₃ w = d := by
      simp only [w, map_add, map_nsmul, h₃₁, h₃₂, h₃₃, smul_zero, add_zero, nsmul_eq_mul,
        mul_one, ZMod.natCast_zmod_val]
      ring
    have e4 : ψ w = ψ g := by
      simp only [w, map_add, map_nsmul, hu₁, hu₂, hu₃, smul_zero, add_zero]
    exact ⟨w, by simp only [phi, AddMonoidHom.prod_apply, e1, e2, e3, e4]⟩
  have hcardΦ : Fintype.card G = c * Fintype.card (ZMod 2 × ZMod 2 × ZMod 2 × H) := by
    rw [hcard, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, ZMod.card]
    ring
  have hsg : ∀ σ σ' : ℤ, (σ = 1 ∨ σ = -1) → (σ' = 1 ∨ σ' = -1) → σ * σ' = 1 ∨ σ * σ' = -1 := by
    rintro σ σ' (rfl | rfl) (rfl | rfl) <;> norm_num
  set v := Indexed.size H
  set add := Indexed.addIdx H
  set E₀ := vecOf v add t (8 * c) e₀
  have mem (e : List ℕ) (he : e ∈ L1) (b : H) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) :
      transl v add (vecOf v add t (8 * c) e) (Indexed.equiv (b₀ - b)) (σ₀ * σ) ∈
        cands v add VL1 :=
    transl_mem_cands (hv1 ▸ List.mem_map_of_mem he) (Indexed.equiv _).isLt (hsg _ _ hσ₀ hσ)
  refine false_of_join3 (hj E₀ (hv0 ▸ List.mem_map_of_mem he₀)) (mem e₁ he₁ b₁ σ₁ hσ₁)
    (mem e₂ he₂ b₂ σ₂ hσ₂) (mem e₃ he₃ b₃ σ₃ hσ₃) (mem e₄ he₄ b₄ σ₄ hσ₄) (mem e₅ he₅ b₅ σ₅ hσ₅)
    (mem e₆ he₆ b₆ σ₆ hσ₆) (mem e₇ he₇ b₇ σ₇ hσ₇) ?_
  simp only [f8, List.all_eq_true, List.mem_range]
  intro y hy
  obtain ⟨x, rfl⟩ := exists_equiv_eq hy
  rw [transl_val hσ₁ hv₁, transl_val hσ₂ hv₂, transl_val hσ₃ hv₃, transl_val hσ₄ hv₄,
    transl_val hσ₅ hv₅, transl_val hσ₆ hv₆, transl_val hσ₇ hv₇, getD_vecOf hy, hv₀,
    full8_sign hσ₀]
  exact full8_channels ε₁ ε₂ ε₃ ψ D hΦ hcardΦ (x + b₀)

end Join

end Klein3

open Klein3 KleinJoin CosetSearch

/-- The join for one contraction vector, on a group given by its factors. -/
def join3Grp (ds : List ℕ) (c : ℤ) (E₀ : List ℤ) (A : List (List ℤ))
    (Bk : List (ℕ × List (List ℤ))) : Bool :=
  onGrp ds fun v _ => join3 c v E₀ A Bk

theorem join3Grp_of {ds : List ℕ} {c : ℤ} {E₀ : List ℤ} {A : List (List ℤ)}
    {Bk : List (ℕ × List (List ℤ))} (h : ∀ d ∈ ds, 0 < d)
    (hj : join3 c (@Indexed.size (Grp ds) _ (Grp.indexed ds h)) E₀ A Bk = true) :
    join3Grp ds c E₀ A Bk = true := by
  unfold join3Grp onGrp
  split_ifs
  exact hj

/-- A row `Grp ms`, `λ ≥ 0`, with `quot ms ds` of fibre size `8c` and forms `as₁`, `as₂`, `as₃`
independent on its kernel (at `us₁`, `us₂`, `us₃`): no SDS when the lists `L0` (contraction) and
`L1` (channels) pass `cosetListCheck`, `VL0`, `VL1` are their vectors and `join3` finds no
choice for any entry of `VL0`. -/
theorem not_hasSDS_of_klein3Row {ms ds as₁ as₂ as₃ us₁ us₂ us₃ : List ℕ} {c k n t : ℕ}
    {lam s s₂ : ℤ} {L0 L1 : List (List ℕ)} {VL0 VL1 : List (List ℤ)}
    {Bk : List (ℕ × List (List ℤ))} (hdv : Dvds ds ms)
    (hF₁ : FormOk 2 as₁ ms) (hF₂ : FormOk 2 as₂ ms) (hF₃ : FormOk 2 as₃ ms)
    (hu₁ : quot ms ds hdv (Grp.ofList ms us₁) = 0) (hu₂ : quot ms ds hdv (Grp.ofList ms us₂) = 0)
    (hu₃ : quot ms ds hdv (Grp.ofList ms us₃) = 0)
    (h₁₁ : form 2 as₁ ms hF₁ (Grp.ofList ms us₁) = 1)
    (h₂₁ : form 2 as₂ ms hF₂ (Grp.ofList ms us₁) = 0)
    (h₃₁ : form 2 as₃ ms hF₃ (Grp.ofList ms us₁) = 0)
    (h₁₂ : form 2 as₁ ms hF₁ (Grp.ofList ms us₂) = 0)
    (h₂₂ : form 2 as₂ ms hF₂ (Grp.ofList ms us₂) = 1)
    (h₃₂ : form 2 as₃ ms hF₃ (Grp.ofList ms us₂) = 0)
    (h₁₃ : form 2 as₁ ms hF₁ (Grp.ofList ms us₃) = 0)
    (h₂₃ : form 2 as₂ ms hF₂ (Grp.ofList ms us₃) = 0)
    (h₃₃ : form 2 as₃ ms hF₃ (Grp.ofList ms us₃) = 1)
    (hn : (n : ℤ) = k - lam) (hlam : 0 ≤ lam) (hrow : CosetRow ms ds (8 * c) k lam t s)
    (hrow₂ : CosetRow ms ds (8 * c) n 0 t s₂)
    (hc : onGrp ds (fun v add => cosetListCheck v add (8 * c) k lam t s L0) = true)
    (hx : onGrp ds (fun v add => cosetListCheck v add (8 * c) n 0 t s₂ L1) = true)
    (hv0 : onGrp ds (fun v add => decide (L0.map (vecOf v add t (8 * c)) = VL0)) = true)
    (hv1 : onGrp ds (fun v add => decide (L1.map (vecOf v add t (8 * c)) = VL1)) = true)
    {A : List (List ℤ)} (hA : onGrp ds (fun v add => decide (cands v add VL1 = A)) = true)
    (hj : ∀ E₀ ∈ VL0, join3Grp ds c E₀ A Bk = true)
    (inst : Fintype (Grp ms)) : ¬ @HasSDS (Grp ms) _ inst k lam := by
  rintro ⟨D, hD⟩
  obtain ⟨-, hprod, -, -, -, -, hss⟩ := hrow
  obtain ⟨-, -, hn', hcop, htH, hpf, hss₂⟩ := hrow₂
  obtain ⟨hds, hc⟩ := onGrp_spec hc
  obtain ⟨hds2, hx⟩ := onGrp_spec hx
  obtain ⟨hds3, hv0⟩ := onGrp_spec hv0
  obtain ⟨hds4, hv1⟩ := onGrp_spec hv1
  obtain ⟨hds5, hA⟩ := onGrp_spec hA
  let _ : Fintype (Grp ds) := Grp.fintype ds hds
  have hφ := quot_surjective ms ds hdv
  have hcard : Fintype.card (Grp ms) = (8 * c) * Fintype.card (Grp ds) := by
    rw [Grp.card_eq, Grp.card_eq, hprod]
  have hnn : ((n : ℤ) - 0).toNat = n := by simp
  rw [hnn] at hcop hpf
  have hn0 : 0 < n := by omega
  refine @false_of_klein3 (Grp ms) (Grp ds) _ inst _ _ (Grp.indexed ds hds) k lam D hD
    (quot ms ds hdv) hφ c hcard (form 2 as₁ ms hF₁) (form 2 as₂ ms hF₂) (form 2 as₃ ms hF₃) _ _ _
    hu₁ hu₂ hu₃ h₁₁ h₂₁ h₃₁ h₁₂ h₂₂ h₃₂ h₁₃ h₂₃ h₃₃ n hn hn0 hlam
    (by rw [Grp.card_eq]; exact hcop) t (by rw [Grp.card_eq]; exact htH)
    (fun p hp hpn => ?_) s s₂ (by rw [hss, Grp.card_eq, hprod]; push_cast; ring)
    (by simpa using hss₂) L0 L1 hc hx VL0 VL1 Bk (of_decide_eq_true hv0) (of_decide_eq_true hv1)
    (fun E₀ hE => ?_)
  · obtain ⟨f, -, hf⟩ := hpf p (List.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd hn0 hpn)))
      (Nat.mod_eq_zero_of_dvd hpn) (isPrimeTD_of_prime hp)
    exact ⟨f, Grp.nsmul_eq_of_mod ds hf⟩
  · have := hj E₀ hE
    unfold join3Grp onGrp at this
    rw [dite_eq_left hds] at this
    rwa [of_decide_eq_true hA]

end SignedDifferenceSets

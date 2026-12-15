module

public import SignedDifferenceSets.EisensteinChars

/-!
# The cube rule (R92)

`H` a quotient of exponent 3 and order `3^r`, `F` the coset sums, `ψ(F) = A + Bω` with
`A² − AB + B² = n` for `ψ ≠ 0`. Suppose every such `(A + Bω)³` is `±c` or `±c̄` for one
`c = x + yω`, `3 ∤ x`, `y = 3^j u`, `3 ∤ u` (checked per row over a box). Then one sign `ε`
serves every `ψ` (`(A + Bω)³ ≡ A + B ≡ s` mod 3), and `t ψ = ±1` (cube `εc` or `εc̄`) is odd in
`ψ`. Frobenius (`F³(g) ≡ 0` mod 3 for `g ≠ 0`) and inversion give
`3^r (F³(g) − F³(−g)) = 3εy β_g` with `β_g = Σ_{t ψ = 1} B(ψ(g))` odd, so `3^(r−j) ∣ β_g`;
Parseval `3 Σ β_g² = |H| (|H| − 1)` then forces `3 · 9^(r−j) ≤ 3^r`.
For `n = p m²` (`c = m³π³`, `p = a² − ab + b²`, `j = v₃(ab(a − b)) + 1`): `r ≤ 2 j − 1`.
-/

@[expose] public section

open ComplexConjugate

namespace SignedDifferenceSets

/-! ### Frobenius: the convolution cube vanishes off `0` mod 3 -/

section Frobenius

variable {H : Type*} [AddCommGroup H] [Fintype H]

/-- `tri a b c g = Σ_{x + y + z = g} a x · b y · c z`. -/
def tri (a b c : H → ℤ) (g : H) : ℤ := ∑ x, ∑ y, a x * b y * c (g - x - y)

theorem tri_swap12 (a b c : H → ℤ) (g : H) : tri a b c g = tri b a c g := by
  unfold tri
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  rw [show g - x - y = g - y - x by abel]
  ring

theorem tri_swap23 (a b c : H → ℤ) (g : H) : tri a b c g = tri a c b g := by
  unfold tri
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Fintype.sum_equiv (Equiv.subLeft (g - x)) _ _ fun y => ?_
  simp only [Equiv.subLeft_apply]
  rw [show g - x - (g - x - y) = y by abel]
  ring

theorem tri_add_left (a a' b c : H → ℤ) (g : H) :
    tri (a + a') b c g = tri a b c g + tri a' b c g := by
  simp only [tri, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem tri_add_mid (a b b' c : H → ℤ) (g : H) :
    tri a (b + b') c g = tri a b c g + tri a b' c g := by
  simp only [tri, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem tri_add_right (a b c c' : H → ℤ) (g : H) :
    tri a b (c + c') g = tri a b c g + tri a b c' g := by
  simp only [tri, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem tri_cube_add (f f' : H → ℤ) (g : H) :
    tri (f + f') (f + f') (f + f') g =
      tri f f f g + tri f' f' f' g + 3 * (tri f f f' g + tri f f' f' g) := by
  have e1 : tri f f' f g = tri f f f' g := tri_swap23 _ _ _ _
  have e2 : tri f' f f g = tri f f f' g := (tri_swap12 _ _ _ _).trans (tri_swap23 _ _ _ _)
  have e3 : tri f' f f' g = tri f f' f' g := tri_swap12 _ _ _ _
  have e4 : tri f' f' f g = tri f f' f' g := (tri_swap23 _ _ _ _).trans (tri_swap12 _ _ _ _)
  simp only [tri_add_left, tri_add_mid, tri_add_right]
  linear_combination e1 + e2 + e3 + e4

theorem tri_single [DecidableEq H] (h3 : ∀ h : H, 3 • h = 0) (h₀ : H) (a : ℤ) {g : H}
    (hg : g ≠ 0) : tri (Pi.single h₀ a) (Pi.single h₀ a) (Pi.single h₀ a) g = 0 := by
  unfold tri
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  by_cases hx : x = h₀
  · by_cases hy : y = h₀
    · subst hx hy
      have hne : g - y - y ≠ y := by
        intro e
        apply hg
        calc g = g - y - y + y + y := by abel
          _ = 3 • y := by rw [e]; abel
          _ = 0 := h3 y
      simp [hne]
    · simp [Pi.single_apply, hy]
  · simp [Pi.single_apply, hx]

/-- Frobenius in `𝔽₃[H]`: `F³ ≡ (Σ F(h)³)·[0]` (mod 3), so `3 ∣ F³(g)` for `g ≠ 0`. -/
theorem three_dvd_tri_cube (h3 : ∀ h : H, 3 • h = 0) (f : H → ℤ) {g : H} (hg : g ≠ 0) :
    (3 : ℤ) ∣ tri f f f g := by
  classical
  have key : ∀ s : Finset H,
      (3 : ℤ) ∣ tri (fun x => if x ∈ s then f x else 0) (fun x => if x ∈ s then f x else 0)
        (fun x => if x ∈ s then f x else 0) g := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [tri]
    | @insert h₀ s hs ih =>
      have e : (fun x => if x ∈ insert h₀ s then f x else 0) =
          (fun x => if x ∈ s then f x else 0) + Pi.single h₀ (f h₀) := by
        funext x
        by_cases hx : x = h₀
        · subst hx
          simp [hs]
        · simp [Finset.mem_insert, hx]
      rw [e, tri_cube_add, tri_single h3 _ _ hg, add_zero]
      exact dvd_add ih (dvd_mul_right _ _)
  simpa using key Finset.univ

end Frobenius

/-! ### Fourier side -/

section Fourier

variable {H : Type*} [AddCommGroup H] [Fintype H]

/-- `ψ(c) = Σ_h c h · ψ h` for an integer function `c` on `H`. -/
noncomputable def charT (c : H → ℤ) (ψ : AddChar H ℂ) : ℂ := ∑ h, (c h : ℂ) * ψ h

/-- The convolution `(a ∗ b) h = Σ_x a x · b (h − x)`. -/
def conv (a b : H → ℤ) (h : H) : ℤ := ∑ x, a x * b (h - x)

theorem charT_conv (a b : H → ℤ) (ψ : AddChar H ℂ) :
    charT (conv a b) ψ = charT a ψ * charT b ψ := by
  rw [charT, charT, charT, Finset.sum_mul_sum]
  simp only [conv, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Fintype.sum_equiv (Equiv.subRight x) _ _ fun h => ?_
  simp only [Equiv.subRight_apply]
  rw [show ψ h = ψ x * ψ (h - x) by rw [← AddChar.map_add_eq_mul, add_sub_cancel]]
  ring

theorem tri_eq_conv (f : H → ℤ) (g : H) : tri f f f g = conv f (conv f f) g := by
  simp only [tri, conv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [show g - x - y = g - x - y by rfl]
  ring

theorem sum_charT_mul (c : H → ℤ) (g : H) :
    ∑ ψ : AddChar H ℂ, charT c ψ * ψ (-g) = Fintype.card H * (c g : ℂ) := by
  classical
  simp only [charT, Finset.sum_mul]
  rw [Finset.sum_comm]
  have e : ∀ h, ∑ ψ : AddChar H ℂ, (c h : ℂ) * ψ h * ψ (-g) =
      (c h : ℂ) * ∑ ψ : AddChar H ℂ, ψ (h - g) := by
    intro h
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul]
    ring
  simp only [e, AddChar.sum_apply_eq_ite, sub_eq_zero, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ g]
  simp only [Finset.mem_univ, ↓reduceIte]
  ring

/-- Inversion of the cube: `Σ_ψ ψ(f)³ ψ(−g) = |H| · F³(g)`. -/
theorem sum_charT_cube (f : H → ℤ) (g : H) :
    ∑ ψ : AddChar H ℂ, charT f ψ ^ 3 * ψ (-g) = Fintype.card H * (tri f f f g : ℂ) := by
  rw [tri_eq_conv, ← sum_charT_mul]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  rw [charT_conv, charT_conv]
  ring

end Fourier

/-! ### Eisenstein coordinates -/

/-- First coordinate of `(A + Bω)³`. -/
def cubeA (A B : ℤ) : ℤ := A ^ 3 + B ^ 3 - 3 * A * B ^ 2

/-- Second coordinate of `(A + Bω)³`. -/
def cubeB (A B : ℤ) : ℤ := 3 * A ^ 2 * B - 3 * A * B ^ 2

theorem eis_cube (A B : ℤ) :
    ((A : ℂ) + B * eisOmega) ^ 3 = cubeA A B + cubeB A B * eisOmega := by
  simp only [cubeA, cubeB]
  push_cast
  linear_combination (3 * (A : ℂ) * B ^ 2 + (B : ℂ) ^ 3 * (eisOmega - 1)) * eisOmega_sq_add

/-- `a + bω` determines `a` and `b`. -/
theorem eis_coord_inj {a b a' b' : ℤ}
    (h : (a : ℂ) + b * eisOmega = a' + b' * eisOmega) : a = a' ∧ b = b' := by
  have him := congrArg Complex.im h
  have hre := congrArg Complex.re h
  simp only [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re,
    Complex.intCast_im, Complex.intCast_re, eisOmega, zero_mul, add_zero, zero_add,
    sub_zero] at him hre
  have hs : (√3 / 2 : ℝ) ≠ 0 := by positivity
  have hb : (b : ℝ) = b' := mul_right_cancel₀ hs him
  have ha : (a : ℝ) = a' := by linarith
  exact ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩

/-- `(A + Bω)³` is `±c` or `±c̄` with `c = x + yω`. -/
def CubeIn (x y A B : ℤ) : Prop :=
  (cubeA A B = x ∧ cubeB A B = y) ∨ (cubeA A B = x - y ∧ cubeB A B = -y) ∨
    (cubeA A B = -x ∧ cubeB A B = -y) ∨ (cubeA A B = y - x ∧ cubeB A B = y)

instance (x y A B : ℤ) : Decidable (CubeIn x y A B) := by unfold CubeIn; infer_instance

theorem three_dvd_cube_sub (a : ℤ) : (3 : ℤ) ∣ a ^ 3 - a := by
  have h : ∀ b : ZMod 3, b ^ 3 - b = 0 := by decide
  have h' := (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ 3 - a) 3).1 (by push_cast; exact h _)
  exact_mod_cast h'

section Values

variable {H : Type*} [AddCommGroup H] [Finite H]

/-- Inversion in coordinates: `ψ(−h) = conj ψ(h)`. -/
theorem charEis_neg (h3 : ∀ h : H, 3 • h = 0) (ψ : AddChar H ℂ) (h : H) :
    charEisA ψ (-h) = charEisA ψ h - charEisB ψ h ∧ charEisB ψ (-h) = -charEisB ψ h := by
  have h1 : ψ h ^ 3 = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, h3, AddChar.map_zero_eq_one]
  have hn : ψ (-h) = conj (ψ h) := AddChar.map_neg_eq_conj ψ h
  rcases pow_three_cases h1 with e | e | e
  · rw [e, map_one] at hn
    simp only [charEisA, charEisB, e, hn, ↓reduceIte]
    norm_num
  · rw [e, conj_eisOmega] at hn
    simp only [charEisA, charEisB, e, hn, eisOmega_ne_one, neg_one_sub_eisOmega_ne_one,
      neg_one_sub_eisOmega_ne, ↓reduceIte]
    norm_num
  · have hc : conj (-1 - eisOmega) = eisOmega := by
      simp only [map_sub, map_neg, map_one, conj_eisOmega]
      ring
    rw [e, hc] at hn
    simp only [charEisA, charEisB, e, hn, eisOmega_ne_one, neg_one_sub_eisOmega_ne_one,
      neg_one_sub_eisOmega_ne, ↓reduceIte]
    norm_num

omit [Finite H] in
theorem charEisA_add_charEisB_mod (ψ : AddChar H ℂ) (h : H) :
    (3 : ℤ) ∣ charEisA ψ h + charEisB ψ h - 1 := by
  unfold charEisA charEisB
  split_ifs <;> norm_num

/-- `ψ(g) − ψ(−g) = B(ψ g) · (2ω + 1)`. -/
theorem char_sub_neg (h3 : ∀ h : H, 3 • h = 0) (ψ : AddChar H ℂ) (g : H) :
    ψ g - ψ (-g) = charEisB ψ g * (2 * eisOmega + 1) := by
  rw [← charEisA_add_charEisB h3 ψ g, ← charEisA_add_charEisB h3 ψ (-g),
    (charEis_neg h3 ψ g).1, (charEis_neg h3 ψ g).2]
  push_cast
  ring

/-- `ψ(g) + ψ(−g) = 2A − B`. -/
theorem char_add_neg (h3 : ∀ h : H, 3 • h = 0) (ψ : AddChar H ℂ) (g : H) :
    ψ g + ψ (-g) = ((2 * charEisA ψ g - charEisB ψ g : ℤ) : ℂ) := by
  rw [← charEisA_add_charEisB h3 ψ g, ← charEisA_add_charEisB h3 ψ (-g),
    (charEis_neg h3 ψ g).1, (charEis_neg h3 ψ g).2]
  push_cast
  ring

end Values

/-! ### The rule -/

section Rule

variable {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] {k : ℕ} {lam : ℤ}
  {D : G → SignType}

theorem charSum_eq_charT [Fintype H] [DecidableEq H] (φ : G →+ H) (D : G → SignType)
    (ψ : AddChar H ℂ) : charSum φ D ψ = charT (contract φ D) ψ := by
  rw [charSum, charT, ← Finset.sum_fiberwise Finset.univ φ]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [contract, Int.cast_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2]

theorem charSumEis_neg [Finite H] (h3 : ∀ h : H, 3 • h = 0) (φ : G →+ H) (D : G → SignType)
    (ψ : AddChar H ℂ) :
    charSumEisA φ D (-ψ) = charSumEisA φ D ψ - charSumEisB φ D ψ ∧
      charSumEisB φ D (-ψ) = -charSumEisB φ D ψ := by
  have hA : ∀ h, charEisA (-ψ) h = charEisA ψ (-h) := fun h => rfl
  have hB : ∀ h, charEisB (-ψ) h = charEisB ψ (-h) := fun h => rfl
  constructor
  · simp only [charSumEisA, charSumEisB, hA, (charEis_neg h3 ψ _).1, mul_sub,
      Finset.sum_sub_distrib]
  · simp only [charSumEisB, hB, (charEis_neg h3 ψ _).2, mul_neg, Finset.sum_neg_distrib]

/-- `|ψ ∈ s, a ψ|` sums: a sum over `-ψ` reindexed. -/
theorem sum_neg_char [Finite H] (f : AddChar H ℂ → ℂ) :
    ∑ ψ : AddChar H ℂ, f (-ψ) = ∑ ψ : AddChar H ℂ, f ψ :=
  Fintype.sum_equiv (Equiv.neg _) _ _ fun _ => rfl

/-- The cube rule: a group with a quotient `H ≅ Z₃^r` and the cube data of `n = k − λ` with
`3^r < 3 · 9^(r − j)` carries no SDS. -/
theorem IsSDS.cube_rule [Fintype H] (hD : IsSDS k lam D) {φ : G →+ H}
    (hφ : Function.Surjective φ) (h3 : ∀ h : H, 3 • h = 0) {r j : ℕ}
    (hcard : Fintype.card H = 3 ^ r) (hj : 1 ≤ j) (hjr : j ≤ r) {x u : ℤ}
    (hx : ¬ (3 : ℤ) ∣ x) (hu : Int.gcd u 3 = 1)
    (hcube : ∀ A B : ℤ, A ^ 2 - A * B + B ^ 2 = k - lam → CubeIn x (3 ^ j * u) A B)
    (hr : 3 ^ r < 3 * 9 ^ (r - j)) : False := by
  classical
  set y : ℤ := 3 ^ j * u with hy
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  have hy0 : y ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hu0
  have h3y : (3 : ℤ) ∣ y := Dvd.dvd.mul_right (dvd_pow_self 3 (by omega)) u
  set s : ℤ := ∑ x, (D x : ℤ) with hs
  set A := charSumEisA φ D with hA
  set B := charSumEisB φ D with hB
  set Z := charSum φ D with hZ
  -- the cube is `≡ s` mod 3
  have hcA : ∀ ψ, (3 : ℤ) ∣ cubeA (A ψ) (B ψ) - s := by
    intro ψ
    have h1 : (3 : ℤ) ∣ A ψ + B ψ - s := by
      have : A ψ + B ψ - s = ∑ x, (D x : ℤ) * (charEisA ψ (φ x) + charEisB ψ (φ x) - 1) := by
        simp only [hA, hB, hs, charSumEisA, charSumEisB, mul_sub, mul_add, mul_one,
          Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [this]
      exact Finset.dvd_sum fun x _ => dvd_mul_of_dvd_right (charEisA_add_charEisB_mod _ _) _
    have h2 : cubeA (A ψ) (B ψ) - s = (A ψ ^ 3 - A ψ) + (B ψ ^ 3 - B ψ) +
        (A ψ + B ψ - s) - 3 * (A ψ * B ψ ^ 2) := by
      unfold cubeA
      ring
    rw [h2]
    exact dvd_sub (dvd_add (dvd_add (three_dvd_cube_sub _) (three_dvd_cube_sub _)) h1)
      (dvd_mul_right _ _)
  -- one sign
  set ε : ℤ := if (3 : ℤ) ∣ s - x then 1 else -1 with hε
  have hε1 : ε = 1 ∨ ε = -1 := by
    rw [hε]
    split_ifs <;> simp
  have hcase : ∀ ψ : AddChar H ℂ, ψ ≠ 0 →
      (cubeA (A ψ) (B ψ) = ε * x ∧ cubeB (A ψ) (B ψ) = ε * y) ∨
        (cubeA (A ψ) (B ψ) = ε * (x - y) ∧ cubeB (A ψ) (B ψ) = -(ε * y)) := by
    intro ψ hψ
    have hc := hcube _ _ (hD.charSumEis_norm hφ h3 hψ)
    have hm := hcA ψ
    rw [hε]
    unfold CubeIn at hc
    split_ifs with hsx
    · rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; constructor <;> linarith
      · right; constructor <;> linarith
      · exfalso; rw [h1] at hm; omega
      · exfalso; rw [h1] at hm; omega
    · rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exfalso; rw [h1] at hm; omega
      · exfalso; rw [h1] at hm; omega
      · left; constructor <;> linarith
      · right; constructor <;> linarith
  have hεy : ε * y ≠ 0 := mul_ne_zero (by rcases hε1 with h | h <;> simp [h]) hy0
  -- the type of a character
  set t : AddChar H ℂ → ℤ := fun ψ =>
    if ψ = 0 then 0 else if cubeB (A ψ) (B ψ) = ε * y then 1 else -1 with ht
  have hcBneg : ∀ ψ, cubeB (A (-ψ)) (B (-ψ)) = -cubeB (A ψ) (B ψ) := by
    intro ψ
    rw [hA, hB, (charSumEis_neg h3 φ D ψ).1, (charSumEis_neg h3 φ D ψ).2]
    unfold cubeB
    ring
  have htneg : ∀ ψ, t (-ψ) = -t ψ := by
    intro ψ
    by_cases hψ : ψ = 0
    · simp [ht, hψ]
    have hψ' : -ψ ≠ 0 := neg_ne_zero.2 hψ
    rcases hcase ψ hψ with ⟨-, h2⟩ | ⟨-, h2⟩
    · have hne : -(ε * y) ≠ ε * y := fun e => hεy (by linarith)
      simp only [ht, hψ, hψ', ↓reduceIte, hcBneg, h2, hne]
    · simp only [ht, hψ, hψ', ↓reduceIte, hcBneg, h2, neg_neg]
      have hne : -(ε * y) ≠ ε * y := fun e => hεy (by linarith)
      simp [hne]
  have ht0 : t 0 = 0 := by simp [ht]
  have htv : ∀ ψ, ψ ≠ 0 → t ψ = 1 ∨ t ψ = -1 := by
    intro ψ hψ
    simp only [ht, hψ, ↓reduceIte]
    split_ifs <;> simp
  -- the cube of every character value
  have hZ3 : ∀ ψ, 2 * Z ψ ^ 3 = (if ψ = 0 then 2 * Z 0 ^ 3 - ε * (2 * x - y) else 0) +
      ε * (2 * x - y) + ε * y * t ψ * (2 * eisOmega + 1) := by
    intro ψ
    by_cases hψ : ψ = 0
    · subst hψ
      simp only [↓reduceIte, ht0, Int.cast_zero]
      ring
    rw [hZ, charSum_eq_eis h3, eis_cube]
    rcases hcase ψ hψ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : t ψ = 1 := by simp [ht, hψ, h2]
      rw [h1, h2, this]
      simp only [hψ, ↓reduceIte]
      push_cast
      ring
    · have hne : -(ε * y) ≠ ε * y := fun e => hεy (by linarith)
      have : t ψ = -1 := by simp [ht, hψ, h2, hne]
      rw [h1, h2, this]
      simp only [hψ, ↓reduceIte]
      push_cast
      ring
  set F := contract φ D with hF
  set Y := tri F F F with hY
  set V : H → ℂ := fun h => ∑ ψ : AddChar H ℂ, (t ψ : ℂ) * ψ h with hV
  have hYV : ∀ g, g ≠ 0 → 2 * (Fintype.card H : ℂ) * (Y g : ℂ) =
      (2 * Z 0 ^ 3 - ε * (2 * x - y)) + ε * y * (2 * eisOmega + 1) * V (-g) := by
    intro g hg
    have hf : ∑ ψ : AddChar H ℂ, Z ψ ^ 3 * ψ (-g) = Fintype.card H * (Y g : ℂ) := by
      rw [hY, ← sum_charT_cube]
      exact Finset.sum_congr rfl fun ψ _ => by rw [hZ, charSum_eq_charT]
    have hsum0 : ∑ ψ : AddChar H ℂ, ψ (-g) = 0 := by
      rw [AddChar.sum_apply_eq_ite]
      simp [hg]
    calc 2 * (Fintype.card H : ℂ) * (Y g : ℂ)
        = ∑ ψ : AddChar H ℂ, 2 * Z ψ ^ 3 * ψ (-g) := by
          rw [mul_assoc, ← hf, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ψ _ => ?_
          ring
      _ = ∑ ψ : AddChar H ℂ, ((if ψ = 0 then 2 * Z 0 ^ 3 - ε * (2 * x - y) else 0) * ψ (-g) +
            ε * (2 * x - y) * ψ (-g) +
            ε * y * (2 * eisOmega + 1) * ((t ψ : ℂ) * ψ (-g))) := by
          refine Finset.sum_congr rfl fun ψ _ => ?_
          rw [hZ3]
          ring
      _ = (2 * Z 0 ^ 3 - ε * (2 * x - y)) + ε * y * (2 * eisOmega + 1) * V (-g) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum, hsum0]
          simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            AddChar.zero_apply, mul_one, mul_zero, add_zero, hV]
  have hVneg : ∀ h, V (-h) = -V h := by
    intro h
    simp only [hV]
    rw [← sum_neg_char, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    rw [htneg, AddChar.neg_apply, neg_neg]
    push_cast
    ring
  -- `V g = β g (2ω + 1)`
  set T := Finset.univ.filter fun ψ : AddChar H ℂ => t ψ = 1 with hT
  set β : H → ℤ := fun g => ∑ ψ ∈ T, charEisB ψ g with hβ
  have hsplit : ∀ (w : AddChar H ℂ → ℂ),
      ∑ ψ, (if t ψ = -1 then w ψ else 0) = ∑ ψ, (if t ψ = 1 then w (-ψ) else 0) := by
    intro w
    rw [← sum_neg_char]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    rw [htneg]
    by_cases h1 : t ψ = 1
    · simp [h1]
    · have : ¬ -t ψ = -1 := fun e => h1 (by linarith)
      simp [h1, this]
  have htpt : ∀ ψ (w : ℂ), (t ψ : ℂ) * w = (if t ψ = 1 then w else 0) -
      (if t ψ = -1 then w else 0) := by
    intro ψ w
    by_cases hψ : ψ = 0
    · simp [hψ, ht0]
    rcases htv ψ hψ with h | h <;> simp [h]
  have hVB : ∀ g, V g = (β g : ℂ) * (2 * eisOmega + 1) := by
    intro g
    simp only [hV, htpt, Finset.sum_sub_distrib]
    rw [hsplit (fun ψ => ψ g), ← Finset.sum_sub_distrib]
    simp only [AddChar.neg_apply, hβ, hT, Int.cast_sum, Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    split_ifs
    · exact char_sub_neg h3 ψ g
    · simp
  -- `β g` is odd
  have hβodd : ∀ g, g ≠ 0 → β g ≠ 0 := by
    intro g hg
    have hsum : ∑ ψ : AddChar H ℂ, (if ψ = 0 then 0 else ψ g) = -1 := by
      have h1 := AddChar.sum_apply_eq_ite g
      simp only [hg, ↓reduceIte] at h1
      have hp : ∀ ψ : AddChar H ℂ, (if ψ = 0 then 0 else ψ g) =
          ψ g - if ψ = 0 then 1 else 0 := by
        intro ψ
        split_ifs with h <;> simp [h]
      simp [hp, Finset.sum_sub_distrib, h1]
    have hpt : ∀ ψ : AddChar H ℂ, (if ψ = 0 then 0 else ψ g) =
        (if t ψ = 1 then ψ g else 0) + (if t ψ = -1 then ψ g else 0) := by
      intro ψ
      by_cases hψ : ψ = 0
      · simp [hψ, ht0]
      rcases htv ψ hψ with h | h <;> simp [h, hψ]
    simp only [hpt, Finset.sum_add_distrib] at hsum
    rw [hsplit (fun ψ => ψ g), ← Finset.sum_add_distrib] at hsum
    have hc : ∑ ψ ∈ T, (2 * charEisA ψ g - charEisB ψ g) = -1 := by
      have : ((∑ ψ ∈ T, (2 * charEisA ψ g - charEisB ψ g) : ℤ) : ℂ) = ((-1 : ℤ) : ℂ) := by
        rw [Int.cast_neg, Int.cast_one, ← hsum, Int.cast_sum, hT, Finset.sum_filter]
        refine Finset.sum_congr rfl fun ψ _ => ?_
        split_ifs
        · rw [AddChar.neg_apply, char_add_neg h3]
        · simp
      exact_mod_cast this
    intro h0
    have : ∑ ψ ∈ T, (2 * charEisA ψ g - charEisB ψ g) =
        2 * ∑ ψ ∈ T, charEisA ψ g - β g := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
    omega
  -- `3^r ∣ y · β g`
  have hdiv : ∀ g, g ≠ 0 → (3 : ℤ) ^ (r - j) ∣ β g := by
    intro g hg
    have hg' : -g ≠ 0 := neg_ne_zero.2 hg
    have e1 := hYV g hg
    have e2 := hYV (-g) hg'
    rw [hVneg] at e1
    rw [neg_neg] at e2
    have hint : (3 : ℤ) ^ r * (Y g - Y (-g)) = 3 * ε * y * β g := by
      have : (((3 : ℤ) ^ r * (Y g - Y (-g)) : ℤ) : ℂ) = ((3 * ε * y * β g : ℤ) : ℂ) := by
        push_cast
        have hω := eisOmega_sq_add
        have hc : (Fintype.card H : ℂ) = 3 ^ r := by exact_mod_cast hcard
        rw [hVB g] at e1 e2
        linear_combination (e1 - e2) / 2 - 4 * (ε : ℂ) * y * β g * hω -
          ((Y g : ℂ) - Y (-g)) * hc
      exact_mod_cast this
    have hY1 : (3 : ℤ) ∣ Y g := three_dvd_tri_cube h3 F hg
    have hY2 : (3 : ℤ) ∣ Y (-g) := three_dvd_tri_cube h3 F hg'
    have h1 : (3 : ℤ) ^ (r + 1) ∣ 3 * ε * y * β g := by
      rw [← hint, pow_succ, mul_comm ((3 : ℤ) ^ r) 3, mul_comm ((3 : ℤ) ^ r)]
      exact mul_dvd_mul (dvd_sub hY1 hY2) dvd_rfl |>.trans (by rw [mul_comm])
    have h2 : (3 : ℤ) ^ r ∣ y * β g := by
      rw [pow_succ', show 3 * ε * y * β g = 3 * (ε * (y * β g)) by ring] at h1
      have h1' := (mul_dvd_mul_iff_left (by norm_num : (3 : ℤ) ≠ 0)).1 h1
      rcases hε1 with h | h
      · simpa [h] using h1'
      · simpa [h] using h1'
    have h3' : (3 : ℤ) ^ (r - j) ∣ u * β g := by
      have e : (3 : ℤ) ^ r = 3 ^ j * 3 ^ (r - j) := by
        rw [← pow_add]
        congr 1
        omega
      rw [e, hy, show (3 : ℤ) ^ j * u * β g = 3 ^ j * (u * β g) by ring] at h2
      exact (mul_dvd_mul_iff_left (pow_ne_zero _ (by norm_num))).1 h2
    have hcop : IsCoprime ((3 : ℤ) ^ (r - j)) u :=
      IsCoprime.pow_left (Int.isCoprime_iff_gcd_eq_one.2 (by rw [Int.gcd_comm]; exact hu))
    exact hcop.dvd_of_dvd_mul_left h3'
  -- Parseval
  have hpars : 3 * ∑ g, β g ^ 2 = (Fintype.card H : ℤ) * (Fintype.card H - 1) := by
    have hsq : ∀ g, V g ^ 2 = -3 * (β g : ℂ) ^ 2 := by
      intro g
      rw [hVB]
      linear_combination (4 * (β g : ℂ) ^ 2) * eisOmega_sq_add
    have htt : ∑ ψ : AddChar H ℂ, (t ψ : ℂ) * t (-ψ) = -((Fintype.card H : ℂ) - 1) := by
      have hpt : ∀ ψ : AddChar H ℂ, (t ψ : ℂ) * t (-ψ) = -(1 - if ψ = 0 then 1 else 0) := by
        intro ψ
        rw [htneg]
        by_cases hψ : ψ = 0
        · simp [hψ, ht0]
        rcases htv ψ hψ with h | h <;> simp [h, hψ]
      simp only [hpt, Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, AddChar.card_eq,
        nsmul_eq_mul, mul_one]
    have hsumV : ∑ g, V g ^ 2 = (Fintype.card H : ℂ) * ∑ ψ : AddChar H ℂ, (t ψ : ℂ) * t (-ψ) := by
      simp only [hV, sq, Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ψ _ => ?_
      rw [Finset.sum_comm]
      have e : ∀ ψ' : AddChar H ℂ, ∑ g, (t ψ : ℂ) * ψ g * ((t ψ' : ℂ) * ψ' g) =
          (t ψ : ℂ) * t ψ' * ∑ g, (ψ + ψ') g := by
        intro ψ'
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [AddChar.add_apply]
        ring
      simp only [e, AddChar.sum_eq_ite, add_eq_zero_iff_eq_neg', mul_ite, mul_zero]
      rw [Finset.sum_ite_eq' Finset.univ (-ψ)]
      simp only [Finset.mem_univ, ↓reduceIte]
      ring
    have : ((3 * ∑ g, β g ^ 2 : ℤ) : ℂ) =
        (((Fintype.card H : ℤ) * (Fintype.card H - 1) : ℤ) : ℂ) := by
      push_cast
      have h1 : ∑ g, V g ^ 2 = -3 * ∑ g, (β g : ℂ) ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun g _ => hsq g
      rw [hsumV, htt] at h1
      linear_combination h1
    exact_mod_cast this
  -- the count
  have hN : (Fintype.card H : ℤ) = 3 ^ r := by exact_mod_cast hcard
  have hlow : ∀ g, g ≠ 0 → (9 : ℤ) ^ (r - j) ≤ β g ^ 2 := by
    intro g hg
    obtain ⟨c, hc⟩ := hdiv g hg
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hβodd g hg (by simpa using hc)
    rw [hc, mul_pow, ← pow_mul, show (9 : ℤ) ^ (r - j) = (3 ^ 2) ^ (r - j) by norm_num,
      ← pow_mul, mul_comm 2]
    have : 1 ≤ c ^ 2 := by
      have := sq_pos_of_ne_zero hc0
      omega
    have h9 : (0 : ℤ) ≤ 3 ^ ((r - j) * 2) := by positivity
    nlinarith
  have hsumlow : ((Fintype.card H : ℤ) - 1) * 9 ^ (r - j) ≤ ∑ g, β g ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : H))]
    have h1 : ∑ g ∈ Finset.univ.erase (0 : H), (9 : ℤ) ^ (r - j) ≤
        ∑ g ∈ Finset.univ.erase (0 : H), β g ^ 2 :=
      Finset.sum_le_sum fun g hg => hlow g (Finset.ne_of_mem_erase hg)
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      nsmul_eq_mul] at h1
    have h0 : 0 ≤ β 0 ^ 2 := sq_nonneg _
    have hc1 : 1 ≤ Fintype.card H := Fintype.card_pos
    push_cast [hc1] at h1
    linarith
  have hr' : (3 : ℤ) ^ r < 3 * 9 ^ (r - j) := by exact_mod_cast hr
  have hpos : (0 : ℤ) < (Fintype.card H : ℤ) - 1 := by
    rw [hN]
    have : (3 : ℤ) ^ 1 ≤ 3 ^ r := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  rw [hN] at hpars hpos hsumlow
  nlinarith

/-- No SDS under the cube rule. -/
theorem not_hasSDS_of_cube_rule [Fintype H] {φ : G →+ H}
    (hφ : Function.Surjective φ) (h3 : ∀ h : H, 3 • h = 0) {r j : ℕ}
    (hcard : Fintype.card H = 3 ^ r) (hj : 1 ≤ j) (hjr : j ≤ r) {x u : ℤ}
    (hx : ¬ (3 : ℤ) ∣ x) (hu : Int.gcd u 3 = 1)
    (hcube : ∀ A B : ℤ, A ^ 2 - A * B + B ^ 2 = k - lam → CubeIn x (3 ^ j * u) A B)
    (hr : 3 ^ r < 3 * 9 ^ (r - j)) : ¬ HasSDS G k lam := fun ⟨_, hD⟩ =>
  hD.cube_rule hφ h3 hcard hj hjr hx hu hcube hr

end Rule

/-! ### The box check -/

/-- A norm-`n` element has `|A|, |B| ≤ N` once `4n < 3(N + 1)²`. -/
theorem eis_abs_le {n A B : ℤ} {N : ℕ} (h : A ^ 2 - A * B + B ^ 2 = n)
    (hN : 4 * n < 3 * ((N : ℤ) + 1) ^ 2) : -(N : ℤ) ≤ A ∧ A ≤ N ∧ -(N : ℤ) ≤ B ∧ B ≤ N := by
  have hA : 3 * A ^ 2 ≤ 4 * n := by nlinarith [sq_nonneg (2 * B - A)]
  have hB : 3 * B ^ 2 ≤ 4 * n := by nlinarith [sq_nonneg (2 * A - B)]
  have hN0 : (0 : ℤ) ≤ N := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- Every `(A, B)` in `[−N, N]²` of norm `n` has cube in `{±c, ±c̄}`. -/
def cubeCheck (N : ℕ) (n x y : ℤ) : Bool :=
  (List.range (2 * N + 1)).all fun i => (List.range (2 * N + 1)).all fun i' =>
    let A : ℤ := (i : ℤ) - N
    let B : ℤ := (i' : ℤ) - N
    decide (A ^ 2 - A * B + B ^ 2 ≠ n) || decide (CubeIn x y A B)

theorem cubeIn_of_cubeCheck {N : ℕ} {n x y : ℤ} (hc : cubeCheck N n x y = true)
    (hN : 4 * n < 3 * ((N : ℤ) + 1) ^ 2) {A B : ℤ} (h : A ^ 2 - A * B + B ^ 2 = n) :
    CubeIn x y A B := by
  obtain ⟨h1, h2, h3, h4⟩ := eis_abs_le h hN
  unfold cubeCheck at hc
  rw [List.all_eq_true] at hc
  have hi := hc (A + N).toNat (List.mem_range.2 (by omega))
  rw [List.all_eq_true] at hi
  have hi' := hi (B + N).toNat (List.mem_range.2 (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hi'
  rw [show ((A + N).toNat : ℤ) - N = A by omega, show ((B + N).toNat : ℤ) - N = B by omega]
    at hi'
  rcases hi' with h' | h'
  · exact absurd h h'
  · exact h'

end SignedDifferenceSets

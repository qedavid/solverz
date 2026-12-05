module

public import SignedDifferenceSets.CubeRule

/-!
# P2, general form: the cube rule (C96)

`cube_rule` (Thm. cube): an SDS with `n = p m²`, `p ≡ 1 (mod 3)` prime, every prime of `m`
`≡ 2 (mod 3)`, `p = a² − ab + b²`, and a quotient `ZMod 3 ^ r` has
`r ≤ 2 v₃(ab(a − b)) + 1`.

`IsSDS.cube_rule` takes the cube data as a hypothesis; here it is proved from the arithmetic of
`a² − ab + b²` (the norm of `a + bω`), in integer coordinates:
- `dvd_of_dvd_norm`: a prime `q ≡ 2 (mod 3)` dividing `A² − AB + B²` divides `A` and `B`;
- `exists_eq_mul_of_norm`: so `A² − AB + B² = p m²` gives `(A, B) = m (A', B')` of norm `p`;
- `cubeIn_of_norm_prime`: `A' + B'ω` is a unit times `π = a + bω` or `π̄`, so its cube is
  `±π³` or `±π̄³` (`CubeIn`).
-/

@[expose] public section

namespace SignedDifferenceSets.General

/-! ### The norm form `A² − AB + B²` -/

/-- An inert prime: `q ≡ 2 (mod 3)` and `q ∣ A² − AB + B²` give `q ∣ A`, `q ∣ B`. -/
theorem dvd_of_dvd_norm {q : ℕ} (hq : q.Prime) (hq3 : q % 3 = 2) {A B : ℤ}
    (h : (q : ℤ) ∣ A ^ 2 - A * B + B ^ 2) : (q : ℤ) ∣ A ∧ (q : ℤ) ∣ B := by
  have : Fact q.Prime := ⟨hq⟩
  have h0 : ((A ^ 2 - A * B + B ^ 2 : ℤ) : ZMod q) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2 h
  push_cast at h0
  have hB : (B : ZMod q) = 0 := by
    by_contra hB
    set x : ZMod q := (A : ZMod q) * (B : ZMod q)⁻¹ with hx
    have hxB : x * B = A := by rw [hx, mul_assoc, inv_mul_cancel₀ hB, mul_one]
    have hx2 : x ^ 2 - x + 1 = 0 := by
      have : (x ^ 2 - x + 1) * (B : ZMod q) ^ 2 = 0 := by
        rw [← h0, ← hxB]; ring
      exact (mul_eq_zero.1 this).resolve_right (pow_ne_zero 2 hB)
    have hx3 : x ^ 3 = -1 := by linear_combination (x + 1) * hx2
    have hx0 : x ≠ 0 := by
      intro h
      rw [h] at hx2
      norm_num at hx2
    obtain ⟨j, hj⟩ : ∃ j, q = 3 * j + 2 := ⟨q / 3, by omega⟩
    have hF := ZMod.pow_card_sub_one_eq_one hx0
    rw [show q - 1 = 3 * j + 1 by omega, pow_succ, pow_mul, hx3] at hF
    rcases neg_one_pow_eq_or (ZMod q) j with h1 | h1
    · rw [h1, one_mul] at hF
      rw [hF] at hx2
      norm_num at hx2
    · rw [h1, neg_one_mul, neg_eq_iff_eq_neg] at hF
      rw [hF] at hx2
      have h3 : ((3 : ℕ) : ZMod q) = 0 := by push_cast; linear_combination hx2
      have := (ZMod.natCast_eq_zero_iff 3 q).1 h3
      rcases (Nat.dvd_prime Nat.prime_three).1 this with h | h <;> omega
  have hA : (A : ZMod q) = 0 := by
    rw [hB] at h0
    simpa using h0
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd A q).1 hA, (ZMod.intCast_zmod_eq_zero_iff_dvd B q).1 hB⟩

/-- `A² − AB + B² = p m²` with every prime of `m` `≡ 2 (mod 3)` gives `(A, B) = m (A', B')`,
`A'² − A'B' + B'² = p`. -/
theorem exists_eq_mul_of_norm (p : ℤ) (m : ℕ) (hm : ∀ q : ℕ, q.Prime → q ∣ m → q % 3 = 2) :
    ∀ A B : ℤ, A ^ 2 - A * B + B ^ 2 = p * (m : ℤ) ^ 2 →
      ∃ A' B' : ℤ, A = m * A' ∧ B = m * B' ∧ A' ^ 2 - A' * B' + B' ^ 2 = p := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro A B hAB
  rcases Nat.lt_trichotomy m 1 with h | h | h
  · have h0 : m = 0 := by omega
    have := hm 3 Nat.prime_three (by rw [h0]; exact dvd_zero 3)
    omega
  · subst h
    exact ⟨A, B, by simp, by simp, by simpa using hAB⟩
  · set q := m.minFac
    have hq : q.Prime := Nat.minFac_prime (by omega)
    obtain ⟨m', hm'⟩ : q ∣ m := Nat.minFac_dvd m
    have hq3 := hm q hq ⟨m', hm'⟩
    have hqd : (q : ℤ) ∣ A ^ 2 - A * B + B ^ 2 :=
      ⟨p * q * m' ^ 2, by rw [hAB, hm']; push_cast; ring⟩
    obtain ⟨⟨A₁, rfl⟩, ⟨B₁, rfl⟩⟩ := dvd_of_dvd_norm hq hq3 hqd
    have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
    have h1 : A₁ ^ 2 - A₁ * B₁ + B₁ ^ 2 = p * (m' : ℤ) ^ 2 := by
      have e : (q : ℤ) ^ 2 * (A₁ ^ 2 - A₁ * B₁ + B₁ ^ 2) = (q : ℤ) ^ 2 * (p * (m' : ℤ) ^ 2) := by
        have h' := hAB
        rw [hm'] at h'
        push_cast at h'
        linear_combination h'
      exact mul_left_cancel₀ (pow_ne_zero 2 hq0) e
    have hm'0 : 0 < m' := by
      rcases Nat.eq_zero_or_pos m' with h0 | h0
      · rw [h0, mul_zero] at hm'; omega
      · exact h0
    have hlt : m' < m := by
      rw [hm']
      have := hq.two_le
      nlinarith
    obtain ⟨A', B', rfl, rfl, h'⟩ := ih m' hlt
      (fun r hr hrm => hm r hr (hrm.trans ⟨q, by rw [hm', mul_comm]⟩)) A₁ B₁ h1
    exact ⟨A', B', by rw [hm']; push_cast; ring, by rw [hm']; push_cast; ring, h'⟩

/-- The six units: `c² − cd + d² = 1`. -/
theorem units_of_norm_one {c d : ℤ} (h : c ^ 2 - c * d + d ^ 2 = 1) :
    (c = 1 ∧ d = 0) ∨ (c = -1 ∧ d = 0) ∨ (c = 0 ∧ d = 1) ∨ (c = 0 ∧ d = -1) ∨
      (c = 1 ∧ d = 1) ∨ (c = -1 ∧ d = -1) := by
  have hc : c ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * d - c)]
  have hd : d ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * c - d)]
  have hc1 : -1 ≤ c ∧ c ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have hd1 : -1 ≤ d ∧ d ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  obtain ⟨hc1, hc2⟩ := hc1
  obtain ⟨hd1, hd2⟩ := hd1
  interval_cases c <;> interval_cases d <;> simp_all

/-- Two elements of prime norm `p`: `A + Bω` is a unit times `a + bω` or `a + bω̄`. -/
theorem exists_unit_of_norm_prime {p a b A B : ℤ} (hp : Prime p)
    (hab : a ^ 2 - a * b + b ^ 2 = p) (hAB : A ^ 2 - A * B + B ^ 2 = p) :
    ∃ c d : ℤ, c ^ 2 - c * d + d ^ 2 = 1 ∧
      ((A = c * a - d * b ∧ B = c * b + d * a - d * b) ∨
        (A = c * (a - b) + d * b ∧ B = d * a - c * b)) := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have key : (A * b - a * B) * (A * b + a * B - B * b) = p * (b ^ 2 - B ^ 2) := by
    linear_combination b ^ 2 * hAB - B ^ 2 * hab
  rcases hp.dvd_or_dvd ⟨_, key⟩ with h | h
  · -- `p` divides both coordinates of `(A + Bω)(a + bω̄)`
    have hn : (A * a - A * b + B * b) ^ 2 - (A * a - A * b + B * b) * (B * a - A * b) +
        (B * a - A * b) ^ 2 = p * p := by
      linear_combination (a ^ 2 - a * b + b ^ 2) * hAB + p * hab
    have h2 : p ∣ B * a - A * b := by
      obtain ⟨t, ht⟩ := h
      exact ⟨-t, by linear_combination -ht⟩
    have h1 : p ∣ A * a - A * b + B * b := by
      refine hp.dvd_of_dvd_pow (n := 2) ?_
      have e : (A * a - A * b + B * b) ^ 2 = p * p + (A * a - A * b + B * b) * (B * a - A * b) -
          (B * a - A * b) ^ 2 := by linear_combination hn
      rw [e]
      exact ((dvd_mul_right p p).add (h2.mul_left _)).sub (h2.pow two_ne_zero)
    obtain ⟨c, hc⟩ := h1
    obtain ⟨d, hd⟩ := h2
    refine ⟨c, d, ?_, Or.inl ⟨?_, ?_⟩⟩
    · refine mul_left_cancel₀ (mul_ne_zero hp0 hp0) ?_
      linear_combination hn - (A * a - A * b + B * b + p * c - (B * a - A * b)) * hc -
        (B * a - A * b + p * d - p * c) * hd
    · refine mul_left_cancel₀ hp0 ?_
      linear_combination a * hc - b * hd - A * hab
    · refine mul_left_cancel₀ hp0 ?_
      linear_combination b * hc + (a - b) * hd - B * hab
  · -- `p` divides both coordinates of `(A + Bω)(a + bω)`
    have hn : (A * a - B * b) ^ 2 - (A * a - B * b) * (A * b + a * B - B * b) +
        (A * b + a * B - B * b) ^ 2 = p * p := by
      linear_combination (a ^ 2 - a * b + b ^ 2) * hAB + p * hab
    have h1 : p ∣ A * a - B * b := by
      refine hp.dvd_of_dvd_pow (n := 2) ?_
      have e : (A * a - B * b) ^ 2 = p * p + (A * a - B * b) * (A * b + a * B - B * b) -
          (A * b + a * B - B * b) ^ 2 := by linear_combination hn
      rw [e]
      exact ((dvd_mul_right p p).add (h.mul_left _)).sub (h.pow two_ne_zero)
    obtain ⟨c, hc⟩ := h1
    obtain ⟨d, hd⟩ := h
    refine ⟨c, d, ?_, Or.inr ⟨?_, ?_⟩⟩
    · refine mul_left_cancel₀ (mul_ne_zero hp0 hp0) ?_
      linear_combination hn - (A * a - B * b + p * c - (A * b + a * B - B * b)) * hc -
        (A * b + a * B - B * b + p * d - p * c) * hd
    · refine mul_left_cancel₀ hp0 ?_
      linear_combination (a - b) * hc + b * hd - A * hab
    · refine mul_left_cancel₀ hp0 ?_
      linear_combination a * hd - b * hc - B * hab

/-- The cube of an element of prime norm `p = a² − ab + b²` is `±π³` or `±π̄³`. -/
theorem cubeIn_of_norm_prime {p a b A B : ℤ} (hp : Prime p)
    (hab : a ^ 2 - a * b + b ^ 2 = p) (hAB : A ^ 2 - A * B + B ^ 2 = p) :
    CubeIn (cubeA a b) (cubeB a b) A B := by
  obtain ⟨c, d, hcd, h⟩ := exists_unit_of_norm_prime hp hab hAB
  unfold CubeIn cubeA cubeB
  rcases units_of_norm_one hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first
      | (refine Or.inl ⟨?_, ?_⟩ <;> ring1)
      | (refine Or.inr (Or.inl ⟨?_, ?_⟩) <;> ring1)
      | (refine Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩)) <;> ring1)
      | (refine Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩)) <;> ring1)

/-- `CubeIn` scales: `(m A')³ = m³ A'³`. -/
theorem cubeIn_mul {x y A B : ℤ} (m : ℤ) (h : CubeIn x y A B) :
    CubeIn (m ^ 3 * x) (m ^ 3 * y) (m * A) (m * B) := by
  have sA : cubeA (m * A) (m * B) = m ^ 3 * cubeA A B := by unfold cubeA; ring
  have sB : cubeB (m * A) (m * B) = m ^ 3 * cubeB A B := by unfold cubeB; ring
  unfold CubeIn at h ⊢
  rw [sA, sB]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨by rw [h1], by rw [h2]⟩
  · exact Or.inr (Or.inl ⟨by rw [h1]; ring, by rw [h2]; ring⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by rw [h1]; ring, by rw [h2]; ring⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by rw [h1]; ring, by rw [h2]⟩))

/-! ### The theorem -/

/-- `p = a² − ab + b²` prime makes `a b (a − b) ≠ 0`. -/
theorem mul_sub_ne_zero_of_prime {p : ℕ} (hp : p.Prime) {a b : ℤ}
    (hab : (p : ℤ) = a ^ 2 - a * b + b ^ 2) : a * b * (a - b) ≠ 0 := by
  have hsq : ∀ c : ℤ, (p : ℤ) ≠ c ^ 2 := by
    intro c hc
    have h : p = c.natAbs * c.natAbs := by
      have := congrArg Int.natAbs hc
      rwa [Int.natAbs_natCast, Int.natAbs_pow, sq] at this
    rw [h] at hp
    rcases Nat.prime_mul_iff.1 hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2] at h1; exact Nat.not_prime_one h1
    · rw [h2] at h1; exact Nat.not_prime_one h1
  intro h0
  rcases mul_eq_zero.1 h0 with h | h
  · rcases mul_eq_zero.1 h with h | h
    · exact hsq b (by rw [hab, h]; ring)
    · exact hsq a (by rw [hab, h]; ring)
  · exact hsq a (by rw [hab, sub_eq_zero.1 h]; ring)

/-- In `ZMod 3`, `α² − αβ + β² = 1` forces `α³ + β³ − 3αβ² ≠ 0` (it is `≡ α + β`). -/
theorem zmod3_cube_ne_zero :
    ∀ α β : ZMod 3, α ^ 2 - α * β + β ^ 2 = 1 → α ^ 3 + β ^ 3 - 3 * α * β ^ 2 ≠ 0 := by
  decide

theorem zmod3_three_nsmul : ∀ z : ZMod 3, 3 • z = 0 := by decide

theorem zmod3_three : (3 : ZMod 3) = 0 := by decide

variable {G : Type*} [AddCommGroup G] [Fintype G] {k : ℕ} {lam : ℤ} {D : G → SignType}

/-- Thm. cube (C96): `n = p m²` with `p ≡ 1 (mod 3)` prime and every prime of `m` `≡ 2 (mod 3)`,
`p = a² − ab + b²`, and a quotient `G → ZMod 3 ^ r`: then `r ≤ 2 w + 1`,
`w = v₃(ab(a − b))`. -/
theorem cube_rule (hD : IsSDS k lam D) {p m : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1)
    (hm : ∀ q : ℕ, q.Prime → q ∣ m → q % 3 = 2) (hn : (k : ℤ) - lam = p * (m : ℤ) ^ 2)
    {a b : ℤ} (hab : (p : ℤ) = a ^ 2 - a * b + b ^ 2) {r : ℕ} (φ : G →+ (Fin r → ZMod 3))
    (hφ : Function.Surjective φ) : r ≤ 2 * padicValInt 3 (a * b * (a - b)) + 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  set w := padicValInt 3 (a * b * (a - b)) with hw
  by_contra hlt
  rw [not_le] at hlt
  have hY0 := mul_sub_ne_zero_of_prime hp hab
  obtain ⟨u₀, hu₀⟩ := padicValInt_dvd (p := 3) (a * b * (a - b))
  rw [← hw, Nat.cast_ofNat] at hu₀
  have hu₀3 : ¬ (3 : ℤ) ∣ u₀ := by
    rintro ⟨v, rfl⟩
    have h : ((3 : ℕ) : ℤ) ^ (w + 1) ∣ a * b * (a - b) := ⟨v, by rw [hu₀]; push_cast; ring⟩
    rcases (padicValInt_dvd_iff (w + 1) _).1 h with h | h
    · exact hY0 h
    · omega
  have hm3 : ¬ (3 : ℤ) ∣ (m : ℤ) := by
    intro h
    have := hm 3 Nat.prime_three (by exact_mod_cast h)
    omega
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  -- the cube data
  set x : ℤ := (m : ℤ) ^ 3 * cubeA a b with hx
  set u : ℤ := (m : ℤ) ^ 3 * u₀ with hu
  have hy : (m : ℤ) ^ 3 * cubeB a b = 3 ^ (w + 1) * u := by
    have : cubeB a b = 3 * (a * b * (a - b)) := by unfold cubeB; ring
    rw [this, hu₀, hu]; ring
  have hcube : ∀ A B : ℤ, A ^ 2 - A * B + B ^ 2 = k - lam → CubeIn x (3 ^ (w + 1) * u) A B := by
    intro A B hAB
    rw [hn] at hAB
    obtain ⟨A', B', rfl, rfl, h'⟩ := exists_eq_mul_of_norm (p : ℤ) m hm A B hAB
    rw [← hy]
    exact cubeIn_mul (m : ℤ) (cubeIn_of_norm_prime hpZ hab.symm h')
  -- `3 ∤ x`: `cubeA a b ≡ a + b` and `p ≡ (a + b)² (mod 3)`
  have hx3 : ¬ (3 : ℤ) ∣ x := by
    intro h
    have h0 : ((x : ℤ) : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).2 h
    have hp1 : ((a : ZMod 3)) ^ 2 - a * b + (b : ZMod 3) ^ 2 = 1 := by
      have : (((p : ℤ) : ZMod 3)) = 1 := by
        rw [Int.cast_natCast, ← Nat.mod_add_div p 3, hp3]
        push_cast
        rw [zmod3_three]
        ring
      rw [hab] at this
      push_cast at this
      exact this
    have key := zmod3_cube_ne_zero
    have hm0 : ((m : ℤ) : ZMod 3) ≠ 0 := fun h =>
      hm3 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 h)
    rw [hx] at h0
    unfold cubeA at h0
    push_cast at h0 hm0
    rcases mul_eq_zero.1 h0 with h | h
    · exact hm0 (pow_eq_zero_iff (by norm_num) |>.1 h)
    · exact key _ _ hp1 h
  have hu3 : Int.gcd u 3 = 1 := by
    have hnd : ¬ (3 : ℤ) ∣ u := by
      intro h
      rcases Int.prime_three.dvd_or_dvd h with h | h
      · exact hm3 (Int.prime_three.dvd_of_dvd_pow h)
      · exact hu₀3 h
    rw [Int.gcd_comm, ← Int.isCoprime_iff_gcd_eq_one]
    exact (Irreducible.coprime_iff_not_dvd Int.prime_three.irreducible).2 hnd
  have h3 : ∀ h : Fin r → ZMod 3, 3 • h = 0 := by
    have := zmod3_three_nsmul
    intro h
    funext i
    exact this (h i)
  have hcard : Fintype.card (Fin r → ZMod 3) = 3 ^ r := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hr : 3 ^ r < 3 * 9 ^ (r - (w + 1)) := by
    have e : 3 * 9 ^ (r - (w + 1)) = 3 ^ (2 * (r - (w + 1)) + 1) := by
      rw [pow_succ, pow_mul]; norm_num; ring
    rw [e]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  exact hD.cube_rule hφ h3 hcard (by omega) (by omega) hx3 hu3 hcube hr

end SignedDifferenceSets.General

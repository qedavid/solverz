module

public import SignedDifferenceSets.PeriodPairRows

/-!
# P2, general form: thm. periodpair as printed (C97)

`PeriodPair.not_hasSDS_pair` takes the class data (`cls`, `rep`, the reachability `hP`, the
class-count identities `hM`, `hM'`) and the decidable certificate `PairKills p r c N X`. Here:
`G = E × ℤ_r` with `3E = 0`, `r ∈ {7, 11}`, `n = p ≡ 1 (mod 3)` prime with `p ∤ v`, the powers of
`p` modulo `r` the nonzero squares; `N₀ ≥ 0` is admissible if `r N₀ ≤ 4p` and `(4p − r N₀) N₀`
is a square. If every `c + dω ∈ ℤ[ω]` (norm `c² − cd + d²`) of admissible norm has `4 ∣ c, d`, or
if `4p − r N₀ > 16 |E|` for every admissible `N₀`, there is no SDS
(`not_hasSDS_periodPair`).

The class data are `PeriodPairRows.cls7`, `rep7`, `hM7`, `hM7'` (and `11`); the reachability
comes from the squares (`reach_of_sq`); `PairKills` from the printed alternatives with the box
`N = 4p` and `X = 16 |E| + 1` (`checkA_of`, `checkB_of`), `gcd(4, |E|) = 1` from `3E = 0`
(`coprime_four_card`). `admissible_iff` relates the Boolean `admissible` to the printed one.
-/

@[expose] public section

open SignedDifferenceSets.PeriodPair

namespace SignedDifferenceSets.General

/-- The Boolean `admissible` is the printed condition: `r b ≤ 4n` and `(4n − r b) b` a square
(for `r ≥ 1`). -/
theorem admissible_iff {n r b : ℕ} (hr : 1 ≤ r) :
    admissible n r b = true ↔ r * b ≤ 4 * n ∧ IsSquare ((4 * n - r * b) * b) := by
  unfold admissible
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨h1, s, -, hs⟩
    exact ⟨h1, s, hs.symm⟩
  · rintro ⟨h1, s, hs⟩
    refine ⟨h1, s, ?_, hs.symm⟩
    have hb : b ≤ 4 * n := le_trans (Nat.le_mul_of_pos_left b hr) h1
    have h2 : s * s ≤ (4 * n) * (4 * n) := by
      rw [← hs]
      exact Nat.mul_le_mul (Nat.sub_le _ _) hb
    have := Nat.mul_self_le_mul_self_iff.1 h2
    omega

/-- `checkB` from the printed alternative: every admissible `b` has `X ≤ 4n − r b`. -/
theorem checkB_of {n r X : ℕ} (hr : 1 ≤ r)
    (h : ∀ b : ℕ, r * b ≤ 4 * n → IsSquare ((4 * n - r * b) * b) → X ≤ 4 * n - r * b) :
    checkB n r X = true := by
  unfold checkB
  rw [List.all_eq_true]
  intro b _
  rcases Bool.eq_false_or_eq_true (admissible n r b) with hb | hb
  · obtain ⟨h1, h2⟩ := (admissible_iff hr).1 hb
    simp [hb, h b h1 h2]
  · simp [hb]

/-- One entry of the box in `checkA`. -/
theorem box_ok {b : ℕ} {c d : ℤ} (h : c ^ 2 - c * d + d ^ 2 = b → 4 ∣ c ∧ 4 ∣ d) :
    (decide (c ^ 2 - c * d + d ^ 2 ≠ b) || decide (c % 4 = 0 ∧ d % 4 = 0)) = true := by
  by_cases hcd : c ^ 2 - c * d + d ^ 2 = b
  · obtain ⟨h1, h2⟩ := h hcd
    simp [Int.emod_eq_zero_of_dvd h1, Int.emod_eq_zero_of_dvd h2]
  · simp [hcd]

/-- `checkA` with the box `N = 4n` from the printed alternative, for `n` prime. -/
theorem checkA_of {n r : ℕ} (hn : n.Prime) (hr : 1 ≤ r)
    (h : ∀ c d : ℤ, ∀ b : ℕ, c ^ 2 - c * d + d ^ 2 = b → r * b ≤ 4 * n →
      IsSquare ((4 * n - r * b) * b) → 4 ∣ c ∧ 4 ∣ d) :
    checkA n r (4 * n) = true := by
  unfold checkA
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range]
  refine ⟨fun b _ => ?_, fun s _ => ?_⟩
  · rcases Bool.eq_false_or_eq_true (admissible n r b) with ha | ha
    · obtain ⟨h1, h2⟩ := (admissible_iff hr).1 ha
      have hb : b ≤ 4 * n := le_trans (Nat.le_mul_of_pos_left b hr) h1
      simp only [ha, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
        List.all_eq_true, List.mem_range]
      refine ⟨?_, fun i _ i' _ => box_ok fun hcd => h _ _ b hcd h1 h2⟩
      have hb' : (b : ℤ) ≤ 4 * n := by exact_mod_cast hb
      push_cast
      nlinarith
    · simp [ha]
  · simp only [bne_iff_ne, ne_eq]
    intro hs
    have h2 : 2 ∣ s := ((Nat.Prime.dvd_mul Nat.prime_two).1
      ⟨2 * n, by rw [hs]; ring⟩).elim id id
    obtain ⟨t, rfl⟩ := h2
    have ht : t * t = n := Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 4) (by rw [← hs]; ring)
    rcases hn.eq_one_or_self_of_dvd t ⟨t, ht.symm⟩ with h1 | h1
    · rw [h1] at ht
      have := hn.one_lt
      omega
    · rw [h1] at ht
      have := hn.one_lt
      nlinarith

/-- `3E = 0` makes `|E|` odd: `gcd(4, |E|) = 1`. -/
theorem coprime_four_card {E : Type*} [AddCommGroup E] [Fintype E] (h3 : ∀ x : E, 3 • x = 0) :
    Nat.Coprime 4 (Fintype.card E) := by
  have h2 : ¬ 2 ∣ Fintype.card E := by
    intro hd
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card 2 hd
    have h2x : 2 • x = 0 := by rw [← hx]; exact addOrderOf_nsmul_eq_zero x
    have hx0 : x = 0 := by
      have := h3 x
      rwa [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, h2x, one_nsmul, zero_add] at this
    rw [hx0, addOrderOf_zero] at hx
    omega
  have := Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 h2)
  simpa using this

/-- The powers of `p` reach every class from its representative if they are the nonzero squares
and each class is a square times its representative. -/
theorem reach_of_sq {r p : ℕ} {cls : ZMod r → Fin 3} {rep : Fin 3 → ZMod r}
    (hsq : ∀ a : ZMod r, (∃ i : ℕ, (p : ZMod r) ^ i = a) ↔ (a ≠ 0 ∧ ∃ b, a = b * b))
    (hcls : ∀ a : ZMod r, (a = 0 ∧ rep (cls a) = 0) ∨
      ∃ a' : ZMod r, (a' ≠ 0 ∧ ∃ b, a' = b * b) ∧ a' * rep (cls a) = a) (a : ZMod r) :
    ∃ i : ℕ, (p : ZMod r) ^ i * rep (cls a) = a := by
  rcases hcls a with ⟨rfl, h⟩ | ⟨a', ha', h⟩
  · exact ⟨0, by rw [h, mul_zero]⟩
  · obtain ⟨i, hi⟩ := (hsq a').2 ha'
    exact ⟨i, by rw [hi, h]⟩

/-- Mod `7`: `0`, the squares `{1, 2, 4}` and the non-squares `3 · {1, 2, 4}`. -/
theorem cls7_sq : ∀ a : ZMod 7, (a = 0 ∧ PeriodPairRows.rep7 (PeriodPairRows.cls7 a) = 0) ∨
    ∃ a' : ZMod 7, (a' ≠ 0 ∧ ∃ b, a' = b * b) ∧
      a' * PeriodPairRows.rep7 (PeriodPairRows.cls7 a) = a := by
  decide +kernel

/-- Mod `11`: `0`, the squares and the non-squares `2 · {squares}`. -/
theorem cls11_sq : ∀ a : ZMod 11, (a = 0 ∧ PeriodPairRows.rep11 (PeriodPairRows.cls11 a) = 0) ∨
    ∃ a' : ZMod 11, (a' ≠ 0 ∧ ∃ b, a' = b * b) ∧
      a' * PeriodPairRows.rep11 (PeriodPairRows.cls11 a) = a := by
  decide +kernel

/-- Thm. periodpair (C97) as printed. -/
theorem not_hasSDS_periodPair {E : Type} [AddCommGroup E] [Fintype E] (h3 : ∀ x : E, 3 • x = 0)
    {r : ℕ} [NeZero r] (hr : r = 7 ∨ r = 11) {k : ℕ} {lam : ℤ} {p : ℕ} (hp : p.Prime)
    (hn : (k : ℤ) - lam = p) (hp3 : p % 3 = 1) (hpv : ¬ p ∣ Fintype.card (E × ZMod r))
    (hsq : ∀ a : ZMod r, (∃ i : ℕ, (p : ZMod r) ^ i = a) ↔ (a ≠ 0 ∧ ∃ b, a = b * b))
    (hkill : (∀ c d : ℤ, ∀ N₀ : ℕ, c ^ 2 - c * d + d ^ 2 = N₀ → r * N₀ ≤ 4 * p →
        IsSquare ((4 * p - r * N₀) * N₀) → 4 ∣ c ∧ 4 ∣ d) ∨
      (∀ N₀ : ℕ, r * N₀ ≤ 4 * p → IsSquare ((4 * p - r * N₀) * N₀) →
        16 * Fintype.card E < 4 * p - r * N₀)) :
    ¬ HasSDS (E × ZMod r) k lam := by
  have hr1 : 1 ≤ r := by omega
  have hcop : Nat.Coprime p (Fintype.card E * r) := by
    rw [Fintype.card_prod, ZMod.card] at hpv
    exact (Nat.Prime.coprime_iff_not_dvd hp).2 hpv
  have hkill' : PairKills p r (Fintype.card E) (4 * p) (16 * Fintype.card E + 1) := by
    rcases hkill with hA | hB
    · exact Or.inl ⟨checkA_of hp hr1 hA, coprime_four_card h3⟩
    · exact Or.inr ⟨checkB_of hr1 fun b hb1 hb2 => Nat.succ_le_of_lt (hB b hb1 hb2),
        Nat.lt_succ_self _⟩
  rcases hr with rfl | rfl
  · exact not_hasSDS_pair h3 hp hn hp3 hcop hr1 PeriodPairRows.cls7 PeriodPairRows.rep7
      (reach_of_sq hsq cls7_sq) (b₁ := 1) (b₂ := 3) (by decide) (by decide)
      PeriodPairRows.hM7 PeriodPairRows.hM7' rfl hkill'
  · exact not_hasSDS_pair h3 hp hn hp3 hcop hr1 PeriodPairRows.cls11 PeriodPairRows.rep11
      (reach_of_sq hsq cls11_sq) (b₁ := 1) (b₂ := 2) (by decide) (by decide)
      PeriodPairRows.hM11 PeriodPairRows.hM11' rfl hkill'

end SignedDifferenceSets.General

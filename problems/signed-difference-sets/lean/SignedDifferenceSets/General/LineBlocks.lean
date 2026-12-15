module

public import SignedDifferenceSets.LineBlocks
public import SignedDifferenceSets.General.Ma

/-!
# P2, general form: the formula for `k` in thm. lineblocks (C64)

Under the hypotheses of `LineBlocks.IsSDS.fibreTypes` (`p` an odd prime, `n = p²`, `p`
self-conjugate on `V`, the `p + 1` classes `ψ_j` over `ρ : G →+ V`, one per line of `ker ρ`) and
`|V| ≥ 2`, the fibre sums are rigid, `Σ_(ρ x = y) D x = p (b + ε [y = y₀])`
(`FibreBlock.IsSDS.rigid_fibres`), so the supports `k_y = Δ_y² + (p − 1)(α_y + β_y)` add up to
`k = p² + |V| b² + 2 ε b` (`IsSDS.k_eq_of_lineBlocks`; the step `hkeq` of
`LineBlocks.not_hasSDS`). `CycloFacts p 1` is `cycloFacts_pow`, and `p ∤ |V|` follows from
self-conjugacy (`not_dvd_card_of_selfConj`).
-/

@[expose] public section

open Finset

namespace SignedDifferenceSets.General

open FibreBlock LineBlocks

variable {G V : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup V] [Fintype V]
  [DecidableEq V]

/-- Thm. lineblocks (C64), "Moreover": with `|V| ≥ 2` the fibre sums are
`Σ_(ρ x = y) D x = p (b + ε [y = y₀])` (`ε = ±1`) and `k = p² + |V| b² + 2 ε b`. -/
theorem IsSDS.k_eq_of_lineBlocks {p k i : ℕ} {lam : ℤ} [hp : Fact p.Prime] (hodd : p % 2 = 1)
    {D : G → SignType} (hD : IsSDS k lam D) (hn : (k : ℤ) - lam = (p : ℤ) ^ 2)
    (hi : 0 < i) (hc : ∀ x : V, p ^ i • x = -x) (cls : Fin (p + 1) → Cls G V p)
    (hr : ∀ j, (cls j).r = 1) (hψ : ∀ j, Function.Surjective (cls j).ψ)
    (ρ : G →+ V) (hρ : ∀ j y, ((cls j).ψ y).2 = ρ y) (hρs : Function.Surjective ρ)
    (hId : ∀ y, ρ y = 0 → bracket cls y = ((p : ℤ) * p) * if y = 0 then 1 else 0)
    (hcard : Fintype.card G = p * p * Fintype.card V) (hV : 2 ≤ Fintype.card V) :
    ∃ b ε : ℤ, ∃ y₀ : V, (ε = 1 ∨ ε = -1) ∧
      (∀ y, contract ρ D y = p * (b + if y = y₀ then ε else 0)) ∧
      (k : ℤ) = p ^ 2 + Fintype.card V * b ^ 2 + 2 * ε * b := by
  have hcert : CycloFacts p 1 := by
    have h := cycloFacts_pow hp.out 0
    rwa [pow_zero] at h
  have hcop : IsCoprime (Fintype.card V : ℤ) p := Nat.isCoprime_iff_coprime.2
    ((Nat.Prime.coprime_iff_not_dvd hp.out).2 (not_dvd_card_of_selfConj hp.out hi hc)).symm
  obtain ⟨Δ, a, b, -, hsum, hk, hT⟩ := LineBlocks.IsSDS.fibreTypes hodd hD (by rw [hn]) hi
    hc cls hr hcert hψ ρ hρ hρs hId hcard
  have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  obtain ⟨b₀, y₀, ε, hε, hb, -⟩ := FibreBlock.IsSDS.rigid_fibres hD hρs (q := p)
    (by rw [hn, sq]) hp.out.ne_zero (fun r hr hrp => ⟨i, hi, by
      rw [(Nat.prime_dvd_prime_iff_eq hr hp.out).1 (Int.natCast_dvd_natCast.1 hrp)]
      exact hc⟩) hcop hV
  obtain ⟨y₁, hy₁⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card V) y₀
  set t := Δ y₁
  have hb₀ : b₀ = p * t := by
    have h1 := hb y₁
    rw [hT, ite_eq_right hy₁] at h1
    linarith
  have hΔ (y : V) : Δ y = t + if y = y₀ then ε else 0 := by
    have h1 := hb y
    rw [hT, hb₀] at h1
    apply mul_left_cancel₀ hpz
    split_ifs at h1 ⊢ <;> linarith
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  refine ⟨t, ε, y₀, hε, fun y => by rw [hT, hΔ], ?_⟩
  have e : ∑ y, kOf p (Δ y) (a y + b y) = ∑ y, (t + if y = y₀ then ε else 0) ^ 2 +
      ((p : ℤ) - 1) * ((∑ y, (a y + b y) : ℕ) : ℤ) := by
    unfold kOf
    rw [sum_add_distrib, ← mul_sum, Nat.cast_sum]
    simp only [hΔ]
  rw [hk, e, sum_sq_rigid, hsum, hε2]
  push_cast
  ring

end SignedDifferenceSets.General

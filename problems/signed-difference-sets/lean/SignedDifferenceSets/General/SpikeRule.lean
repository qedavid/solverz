module

public import SignedDifferenceSets.SpikeRule

/-!
# P2, general form: prop. spike without the integer `M` (C100)

`SpikeRule.even_of_spike` takes an integer `M` with `M y = y` on `P` and `M y = 0` on `Q`. The
print has instead that `|Q|` is prime to `p = |P|`; then `M ≡ 1 (mod |P|)`, `M ≡ 0 (mod |Q|)`
exists by the Chinese remainder theorem (`exists_nsmul_eq_self_and_zero`), and
`General.SpikeRule.even_of_spike` is the theorem with that hypothesis in place of `M`.
-/

@[expose] public section

namespace SignedDifferenceSets.General

/-- For `gcd(|P|, |Q|) = 1` some `M` acts as `1` on `P` and as `0` on `Q`. -/
theorem exists_nsmul_eq_self_and_zero {P Q : Type*} [AddCommGroup P] [Fintype P]
    [AddCommGroup Q] [Fintype Q] (hPQ : Nat.Coprime (Fintype.card P) (Fintype.card Q)) :
    ∃ M : ℕ, (∀ y : P, M • y = y) ∧ ∀ y : Q, M • y = 0 := by
  obtain ⟨M, hM1, hM0⟩ := Nat.chineseRemainder hPQ 1 0
  refine ⟨M, fun y => ?_, fun y => ?_⟩
  · have h1 : M % Fintype.card P = 1 % Fintype.card P := hM1
    rcases Nat.lt_or_ge 1 (Fintype.card P) with h | h
    · rw [Nat.mod_eq_of_lt h] at h1
      rw [← Nat.div_add_mod M (Fintype.card P), h1, add_nsmul, mul_comm, mul_smul,
        card_nsmul_eq_zero, smul_zero, zero_add, one_nsmul]
    · have : Subsingleton P := Fintype.card_le_one_iff_subsingleton.1 h
      exact Subsingleton.elim _ _
  · obtain ⟨c, hc⟩ := Nat.modEq_zero_iff_dvd.1 hM0
    rw [hc, mul_comm, mul_smul, card_nsmul_eq_zero, smul_zero]

variable {G V P Q : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup V] [Fintype V]
  [DecidableEq V] [AddCommGroup P] [Fintype P] [AddCommGroup Q] [Fintype Q] {k : ℕ} {lam : ℤ}
  {D : G → SignType}

/-- Prop. spike (C100) with `gcd(|P|, |Q|) = 1` (printed) in place of the integer `M`: under the
spike test every fibre of `ψ` is even. -/
theorem SpikeRule.even_of_spike (hD : IsSDS k lam D) (ψ : G →+ V) (hψ : Function.Surjective ψ)
    (hcard : Fintype.card G = 2 * Fintype.card V) (ε : G →+ ZMod 2) {u : G} (hu : ψ u = 0)
    (hεu : ε u = 1) (hn0 : (k : ℤ) - lam ≠ 0)
    (hcop : IsCoprime (Fintype.card V : ℤ) ((k : ℤ) - lam)) {t : ℕ}
    (htV : Nat.Coprime t (Fintype.card V))
    (ht : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (k : ℤ) - lam → ∃ f : ℕ, ∀ x : V, t • x = p ^ f • x)
    (πP : V →+ P) (hπP : Function.Surjective πP) (πQ : V →+ Q) (hπQ : Function.Surjective πQ)
    {cP cQ : ℕ}
    (hcP : Fintype.card V = cP * Fintype.card P) (hcQ : Fintype.card V = cQ * Fintype.card Q)
    (hpP : (Fintype.card P).Prime) (hcQp : cQ.Prime) (hcQo : Odd cQ) (hQo : Odd (Fintype.card Q))
    (hQ1 : ∃ y : Q, y ≠ 0) (hPQ : Nat.Coprime (Fintype.card P) (Fintype.card Q)) {R : ℤ}
    (hR : R * R = (k : ℤ) - lam) (hR2 : (2 : ℤ) ∣ R)
    (hscP : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ R → ∃ i : ℕ, 0 < i ∧ ∀ y : P, p ^ i • y = -y)
    (hcopP : IsCoprime (Fintype.card P : ℤ) R) (htP : ∀ y : P, t • y = y → y = 0)
    (hscQ : ∃ i : ℕ, 0 < i ∧ ∀ y : Q, 2 ^ i • y = -y) {s : ℤ}
    (hs : s * s = k + lam * (2 * Fintype.card V - 1))
    (hspike : _root_.SignedDifferenceSets.SpikeRule.spikeOK (Fintype.card P) R s cP = true) :
    ∀ x, (2 : ℤ) ∣ KleinTomography.twist ε ψ D x := by
  obtain ⟨M, hMP, hMQ⟩ := exists_nsmul_eq_self_and_zero hPQ
  exact _root_.SignedDifferenceSets.SpikeRule.even_of_spike hD ψ hψ hcard ε hu hεu hn0 hcop htV
    ht πP hπP πQ hπQ hcP hcQ hpP hcQp hcQo hQo hQ1 hR hR2 hscP hcopP htP hscQ hMP hMQ hs hspike

end SignedDifferenceSets.General

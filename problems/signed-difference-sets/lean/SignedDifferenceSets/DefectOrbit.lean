module

public import SignedDifferenceSets.MultiplierDefect
public import SignedDifferenceSets.OrbitSearch

/-!
# The orbit exhaust after the multiplier defect (G2 angle A)

A2 (`IsSDS.exists_fixed_of_defect`) makes some SDS with the row's parameters fixed by
`x ↦ t x` on `G` itself, where C9/C10 need `|G|` prime to `n`; its sign sum is `±s` (C1) and
negation turns `−s` into `s`. `DefectOrbitRow` states A2's hypotheses with `n₁ = t^e` and the
orbit exhaust for `s`, all for `decide +kernel` (`not_hasSDS_of_defectOrbitRow`).
-/

@[expose] public section

namespace SignedDifferenceSets

/-- A row `Grp ms`, `(k, λ)` with `k − λ = t^e m₄`, `|G|` prime to `t^e`, `t` prime to `|G|`,
`s² = k + λ (v − 1)`, `v − 2s + λ < t^e`, and the orbit exhaust for `t` and `s`. -/
def DefectOrbitRow (ms : List ℕ) (k : ℕ) (lam : ℤ) (t e m4 s : ℕ) : Prop :=
  (k : ℤ) - lam = ((t ^ e : ℕ) : ℤ) * m4 ∧ 0 < m4 ∧ Nat.Coprime ms.prod (t ^ e) ∧
    IsPrimeTD t ∧ Nat.Coprime t ms.prod ∧ (s : ℤ) * s = k + lam * ((ms.prod : ℤ) - 1) ∧
    (ms.prod : ℤ) - 2 * s + lam < ((t ^ e : ℕ) : ℤ) ∧ orbitExhaust ms k lam t s = true

instance (ms : List ℕ) (k : ℕ) (lam : ℤ) (t e m4 s : ℕ) :
    Decidable (DefectOrbitRow ms k lam t e m4 s) := by
  unfold DefectOrbitRow; infer_instance

/-- A row meeting `DefectOrbitRow` has no SDS. -/
theorem not_hasSDS_of_defectOrbitRow {ms : List ℕ} {k : ℕ} {lam : ℤ} {t e m4 s : ℕ}
    (h : DefectOrbitRow ms k lam t e m4 s) (inst : Fintype (Grp ms)) :
    ¬ @HasSDS (Grp ms) _ inst k lam := by
  rintro ⟨D, hD⟩
  obtain ⟨hn1, hm4, hcopn, htp, htv, hss, hL, hex⟩ := h
  have hcardG : Fintype.card (Grp ms) = ms.prod := Grp.card_eq ms
  have htprime := htp.prime
  obtain ⟨D', hD', hfix⟩ := hD.exists_fixed_of_defect (n₁ := ((t ^ e : ℕ) : ℤ)) (m := m4)
    hn1 (by have := htprime.pos; positivity) (by exact_mod_cast hm4)
    (by rw [hcardG]; exact Nat.isCoprime_iff_coprime.2 hcopn) (s := s)
    (by rw [hcardG]; exact hss) (by rw [hcardG]; exact hL) (t := t)
    (by rw [hcardG]; exact htv) (fun p hp hpd => by
      have hpt : p = t := (Nat.prime_dvd_prime_iff_eq hp htprime).1
        (hp.dvd_of_dvd_pow (Int.natCast_dvd_natCast.1 hpd))
      exact ⟨1, fun x => by rw [hpt, pow_one]⟩)
  have hsum := hD'.sum_sq
  rw [hcardG] at hsum
  have hs2 : (∑ x, (D' x : ℤ)) * (∑ x, (D' x : ℤ)) = (s : ℤ) * s := by rw [← sq, hsum, hss]
  rcases mul_self_eq_mul_self_iff.1 hs2 with h1 | h1
  · exact orbitExhaust_sound hex inst ⟨_, hD', hfix, h1⟩
  · refine orbitExhaust_sound hex inst ⟨_, hD'.neg, fun x => congrArg Neg.neg (hfix x), ?_⟩
    simp only [SignType.coe_neg, Finset.sum_neg_distrib, h1, neg_neg]

end SignedDifferenceSets

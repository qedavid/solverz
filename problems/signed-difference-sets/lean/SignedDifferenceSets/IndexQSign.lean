module

public import SignedDifferenceSets.Complement
public import SignedDifferenceSets.IndexQ

/-!
# F4's index-q reduction, counting with signs (H133)

Refines `IndexQ`'s bound: a term `(D x − D (x + p))²` is at most
`[x free] + 3 [D x = −1] + 3 [D (x + p) = −1]` (two values in `{0, 1}` differ by at most `1`), so
`2 n ≤ #free + 6 M` with `M` the minus points; with the sign sum `s ≥ 0` (C1, C2),
`6 M = 3 (k − s)` (`two_mul_le_forced_minus`). `ForcedSignRow` checks a row breaks this, by
`decide +kernel`. On `ZMod 475` with `n = 121` (N63314, N63320: one minus point) the 95 points of
the index-5 subgroup are the only free ones, and `95 + 6 < 242`.
-/

@[expose] public section

namespace SignedDifferenceSets

namespace IndexQ

section Sums

variable {G : Type*} [AddCommGroup G] [Fintype G] {k : ℕ} {lam : ℤ} {D : G → SignType}

theorem sq_sub_le_minus (a b : SignType) :
    ((a : ℤ) - b) ^ 2 ≤ 1 + 3 * (if a = -1 then 1 else 0) + 3 * (if b = -1 then 1 else 0) := by
  cases a <;> cases b <;> decide

/-- The signed forced-zero bound: `2 n ≤ #{x free} + 3 (k − ∑ D)`. -/
theorem two_mul_le_forced_minus [DecidableEq G] (hD : IsSDS k lam D) {p : G} (hp : p ≠ 0)
    (ts : List ℕ) (hfix : ∀ t ∈ ts, ∀ x, D (t • x) = D x) :
    2 * ((k : ℤ) - lam) ≤
      ((Finset.univ.filter fun x : G => ∀ t ∈ ts, t • x ≠ x + p).card : ℤ) +
        3 * ((k : ℤ) - ∑ x, (D x : ℤ)) := by
  have hb : ∀ x, ((D x : ℤ) - D (x + p)) ^ 2 ≤
      (if ∀ t ∈ ts, t • x ≠ x + p then 1 else 0) + 3 * nInd D x + 3 * nInd D (x + p) := by
    intro x
    have h0 : 0 ≤ nInd D x := nInd_nonneg D x
    have h1 : 0 ≤ nInd D (x + p) := nInd_nonneg D (x + p)
    split_ifs with h
    · have := sq_sub_le_minus (D x) (D (x + p))
      simp only [nInd]
      linarith
    · simp only [not_forall, not_not] at h
      obtain ⟨t, ht, htx⟩ := h
      rw [← htx, hfix t ht x, sub_self]
      have := nInd_nonneg D (t • x)
      norm_num
      linarith
  have hshift : ∑ x, nInd D (x + p) = ∑ x, nInd D x := sum_add_right (nInd D) p
  have hm := hD.two_sum_nInd
  rw [← sum_sq_sub_shift hD hp, Finset.natCast_card_filter]
  calc ∑ x, ((D x : ℤ) - D (x + p)) ^ 2
      ≤ ∑ x, ((if ∀ t ∈ ts, t • x ≠ x + p then 1 else 0) + 3 * nInd D x + 3 * nInd D (x + p)) :=
        Finset.sum_le_sum fun x _ => hb x
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          hshift]
        linarith

end Sums

/-- A row `Grp ms`, `k`, `λ` with multipliers `ts`, the shift numbered `p` and sign sum `s ≥ 0`:
C9's hypotheses (`C9List`), `0 < p < v`, `s² = k + λ (v − 1)` (C1), and
`forcedCount + 3 (k − s) < 2 n`. For `decide`. -/
def ForcedSignRow (ms : List ℕ) (k : ℕ) (lam : ℤ) (ts : List ℕ) (p s : ℕ) : Prop :=
  (∀ m ∈ ms, 0 < m) ∧ C9List ms k lam ts ∧ 0 < p ∧ p < ms.prod ∧
    (s : ℤ) * s = k + lam * ((ms.prod : ℤ) - 1) ∧
    (forcedCountRow ms ts p : ℤ) + 3 * ((k : ℤ) - s) < 2 * ((k : ℤ) - lam)

instance (ms : List ℕ) (k : ℕ) (lam : ℤ) (ts : List ℕ) (p s : ℕ) :
    Decidable (ForcedSignRow ms k lam ts p s) := by
  unfold ForcedSignRow; infer_instance

/-- A row meeting `ForcedSignRow` has no SDS: C9's translate (negated if its sign sum is `−s`)
breaks the signed forced-zero bound. -/
theorem not_hasSDS_of_forcedSignRow {ms : List ℕ} {k : ℕ} {lam : ℤ} {ts : List ℕ} {p s : ℕ}
    (h : ForcedSignRow ms k lam ts p s) (inst : Fintype (Grp ms)) :
    ¬ @HasSDS (Grp ms) _ inst k lam := by
  classical
  rintro ⟨D, hD⟩
  obtain ⟨hms, hc9, hp0, hpv, hs, hcount⟩ := h
  obtain ⟨a, hfix⟩ := exists_translate_fixed_list hc9 hD
  unfold forcedCountRow at hcount
  split at hcount
  · rename_i hms'
    let _inst : Indexed (Grp ms) := Grp.indexed ms hms'
    have hsize : Indexed.size (Grp ms) = ms.prod := by
      rw [← Grp.card_eq ms, Fintype.card_congr (Indexed.equiv (G := Grp ms)), Fintype.card_fin]
    have hpv' : p < Indexed.size (Grp ms) := by rw [hsize]; exact hpv
    have hne : (Indexed.equiv.symm ⟨p, hpv'⟩ : Grp ms) ≠ 0 := by
      intro h0
      have := congrArg (fun x : Grp ms => (Indexed.equiv x : ℕ)) h0
      simp [Indexed.equiv_zero] at this
      omega
    rw [forcedCount_eq ts hpv'] at hcount
    have hD' := hD.translate a
    have hsq := hD'.sum_sq
    rw [Grp.card_eq ms] at hsq
    have hss : (∑ x, (D (x + a) : ℤ)) * (∑ x, (D (x + a) : ℤ)) = (s : ℤ) * s := by
      rw [← sq, hsq, hs]
    rcases mul_self_eq_mul_self_iff.1 hss with h1 | h1
    · have := two_mul_le_forced_minus hD' hne ts hfix
      linarith
    · have hfix' : ∀ t ∈ ts, ∀ x, -D (t • x + a) = -D (x + a) := fun t ht x => by
        rw [hfix t ht x]
      have := two_mul_le_forced_minus hD'.neg hne ts hfix'
      simp only [SignType.coe_neg, Finset.sum_neg_distrib, h1, neg_neg] at this
      linarith
  · exact absurd hms ‹_›

end IndexQ

end SignedDifferenceSets

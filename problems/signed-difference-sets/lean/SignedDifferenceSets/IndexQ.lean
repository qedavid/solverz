module

public import SignedDifferenceSets.MultiplierWitt
public import SignedDifferenceSets.OrbitSearch

/-!
# F4's index-q reduction, counting form (H133)

For an SDS `D` and any `p₀ ≠ 0`, `∑ₓ (D x − D (x + p₀))² = 2 (k − λ)` (`sum_sq_sub_shift`). If
`D` is fixed by the multipliers `t ∈ T` (C9 gives one translate fixed by all of them), the terms
with `t x = x + p₀` for some `t ∈ T` vanish (F4's forced zeros: off the index-`q` subgroup
`t ≡ 1 mod e/q` gives `t x = x + p₀`), and each other term is at most `4`. So
`2 n ≤ 4 · #{x : t x ≠ x + p₀ for every t ∈ T}` (`false_of_forcedCount`). `ForcedRow` checks
that a row breaks this, by `decide +kernel`.
-/

@[expose] public section

namespace SignedDifferenceSets

namespace IndexQ

open OrbitSearch

section Sums

variable {G : Type*} [AddCommGroup G] [Fintype G] {k : ℕ} {lam : ℤ} {D : G → SignType}

/-- `∑ₓ (D x − D (x + p₀))² = 2 (k − λ)` for `p₀ ≠ 0`. -/
theorem sum_sq_sub_shift (hD : IsSDS k lam D) {p : G} (hp : p ≠ 0) :
    ∑ x, ((D x : ℤ) - D (x + p)) ^ 2 = 2 * ((k : ℤ) - lam) := by
  classical
  have h0 := hD.autocorr 0
  have hp' := hD.autocorr p
  simp only [add_zero, ite_true, sub_add_cancel] at h0
  simp only [hp, ite_false, zero_add] at hp'
  have hsh : ∑ x, (D (x + p) : ℤ) * D (x + p) = ∑ x, (D x : ℤ) * D x :=
    Fintype.sum_equiv (Equiv.addRight p) _ _ fun _ => rfl
  have e : ∀ x, ((D x : ℤ) - D (x + p)) ^ 2 =
      (D x : ℤ) * D x + (D (x + p) : ℤ) * D (x + p) - 2 * ((D x : ℤ) * D (x + p)) :=
    fun x => by ring
  simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsh, h0, hp']
  ring

theorem sq_sub_le_four (a b : SignType) : ((a : ℤ) - b) ^ 2 ≤ 4 := by
  cases a <;> cases b <;> decide

/-- The forced-zero bound: `2 n ≤ 4 · #{x : t x ≠ x + p₀ for every t ∈ T}`. -/
theorem two_mul_le_forced [DecidableEq G] (hD : IsSDS k lam D) {p : G} (hp : p ≠ 0)
    (ts : List ℕ) (hfix : ∀ t ∈ ts, ∀ x, D (t • x) = D x) :
    2 * ((k : ℤ) - lam) ≤
      4 * ((Finset.univ.filter fun x : G => ∀ t ∈ ts, t • x ≠ x + p).card : ℤ) := by
  rw [← sum_sq_sub_shift hD hp, Finset.natCast_card_filter, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  split_ifs with h
  · simpa using sq_sub_le_four (D x) (D (x + p))
  · simp only [not_forall, not_not] at h
    obtain ⟨t, ht, htx⟩ := h
    rw [← htx, hfix t ht x]
    simp

end Sums

/-! ### The count on numbered elements -/

section Indexed

variable {G : Type*} [AddCommGroup G] [Indexed G]

/-- The numbers `y < v` with `t y ≠ y + p` for every `t ∈ ts` (through `mulIdx`, `add`). -/
def forcedCount (v : ℕ) (add : ℕ → ℕ → ℕ) (ts : List ℕ) (p : ℕ) : ℕ :=
  countTo (fun y => ts.all fun t => mulIdx add y t t != add y p) v

variable [Fintype G] {k : ℕ} {lam : ℤ} {D : G → SignType}

/-- `forcedCount` counts the `x : G` with `t x ≠ x + p` for every `t ∈ ts`. -/
theorem forcedCount_eq [DecidableEq G] (ts : List ℕ) {p : ℕ} (hp : p < Indexed.size G) :
    forcedCount (Indexed.size G) (Indexed.addIdx G) ts p =
      (Finset.univ.filter fun x : G =>
        ∀ t ∈ ts, t • x ≠ x + Indexed.equiv.symm ⟨p, hp⟩).card := by
  have key (x : G) : (ts.all fun t => mulIdx (Indexed.addIdx G) (Indexed.equiv x) t t !=
      Indexed.addIdx G (Indexed.equiv x) p) = true ↔
        ∀ t ∈ ts, t • x ≠ x + Indexed.equiv.symm ⟨p, hp⟩ := by
    simp only [List.all_eq_true, bne_iff_ne, ne_eq]
    refine forall₂_congr fun t _ => not_congr ?_
    rw [← Indexed.equiv_nsmul x t t le_rfl]
    have hpe : p = (Indexed.equiv (Indexed.equiv.symm ⟨p, hp⟩ : G) : ℕ) := by simp
    conv_lhs => rw [hpe, ← Indexed.equiv_add]
    rw [Fin.val_inj, Equiv.apply_eq_iff_eq]
  rw [forcedCount, countTo_eq]
  symm
  refine Finset.card_bij (fun x _ => (Indexed.equiv x : ℕ)) (fun x hx => ?_)
    (fun x _ y _ h => Indexed.equiv.injective (Fin.ext h)) (fun i hi => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨(Indexed.equiv x).isLt, (key x).2 hx⟩
  · simp only [Finset.mem_filter, Finset.mem_range] at hi
    refine ⟨Indexed.equiv.symm ⟨i, hi.1⟩, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (key _).1 (by simpa using hi.2)

/-- If `4 · forcedCount < 2 n` for some `p ≠ 0`, no SDS on `G` is fixed by every `t ∈ ts`. -/
theorem false_of_forcedCount (hD : IsSDS k lam D) (ts : List ℕ)
    (hfix : ∀ t ∈ ts, ∀ x, D (t • x) = D x) {p : ℕ} (hp : p < Indexed.size G) (hp0 : p ≠ 0)
    (h : 4 * (forcedCount (Indexed.size G) (Indexed.addIdx G) ts p : ℤ) < 2 * ((k : ℤ) - lam)) :
    False := by
  classical
  have hne : (Indexed.equiv.symm ⟨p, hp⟩ : G) ≠ 0 := by
    intro h0
    apply hp0
    have := congrArg (fun x : G => (Indexed.equiv x : ℕ)) h0
    simpa [Indexed.equiv_zero] using this
  have := two_mul_le_forced hD hne ts hfix
  rw [forcedCount_eq ts hp] at h
  convert (lt_irrefl _ (lt_of_le_of_lt this h))

end Indexed

/-! ### Rows -/

/-- C9's hypotheses for the multipliers `ts` on the row `Grp ms`: `n = k − λ > 0` prime to `v`,
each `t` prime to `v` and `≡ q^f` on every factor for each prime `q ∣ n`. By trial division. -/
def C9List (ms : List ℕ) (k : ℕ) (lam : ℤ) (ts : List ℕ) : Prop :=
  0 < (k : ℤ) - lam ∧ Nat.Coprime ms.prod ((k : ℤ) - lam).toNat ∧
    ∀ t ∈ ts, Nat.Coprime t ms.prod ∧
      ∀ q ∈ List.range (((k : ℤ) - lam).toNat + 1), ((k : ℤ) - lam).toNat % q = 0 →
        IsPrimeTD q → ∃ f ∈ List.range ms.prod, ∀ m ∈ ms, t % m = q ^ f % m

instance (ms : List ℕ) (k : ℕ) (lam : ℤ) (ts : List ℕ) : Decidable (C9List ms k lam ts) := by
  unfold C9List; infer_instance

/-- C9 for a list: some translate of an SDS on `Grp ms` is fixed by every `t ∈ ts`. -/
theorem exists_translate_fixed_list {ms : List ℕ} {k : ℕ} {lam : ℤ} {ts : List ℕ}
    (h : C9List ms k lam ts) [Fintype (Grp ms)] {D : Grp ms → SignType} (hD : IsSDS k lam D) :
    ∃ a : Grp ms, ∀ t ∈ ts, ∀ x, D (t • x + a) = D (x + a) := by
  obtain ⟨hn, hcop, hts⟩ := h
  have hnz : (k : ℤ) - lam = (((k : ℤ) - lam).toNat : ℤ) := (Int.toNat_of_nonneg hn.le).symm
  have hpos : 0 < ((k : ℤ) - lam).toNat := by omega
  have hcard : Fintype.card (Grp ms) = ms.prod := Grp.card_eq ms
  have hcopZ : IsCoprime (Fintype.card (Grp ms) : ℤ) ((k : ℤ) - lam) := by
    rw [hcard, hnz]
    exact Nat.isCoprime_iff_coprime.2 hcop
  obtain ⟨a, ha⟩ := hD.exists_translate_fixed' hn.ne' hcopZ
  refine ⟨a, fun t ht => ?_⟩
  obtain ⟨htv, hpf⟩ := hts t ht
  exact ha t (by rw [hcard]; exact htv) fun q hq hqn => by
    rw [hnz, Int.natCast_dvd_natCast] at hqn
    obtain ⟨f, -, hf⟩ := hpf q (List.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd hpos hqn)))
      (Nat.mod_eq_zero_of_dvd hqn) (isPrimeTD_of_prime hq)
    exact ⟨f, Grp.nsmul_eq_of_mod ms hf⟩

/-- The forced count on the row `Grp ms` (every factor positive), else `0`. -/
def forcedCountRow (ms : List ℕ) (ts : List ℕ) (p : ℕ) : ℕ :=
  if h : ∀ m ∈ ms, 0 < m then
    @forcedCount (@Indexed.size (Grp ms) _ (Grp.indexed ms h))
      (@Indexed.addIdx (Grp ms) _ (Grp.indexed ms h)) ts p
  else 0

/-- A row `Grp ms`, `k`, `λ` with multipliers `ts` and the shift numbered `p`: C9's hypotheses
(`C9List`), `0 < p < v`, and `4 · forcedCount < 2 n`. For `decide`. -/
def ForcedRow (ms : List ℕ) (k : ℕ) (lam : ℤ) (ts : List ℕ) (p : ℕ) : Prop :=
  (∀ m ∈ ms, 0 < m) ∧ C9List ms k lam ts ∧ 0 < p ∧ p < ms.prod ∧
    4 * (forcedCountRow ms ts p : ℤ) < 2 * ((k : ℤ) - lam)

instance (ms : List ℕ) (k : ℕ) (lam : ℤ) (ts : List ℕ) (p : ℕ) :
    Decidable (ForcedRow ms k lam ts p) := by
  unfold ForcedRow; infer_instance

/-- A row meeting `ForcedRow` has no SDS: C9 gives a translate fixed by every `t ∈ ts`, which
breaks the forced-zero bound. -/
theorem not_hasSDS_of_forcedRow {ms : List ℕ} {k : ℕ} {lam : ℤ} {ts : List ℕ} {p : ℕ}
    (h : ForcedRow ms k lam ts p) (inst : Fintype (Grp ms)) : ¬ @HasSDS (Grp ms) _ inst k lam := by
  rintro ⟨D, hD⟩
  obtain ⟨hms, hc9, hp0, hpv, hcount⟩ := h
  obtain ⟨a, hfix⟩ := exists_translate_fixed_list hc9 hD
  unfold forcedCountRow at hcount
  split at hcount
  · rename_i hms'
    have hsize : @Indexed.size (Grp ms) _ (Grp.indexed ms hms') = ms.prod := by
      rw [← Grp.card_eq ms, Fintype.card_congr (@Indexed.equiv (Grp ms) _ (Grp.indexed ms hms')),
        Fintype.card_fin]
    exact @false_of_forcedCount (Grp ms) _ (Grp.indexed ms hms') inst k lam _ (hD.translate a) ts
      hfix p (by rw [hsize]; exact hpv) hp0.ne' hcount
  · exact absurd hms ‹_›

end IndexQ

end SignedDifferenceSets

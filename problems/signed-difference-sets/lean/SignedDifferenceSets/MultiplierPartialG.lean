module

public import SignedDifferenceSets.FixedSubgroup
public import SignedDifferenceSets.MultiplierPartial

/-!
# The partial multiplier theorem on the whole group (R86, Angle 3)

C50 (`MultiplierPartial.lean`) taken at `H = G` (`a = D`, `c = 1`, `μ = λ`): for an SDS with
`gcd(v, n) = 1`, `n = n₁ m`, sign sum `s` and `v − 2s + λ < n₁ (L + 1)`, if `PointMass G m L`
holds (from `trivCheck` over the cycles of `t'`, a power of each prime of `m`), one translate of
`D` is fixed by every `t` prime to `v` that is a power of each prime of `n₁` on `G`
(`IsSDS.exists_translate_fixed_mf`). This group `M₁ = ⋂_(q ∣ n₁) ⟨q⟩` contains C9's `M`, and is
cyclic. The translate then feeds the orbit exhaust (`MFGOrbitRow`) or the fixed-subgroup
congruences, C66 (`MFGFixedRow`), in place of C9's translate.
-/

@[expose] public section

namespace SignedDifferenceSets

namespace MFG

open MF CosetSearch OrbitSearch FixedSub

/-- `u` is `≡ p^f` on every factor of `ms` for each prime `p ∣ n₁` (trial division). -/
def PowOf (ms : List ℕ) (n₁ u : ℕ) : Prop :=
  ∀ p ∈ List.range (n₁ + 1), n₁ % p = 0 → IsPrimeTD p →
    ∃ f ∈ List.range ms.prod, ∀ d ∈ ms, u % d = p ^ f % d

instance (ms : List ℕ) (n₁ u : ℕ) : Decidable (PowOf ms n₁ u) := by
  unfold PowOf; infer_instance

theorem PowOf.spec {ms : List ℕ} {n₁ u : ℕ} (h : PowOf ms n₁ u) (hn₁ : 0 < n₁) :
    ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (n₁ : ℤ) → ∃ f : ℕ, ∀ x : Grp ms, u • x = p ^ f • x :=
  fun p hp hpn => by
    have hpn' : p ∣ n₁ := Int.natCast_dvd_natCast.1 hpn
    obtain ⟨f, -, hf⟩ := h p (List.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd hn₁ hpn')))
      (Nat.mod_eq_zero_of_dvd hpn') (isPrimeTD_of_prime hp)
    exact ⟨f, Grp.nsmul_eq_of_mod ms hf⟩

/-- MF at `H = G`: a translate of `D` fixed by every `t` of `M₁` at once. -/
theorem IsSDS.exists_translate_fixed_mf {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {k : ℕ} {lam : ℤ} {D : G → SignType} (hD : IsSDS k lam D)
    (hn0 : (k : ℤ) - lam ≠ 0) (hcop : IsCoprime (Fintype.card G : ℤ) ((k : ℤ) - lam))
    {n₁ m : ℤ} (hnm : (k : ℤ) - lam = n₁ * m) (hn₁ : 0 < n₁) {s : ℤ}
    (hs : ∑ x, (D x : ℤ) = s) {L : ℤ} (hL : (Fintype.card G : ℤ) - 2 * s + lam < n₁ * (L + 1))
    (hpt : PointMass G m L) :
    ∃ c₀ : G, ∀ t : ℕ, Nat.Coprime t (Fintype.card G) →
      (∀ p : ℕ, p.Prime → (p : ℤ) ∣ n₁ → ∃ f : ℕ, ∀ x : G, t • x = p ^ f • x) →
        ∀ x, D (t • x + c₀) = D (x + c₀) := by
  obtain ⟨c₀, hc₀⟩ := exists_translate_fixed_of_partial (a := fun x => (D x : ℤ)) hD.autocorr
    hn0 hcop hnm hn₁ (c := 1) (fun x => by cases D x <;> simp) hs
    (by simp only [Nat.cast_one, one_mul, mul_one]; exact hL) hpt
  exact ⟨c₀, fun t ht hp x => sign_eq_of_cast_eq (hc₀ t ht hp x)⟩

/-! ### Rows -/

/-- MF's hypotheses at `H = G` on the row `Grp ms`: `n = k − λ > 0` prime to `v`, `n₁ ∣ n`,
`t'` prime to `v` and a power of each prime of `m = n / n₁`, C1 (`s² = k + λ (v − 1)`),
`v − 2s + λ < n₁ (L + 1)`, and `trivCheck` for `PointMass`. For `decide +kernel`. -/
def MFGRow (ms : List ℕ) (k : ℕ) (lam : ℤ) (n₁ L t' : ℕ) (s : ℤ) : Prop :=
  0 < (k : ℤ) - lam ∧ Nat.Coprime ms.prod ((k : ℤ) - lam).toNat ∧
    0 < n₁ ∧ ((k : ℤ) - lam).toNat % n₁ = 0 ∧
    Nat.Coprime t' ms.prod ∧ PowOf ms (mfM k lam n₁) t' ∧
    s * s = k + lam * ((ms.prod : ℤ) - 1) ∧
    (ms.prod : ℤ) - 2 * s + lam < n₁ * ((L : ℤ) + 1) ∧
    onGrp ms (fun v add => trivCheck v add t' L (mfM k lam n₁)) = true

instance (ms : List ℕ) (k : ℕ) (lam : ℤ) (n₁ L t' : ℕ) (s : ℤ) :
    Decidable (MFGRow ms k lam n₁ L t' s) := by
  unfold MFGRow; infer_instance

/-- On an `MFGRow`, every SDS has a translate or negated translate with sign sum `s` fixed by
every `u` prime to `v` that is a power of each prime of `n₁`. -/
theorem exists_fixed_of_mfgRow {ms : List ℕ} {k : ℕ} {lam : ℤ} {n₁ L t' : ℕ} {s : ℤ}
    (h : MFGRow ms k lam n₁ L t' s) (inst : Fintype (Grp ms)) {D₀ : Grp ms → SignType}
    (hD₀ : IsSDS k lam D₀) :
    ∃ D : Grp ms → SignType, IsSDS k lam D ∧ ∑ x, (D x : ℤ) = s ∧
      ∀ u : ℕ, Nat.Coprime u ms.prod → PowOf ms n₁ u → ∀ x, D (u • x) = D x := by
  obtain ⟨hn, hcop, hn₁, hn₁n, ht'v, ht'p, hss, hL, hchk⟩ := h
  obtain ⟨hms, hchk⟩ := onGrp_spec hchk
  have hcard : Fintype.card (Grp ms) = ms.prod := Grp.card_eq ms
  have hnz : (k : ℤ) - lam = (((k : ℤ) - lam).toNat : ℤ) := (Int.toNat_of_nonneg hn.le).symm
  obtain ⟨m, hm⟩ : n₁ ∣ ((k : ℤ) - lam).toNat := Nat.dvd_of_mod_eq_zero hn₁n
  have hmM : mfM k lam n₁ = m := by rw [mfM, hm, Nat.mul_div_cancel_left _ hn₁]
  rw [hmM] at ht'p hchk
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hm; omega
  have hnm : (k : ℤ) - lam = (n₁ : ℤ) * (m : ℤ) := by rw [hnz, hm]; push_cast; ring
  have hcopZ : IsCoprime (Fintype.card (Grp ms) : ℤ) ((k : ℤ) - lam) := by
    rw [hcard, hnz]; exact Nat.isCoprime_iff_coprime.2 hcop
  have hcopm : IsCoprime (Fintype.card (Grp ms) : ℤ) (m : ℤ) :=
    hcopZ.of_isCoprime_of_dvd_right ⟨n₁, by rw [hnm, mul_comm]⟩
  have hpt : PointMass (Grp ms) m L :=
    @pointMass_of_trivCheck (Grp ms) _ _ _ (Grp.indexed ms hms) _ (by exact_mod_cast hm0) hcopm
      _ _ (by rw [hcard]; exact ht'v) (ht'p.spec hm0) hchk
  have key : ∀ D : Grp ms → SignType, IsSDS k lam D → ∑ x, (D x : ℤ) = s →
      ∃ D' : Grp ms → SignType, IsSDS k lam D' ∧ ∑ x, (D' x : ℤ) = s ∧
        ∀ u : ℕ, Nat.Coprime u ms.prod → PowOf ms n₁ u → ∀ x, D' (u • x) = D' x := by
    intro D hD hsD
    obtain ⟨c₀, hc₀⟩ := IsSDS.exists_translate_fixed_mf hD (by omega) hcopZ hnm
      (by exact_mod_cast hn₁) hsD (by rw [hcard]; exact hL) hpt
    refine ⟨fun x => D (x + c₀), hD.translate c₀, ?_,
      fun u hu hpu x => hc₀ u (by rw [hcard]; exact hu) (hpu.spec hn₁) x⟩
    rw [← hsD]
    exact Fintype.sum_equiv (Equiv.addRight c₀) _ _ fun _ => rfl
  have hsq := hD₀.sum_sq
  rw [hcard] at hsq
  have hss' : (∑ x, (D₀ x : ℤ)) * (∑ x, (D₀ x : ℤ)) = s * s := by rw [← sq, hsq, hss]
  rcases mul_self_eq_mul_self_iff.1 hss' with h1 | h1
  · exact key D₀ hD₀ h1
  · exact key _ hD₀.neg (by simp only [SignType.coe_neg, Finset.sum_neg_distrib, h1, neg_neg])

/-- An `MFGRow` whose orbit exhaust under `x ↦ t x` (`t ∈ M₁`) holds for `s`. -/
def MFGOrbitRow (ms : List ℕ) (k : ℕ) (lam : ℤ) (n₁ L t' t : ℕ) (s : ℤ) : Prop :=
  MFGRow ms k lam n₁ L t' s ∧ Nat.Coprime t ms.prod ∧ PowOf ms n₁ t ∧
    orbitExhaust ms k lam t s = true

instance (ms : List ℕ) (k : ℕ) (lam : ℤ) (n₁ L t' t : ℕ) (s : ℤ) :
    Decidable (MFGOrbitRow ms k lam n₁ L t' t s) := by
  unfold MFGOrbitRow; infer_instance

/-- An `MFGOrbitRow` has no SDS: MF's translate is fixed by `t`, and the exhaust finds none. -/
theorem not_hasSDS_of_mfgOrbitRow {ms : List ℕ} {k : ℕ} {lam : ℤ} {n₁ L t' t : ℕ} {s : ℤ}
    (h : MFGOrbitRow ms k lam n₁ L t' t s) (inst : Fintype (Grp ms)) :
    ¬ @HasSDS (Grp ms) _ inst k lam := by
  rintro ⟨D₀, hD₀⟩
  obtain ⟨hr, htv, htp, hex⟩ := h
  obtain ⟨D, hD, hs, hfix⟩ := exists_fixed_of_mfgRow hr inst hD₀
  exact orbitExhaust_sound hex inst ⟨D, hD, hfix t htv htp, hs⟩

/-- An `MFGRow` with C66's checks for `t ∈ us ⊆ M₁` (`FixedSubgroup.lean`). -/
def MFGFixedRow (ms : List ℕ) (k : ℕ) (lam : ℤ) (n₁ L t' t : ℕ) (us : List ℕ) (s : ℤ)
    (c : Cert) : Prop :=
  MFGRow ms k lam n₁ L t' s ∧ t ∈ us ∧ (∀ u ∈ us, Nat.Coprime u ms.prod ∧ PowOf ms n₁ u) ∧
    fixedSubPre ms k lam t us s c = true

instance (ms : List ℕ) (k : ℕ) (lam : ℤ) (n₁ L t' t : ℕ) (us : List ℕ) (s : ℤ) (c : Cert) :
    Decidable (MFGFixedRow ms k lam n₁ L t' t us s c) := by
  unfold MFGFixedRow; infer_instance

/-- An `MFGFixedRow` whose search chunks all hold has no SDS: MF's translate is fixed by every
`u ∈ us`, and C66's search finds none. -/
theorem not_hasSDS_of_mfgFixedRow {ms : List ℕ} {k : ℕ} {lam : ℤ} {n₁ L t' t : ℕ}
    {us : List ℕ} {s : ℤ} {c : Cert} {N : ℕ} (h : MFGFixedRow ms k lam n₁ L t' t us s c)
    (hch : chunkOk c 0 N = true) (hN : 2 ^ c.j ≤ N) (inst : Fintype (Grp ms)) :
    ¬ @HasSDS (Grp ms) _ inst k lam := by
  rintro ⟨D₀, hD₀⟩
  obtain ⟨hr, htu, hus, hpre⟩ := h
  obtain ⟨D, hD, hs, hfix⟩ := exists_fixed_of_mfgRow hr inst hD₀
  unfold fixedSubPre at hpre
  split_ifs at hpre with hms
  exact @false_of_preCheck _ _ (Grp.indexed ms hms) _ _ _ _ _ _ _ hpre _ hch hN _ hD
    (hfix t (hus t htu).1 (hus t htu).2) (fun u hu => hfix u (hus u hu).1 (hus u hu).2) hs

end MFG

end SignedDifferenceSets

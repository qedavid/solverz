module

public import SignedDifferenceSets.MaEPatternSound
public import SignedDifferenceSets.MaEPatternRoots

/-!
# C113's full criterion at `j = 1`, `c < p^b`: rows

On a C21 quotient `ZMod p × K` (written `ZMod (1 * p) × K`) with fibres `c < p^b` Theorem E's
pattern is `0/1`; its column `κ` is the list of `x < p` with `E(x, κ) = 1`, its root
`ζ κ = ζ(0, κ)`. They meet the hypotheses of `MaEPattern.false_of_fullDead`: (F2) and (S2) from the
coset sums, (E1) as column correlations, the root relations, the box and C7's bounds through
`Σ_x g(Y(x, κ)) = p g(a) + σ (g(a + p^b) − g(a))` (`IsSDS.false_of_fullDead`). `EPatternCert`
carries the quotient, `s`, the centre `t` and the root list; `EPatternCert.not_hasSDS` checks a row
by `decide +kernel`.
-/

@[expose] public section

namespace SignedDifferenceSets

namespace MaEPattern

/-- `Σ_{i < n} [i ∈ T ∧ Q i] = |T ∩ Q|` for `T` without duplicates below `n`. -/
theorem sum_range_ite_mem {n : ℕ} {T : List ℕ} (hT : T.Nodup) (hTn : ∀ x ∈ T, x < n)
    (Q : ℕ → Prop) [DecidablePred Q] :
    ∑ i ∈ Finset.range n, (if i ∈ T ∧ Q i then (1 : ℤ) else 0) =
      (T.filter fun x => decide (Q x)).length := by
  rw [Finset.sum_boole]
  have : (Finset.range n).filter (fun i => i ∈ T ∧ Q i) =
      (T.filter fun x => decide (Q x)).toFinset := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset, List.mem_filter,
      decide_eq_true_eq]
    constructor
    · rintro ⟨-, h1, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨hTn i h1, h1, h2⟩
  rw [this, List.toFinset_card_of_nodup (hT.filter _)]

end MaEPattern

open MaEPattern

section SDS

variable {G K : Type} [AddCommGroup G] [Fintype G] [AddCommGroup K] [Fintype K] [DecidableEq K]

omit [DecidableEq K] in
/-- C113's full criterion at `j = 1`: on a C21 quotient `ZMod (1 p) × K` with fibres
`c < p^b`, `k − λ = p^(2b) n'`, `n' > 0` and `s² = k + λ (v − 1)`, a passing `fullDead` leaves no
SDS. -/
theorem IsSDS.false_of_fullDead {p i b c k n' : ℕ} {lam s t : ℤ} {roots : List (List ℤ)}
    [hp : Fact p.Prime] [NeZero (1 * p)] [Indexed K] {φ : G →+ ZMod (1 * p) × K}
    (hφ : Function.Surjective φ) (hcard : Fintype.card G = c * Fintype.card (ZMod (1 * p) × K))
    (hi : 0 < i) (hc : ∀ x : K, p ^ i • x = -x) (hn : (k : ℤ) - lam = (p : ℤ) ^ (2 * b) * n')
    (hn0 : 0 < n') (hcq : c < p ^ b) (hcert : CycloFacts p 1)
    (hs : s * s = k + lam * ((Fintype.card G : ℤ) - 1)) {D : G → SignType} (hD : IsSDS k lam D)
    (hchk : fullDead p b c k lam s n' (Indexed.size K) (Indexed.addIdx K) t roots = true) :
    False := by
  classical
  obtain ⟨D, hD, hsD⟩ := hD.exists_sum_eq hs
  have hp0 : 0 < p := hp.out.pos
  have hc1 : 1 ≤ c := one_le_of_card hcard
  have hb : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · rw [h, pow_zero] at hcq
      omega
    · exact h
  obtain ⟨ζ, E, hY, hE0, hEz, hEb, hE1, -, hζc, hsum, hcorr, hbox⟩ :=
    hD.exists_epattern_root (n' := (n' : ℤ)) hφ hcard hi hc hn hb hcert
  set π := maQuot K 1 p with hπ
  have hq : (0 : ℤ) < (p : ℤ) ^ b := pow_pos (by exact_mod_cast hp0) b
  have hcq' : (c : ℤ) < (p : ℤ) ^ b := by exact_mod_cast hcq
  have hEle : ∀ h, E h ≤ 1 := fun h => by
    by_contra hlt
    have h2 : (2 : ℤ) ≤ E h := by omega
    have := mul_le_mul_of_nonneg_left h2 hq.le
    linarith [hEb h]
  have h01 : ∀ h, E h = 0 ∨ E h = 1 := fun h => by
    have := hE0 h
    have := hEle h
    omega
  have hpn : 1 * p = p := one_mul p
  have hval : ∀ y : ZMod (1 * p), y.val < p := fun y => by
    have := ZMod.val_lt y
    omega
  have hπy : ∀ (y : ZMod (1 * p)) (κ : K), π (y, κ) = (0, κ) :=
    fun y κ => Prod.ext (Subsingleton.elim _ _) rfl
  have hsumHb : ∀ f : ZMod 1 × K → ℤ, ∑ hb, f hb = ∑ κ, f (0, κ) := fun f => by
    rw [Fintype.sum_prod_type, Fintype.sum_subsingleton _ (0 : ZMod 1)]
  -- the columns
  set col : K → List ℕ := fun κ =>
    (List.range p).filter fun x => decide (E ((x : ZMod (1 * p)), κ) = 1) with hcol
  have hcolnd : ∀ κ, (col κ).Nodup := fun κ => (List.nodup_range).filter _
  have hcolp : ∀ κ, ∀ x ∈ col κ, x < p := fun κ x hx => by
    simp only [hcol, List.mem_filter, List.mem_range] at hx
    exact hx.1
  have hEeq : ∀ (y : ZMod (1 * p)) (κ : K), E (y, κ) = if y.val ∈ col κ then 1 else 0 := by
    intro y κ
    have hm : y.val ∈ col κ ↔ E (y, κ) = 1 := by
      simp only [hcol, List.mem_filter, List.mem_range, decide_eq_true_eq, ZMod.natCast_zmod_val]
      exact ⟨fun h => h.2, fun h => ⟨hval y, h⟩⟩
    by_cases h : E (y, κ) = 1
    · rw [ite_eq_left (hm.2 h), h]
    · rw [ite_eq_right (fun h' => h (hm.1 h'))]
      exact (h01 _).resolve_right h
  have hcast : ∀ d : ℕ, d < p → ((d : ZMod (1 * p))).val = d := fun d hd =>
    ZMod.val_cast_of_lt (by omega)
  have hsumZ : ∀ f : ℕ → ℤ, ∑ y : ZMod (1 * p), f y.val = ∑ x ∈ Finset.range p, f x := by
    intro f
    calc ∑ y : ZMod (1 * p), f y.val
        = ∑ i ∈ Finset.range (Indexed.size (ZMod (1 * p))), f i := sum_equiv f
      _ = ∑ i ∈ Finset.range p, f i := by
        rw [show Finset.range (Indexed.size (ZMod (1 * p))) = Finset.range p from
          congrArg Finset.range hpn]
  -- the coset sums are the column lengths
  have hσ : ∀ κ, cosetSum K 1 p E (0, κ) = (col κ).length := by
    intro κ
    have h1 := cosetSum_eq E ((0 : ZMod (1 * p)), κ)
    rw [hπy] at h1
    rw [← h1]
    have e : ∀ t' ∈ Finset.range p, E (((0 : ZMod (1 * p)), κ) + t' • maGen K 1 p) =
        if t' ∈ col κ then 1 else 0 := by
      intro t' ht'
      have : ((0 : ZMod (1 * p)), κ) + t' • maGen K 1 p = ((t' : ZMod (1 * p)), κ) := by
        simp [maGen, Prod.smul_mk, nsmul_eq_mul]
      rw [this, hEeq, hcast t' (Finset.mem_range.1 ht')]
    rw [Finset.sum_congr rfl e]
    have := sum_range_ite_mem (hcolnd κ) (hcolp κ) (fun _ => True)
    simpa using this
  -- (E1) as column correlations
  have hcorrE : ∀ (γ : K) (d : ℕ), d < p →
      autoCorr E ((d : ZMod (1 * p)), γ) = ∑ κ, (corr p (col κ) (col (κ + γ)) d : ℤ) := by
    intro γ d hd
    rw [autoCorr, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun κ _ => ?_
    have e : ∀ y : ZMod (1 * p), E (y, κ) * E ((y, κ) + ((d : ZMod (1 * p)), γ)) =
        if y.val ∈ col κ ∧ (y.val + d) % p ∈ col (κ + γ) then 1 else 0 := by
      intro y
      rw [Prod.mk_add_mk, hEeq, hEeq, ZMod.val_add, hcast d hd,
        congrArg ((y.val + d) % ·) hpn]
      by_cases h1 : y.val ∈ col κ <;> by_cases h2 : (y.val + d) % p ∈ col (κ + γ) <;>
        simp [h1, h2]
    simp only [e]
    rw [hsumZ fun x => if x ∈ col κ ∧ (x + d) % p ∈ col (κ + γ) then (1 : ℤ) else 0,
      sum_range_ite_mem (hcolnd κ) (hcolp κ)]
    rfl
  -- the bounds of a column
  have hcardH : Fintype.card (ZMod (1 * p) × K) = p * Fintype.card (ZMod 1 × K) := by
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card]
    ring
  have hσle : ∀ hb, cosetSum K 1 p E hb ≤ p - 1 := by
    intro hb
    obtain ⟨h, rfl⟩ := maQuot_surjective K 1 p hb
    obtain ⟨x, hx, hx0⟩ := hEz h
    rw [cosetSum, ← Finset.add_sum_erase _ _ hx, hx0, zero_add]
    have hle := Finset.sum_le_card_nsmul ((fibre (maQuot K 1 p) (maQuot K 1 p h)).erase x) E 1
      fun z _ => hEle z
    rw [Finset.card_erase_of_mem hx, card_fibre_eq (maQuot_surjective K 1 p) hcardH,
      nsmul_eq_mul, mul_one, Nat.cast_sub hp0] at hle
    simpa using hle
  have hlen : ∀ κ, (col κ).length ≤ p - 1 := fun κ => by
    have := hσle (0, κ)
    rw [hσ] at this
    omega
  -- `Σ_x g(Y(x, κ))`
  have hfib : ∀ hb, (fibre π hb).card = p := card_fibre_eq (maQuot_surjective K 1 p) hcardH
  have hsumY : ∀ g : ℤ → ℤ, ∑ h, g (contract φ D h) =
      ∑ κ, mterm p b g (ζ (0, κ)) (col κ).length := by
    intro g
    rw [← sum_fibre π, hsumHb]
    refine Finset.sum_congr rfl fun κ _ => ?_
    have e : ∀ x ∈ fibre π (0, κ), g (contract φ D x) =
        g (ζ (0, κ) - (p : ℤ) ^ (b - 1) * cosetSum K 1 p E (0, κ)) +
          (g (ζ (0, κ) - (p : ℤ) ^ (b - 1) * cosetSum K 1 p E (0, κ) + (p : ℤ) ^ b) -
            g (ζ (0, κ) - (p : ℤ) ^ (b - 1) * cosetSum K 1 p E (0, κ))) * E x := by
      intro x hx
      rw [hY, (Finset.mem_filter.1 hx).2]
      rcases h01 x with e | e <;> rw [e] <;> ring_nf
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_const, hfib, ← Finset.mul_sum,
      ← cosetSum, hσ, mterm, nsmul_eq_mul]
    ring
  -- the column hypotheses
  refine MaEPattern.false_of_fullDead (fun κ => col κ) (fun κ => ζ (0, κ)) hp.out.two_le
    (fun κ => List.pairwise_lt_range.filter _) hcolp hlen ?_ ?_ ?_ (fun κ => hζc _) ?_ ?_ ?_ ?_
    ?_ ?_ hn0 hchk
  · -- (F2)
    have := sum_cosetSum_defect hp0 (fun h => by rcases h01 h with e | e <;> rw [e] <;> norm_num)
      hE1
    rw [hsumHb] at this
    simpa only [hσ] using this
  · -- (S2)
    intro x y hx hy hxy
    have hx' : cosetSum K 1 p E (0, x) ≠ 0 := by
      rw [hσ]
      exact_mod_cast mt List.length_eq_zero_iff.1 hx
    have hy' : cosetSum K 1 p E (0, y) ≠ 0 := by
      rw [hσ]
      exact_mod_cast mt List.length_eq_zero_iff.1 hy
    obtain ⟨x', hne, h1, h2⟩ := cosetSum_pair hE0 (fun hb => by have := hσle hb; omega) hE1 hx' hy'
      (fun h => hxy (congrArg Prod.snd h))
    have ex' : x' = (0, x'.2) := Prod.ext (Subsingleton.elim _ _) rfl
    refine ⟨x'.2, fun h => hne (by rw [ex', h]), ?_, ?_⟩
    · rw [ex', hσ] at h1
      exact fun h => h1 (by rw [h]; rfl)
    · have : x' + ((0, y) - (0, x)) = (0, x'.2 + (y - x)) := Prod.ext (Subsingleton.elim _ _) rfl
      rw [this, hσ] at h2
      exact fun h => h2 (by rw [h]; rfl)
  · -- (E1)
    intro γ d hd1 hd2
    have h1 := hE1 ((0 : ZMod (1 * p)), γ) d
    have hdu : ((0 : ZMod (1 * p)), γ) + d • maGen K 1 p = ((d : ZMod (1 * p)), γ) := by
      simp [maGen, Prod.smul_mk, nsmul_eq_mul]
    have hd0 : ((d : ZMod (1 * p)), γ) ≠ 0 := fun h => by
      have := congrArg (fun z => z.1.val) h
      simp only [Prod.fst_zero, ZMod.val_zero, hcast d hd2] at this
      omega
    have h0 := hcorrE γ 0 hp0
    simp only [Nat.cast_zero] at h0
    rw [hdu, ite_eq_right hd0, hcorrE γ d hd2, h0] at h1
    by_cases hγ : γ = 0
    · subst hγ
      simp at h1 ⊢
      linarith
    · rw [ite_eq_right (fun h => hγ (congrArg Prod.snd h))] at h1
      rw [ite_eq_right hγ]
      linarith
  · -- `p Σ ζ = s`
    rw [← hsD, ← hsum, hsumHb]
  · -- squares
    have := hcorr 0
    rw [ite_eq_left rfl] at this
    simp only [autoCorr, add_zero, hsumHb] at this
    linear_combination this
  · -- autocorrelation
    intro γ hγ
    have h0 : ((0 : ZMod 1), γ) ≠ 0 := fun h => hγ (congrArg Prod.snd h)
    have := hcorr (0, γ)
    rw [ite_eq_right h0, add_zero] at this
    simp only [autoCorr, hsumHb, Prod.mk_add_mk, add_zero] at this
    linear_combination this
  · -- box
    intro κ
    obtain ⟨x, hx, hx0⟩ := hEz ((0 : ZMod (1 * p)), κ)
    have hxπ : π x = (0, κ) := by rw [(Finset.mem_filter.1 hx).2, hπy]
    have h1 := hbox x
    rw [hxπ, hx0, mul_zero, add_zero, hσ] at h1
    refine ⟨h1, ?_⟩
    rcases Nat.eq_zero_or_pos (col κ).length with h | h
    · exact Or.inl h
    · right
      obtain ⟨x0, hx0m⟩ := List.exists_mem_of_length_pos h
      have hE1x : E ((x0 : ZMod (1 * p)), κ) = 1 := by
        simp only [hcol, List.mem_filter, decide_eq_true_eq] at hx0m
        exact hx0m.2
      have h2 := hbox ((x0 : ZMod (1 * p)), κ)
      rw [hπy, hE1x, mul_one, hσ] at h2
      exact h2
  · -- `Σ |Y| ≤ k`
    rw [← hsumY]
    exact hD.sum_abs_contract_le φ
  · -- `k ≤ Σ maxMarked c Y`
    rw [← hsumY]
    have hfibG := card_fibre_eq hφ hcard
    calc (k : ℤ) = ∑ h, (marked φ D h : ℤ) := (hD.sum_marked φ).symm
      _ ≤ ∑ h, maxMarked c (contract φ D h) := Finset.sum_le_sum fun h _ =>
          marked_le_maxMarked φ D h (by
            have := marked_le_card φ D h
            rw [hfibG h] at this
            exact_mod_cast this)

end SDS

/-! ### Rows -/

/-- A certificate for C113's full criterion at `j = 1`: C21's quotient `ZMod p × Grp ks` (forms
`A` onto it with preimages `P`), `p^i ≡ −1` on `Grp ks`, `b` and `n'` with `k − λ = p^(2b) n'`,
the sign sum `s`, the centre `t` of the root search and the roots. -/
structure EPatternCert where
  p : ℕ
  i : ℕ
  b : ℕ
  n' : ℕ
  ks : List ℕ
  A : List (List ℕ)
  P : List (List ℕ)
  s : ℤ
  t : ℤ
  roots : List (List ℤ)
  deriving DecidableEq

/-- The fibre size `c = |G| / (p |K|)` of the certificate's quotient. -/
def EPatternCert.fib (w : Row) (c : EPatternCert) : ℕ := w.ms.prod / (c.p * c.ks.prod)

/-- C21's hypotheses at `j = 1`, `k − λ = p^(2b) n'` with `n' > 0`, fibres `c < p^b` and
`s² = k + λ (v − 1)`. -/
def EPatternCert.Valid (w : Row) (c : EPatternCert) : Prop :=
  IsPrimeTD c.p ∧ 0 < c.i ∧ c.ks ≠ [] ∧ (∀ d ∈ c.ks, d ∣ c.p ^ c.i + 1) ∧
    MapOk w.ms (c.p :: c.ks) c.A ∧ SurjCert w.ms (c.p :: c.ks) c.A c.P ∧
    c.p * c.ks.prod ∣ w.ms.prod ∧ (w.k : ℤ) - w.lam = (c.p : ℤ) ^ (2 * c.b) * c.n' ∧
    0 < c.n' ∧ (c.p, 1) ∈ MaRows.maPairs ∧ c.fib w < c.p ^ c.b ∧
    c.s * c.s = w.k + w.lam * ((w.ms.prod : ℤ) - 1)

/-- The search on `Grp ks`. -/
def EPatternCert.Dead (w : Row) (c : EPatternCert) : Bool :=
  if h : ∀ m ∈ c.ks, 0 < m then
    letI := Grp.indexed c.ks h
    fullDead c.p c.b (c.fib w) w.k w.lam c.s c.n' (Indexed.size (Grp c.ks))
      (Indexed.addIdx (Grp c.ks)) c.t c.roots
  else false

/-- The hypotheses and the search. -/
def EPatternCert.Kills (w : Row) (c : EPatternCert) : Prop := c.Valid w ∧ c.Dead w = true

instance EPatternCert.instDecidableValid (w : Row) (c : EPatternCert) : Decidable (c.Valid w) := by
  unfold EPatternCert.Valid; infer_instance

instance EPatternCert.instDecidableKills (w : Row) (c : EPatternCert) : Decidable (c.Kills w) := by
  unfold EPatternCert.Kills; infer_instance

/-- A row a certificate for C113's full criterion kills has no SDS, whatever `Fintype` instance
its group carries. -/
theorem EPatternCert.not_hasSDS {w : Row} {c : EPatternCert} (h : c.Kills w)
    (inst : Fintype (Grp w.ms)) : ¬ @HasSDS (Grp w.ms) _ inst w.k w.lam := by
  obtain ⟨p, i, b, n', ks, A, P, s, t, roots⟩ := c
  obtain ⟨⟨hp, hi, hne, hks, hmap, hsurj, hprod, hn, hn0, hpair, hcq, hs⟩, hdead⟩ := h
  dsimp only [EPatternCert.fib, EPatternCert.Dead] at hcq hdead
  rintro ⟨D, hD⟩
  obtain ⟨k₀, ks, rfl⟩ := List.exists_cons_of_ne_nil hne
  have : Fact p.Prime := ⟨hp.prime⟩
  have hpos : ∀ m ∈ k₀ :: ks, 0 < m := fun d hd =>
    Nat.pos_of_dvd_of_pos (hks d hd) (by positivity)
  rw [dite_eq_left hpos] at hdead
  let _ : Fintype (Grp (k₀ :: ks)) := Grp.fintype _ hpos
  let _ : Indexed (Grp (k₀ :: ks)) := Grp.indexed _ hpos
  have : NeZero p := ⟨hp.prime.ne_zero⟩
  have : NeZero (1 * p) := ⟨by rw [one_mul]; exact hp.prime.ne_zero⟩
  have hconj (x : Grp (k₀ :: ks)) : p ^ i • x = -x := by
    have := Grp.nsmul_eq_zero (N := p ^ i + 1) (k₀ :: ks) hks x
    rw [add_smul, one_smul] at this
    exact eq_neg_of_add_eq_zero_left this
  let φ : Grp w.ms →+ ZMod p × Grp (k₀ :: ks) := linMap w.ms (p :: k₀ :: ks) A hmap
  have hφ : Function.Surjective φ := linMap_surjective hmap hsurj
  let e : ZMod p × Grp (k₀ :: ks) ≃+ ZMod (1 * p) × Grp (k₀ :: ks) :=
    AddEquiv.prodCongr (ZMod.ringEquivCongr (one_mul p).symm).toAddEquiv (AddEquiv.refl _)
  have hcard : Fintype.card (Grp w.ms) = w.ms.prod / (p * (k₀ :: ks).prod) *
      Fintype.card (ZMod (1 * p) × Grp (k₀ :: ks)) := by
    rw [Grp.card_eq, Fintype.card_prod, ZMod.card, Grp.card_eq, one_mul,
      Nat.div_mul_cancel hprod]
  have hs' : s * s = w.k + w.lam * ((Fintype.card (Grp w.ms) : ℤ) - 1) := by
    rw [Grp.card_eq]
    exact hs
  exact hD.false_of_fullDead (φ := e.toAddMonoidHom.comp φ) (e.surjective.comp hφ) hcard hi
    hconj hn hn0 hcq (MaRows.cycloFacts_of_mem_maPairs hpair) hs' hdead

end SignedDifferenceSets

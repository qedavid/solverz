module

public import SignedDifferenceSets.MaEPattern

/-!
# The E-only end of C113's criterion, checked by the kernel

With fibres `c < p^b` the pattern `E` of Theorem E (`IsSDS.exists_epattern`) is `0/1`, its coset
sums `σ` lie in `[0, p − 1]`, and (F2), (S2) hold on `ZMod r × K`. The support `S = {σ ≠ 0}` is
then nonempty, has an admissible size profile (`|S|` values `t ∈ [1, p − 1]` with
`Σ t (p − t) = (p − 1) n'`, so `|S| ≤ n'`) and meets (S2) in the pair form "every `y − x ≠ 0`
recurs as `y' − x'` with `x' ≠ x`". `supportsDead` lists, on the numbers of `Indexed`, every
support containing `0` (translation is free) whose size has a profile, and asks (S2) to fail on
each (`false_of_supportsDead`). `EOnlyCert.Kills` checks a row by `decide +kernel`
(`EOnlyCert.not_hasSDS`).
-/

@[expose] public section

namespace SignedDifferenceSets

namespace MaEPattern

/-! ### The checks -/

/-- `r` values `t ∈ [1, p − 1]` can have `Σ t (p − t) = T`. -/
def profileOk (p : ℕ) : ℕ → ℤ → Bool
  | 0, T => decide (T = 0)
  | r + 1, T => (List.range' 1 (p - 1)).any fun t => profileOk p r (T - t * ((p : ℤ) - t))

theorem profileOk_of_list (p : ℕ) : ∀ l : List ℤ, (∀ t ∈ l, 1 ≤ t ∧ t ≤ (p : ℤ) - 1) →
    profileOk p l.length (l.map fun t : ℤ => t * ((p : ℤ) - t)).sum = true
  | [], _ => by simp [profileOk]
  | t :: l, h => by
    obtain ⟨h1, h2⟩ := h t List.mem_cons_self
    simp only [List.length_cons, profileOk, List.any_eq_true, List.mem_range'_1]
    refine ⟨t.toNat, ⟨by omega, by omega⟩, ?_⟩
    rw [Int.toNat_of_nonneg (by omega), List.map_cons, List.sum_cons, add_sub_cancel_left]
    exact profileOk_of_list p l fun t' ht' => h t' (List.mem_cons_of_mem _ ht')

/-- (S2) on a list of numbers: every difference `y − x ≠ 0` recurs as `y' − x'` with `x' ≠ x`
(tested as `y' + x = y + x'`). -/
def s2Ok (add : ℕ → ℕ → ℕ) (L : List ℕ) : Bool :=
  L.all fun x => L.all fun y => decide (x = y) ||
    L.any fun x' => !decide (x' = x) && L.any fun y' => decide (add y' x = add y x')

/-- Every support `0 :: l`, `l` a sublist of `1, …, N − 1` of length `r < n'` such that `r + 1`
values have a size profile, fails (S2). -/
def supportsDead (N : ℕ) (add : ℕ → ℕ → ℕ) (p n' : ℕ) : Bool :=
  (List.range n').all fun r => !profileOk p (r + 1) (((p : ℤ) - 1) * n') ||
    (List.sublistsLen r (List.range' 1 (N - 1))).all fun l => !s2Ok add (0 :: l)

/-- An increasing list in `[a, a + n)` is a sublist of `range' a n`. -/
theorem sublist_range' : ∀ (n a : ℕ) (l : List ℕ), l.Pairwise (· < ·) →
    (∀ m ∈ l, a ≤ m ∧ m < a + n) → List.Sublist l (List.range' a n)
  | 0, a, [], _, _ => List.Sublist.slnil
  | 0, a, m :: l, _, h => by
    have := h m List.mem_cons_self
    exfalso
    omega
  | n + 1, a, l, hl, h => by
    rw [List.range'_succ]
    rcases l with _ | ⟨m, l⟩
    · exact List.nil_sublist _
    obtain ⟨hlt, hl'⟩ := List.pairwise_cons.1 hl
    by_cases hm : m = a
    · subst hm
      refine (sublist_range' n (m + 1) l hl' fun x hx => ?_).cons_cons m
      have := hlt x hx
      have := h x (List.mem_cons_of_mem _ hx)
      omega
    · refine (sublist_range' n (a + 1) (m :: l) hl fun x hx => ?_).cons a
      have h1 := h x hx
      rcases List.mem_cons.1 hx with rfl | hx'
      · omega
      · have := hlt x hx'
        have := h m List.mem_cons_self
        omega

section Check

variable {Hb : Type*} [AddCommGroup Hb] [Fintype Hb] [DecidableEq Hb] [Indexed Hb]

omit [Fintype Hb] [DecidableEq Hb] in
theorem s2Ok_of_pairs {S : Finset Hb}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ x' ∈ S, x' ≠ x ∧ x' + (y - x) ∈ S) {L : List ℕ}
    (hL : ∀ m, m ∈ L ↔ ∃ x ∈ S, (Indexed.equiv x : ℕ) = m) :
    s2Ok (Indexed.addIdx Hb) L = true := by
  simp only [s2Ok, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
    Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  intro ix hix iy hiy
  obtain ⟨x, hx, rfl⟩ := (hL ix).1 hix
  obtain ⟨y, hy, rfl⟩ := (hL iy).1 hiy
  by_cases hxy : x = y
  · exact Or.inl (by rw [hxy])
  obtain ⟨x', hx', hne, hy'⟩ := hS x hx y hy hxy
  refine Or.inr ⟨Indexed.equiv x', (hL _).2 ⟨x', hx', rfl⟩,
    ⟨fun h => hne (Indexed.equiv.injective (Fin.ext h)), Indexed.equiv (x' + (y - x)),
      (hL _).2 ⟨_, hy', rfl⟩, ?_⟩⟩
  rw [← Indexed.equiv_add, ← Indexed.equiv_add, show x' + (y - x) + x = y + x' by abel]

omit [DecidableEq Hb] in
/-- `supportsDead` for a `σ` with `σ 0 ≠ 0`. -/
theorem false_of_supportsDead_zero {p n' : ℕ} (hp : 2 ≤ p) {σ : Hb → ℤ}
    (h0 : ∀ x, 0 ≤ σ x) (hlt : ∀ x, σ x ≤ p - 1)
    (hF2 : ∑ x, σ x * (p - σ x) = (p - 1) * n')
    (hS2 : ∀ x y, σ x ≠ 0 → σ y ≠ 0 → x ≠ y → ∃ x', x' ≠ x ∧ σ x' ≠ 0 ∧ σ (x' + (y - x)) ≠ 0)
    (hσ0 : σ 0 ≠ 0) (hdead : supportsDead (Indexed.size Hb) (Indexed.addIdx Hb) p n' = true) :
    False := by
  classical
  set S := Finset.univ.filter fun x => σ x ≠ 0 with hSdef
  have hmemS : ∀ x, x ∈ S ↔ σ x ≠ 0 := fun x => by simp [hSdef]
  have hpos : ∀ x ∈ S, 1 ≤ σ x := fun x hx => by
    have := (hmemS x).1 hx
    have := h0 x
    omega
  have hFS : ∑ x ∈ S, σ x * (p - σ x) = (p - 1) * n' := by
    rw [← hF2, hSdef, Finset.sum_filter_of_ne]
    intro x _ hx h
    exact hx (by rw [h, zero_mul])
  -- `|S| ≤ n'`
  have hcard : S.card ≤ n' := by
    have hle : ∑ x ∈ S, ((p : ℤ) - 1) ≤ ∑ x ∈ S, σ x * (p - σ x) :=
      Finset.sum_le_sum fun x hx => by
        have := hpos x hx
        have := hlt x
        nlinarith
    rw [hFS, Finset.sum_const, nsmul_eq_mul] at hle
    have hp1 : (0 : ℤ) < p - 1 := by
      have : (2 : ℤ) ≤ p := by exact_mod_cast hp
      linarith
    have h2 : (S.card : ℤ) * (p - 1) ≤ n' * (p - 1) := by linarith
    exact_mod_cast le_of_mul_le_mul_right h2 hp1
  have h0S : (0 : Hb) ∈ S := (hmemS 0).2 hσ0
  -- the support's numbers, `0` first
  set L := ((S.erase 0).image fun x => (Indexed.equiv x : ℕ)).sort (· ≤ ·) with hLdef
  have hinj : Function.Injective fun x : Hb => (Indexed.equiv x : ℕ) :=
    fun x y h => Indexed.equiv.injective (Fin.ext h)
  have hmemL : ∀ m, m ∈ L ↔ ∃ x ∈ S.erase 0, (Indexed.equiv x : ℕ) = m := fun m => by
    simp [hLdef]
  have hlen : L.length + 1 = S.card := by
    rw [hLdef, Finset.length_sort, Finset.card_image_of_injective _ hinj,
      Finset.card_erase_of_mem h0S]
    have := Finset.card_pos.2 ⟨0, h0S⟩
    omega
  have hsub : List.Sublist L (List.range' 1 (Indexed.size Hb - 1)) := by
    refine sublist_range' _ _ _ ?_ fun m hm => ?_
    · exact ((Finset.pairwise_sort _ _).and (Finset.sort_nodup _ _)).imp
        fun h => lt_of_le_of_ne h.1 h.2
    · obtain ⟨x, hx, rfl⟩ := (hmemL m).1 hm
      have h1 := equiv_ne_zero (Finset.ne_of_mem_erase hx)
      have h2 := (Indexed.equiv x).isLt
      omega
  have hprof : profileOk p (L.length + 1) (((p : ℤ) - 1) * n') = true := by
    have := profileOk_of_list p (S.toList.map σ) fun t ht => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ht
      exact ⟨hpos x (Finset.mem_toList.1 hx), hlt x⟩
    have e : ((S.toList.map σ).map fun t => t * ((p : ℤ) - t)).sum = ∑ x ∈ S, σ x * (p - σ x) := by
      rw [List.map_map, Finset.sum_map_toList]
      rfl
    rwa [List.length_map, Finset.length_toList, e, hFS, ← hlen] at this
  have hs2 : s2Ok (Indexed.addIdx Hb) (0 :: L) = true := by
    refine s2Ok_of_pairs (S := S) (fun x hx y hy hxy => ?_) fun m => ?_
    · obtain ⟨x', hne, h1, h2⟩ := hS2 x y ((hmemS x).1 hx) ((hmemS y).1 hy) hxy
      exact ⟨x', (hmemS x').2 h1, hne, (hmemS _).2 h2⟩
    · rw [List.mem_cons, hmemL]
      constructor
      · rintro (rfl | ⟨x, hx, rfl⟩)
        · exact ⟨0, h0S, Indexed.equiv_zero⟩
        · exact ⟨x, Finset.mem_of_mem_erase hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        by_cases hx0 : x = 0
        · subst hx0
          exact Or.inl Indexed.equiv_zero
        · exact Or.inr ⟨x, Finset.mem_erase.2 ⟨hx0, hx⟩, rfl⟩
  have hr : L.length ∈ List.range n' := List.mem_range.2 (by omega)
  simp only [supportsDead, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.mem_sublistsLen] at hdead
  rcases hdead L.length hr with h | h
  · rw [hprof] at h
    exact Bool.noConfusion h
  · have := h L ⟨hsub, rfl⟩
    rw [hs2] at this
    exact Bool.noConfusion this

omit [DecidableEq Hb] in
/-- No `σ : Hb → [0, p − 1]` with (F2) `Σ σ (p − σ) = (p − 1) n'`, `n' > 0`, and (S2) survives
`supportsDead`. -/
theorem false_of_supportsDead {p n' : ℕ} (hp : 2 ≤ p) (hn' : 0 < n') {σ : Hb → ℤ}
    (h0 : ∀ x, 0 ≤ σ x) (hlt : ∀ x, σ x ≤ p - 1)
    (hF2 : ∑ x, σ x * (p - σ x) = (p - 1) * n')
    (hS2 : ∀ x y, σ x ≠ 0 → σ y ≠ 0 → x ≠ y → ∃ x', x' ≠ x ∧ σ x' ≠ 0 ∧ σ (x' + (y - x)) ≠ 0)
    (hdead : supportsDead (Indexed.size Hb) (Indexed.addIdx Hb) p n' = true) : False := by
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, σ x₀ ≠ 0 := by
    by_contra h
    push Not at h
    simp only [h, zero_mul, Finset.sum_const_zero] at hF2
    have : (2 : ℤ) ≤ p := by exact_mod_cast hp
    have : (0 : ℤ) < n' := by exact_mod_cast hn'
    nlinarith
  refine false_of_supportsDead_zero hp (σ := fun x => σ (x + x₀)) (fun x => h0 _)
    (fun x => hlt _) ?_ (fun x y hx hy hxy => ?_) (by simpa using hx₀) hdead
  · rw [← hF2]
    exact Equiv.sum_comp (Equiv.addRight x₀) fun x => σ x * (p - σ x)
  · obtain ⟨x', hne, h1, h2⟩ := hS2 (x + x₀) (y + x₀) hx hy (fun h => hxy (add_right_cancel h))
    refine ⟨x' - x₀, fun h => hne (by rw [← h, sub_add_cancel]), by simpa using h1, ?_⟩
    rw [show x' - x₀ + (y - x) + x₀ = x' + (y + x₀ - (x + x₀)) by abel]
    exact h2

end Check

end MaEPattern

open MaEPattern

/-! ### The E-only end on a Ma quotient -/

section SDS

variable {G K : Type} [AddCommGroup G] [Fintype G] [AddCommGroup K] [Fintype K] [DecidableEq K]

omit [DecidableEq K] in
/-- C113's E-only end: on a C21 quotient `ZMod (r p) × K` with fibres `c < p^b` and
`k − λ = p^(2b) n'`, `n' > 0`, a support check that passes leaves no SDS. -/
theorem IsSDS.false_of_eOnly {p r i b c k n' : ℕ} {lam : ℤ} [hp : Fact p.Prime]
    [NeZero (r * p)] [NeZero r] [Indexed (ZMod r × K)] {φ : G →+ ZMod (r * p) × K}
    (hφ : Function.Surjective φ) (hcard : Fintype.card G = c * Fintype.card (ZMod (r * p) × K))
    (hi : 0 < i) (hc : ∀ x : K, p ^ i • x = -x) (hn : (k : ℤ) - lam = (p : ℤ) ^ (2 * b) * n')
    (hn0 : 0 < n') (hcq : c < p ^ b) (hcert : CycloFacts p r) {D : G → SignType}
    (hD : IsSDS k lam D)
    (hdead : supportsDead (Indexed.size (ZMod r × K)) (Indexed.addIdx (ZMod r × K)) p n' = true) :
    False := by
  classical
  obtain ⟨-, E, -, hE0, hEz, hEb, hE1⟩ := hD.exists_epattern (n' := (n' : ℤ)) hφ hcard hi hc
    hn hcert
  have hq : (0 : ℤ) < (p : ℤ) ^ b := pow_pos (by exact_mod_cast hp.out.pos) b
  have hcq' : (c : ℤ) < (p : ℤ) ^ b := by exact_mod_cast hcq
  have hE1' : ∀ h, E h ≤ 1 := fun h => by
    by_contra hlt
    have h2 : (2 : ℤ) ≤ E h := by omega
    have := mul_le_mul_of_nonneg_left h2 hq.le
    linarith [hEb h]
  have h01 : ∀ h, E h * E h = E h := fun h => by
    rcases (show E h = 0 ∨ E h = 1 by have := hE0 h; have := hE1' h; omega) with e | e <;>
      simp [e]
  have hp0 : 0 < p := hp.out.pos
  have hcardH : Fintype.card (ZMod (r * p) × K) = p * Fintype.card (ZMod r × K) := by
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card]
    ring
  have hσle : ∀ hb, cosetSum K r p E hb ≤ p - 1 := by
    intro hb
    obtain ⟨h, rfl⟩ := maQuot_surjective K r p hb
    obtain ⟨x, hx, hx0⟩ := hEz h
    rw [cosetSum, ← Finset.add_sum_erase _ _ hx, hx0, zero_add]
    have hle := Finset.sum_le_card_nsmul ((fibre (maQuot K r p) (maQuot K r p h)).erase x) E 1
      fun z _ => hE1' z
    rw [Finset.card_erase_of_mem hx, card_fibre_eq (maQuot_surjective K r p) hcardH,
      nsmul_eq_mul, mul_one] at hle
    rw [Nat.cast_sub hp0] at hle
    simpa using hle
  exact false_of_supportsDead hp.out.two_le hn0 (σ := cosetSum K r p E)
    (fun hb => Finset.sum_nonneg fun z _ => hE0 z) hσle
    (sum_cosetSum_defect hp0 h01 hE1)
    (fun x y hx hy hxy => cosetSum_pair hE0 (fun hb => by have := hσle hb; omega) hE1 hx hy hxy)
    hdead

end SDS

/-! ### Rows -/

/-- An E-only certificate: C21's quotient `ZMod p × Grp ks` (`j = 1`; forms `A` onto it with
preimages `P`), `p^i ≡ −1` on `Grp ks`, `b` and `n'` with `k − λ = p^(2b) n'`. -/
structure EOnlyCert where
  p : ℕ
  i : ℕ
  b : ℕ
  n' : ℕ
  ks : List ℕ
  A : List (List ℕ)
  P : List (List ℕ)
  deriving DecidableEq

/-- The fibre size `c = |G| / (p |K|)` of the certificate's quotient. -/
def EOnlyCert.fib (w : Row) (c : EOnlyCert) : ℕ := w.ms.prod / (c.p * c.ks.prod)

/-- C21's hypotheses at `j = 1` (`(p, 1) ∈ MaRows.maPairs`), `k − λ = p^(2b) n'` with `n' > 0`,
and fibres `c < p^b`. -/
def EOnlyCert.Valid (w : Row) (c : EOnlyCert) : Prop :=
  IsPrimeTD c.p ∧ 0 < c.i ∧ c.ks ≠ [] ∧ (∀ d ∈ c.ks, d ∣ c.p ^ c.i + 1) ∧
    MapOk w.ms (c.p :: c.ks) c.A ∧ SurjCert w.ms (c.p :: c.ks) c.A c.P ∧
    c.p * c.ks.prod ∣ w.ms.prod ∧ (w.k : ℤ) - w.lam = (c.p : ℤ) ^ (2 * c.b) * c.n' ∧
    0 < c.n' ∧ (c.p, 1) ∈ MaRows.maPairs ∧ c.fib w < c.p ^ c.b

/-- The support check on `ZMod 1 × Grp ks`. -/
def EOnlyCert.Dead (c : EOnlyCert) : Bool :=
  if h : ∀ m ∈ c.ks, 0 < m then
    letI := Grp.indexed c.ks h
    supportsDead (Indexed.size (ZMod 1 × Grp c.ks)) (Indexed.addIdx (ZMod 1 × Grp c.ks)) c.p c.n'
  else false

/-- The hypotheses and the support check. -/
def EOnlyCert.Kills (w : Row) (c : EOnlyCert) : Prop := c.Valid w ∧ c.Dead = true

instance EOnlyCert.instDecidableValid (w : Row) (c : EOnlyCert) : Decidable (c.Valid w) := by
  unfold EOnlyCert.Valid; infer_instance

instance EOnlyCert.instDecidableKills (w : Row) (c : EOnlyCert) : Decidable (c.Kills w) := by
  unfold EOnlyCert.Kills; infer_instance

/-- A row an E-only certificate kills has no SDS, whatever `Fintype` instance its group
carries. -/
theorem EOnlyCert.not_hasSDS {w : Row} {c : EOnlyCert} (h : c.Kills w)
    (inst : Fintype (Grp w.ms)) : ¬ @HasSDS (Grp w.ms) _ inst w.k w.lam := by
  obtain ⟨p, i, b, n', ks, A, P⟩ := c
  obtain ⟨⟨hp, hi, hne, hks, hmap, hsurj, hprod, hn, hn0, hpair, hcq⟩, hdead⟩ := h
  dsimp only [EOnlyCert.fib, EOnlyCert.Dead] at hcq hdead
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
  exact hD.false_of_eOnly (r := 1) (φ := e.toAddMonoidHom.comp φ) (e.surjective.comp hφ) hcard hi
    hconj hn hn0 hcq (MaRows.cycloFacts_of_mem_maPairs hpair) hdead

end SignedDifferenceSets

module

public import SignedDifferenceSets.ContractionCheck

/-!
# Tests on pairs of quotients (C111 (a))

The pair test on `G ⧸ K₁` and `G ⧸ K₂` asks for vectors that pass the single tests there and
have the same contraction to `G ⧸ (K₁ ⊔ K₂)`. For any test that contraction preserves and that
fixes the sum `s` (`pair_passes_of_closed`), and so for the conditions of the contraction lemma
`lem:contraction` (`Demands` and `Σ a = s`, `pair_passes`): if every single test on a proper
quotient `G ⧸ K`, `K ≠ 0`, passes, a pair fails only if `K₁ ⊓ K₂ = ⊥` and `K₁ ⊔ K₂ ≠ ⊤`.
The vectors come from `G ⧸ (K₁ ⊓ K₂)` in the first case and from the singles in the second.
-/

@[expose] public section

noncomputable section

namespace SignedDifferenceSets

namespace PairsOfQuotients

theorem even_abs_sub (y : ℤ) : Even (|y| - y) := by
  rcases abs_choice y with h | h <;> rw [h]
  · exact ⟨0, by ring⟩
  · exact ⟨-y, by ring⟩

section Push

variable {J H M : Type*} [AddCommGroup J] [Fintype J] [AddCommGroup H] [Fintype H]
  [AddCommGroup M] [Fintype M] [DecidableEq H] [DecidableEq M]

/-- The contraction of an integer vector `a` on `J` along `f`: its sums over the fibres. -/
def push (f : J →+ H) (a : J → ℤ) (h : H) : ℤ := ∑ x ∈ fibre f h, a x

/-- Contraction adds up the vector. -/
theorem sum_push (f : J →+ H) (a : J → ℤ) : ∑ h, push f a h = ∑ x, a x :=
  sum_fibre f a

omit [Fintype M] in
/-- Contracting twice is contracting along the composite. -/
theorem push_comp (f : H →+ M) (g : J →+ H) (a : J → ℤ) :
    push (f.comp g) a = push f (push g a) := by
  funext m
  simp only [push, fibre, AddMonoidHom.comp_apply]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun x => f (g x) = m)
    (t := Finset.univ.filter fun y => f y = m) (g := g) (fun x hx => by simpa using hx)]
  refine Finset.sum_congr rfl fun y hy => Finset.sum_congr ?_ fun _ _ => rfl
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
  exact ⟨And.right, fun h => ⟨by rw [h]; exact hy, h⟩⟩

omit [Fintype H] in
/-- Onto a group with one element, contraction is the sum. -/
theorem push_of_subsingleton (hH : ∀ y z : H, y = z) (f : J →+ H) (a : J → ℤ) (m : H) :
    push f a m = ∑ x, a x := by
  simp only [push, fibre]
  rw [Finset.filter_true_of_mem fun x _ => hH _ _]

/-- The autocorrelation of the contraction at `g'` sums that of `a` over the fibre of `g'`. -/
theorem push_autocorr_eq (f : J →+ H) (a : J → ℤ) (g' : H) :
    ∑ h, push f a h * push f a (h + g') = ∑ t ∈ fibre f g', ∑ x, a x * a (x + t) := by
  simp only [push, Finset.sum_mul_sum, fibre]
  calc ∑ h, ∑ x ∈ Finset.univ.filter (fun x => f x = h),
        ∑ y ∈ Finset.univ.filter (fun y => f y = h + g'), a x * a y
      = ∑ x, ∑ y ∈ Finset.univ.filter (fun y => f y = f x + g'), a x * a y := by
        rw [← Finset.sum_fiberwise Finset.univ (fun x => f x)
          (fun x => ∑ y ∈ Finset.univ.filter (fun y => f y = f x + g'), a x * a y)]
        refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun x hx => ?_
        rw [(Finset.mem_filter.1 hx).2]
    _ = ∑ x, ∑ t ∈ Finset.univ.filter (fun t => f t = g'), a x * a (x + t) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        refine Finset.sum_nbij' (fun y => y - x) (fun t => x + t) ?_ ?_ ?_ ?_ ?_ <;>
          intro b hb <;> simp_all [map_sub, add_sub_cancel_left]
    _ = ∑ t ∈ Finset.univ.filter (fun t => f t = g'), ∑ x, a x * a (x + t) :=
        Finset.sum_comm

/-- The conditions of the contraction lemma pass down a surjection with fibres of size `d`:
fibres of size `c` on `J` become fibres of size `c d` on `H`. -/
theorem demands_push {c d k : ℕ} {lam : ℤ} {a : J → ℤ} (ha : Demands c k lam a) {f : J →+ H}
    (hf : Function.Surjective f) (hcard : Fintype.card J = d * Fintype.card H) :
    Demands (c * d) k lam (push f a) where
  bound h := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun x _ => ha.bound x).trans ?_)
    rw [Finset.sum_const, card_fibre_eq hf hcard, nsmul_eq_mul]
    push_cast
    rw [mul_comm]
  sq := by
    classical
    have h0 := push_autocorr_eq f a 0
    simp only [add_zero] at h0
    have hmem : (0 : J) ∈ fibre f 0 := by simp [fibre]
    rw [h0, ← Finset.add_sum_erase _ _ hmem]
    simp only [add_zero]
    rw [ha.sq,
      Finset.sum_congr rfl fun t ht => ha.corr t (Finset.ne_of_mem_erase ht), Finset.sum_const,
      Finset.card_erase_of_mem hmem, card_fibre_eq hf hcard, nsmul_eq_mul]
    have hd : 1 ≤ d := by
      have := card_fibre_eq hf hcard 0
      rw [← this]
      exact Finset.card_pos.2 ⟨0, hmem⟩
    push_cast [hd]
    ring
  corr g hg := by
    rw [push_autocorr_eq, Finset.sum_congr rfl fun t ht => ha.corr t ?_, Finset.sum_const,
      card_fibre_eq hf hcard, nsmul_eq_mul]
    · push_cast
      ring
    · rintro rfl
      exact hg ((Finset.mem_filter.1 ht).2.symm.trans (map_zero f))
  abs := by
    calc ∑ h, |push f a h| ≤ ∑ h, ∑ x ∈ fibre f h, |a x| :=
          Finset.sum_le_sum fun h _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x, |a x| := sum_fibre f _
      _ ≤ k := ha.abs
  parity := by
    have e : (k : ℤ) - ∑ h, |push f a h| = ((k : ℤ) - ∑ x, |a x|) +
        ∑ h, ((∑ x ∈ fibre f h, (|a x| - a x)) + (push f a h - |push f a h|)) := by
      rw [← sum_fibre f (fun x => |a x|)]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, push]
      ring
    rw [e, ← Int.even_iff]
    refine Even.add (Int.even_iff.2 ha.parity) (Finset.even_sum _ fun h _ => Even.add
      (Finset.even_sum _ fun x _ => even_abs_sub _) ?_)
    have := even_abs_sub (push f a h)
    rw [← even_neg]
    simpa using this

end Push

section Quot

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The map `G ⧸ L → G ⧸ K` for `L ≤ K`. -/
def qmap {L K : AddSubgroup G} (h : L ≤ K) : G ⧸ L →+ G ⧸ K :=
  QuotientAddGroup.map L K (AddMonoidHom.id G) h

omit [Fintype G] in
theorem qmap_surjective {L K : AddSubgroup G} (h : L ≤ K) : Function.Surjective (qmap h) := by
  intro y
  induction y using QuotientAddGroup.induction_on with
  | H x => exact ⟨x, rfl⟩

omit [Fintype G] in
theorem qmap_comp {L K N : AddSubgroup G} (h₁ : L ≤ K) (h₂ : K ≤ N) :
    (qmap h₂).comp (qmap h₁) = qmap (h₁.trans h₂) :=
  AddMonoidHom.ext fun y => QuotientAddGroup.induction_on y fun _ => rfl

open Classical in
/-- For `L ≤ K`, `|K| = |L| d` and `|G ⧸ L| = d |G ⧸ K|`. -/
theorem exists_card_quot {L K : AddSubgroup G} (h : L ≤ K) :
    ∃ d : ℕ, Nat.card K = Nat.card L * d ∧
      Fintype.card (G ⧸ L) = d * Fintype.card (G ⧸ K) := by
  obtain ⟨d, hd⟩ := AddSubgroup.card_dvd_of_le h
  refine ⟨d, hd, ?_⟩
  have hL := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup L
  have hK := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup K
  rw [hd] at hK
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  have hpos : 0 < Nat.card L := Nat.card_pos
  exact Nat.eq_of_mul_eq_mul_right hpos (by rw [← hL, hK]; ring)

open Classical in
/-- The conditions of the contraction lemma pass from `G ⧸ L` (fibres `|L|`) to `G ⧸ K`
(fibres `|K|`) for `L ≤ K`. -/
theorem demands_push_quot {L K : AddSubgroup G} (h : L ≤ K) {k : ℕ} {lam : ℤ}
    {a : G ⧸ L → ℤ} (ha : Demands (Nat.card L) k lam a) :
    Demands (Nat.card K) k lam (push (qmap h) a) := by
  obtain ⟨d, hK, hcard⟩ := exists_card_quot h
  rw [hK]
  exact demands_push ha (qmap_surjective h) hcard

open Classical in
/-- C111 (a) for any test `T` on the quotients that contraction preserves and that fixes the
sum `s`: if every proper quotient `G ⧸ K`, `K ≠ 0`, passes its single test and
`K₁ ⊓ K₂ ≠ 0` or `K₁ ⊔ K₂ = G`, then the pair `(K₁, K₂)` passes. -/
theorem pair_passes_of_closed {s : ℤ} (T : ∀ K : AddSubgroup G, (G ⧸ K → ℤ) → Prop)
    (hT : ∀ {L K : AddSubgroup G} (h : L ≤ K) (a : G ⧸ L → ℤ), T L a → T K (push (qmap h) a))
    (hs : ∀ (K : AddSubgroup G) (a : G ⧸ K → ℤ), T K a → ∑ h, a h = s)
    (hsingle : ∀ K : AddSubgroup G, K ≠ ⊥ → K ≠ ⊤ → ∃ a, T K a)
    {K₁ K₂ : AddSubgroup G} (hK₁ : K₁ ≠ ⊥) (hK₂ : K₂ ≠ ⊥) (hK₁' : K₁ ≠ ⊤) (hK₂' : K₂ ≠ ⊤)
    (hpair : K₁ ⊓ K₂ ≠ ⊥ ∨ K₁ ⊔ K₂ = ⊤) :
    ∃ (Y₁ : G ⧸ K₁ → ℤ) (Y₂ : G ⧸ K₂ → ℤ), T K₁ Y₁ ∧ T K₂ Y₂ ∧
      push (qmap (le_sup_left : K₁ ≤ K₁ ⊔ K₂)) Y₁ = push (qmap le_sup_right) Y₂ := by
  rcases hpair with h | h
  · have htop : K₁ ⊓ K₂ ≠ ⊤ := fun ht => hK₁' (top_le_iff.1 (ht ▸ inf_le_left))
    obtain ⟨a, ha⟩ := hsingle _ h htop
    refine ⟨_, _, hT inf_le_left a ha, hT inf_le_right a ha, ?_⟩
    rw [← push_comp, ← push_comp, qmap_comp, qmap_comp]
  · obtain ⟨Y₁, h₁⟩ := hsingle K₁ hK₁ hK₁'
    obtain ⟨Y₂, h₂⟩ := hsingle K₂ hK₂ hK₂'
    have hsub : ∀ y z : G ⧸ (K₁ ⊔ K₂), y = z := fun y z => by
      induction y using QuotientAddGroup.induction_on with
      | H x =>
        induction z using QuotientAddGroup.induction_on with
        | H x' =>
          rw [QuotientAddGroup.eq, h]
          exact AddSubgroup.mem_top _
    refine ⟨Y₁, Y₂, h₁, h₂, funext fun m => ?_⟩
    rw [push_of_subsingleton hsub, push_of_subsingleton hsub, hs _ _ h₁, hs _ _ h₂]

open Classical in
/-- C111 (a) for the conditions of the contraction lemma (`lem:contraction`): coset-sum
vectors `a` on `G ⧸ K` with fibres `|K|`, `Demands` and `Σ a = s`. If every proper quotient
`G ⧸ K`, `K ≠ 0`, carries one, a pair `(K₁, K₂)` of nontrivial proper subgroups with
`K₁ ⊓ K₂ ≠ 0` or `K₁ ⊔ K₂ = G` carries two that agree on `G ⧸ (K₁ ⊔ K₂)`. -/
theorem pair_passes {k : ℕ} {lam s : ℤ}
    (hsingle : ∀ K : AddSubgroup G, K ≠ ⊥ → K ≠ ⊤ →
      ∃ a : G ⧸ K → ℤ, Demands (Nat.card K) k lam a ∧ ∑ h, a h = s)
    {K₁ K₂ : AddSubgroup G} (hK₁ : K₁ ≠ ⊥) (hK₂ : K₂ ≠ ⊥) (hK₁' : K₁ ≠ ⊤) (hK₂' : K₂ ≠ ⊤)
    (hpair : K₁ ⊓ K₂ ≠ ⊥ ∨ K₁ ⊔ K₂ = ⊤) :
    ∃ (Y₁ : G ⧸ K₁ → ℤ) (Y₂ : G ⧸ K₂ → ℤ),
      (Demands (Nat.card K₁) k lam Y₁ ∧ ∑ h, Y₁ h = s) ∧
      (Demands (Nat.card K₂) k lam Y₂ ∧ ∑ h, Y₂ h = s) ∧
      push (qmap (le_sup_left : K₁ ≤ K₁ ⊔ K₂)) Y₁ = push (qmap le_sup_right) Y₂ :=
  pair_passes_of_closed (fun K a => Demands (Nat.card K) k lam a ∧ ∑ h, a h = s)
    (fun h a ha => ⟨demands_push_quot h ha.1, by rw [sum_push]; exact ha.2⟩) (fun _ _ ha => ha.2)
    hsingle hK₁ hK₂ hK₁' hK₂' hpair

end Quot

end PairsOfQuotients

end SignedDifferenceSets

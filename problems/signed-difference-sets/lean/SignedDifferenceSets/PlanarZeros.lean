module

public import SignedDifferenceSets.MultiplierWitt
public import SignedDifferenceSets.OrbitSearch
public import SignedDifferenceSets.Parity

/-!
# Planar zeros (PZ)

Let `v` be odd, `λ` even and `d (d − 1) = v − 1` for `d = v − k`. By C8 every `g ≠ 0` joins two
unmarked elements; counting pairs, exactly one pair (`IsSDS.zeros_unique`): the zero set `Z` is
a planar difference set, and `1_Z` has autocorrelation `(d − 1) [g = 0] + 1`. If `d − 1` is prime
to `v` and `2 ≡ p^f` on `G` for every prime `p ∣ d − 1`, C9 gives a translate `Z′` of `Z` fixed
by `x ↦ 2x`. A power `x ↦ 2^j x` of order dividing 3 with no nonzero fixed point permutes `Z′`;
with `3 ∤ d` it fixes a point of `Z′`, so `0 ∈ Z′`. Then for `x ∈ Z′ ∖ 0` the pairs `(0, x)` and
`(x, 2x)` both give the difference `x`: a contradiction (R66). Rows: `not_hasSDS_of_pzRow`.
-/

@[expose] public section

namespace SignedDifferenceSets

variable {G : Type*} [AddCommGroup G] [Fintype G] {k : ℕ} {lam : ℤ} {D : G → SignType}

/-- C8 at equality: with `v` odd, `λ` even and `d (d − 1) = v − 1`, each `g ≠ 0` joins at most
one pair of unmarked elements. -/
theorem IsSDS.zeros_unique (hD : IsSDS k lam D) (hv : Odd (Fintype.card G)) (hlam : Even lam)
    (hd : (Fintype.card G - k) * (Fintype.card G - k - 1) = Fintype.card G - 1) {g x y : G}
    (hg : g ≠ 0) (hx : D x = 0) (hxg : D (x + g) = 0) (hy : D y = 0) (hyg : D (y + g) = 0) :
    x = y := by
  classical
  set f : G × G → G := fun p => p.2 - p.1 with hf
  have hsub : Finset.univ.erase (0 : G) ⊆ (zeros D).offDiag.image f := by
    intro g' hg'
    have hg0 : g' ≠ 0 := Finset.ne_of_mem_erase hg'
    obtain ⟨z, hz, hzg⟩ := hD.exists_zeros_of_parity hv hlam hg0
    refine Finset.mem_image.2 ⟨(z, z + g'), ?_, by simp [hf]⟩
    simp [Finset.mem_offDiag, zeros, hz, hzg, hg0]
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_image_le (s := (zeros D).offDiag) (f := f)
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at h1
  rw [Finset.offDiag_card, hD.card_zeros] at h2
  have hcard : ((zeros D).offDiag.image f).card = (zeros D).offDiag.card := by
    rw [Finset.offDiag_card, hD.card_zeros]
    have hm := Nat.mul_sub_one (Fintype.card G - k) (Fintype.card G - k)
    generalize Fintype.card G - k = d at h1 h2 hd hm ⊢
    omega
  have hinj := Finset.card_image_iff.1 hcard
  have hmx : (x, x + g) ∈ (zeros D).offDiag := by
    simp [Finset.mem_offDiag, zeros, hx, hxg, hg]
  have hmy : (y, y + g) ∈ (zeros D).offDiag := by
    simp [Finset.mem_offDiag, zeros, hy, hyg, hg]
  exact congrArg Prod.fst (hinj hmx hmy (by simp [hf]))

/-- rem:parity at equality: with `v` odd, `λ` even and `d (d − 1) = v − 1`, the zero set is a planar
difference set: each `g ≠ 0` is a difference of two unmarked elements exactly once. -/
theorem IsSDS.existsUnique_zeros_of_planar (hD : IsSDS k lam D) (hv : Odd (Fintype.card G))
    (hlam : Even lam)
    (hd : (Fintype.card G - k) * (Fintype.card G - k - 1) = Fintype.card G - 1) {g : G}
    (hg : g ≠ 0) : ∃! x, D x = 0 ∧ D (x + g) = 0 := by
  obtain ⟨x, hx, hxg⟩ := hD.exists_zeros_of_parity hv hlam hg
  exact ⟨x, ⟨hx, hxg⟩, fun y hy => hD.zeros_unique hv hlam hd hg hy.1 hy.2 hx hxg⟩

/-- At equality the zero set's indicator has autocorrelation `(d − 1) [g = 0] + 1`. -/
theorem IsSDS.zeros_autocorr [DecidableEq G] (hD : IsSDS k lam D) (hv : Odd (Fintype.card G))
    (hlam : Even lam)
    (hd : (Fintype.card G - k) * (Fintype.card G - k - 1) = Fintype.card G - 1) (g : G) :
    ∑ h, (if D h = 0 then (1 : ℤ) else 0) * (if D (h + g) = 0 then 1 else 0) =
      (if g = 0 then ((Fintype.card G - k : ℕ) : ℤ) - 1 else 0) + 1 := by
  by_cases hg : g = 0
  · subst hg
    rw [ite_eq_left rfl, sub_add_cancel, ← hD.card_zeros, zeros, Finset.card_filter]
    push_cast
    exact Finset.sum_congr rfl fun x _ => by rw [add_zero]; split_ifs <;> simp
  · obtain ⟨x, hx, hxg⟩ := hD.exists_zeros_of_parity hv hlam hg
    rw [ite_eq_right hg, zero_add]
    calc ∑ h, (if D h = 0 then (1 : ℤ) else 0) * (if D (h + g) = 0 then 1 else 0)
        = ∑ h, if h = x then (1 : ℤ) else 0 := Finset.sum_congr rfl fun h _ => by
          by_cases hh : h = x
          · subst hh
            simp [hx, hxg]
          · rw [ite_eq_right hh]
            by_cases h1 : D h = 0
            · by_cases h2 : D (h + g) = 0
              · exact absurd (hD.zeros_unique hv hlam hd hg h1 h2 hx hxg) hh
              · simp [h2]
            · simp [h1]
      _ = 1 := by simp

/-- PZ: no SDS when `v` is odd, `λ` even, `d (d − 1) = v − 1` with `d = v − k ≥ 2` and `3 ∤ d`,
`d − 1` is prime to `v`, `2 ≡ p^f` on `G` for every prime `p ∣ d − 1`, and `x ↦ 2^j x` has order
dividing 3 and no nonzero fixed point. -/
theorem IsSDS.false_of_planarZeros (hD : IsSDS k lam D)
    (hv : Odd (Fintype.card G)) (hlam : Even lam)
    (hd : (Fintype.card G - k) * (Fintype.card G - k - 1) = Fintype.card G - 1)
    (hd2 : 2 ≤ Fintype.card G - k) (hd3 : ¬ 3 ∣ Fintype.card G - k)
    (hcop : IsCoprime (Fintype.card G : ℤ) (((Fintype.card G - k : ℕ) : ℤ) - 1))
    (h2 : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ ((Fintype.card G - k : ℕ) : ℤ) - 1 →
      ∃ f : ℕ, ∀ x : G, 2 • x = p ^ f • x)
    {j : ℕ} (hj3 : ∀ x : G, 2 ^ j • 2 ^ j • 2 ^ j • x = x)
    (hj1 : ∀ x : G, 2 ^ j • x = x → x = 0) : False := by
  classical
  set u : G → ℤ := fun x => if D x = 0 then 1 else 0 with hu
  have hn0 : ((Fintype.card G - k : ℕ) : ℤ) - 1 ≠ 0 := by omega
  obtain ⟨c, hc⟩ :=
    exists_translate_fixed_of_autocorr' (a := u) (hD.zeros_autocorr hv hlam hd) hn0 hcop
  have hfix := hc 2 (Nat.coprime_two_left.2 hv) h2
  -- the translate's zero set `Z′` is closed under `x ↦ 2^m x`
  have hZ2 (x : G) : D (2 • x + c) = 0 ↔ D (x + c) = 0 := by
    have e := hfix x
    simp only [hu] at e
    by_cases h1 : D (2 • x + c) = 0 <;> by_cases h2 : D (x + c) = 0 <;> simp [h1, h2] at e ⊢
  have hZj (m : ℕ) (x : G) : D (2 ^ m • x + c) = 0 ↔ D (x + c) = 0 := by
    induction m with
    | zero => rw [pow_zero, one_nsmul]
    | succ m ih => rw [pow_succ', ← smul_smul, hZ2, ih]
  have hcardZ : Fintype.card {x : G // D (x + c) = 0} = Fintype.card G - k := by
    rw [Fintype.card_subtype]
    exact (hD.translate c).card_zeros
  -- `x ↦ 2^j x` permutes `Z′` with order dividing 3; `3 ∤ |Z′|` gives a fixed point, `0`
  let e : Equiv.Perm G :=
    ⟨fun x => 2 ^ j • x, fun x => 2 ^ j • 2 ^ j • x, fun x => hj3 x, fun x => hj3 x⟩
  let σ : Equiv.Perm {x : G // D (x + c) = 0} := e.subtypePerm fun x => hZj j x
  have hσ : σ ^ 3 ^ 1 = 1 := by
    rw [pow_one]
    refine Equiv.ext fun y => Subtype.ext ?_
    rw [Equiv.Perm.coe_pow]
    exact hj3 y.1
  obtain ⟨⟨x0, hx0⟩, hfp⟩ := Equiv.Perm.exists_fixed_point_of_prime (p := 3) (n := 1)
    (by rw [hcardZ]; exact hd3) hσ
  have h0 : x0 = 0 := hj1 x0 (congrArg Subtype.val hfp)
  subst h0
  -- a nonzero `x ∈ Z′`: `(0, x)` and `(x, 2x)` both give `x`
  obtain ⟨⟨x, hx⟩, hne⟩ := Fintype.exists_ne_of_one_lt_card (by rw [hcardZ]; omega)
    (⟨0, hx0⟩ : {x : G // D (x + c) = 0})
  have hx0' : x ≠ 0 := fun h => hne (Subtype.ext h)
  have h2x : D (x + x + c) = 0 := by
    rw [← two_nsmul, hZ2]
    exact hx
  exact hx0' ((hD.translate c).zeros_unique hv hlam hd hx0' hx0 (by simpa using hx) hx h2x).symm

/-! ### Rows -/

/-- PZ's hypotheses but `3 ∤ d` on a row `Grp ms`, `k`, `λ`, by trial division: `v` odd, `λ`
even, `d (d − 1) = v − 1` with `d = v − k ≥ 2`, `d − 1` prime to `v`, `2 ≡ p^f` on every factor
for each prime `p ∣ d − 1`, `2^(3j) ≡ 1` and `(2^j − 1) b ≡ 1` on every factor. -/
def PZHyp (ms : List ℕ) (k : ℕ) (lam : ℤ) (j b : ℕ) : Prop :=
  ms.prod % 2 = 1 ∧ lam % 2 = 0 ∧
    (ms.prod - k) * (ms.prod - k - 1) = ms.prod - 1 ∧ 2 ≤ ms.prod - k ∧
    Nat.Coprime ms.prod (ms.prod - k - 1) ∧
    (∀ p ∈ List.range (ms.prod - k), (ms.prod - k - 1) % p = 0 → IsPrimeTD p →
      ∃ f ∈ List.range ms.prod, ∀ m ∈ ms, 2 % m = p ^ f % m) ∧
    (∀ m ∈ ms, 2 ^ (3 * j) % m = 1 % m) ∧ (∀ m ∈ ms, (2 ^ j - 1) * b % m = 1 % m)

instance (ms : List ℕ) (k : ℕ) (lam : ℤ) (j b : ℕ) : Decidable (PZHyp ms k lam j b) := by
  unfold PZHyp; infer_instance

/-- A row `Grp ms`, `k`, `λ` meets PZ's hypotheses: `PZHyp` and `3 ∤ d`. -/
def PZRow (ms : List ℕ) (k : ℕ) (lam : ℤ) (j b : ℕ) : Prop :=
  PZHyp ms k lam j b ∧ (ms.prod - k) % 3 ≠ 0

instance (ms : List ℕ) (k : ℕ) (lam : ℤ) (j b : ℕ) : Decidable (PZRow ms k lam j b) := by
  unfold PZRow; infer_instance

/-- A row meeting `PZRow` has no SDS. -/
theorem not_hasSDS_of_pzRow {ms : List ℕ} {k : ℕ} {lam : ℤ} {j b : ℕ} (h : PZRow ms k lam j b)
    (inst : Fintype (Grp ms)) : ¬ @HasSDS (Grp ms) _ inst k lam := by
  rintro ⟨D, hD⟩
  obtain ⟨⟨hodd, hlam, hd, hd2, hcop, hpf, hj3, hj1⟩, hd3⟩ := h
  have hcard : Fintype.card (Grp ms) = ms.prod := Grp.card_eq ms
  have e1 : ((ms.prod - k : ℕ) : ℤ) - 1 = ((ms.prod - k - 1 : ℕ) : ℤ) := by omega
  refine hD.false_of_planarZeros (j := j) (by rw [hcard]; exact Nat.odd_iff.2 hodd)
    (Int.even_iff.2 hlam) (by rw [hcard]; exact hd) (by rw [hcard]; exact hd2)
    (by rw [hcard]; omega) (by rw [hcard, e1]; exact Nat.isCoprime_iff_coprime.2 hcop)
    (fun p hp hpn => ?_) (fun x => ?_) (fun x hx => ?_)
  · rw [hcard, e1, Int.natCast_dvd_natCast] at hpn
    obtain ⟨f, -, hf⟩ := hpf p (List.mem_range.2 (by
      have := Nat.le_of_dvd (by omega) hpn
      omega)) (Nat.mod_eq_zero_of_dvd hpn) (isPrimeTD_of_prime hp)
    exact ⟨f, Grp.nsmul_eq_of_mod ms hf⟩
  · calc 2 ^ j • 2 ^ j • 2 ^ j • x = 2 ^ (3 * j) • x := by
          rw [smul_smul, smul_smul]
          congr 1
          ring
      _ = 1 • x := Grp.nsmul_eq_of_mod ms hj3 x
      _ = x := one_nsmul x
  · have h1 : (2 ^ j - 1) • x = 0 := by
      have e : (2 ^ j - 1 + 1) • x = 2 ^ j • x := by rw [Nat.sub_add_cancel Nat.one_le_two_pow]
      rw [add_nsmul, one_nsmul, hx] at e
      exact add_eq_right.1 e
    calc x = 1 • x := (one_nsmul x).symm
      _ = ((2 ^ j - 1) * b) • x := Grp.nsmul_eq_of_mod ms (fun m hm => (hj1 m hm).symm) x
      _ = b • (2 ^ j - 1) • x := by rw [mul_comm, ← smul_smul]
      _ = 0 := by rw [h1, smul_zero]

end SignedDifferenceSets

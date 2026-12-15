module

public import SignedDifferenceSets.FibreResidueRows.N7451Neg

/-!
# Rows closed by fibre sums mod the cycle length (G2 angle 3, R91), part 02

N7451, SDS(176, 144, 108) on `Z4 × Z4 × Z11`: A2 (C65, `n₁ = 9`, `t = 3`) gives an SDS fixed by
`x ↦ 3 x`, so the fibre sums `A` on `Z4 × Z4` satisfy `A (−h) = A h`, and (by `x ↦ 9 x`, cycles of
length 5 on `Z11 ∖ {0}`) are `0, ±1 (mod 5)`; `resSearch` finds none for `s = ±138`
(`false_of_resSearch_fixed`).
-/

@[expose] public section

namespace SignedDifferenceSets.FibreResidueRows

open FixedFibre FibreResidue

/-- The search order: the pairs `{h, −h}` of `Z4 × Z4`, then the four points with `2 h = 0`. -/
def n7451Ord : List ℕ := [1, 3, 4, 12, 5, 15, 6, 14, 7, 13, 9, 11, 0, 2, 8, 10]

/-- The flagged coordinates (`−h` after `h`). -/
def n7451Ties : List Bool :=
  [false, true, false, true, false, true, false, true, false, true, false, true,
    false, false, false, false]

theorem n7451_order :
    OrderOK (Indexed.size (ZMod 4 × ZMod 4)) (Indexed.addIdx (ZMod 4 × ZMod 4)) 3 n7451Ord
      n7451Pos n7451Ties = true := by
  decide +kernel

/-- The search for `s = 138`, split in `N7451Pos`. -/
theorem n7451_search_pos :
    resSearch (Indexed.size (ZMod 4 × ZMod 4)) (Indexed.addIdx (ZMod 4 × ZMod 4)) (11 : ℕ)
      ((144 : ℕ) + 108 * (((11 : ℕ) : ℤ) - 1)) (108 * (11 : ℕ)) (144 : ℕ) 138 5 n7451Pos
      n7451Ties = true :=
  n7451_p

/-- The search for `s = −138`, split in `N7451Neg`. -/
theorem n7451_search_neg :
    resSearch (Indexed.size (ZMod 4 × ZMod 4)) (Indexed.addIdx (ZMod 4 × ZMod 4)) (11 : ℕ)
      ((144 : ℕ) + 108 * (((11 : ℕ) : ℤ) - 1)) (108 * (11 : ℕ)) (144 : ℕ) (-138) 5 n7451Pos
      n7451Ties = true :=
  n7451_n

/-- The cycles of `y ↦ 9 y` on `Z11 ∖ {0}`: representatives `1, 10`, length 5. -/
theorem orbit11 : OrbitCert 11 ((9 : ℕ) : ZMod 11) {1, 10} 5 := by decide

/-- `p ∣ 9` for a prime `p` forces `3 x = p x`. -/
theorem pow_of_dvd_9 {G : Type*} [AddCommGroup G] (p : ℕ) (hp : p.Prime) (hpd : (p : ℤ) ∣ 9) :
    ∃ f : ℕ, ∀ x : G, (3 : ℕ) • x = p ^ f • x := by
  have h3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1
    (hp.dvd_of_dvd_pow (n := 2) (by exact_mod_cast hpd))
  exact ⟨1, fun x => by rw [h3, pow_one]⟩

/-- N7451 SDS(176,144,108,[4, 44]): `φ` onto `Z4 × Z4`, `ι y = (0, 4 y)`, `a = 33`. -/
theorem n7451_not_hasSDS : ¬ HasSDS (ZMod 4 × ZMod 44) 144 108 := by
  rintro ⟨D, hD⟩
  have hG : Fintype.card (ZMod 4 × ZMod 44) = 176 := by simp [ZMod.card]
  have hH : Fintype.card (ZMod 4 × ZMod 4) = 16 := by simp [ZMod.card]
  obtain ⟨D', hD', hfix⟩ := hD.exists_fixed_of_defect (n₁ := 9) (m := 4) (by norm_num)
    (by norm_num) (by norm_num) (by rw [hG]; norm_num) (s := 138) (by rw [hG]; norm_num)
    (by rw [hG]; norm_num) (t := 3) (by rw [hG]; norm_num) pow_of_dvd_9
  let φ : ZMod 4 × ZMod 44 →+ ZMod 4 × ZMod 4 := quot [4, 44] [4, 4] (by decide)
  let ι : ZMod 11 →+ ZMod 4 × ZMod 44 :=
    (AddMonoidHom.inr (ZMod 4) (ZMod 44)).comp (zmodMul 11 44 4 (by norm_num))
  refine false_of_resSearch_fixed hD' (t' := 9) (u := 59) (fun x => ?_) hfix
    (fun x => by rw [show (9 : ℕ) • x = 3 • 3 • x by rw [smul_smul]; rfl, hfix, hfix])
    (φ := φ) (quot_surjective [4, 44] [4, 4] (by decide)) (ι := ι) (by decide +kernel)
    (by decide +kernel) (by rw [hG, hH]) (a := 33) (fun x => ?_) (fun x => ?_) orbit11
    (s := 138) (by rw [hG]; norm_num) n7451_order n7451_search_pos n7451_search_neg
  · rw [show (59 * 3 : ℕ) = 176 + 1 from rfl, add_nsmul, one_nsmul,
      Grp.nsmul_eq_zero [4, 44] (by decide) x, zero_add]
  · rw [map_nsmul, show (33 : ℕ) = 32 + 1 from rfl, add_nsmul, one_nsmul,
      Grp.nsmul_eq_zero [4, 4] (by decide) (φ x), zero_add]
  · rw [smul_smul, show (9 * 33 : ℕ) = 264 + 33 from rfl, add_nsmul,
      Grp.nsmul_eq_zero [4, 44] (by decide) x, zero_add]

end SignedDifferenceSets.FibreResidueRows

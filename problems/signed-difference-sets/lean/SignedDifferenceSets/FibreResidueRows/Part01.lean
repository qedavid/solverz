module

public import SignedDifferenceSets.FibreResidue

/-!
# Rows closed by fibre sums mod the cycle length (G2 angle 3, R91), part 01

N69943 and N69944, SDS(496, 454, 258) on `U × Z31` with `|U| = 16`: A2 (C65, `n₁ = 49`) gives an
SDS fixed by `x ↦ 49 x`, which fixes `U` and has cycles of length 15 on `Z31 ∖ {0}`; the fibre
sums over `Z31` are `0, ±1 (mod 15)`, and `varCheck` (S3: `102² > 16 Q − s² = 2940`) rules them
out (`false_of_varCheck`).
-/

@[expose] public section

namespace SignedDifferenceSets.FibreResidueRows

open FixedFibre FibreResidue

/-- `p ∣ 49` for a prime `p` forces `49 x = p² x`. -/
theorem pow_of_dvd_49 {G : Type*} [AddCommGroup G] (p : ℕ) (hp : p.Prime) (hpd : (p : ℤ) ∣ 49) :
    ∃ f : ℕ, ∀ x : G, (49 : ℕ) • x = p ^ f • x := by
  have h7 : p = 7 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1
    (hp.dvd_of_dvd_pow (n := 2) (by exact_mod_cast hpd))
  exact ⟨2, fun x => by rw [h7, show (7 : ℕ) ^ 2 = 49 by norm_num]⟩

/-- The cycles of `y ↦ 49 y` on `Z31 ∖ {0}`: representatives `1, 30`, length 15. -/
theorem orbit31 : OrbitCert 31 ((49 : ℕ) : ZMod 31) {1, 30} 15 := by decide

theorem varCheck16 : varCheck 16 31 15 (454 + 258 * ((31 : ℤ) - 1)) 358 = true := by
  decide +kernel

/-- N69943 SDS(496,454,258,[2, 248]): `φ` onto `Z2 × Z8`, `ι y = (0, 8 y)`, `a = 465`. -/
theorem n69943_not_hasSDS : ¬ HasSDS (ZMod 2 × ZMod 248) 454 258 := by
  rintro ⟨D, hD⟩
  have hG : Fintype.card (ZMod 2 × ZMod 248) = 496 := by simp [ZMod.card]
  have hH : Fintype.card (ZMod 2 × ZMod 8) = 16 := by simp [ZMod.card]
  obtain ⟨D', hD', hfix⟩ := hD.exists_fixed_of_defect (n₁ := 49) (m := 4) (by norm_num)
    (by norm_num) (by norm_num) (by rw [hG]; norm_num) (s := 358) (by rw [hG]; norm_num)
    (by rw [hG]; norm_num) (t := 49) (by rw [hG]; norm_num) pow_of_dvd_49
  let φ : ZMod 2 × ZMod 248 →+ ZMod 2 × ZMod 8 := quot [2, 248] [2, 8] (by decide)
  let ι : ZMod 31 →+ ZMod 2 × ZMod 248 :=
    (AddMonoidHom.inr (ZMod 2) (ZMod 248)).comp (zmodMul 31 248 8 (by norm_num))
  refine false_of_varCheck hD' hfix (φ := φ) (quot_surjective [2, 248] [2, 8] (by decide))
    (ι := ι) (by decide +kernel) (by decide +kernel) (by rw [hG, hH]) (a := 465)
    (fun x => ?_) (fun x => ?_) orbit31 (s := 358)
    (by rw [hG]; norm_num) (by rw [hH]; exact varCheck16)
  · rw [map_nsmul, show (465 : ℕ) = 464 + 1 from rfl, add_nsmul, one_nsmul,
      Grp.nsmul_eq_zero [2, 8] (by decide) (φ x), zero_add]
  · rw [smul_smul, show (49 * 465 : ℕ) = 22320 + 465 from rfl, add_nsmul,
      Grp.nsmul_eq_zero [2, 248] (by decide) x, zero_add]

/-- N69944 SDS(496,454,258,[4, 124]): `φ` onto `Z4 × Z4`, `ι y = (0, 4 y)`, `a = 465`. -/
theorem n69944_not_hasSDS : ¬ HasSDS (ZMod 4 × ZMod 124) 454 258 := by
  rintro ⟨D, hD⟩
  have hG : Fintype.card (ZMod 4 × ZMod 124) = 496 := by simp [ZMod.card]
  have hH : Fintype.card (ZMod 4 × ZMod 4) = 16 := by simp [ZMod.card]
  obtain ⟨D', hD', hfix⟩ := hD.exists_fixed_of_defect (n₁ := 49) (m := 4) (by norm_num)
    (by norm_num) (by norm_num) (by rw [hG]; norm_num) (s := 358) (by rw [hG]; norm_num)
    (by rw [hG]; norm_num) (t := 49) (by rw [hG]; norm_num) pow_of_dvd_49
  let φ : ZMod 4 × ZMod 124 →+ ZMod 4 × ZMod 4 := quot [4, 124] [4, 4] (by decide)
  let ι : ZMod 31 →+ ZMod 4 × ZMod 124 :=
    (AddMonoidHom.inr (ZMod 4) (ZMod 124)).comp (zmodMul 31 124 4 (by norm_num))
  refine false_of_varCheck hD' hfix (φ := φ) (quot_surjective [4, 124] [4, 4] (by decide))
    (ι := ι) (by decide +kernel) (by decide +kernel) (by rw [hG, hH]) (a := 465)
    (fun x => ?_) (fun x => ?_) orbit31 (s := 358)
    (by rw [hG]; norm_num) (by rw [hH]; exact varCheck16)
  · rw [map_nsmul, show (465 : ℕ) = 464 + 1 from rfl, add_nsmul, one_nsmul,
      Grp.nsmul_eq_zero [4, 4] (by decide) (φ x), zero_add]
  · rw [smul_smul, show (49 * 465 : ℕ) = 22320 + 465 from rfl, add_nsmul,
      Grp.nsmul_eq_zero [4, 124] (by decide) x, zero_add]

end SignedDifferenceSets.FibreResidueRows

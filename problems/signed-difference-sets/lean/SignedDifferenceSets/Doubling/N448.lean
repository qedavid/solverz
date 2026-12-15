module

public import SignedDifferenceSets.Doubling.General
public import SignedDifferenceSets.SetCheck
public import SignedDifferenceSets.Iso

/-!
# N448 from the doubling

The (54, 38, 2) SDS of N448 in `C₃ × C₃ × C₆` (object O79) from `isSDS_double_prod`: its halves
`Z`, a (27, 10, 1) SDS, and `T`, a (27, 9, 0) SDS on `K = C₃³` with disjoint supports
(`scratch/doubling/n448_halves.py`), doubled on `ZMod 2 × K ≅ C₃ × C₃ × C₆`.
-/

@[expose] public section

namespace SignedDifferenceSets.Doubling.N448

/-- The group `K = C₃³`. -/
abbrev K : Type := ZMod 3 × ZMod 3 × ZMod 3

/-- `Z`'s plus and minus elements, as bits over the element numbers of `Indexed K`. -/
def zPlus : ℕ := 0x7a18001

/-- See `zPlus`. -/
def zMinus : ℕ := 0x420000

/-- `T`'s plus elements. -/
def tPlus : ℕ := 0x122e

/-- `T`'s minus elements. -/
def tMinus : ℕ := 0x80050

/-- The halved SDS `Z`. -/
def z : K → SignType := fun x => ofMasks zPlus zMinus (Indexed.equiv x)

/-- The weighing part `T`. -/
def t : K → SignType := fun x => ofMasks tPlus tMinus (Indexed.equiv x)

set_option maxRecDepth 100000 in
theorem isSDS_z : IsSDS 10 1 z :=
  isSDS_of_checkSet (G := K) (P := zPlus) (N := zMinus) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem isSDS_t : IsSDS 9 0 t :=
  isSDS_of_checkSet (G := K) (P := tPlus) (N := tMinus) (by decide +kernel)

theorem z_t_disjoint : ∀ y, z y = 0 ∨ t y = 0 := by
  have h : allTo (fun i => ofMasks zPlus zMinus i == 0 || ofMasks tPlus tMinus i == 0) 27 =
      true := by decide +kernel
  intro y
  have := (allTo_iff _ _).1 h (Indexed.equiv y) (Indexed.equiv y).isLt
  simpa [z, t] using this

/-- `C₃ × C₃ × C₆ ≅ ZMod 2 × C₃³`, by `C₆ ≅ C₂ × C₃`. -/
def iso : ZMod 2 × K ≃+ ZMod 3 × ZMod 3 × ZMod 6 :=
  let crt : ZMod 6 ≃+ ZMod 2 × ZMod 3 :=
    (ZMod.chineseRemainder (by norm_num : Nat.Coprime 2 3)).toAddEquiv
  let shuffle : ZMod 3 × ZMod 3 × (ZMod 2 × ZMod 3) ≃+ ZMod 2 × K :=
    { toFun := fun x => (x.2.2.1, (x.1, x.2.1, x.2.2.2))
      invFun := fun y => (y.2.1, y.2.2.1, (y.1, y.2.2.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  ((AddEquiv.prodCongr (AddEquiv.refl _) (AddEquiv.prodCongr (AddEquiv.refl _) crt)).trans
    shuffle).symm

/-- N448 (54, 38, 2) in `C₃ × C₃ × C₆`, from the doubling. -/
theorem hasSDS : HasSDS (ZMod 3 × ZMod 3 × ZMod 6) 38 2 := by
  obtain ⟨D, hD, -⟩ := isSDS_double_prod (k := 38) (lam := 2) (by norm_num) (by norm_num)
    (by norm_num) isSDS_z isSDS_t z_t_disjoint
  exact HasSDS.of_addEquiv iso ⟨D, hD⟩

end SignedDifferenceSets.Doubling.N448

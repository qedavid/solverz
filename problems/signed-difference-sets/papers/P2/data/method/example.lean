import SignedDifferenceSets.BoxRows.Part01

/-! The worked case of Section 10 of P2: N290, (45, 37, 21) in `ZMod 3 × ZMod 15`.
Run from the repository root, after the library is built: `lake env lean <this file>`; its output is `example.out`. -/

open SignedDifferenceSets

#print axioms BoxRows.part01_not_hasSDS

/-- The list theorem at the case's entry is the case's statement: `Grp [3, 15]` unfolds to `ZMod 3 × ZMod 15`. -/
theorem n290 : ¬ HasSDS (ZMod 3 × ZMod 15) 37 21 :=
  BoxRows.part01_not_hasSDS (x := (⟨290, [3, 15], 37, 21⟩, ⟨2, 2, 1, [3, 3], 31⟩))
    (List.mem_cons_of_mem _ List.mem_cons_self) _

#print axioms n290

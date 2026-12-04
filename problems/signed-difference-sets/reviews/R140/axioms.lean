import SignedDifferenceSets.Square
import SignedDifferenceSets.Symmetry
import SignedDifferenceSets.Contraction
import SignedDifferenceSets.Fold
import SignedDifferenceSets.Pds
import SignedDifferenceSets.MultiplierWitt
import SignedDifferenceSets.Multipliers.Basic
import SignedDifferenceSets.Parity
import SignedDifferenceSets.PlanarZeros
import SignedDifferenceSets.General.Complement
import SignedDifferenceSets.OneZero
import SignedDifferenceSets.FullWeight
import SignedDifferenceSets.Answer.N3

/-! R140: the Lean theorems that Appendix D names for Sections 2 and 3, their statements as compiled, their axioms,
and Example 3.3 restated through Theorem 3.1's rule. -/

open SignedDifferenceSets

-- Example 3.3 from the rule of Theorem 3.1 (support parity), not from the row list
example : ¬ HasSDS (ZMod 47) 41 (20 : ℤ) :=
  not_hasSDS_of_supportParity (v := 47) (ZMod.card 47) (by decide)

-- the (54, 52, 16) instance through the complement bound: s = 30, k_- = 11, mu' = 10, 110 > 106 (E = 0)
example : (11 : ℤ) * (11 - 1) > (54 - 1) * (10 / 4) + (1 - 1) * (2 * (10 / 8)) := by decide

#check @General.complement_bounds
#check @IsSDS.sum_eq_zero_or
#check @FullWeight.e_neg
#check @Answer.N3.not_hasSDS

#print axioms IsSDS.sum_sq
#print axioms IsSDS.translate
#print axioms IsSDS.neg
#print axioms abs_contract_le
#print axioms card_fibre_eq
#print axioms sum_fibre
#print axioms IsSDS.contract_sq
#print axioms IsSDS.contract_autocorr
#print axioms IsSDS.sum_abs_contract_le
#print axioms IsSDS.sum_abs_contract_parity
#print axioms HasDS.hasSDS_fold
#print axioms IsDS.isSDS_fold
#print axioms IsPDS.isSDS_minusZero
#print axioms exists_translate_fixed_of_autocorr'
#print axioms IsSDS.exists_translate_fixed'
#print axioms IsSDS.exists_translate_fixed_contract'
#print axioms IsSDS.exists_zeros_of_parity
#print axioms not_hasSDS_of_supportParity
#print axioms IsSDS.odd_card_zeros_pairs
#print axioms IsSDS.existsUnique_zeros_of_planar
#print axioms IsSDS.zeros_autocorr
#print axioms General.complement_bounds
#print axioms IsSDS.compBounds
#print axioms IsSDS.sum_eq_zero_or
#print axioms FullWeight.e_neg
#print axioms FullWeight.e_add_N
#print axioms Answer.N3.not_hasSDS

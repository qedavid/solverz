import SignedDifferenceSets.ModQ
import SignedDifferenceSets.WilbrinkTwo
import SignedDifferenceSets.WilbrinkQuot
import SignedDifferenceSets.General.Slice
import SignedDifferenceSets.SliceRules
import SignedDifferenceSets.SliceWeights
import SignedDifferenceSets.SliceOrbits
import SignedDifferenceSets.G3Rows.Part01
import SignedDifferenceSets.G3RRows.Part01
import SignedDifferenceSets.FieldDescentChain
import SignedDifferenceSets.UnramifiedDescent
import SignedDifferenceSets.UnramifiedRows
import SignedDifferenceSets.KroneckerDescent
import SignedDifferenceSets.General.Inertia
import SignedDifferenceSets.InertiaRows.Part02
/-! R143: axioms of the theorems that Appendix D lists for Sections 5 and 6, by the names of the index. -/
open SignedDifferenceSets
#print axioms IsSDS.charSum_mul_charSum_neg
#print axioms IsSDS.charSum_eq_zero_or
#print axioms IsSDS.wilbrink_two
#print axioms IsSDS.w2q
#print axioms IsSDS.w2q_counts
#print axioms not_hasSDS_of_w2qRow
#print axioms General.slice_lemma
#print axioms General.slice_lemma_twist
#print axioms Slice.slice_congr
#print axioms Ramified.slice_congr_twist
#print axioms Slice.not_hasSDS_of_large_prime
#print axioms G3Rows.n1110_not_hasSDS
#print axioms General.slice_weights
#print axioms General.slice_weight_class
#print axioms SliceW.okK_marked
#print axioms not_hasSDS_of_wRow
#print axioms General.ruleR_multiplier
#print axioms General.ruleR_slices_fixed
#print axioms Ramified.exists_multiplier_ram
#print axioms Ramified.exists_translate_slices_fixed
#print axioms not_hasSDS_of_rRow
#print axioms G3RRows.n884_not_hasSDS
#print axioms FieldDescent.totient_mul_le_of_chi
#print axioms IsSDS.totient_mul_le_of_chain
#print axioms IsSDS.totient_mul_le_of_descent
#print axioms IsSDS.totient_mul_le
#print axioms unramifiedRows1_not_hasSDS
#print axioms IsSDS.exists_translate_fixed_of_prime
#print axioms not_hasSDS_of_rcosetRow
#print axioms General.no_autocorr_inertia
#print axioms General.IsSDS.no_contraction_inertia
#print axioms InertiaDescent.false_of_inertia
#print axioms not_hasSDS_of_inertiaRow
#print axioms InertiaRows.n473_not_hasSDS
-- the four names the index gives without their namespace
#print axioms WilbrinkQuot.IsSDS.w2q
#print axioms WilbrinkQuot.IsSDS.w2q_counts
#print axioms WilbrinkQuot.not_hasSDS_of_w2qRow
#print axioms InertiaDescent.not_hasSDS_of_inertiaRow

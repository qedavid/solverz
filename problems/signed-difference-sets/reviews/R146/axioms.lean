import SignedDifferenceSets.FibreResidueSearch
import SignedDifferenceSets.CrossLink
import SignedDifferenceSets.OrbitImage
import SignedDifferenceSets.PeriodPairRows
import SignedDifferenceSets.IndexQRows.Part02
import SignedDifferenceSets.LineBudgets
import SignedDifferenceSets.RuleDVec
import SignedDifferenceSets.RuleDJoint
import SignedDifferenceSets.CentreDichotomy
import SignedDifferenceSets.KroneckerExempt
import SignedDifferenceSets.TwistSelfConj
import SignedDifferenceSets.Z4Z2Join
import SignedDifferenceSets.OddFibre
import SignedDifferenceSets.TwoAdicJoin
import SignedDifferenceSets.SpikeRuleRow

/-! R146: the index rows of Appendix A.5 and A.6 resolve and are axiom-clean. -/
open SignedDifferenceSets
#print axioms FibreResidue.false_of_resSearch_fixed
#print axioms FibreResidue.false_of_varCheck
#print axioms CrossLink.not_hasSDS_of_linkRow
#print axioms OrbitFibres.not_hasSDS_of_row
#print axioms OrbitImage.not_hasSDS_of_f2Row
#print axioms PeriodPair.not_hasSDS_pair
#print axioms PeriodPairRows.hM7
#print axioms PeriodPairRows.hM11
#print axioms IndexQSplit.autocorr_split
#print axioms IndexQSplit.false_of_splitCheck
#print axioms IndexQRows.not_hasSDS_z140
#print axioms LineBudgets.not_hasSDS
#print axioms LineBudgets.not_hasSDS_data
#print axioms CosetOwnership.not_hasSDS_pigeon
#print axioms CosetOwnership.not_hasSDS_of_not_dvd
#print axioms RuleD.not_hasSDS
#print axioms RuleD.not_hasSDS_joint
#print axioms RuleD.not_hasSDS_vec
#print axioms CentreDichotomy.dichotomy
#print axioms CentreDichotomy.sq_dvd_of_const_mod
#print axioms CentreDichotomy.not_hasSDS_dich
#print axioms RuleT.not_hasSDS_sc
#print axioms RuleTQuot.not_hasSDS_quot
#print axioms KroneckerExempt.not_hasSDS_sc_exempt
#print axioms KleinTomography.klein_demands
#print axioms KleinTomography.not_hasSDS_of_kleinKills
#print axioms TwistBox.not_hasSDS_90_18_2
#print axioms TwistBox.not_hasSDS_90_72_8
#print axioms not_hasSDS_of_join1Row
#print axioms not_hasSDS_of_kleinJoinRow
#print axioms not_hasSDS_of_klein3Row
#print axioms not_hasSDS_of_z4z2Row
#print axioms HalvedJoin.exists_halfPair
#print axioms HalfPairCert.not_hasSDS
#print axioms OddFibre.not_hasSDS_of_liftJoinRow
#print axioms OddFibre.not_hasSDS_of_noTwistRow
#print axioms TwoAdicJoin.exists_normal
#print axioms TwoAdicJoin.not_hasSDS_of_row
#print axioms SpikeRule.even_of_spike
#print axioms SpikeRule.not_hasSDS_of_spikeNoTRow

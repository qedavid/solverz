import SignedDifferenceSets.PlanarZeros
import SignedDifferenceSets.FullWeight
import SignedDifferenceSets.TwoTorsion
import SignedDifferenceSets.MarkedCounts
import SignedDifferenceSets.MarkedCountsInt
import SignedDifferenceSets.PairRows.N464
import SignedDifferenceSets.MaCosetCounts
import SignedDifferenceSets.MaTower
import SignedDifferenceSets.General.EPattern
import SignedDifferenceSets.MaEPatternRoots
import SignedDifferenceSets.MaEPatternCheck
import SignedDifferenceSets.FibreRules
import SignedDifferenceSets.FibreCount
import SignedDifferenceSets.FibreQuot
import SignedDifferenceSets.EdgeSplit
import SignedDifferenceSets.EdgeBlocks
import SignedDifferenceSets.RuleE
import SignedDifferenceSets.TwoPowerSlicesRow
import SignedDifferenceSets.TwoPowerSlices
import SignedDifferenceSets.TwoPowerRing
import SignedDifferenceSets.ModQSplit
import SignedDifferenceSets.QuotSplit
import SignedDifferenceSets.OrbitLattice
import SignedDifferenceSets.Confinement
import SignedDifferenceSets.IntegerChannel
open SignedDifferenceSets
#print axioms IsSDS.false_of_planarZeros
#print axioms FullWeight.e_neg
#print axioms FullWeight.e_add_N
#print axioms not_hasSDS_of_d2
#print axioms not_hasSDS_of_d3
#print axioms TwoTorsion.not_hasSDS
#print axioms not_hasSDS_of_marked
#print axioms not_hasSDS_of_counts
#print axioms PairRows.N464.n464_not_hasSDS
#print axioms IsSDS.false_of_cosetWeights
#print axioms MaCosetCert.not_hasSDS
#print axioms MaTowerCert.not_hasSDS
#print axioms General.ma_exists_epattern
#print axioms IsSDS.exists_epattern_root
#print axioms IsSDS.exists_epattern
#print axioms EOnlyCert.not_hasSDS
#print axioms FibreBlock.false_of_blocking
#print axioms FibreBlock.false_of_mass
#print axioms FibreBlock.false_of_count3
#print axioms FibreQuot.not_hasSDS_of_quot
#print axioms FibreQuot.not_hasSDS_of_quotRes
#print axioms IsSDS.two_dvd_sub_of_edge
#print axioms hasSDS_half_of_parity
#print axioms HasSDS.add_le_sq
#print axioms EdgeCert.not_hasSDS
#print axioms EdgeBlocks.not_hasSDS_of_blocks
#print axioms BlockCert.not_hasSDS
#print axioms RuleE.even_contract
#print axioms RuleECert.not_hasSDS
#print axioms TwoPowerSlices.level_of_ac
#print axioms TwoPowerRing.two_pow_dvd_of_negacyclic
#print axioms TwoPowerSlices.one_active
#print axioms TwoPowerSlices.not_hasSDS_of_sc2Row
#print axioms ModQSplit.not_hasSDS_of_modQ
#print axioms QuotSplit.not_hasSDS_of_quot
#print axioms OrbitLattice.not_hasSDS_of_orbLat
#print axioms Confinement.mul_le_of_confined
#print axioms Confinement.not_hasSDS_of_confineRow
#print axioms Confinement.exists_level
#print axioms Confinement.uniform
#print axioms IntegerChannel.exists_level_sign
#print axioms IntegerChannel.fixed_of_rel
#print axioms IntegerChannel.mul_le_of_fixed
#print axioms IntegerChannel.not_hasSDS_of_channelRow

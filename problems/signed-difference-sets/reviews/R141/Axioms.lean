import SignedDifferenceSets.General.Ma
import SignedDifferenceSets.General.Cube
import SignedDifferenceSets.General.SylowQuot
import SignedDifferenceSets.DescentStandard
import SignedDifferenceSets.FibreRules
import SignedDifferenceSets.ImageSearch
import SignedDifferenceSets.HalvingParams
import SignedDifferenceSets.CirculantWeighing
import SignedDifferenceSets.MaDividedRes
import SignedDifferenceSets.MaDescent
import SignedDifferenceSets.RealChars
import SignedDifferenceSets.EisensteinChars
import SignedDifferenceSets.CompositeModulus
import SignedDifferenceSets.MaEdgeCyclic
import SignedDifferenceSets.Tests.MaNonCyclic
/-! R141: axioms of the theorems that Appendix D lists for Section 4. -/
open SignedDifferenceSets
#print axioms IsSDS.contract_congr_pow
#print axioms not_hasSDS_of_box
#print axioms boxOk_of_congr
#print axioms not_hasSDS_of_compositeModulus
#print axioms SelfConjValue.exists_prim_eq_ram
#print axioms ImageSearch.exists_tv_eq
#print axioms DividedDescent.IsSDS.isSDS_of_contract_eq
#print axioms DividedDescent.IsSDS.isSDS_divided
#print axioms Rigid.eq_rigid
#print axioms FibreBlock.IsSDS.rigid_fibres
#print axioms General.ma_dvd_contract_sub
#print axioms General.ma_le
#print axioms General.cycloFacts_pow
#print axioms maCombRule
#print axioms cw195_100_not_hasSDS
#print axioms General.ma_exists_divided
#print axioms General.ma_exists_divided2
#print axioms General.ma_dvd_contract_quot_sub
#print axioms IsSDS.prod_dvd_divided_sub
#print axioms General.ma_dvd_lam_mul
#print axioms IsSDS.prime_dvd_lam_of_cyclic_sylow
#print axioms not_hasSDS_of_maDescent
#print axioms hasSDS_half_of_parity
#print axioms halves_of_isSDS
#print axioms IsSDS.exists_halving_params
#print axioms exists_halves_params
#print axioms FibreBlock.sum_prim_sq
#print axioms FibreBlock.block
#print axioms FibreBlock.IsSDS.block_cls
#print axioms Tests.MaNonCyclic.sds981_ma_noncyclic_fails
#print axioms not_hasSDS_of_realChars
#print axioms not_hasSDS_of_gaussChars
#print axioms not_hasSDS_of_eisensteinChars
#print axioms General.sylow_odd_quot
#print axioms General.exists_sq_of_two_quot
#print axioms General.sylow_two_dvd_quot
#print axioms General.sylow_two_not_dvd_quot
#print axioms General.cube_rule

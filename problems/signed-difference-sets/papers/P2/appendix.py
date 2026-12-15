"""Writes sections/appendix.tex: every numbered statement of the paper with its Lean names.

A statement's claims are read from the `% C<n>` comment on its \\begin line (or on its \\label line); each claim's Lean names come
from the Lean column of ../../claims/_claims.md, corrected by RENAME and preceded by the statement's own theorems in CLOSER (not
repeated; REPLACED: the claims' names are dropped, as they are not this statement's theorem); TESTS go last, after a semicolon.
A remark gets a row only if CLOSER lists it; NOTE gives the text of a row without a single Lean name; the remarks in brackets
after a row's names come from AS_TEST and CLAUSE; EXTRA lists the searches of Appendix C, which are
not numbered statements. Every name is checked to be declared in a git-tracked module of the root's import closure. Run it
after a change to the statements or the claims. How the cited Lean relates to each printed statement is audited in
data/scope.tsv (an internal file, not printed).
"""
import re
import subprocess
from pathlib import Path

HERE = Path(__file__).parent
PROBLEM = HERE.parents[1]
ROOT_MODULE = "SignedDifferenceSets"
LEAN = PROBLEM / "lean" / ROOT_MODULE
IMPORT = re.compile(r"^(?:public |private )?import (\S+)", re.M)
SECTIONS = ["introduction", "preliminaries", "counting", "characters", "primeonce", "fielddescent", "multipliers", "lines", "constructions", "census", "technical"]
REMARK = "remark"  # listed only when CLOSER names it
SENTENCE = "sentence"  # a known fact stated in a sentence, its \\label in the text (F21 of the final review)
# label of such a sentence -> the row heading, which points to its place
SENTENCES = {
    "lem:square": r"\S\ref{sec:notation}, $s^2 = k+\lambda(v-1)$",
    "lem:translate": r"\S\ref{sec:basics}, translates and $-D$",
    "res:selfconjvalue": r"\S\ref{sec:turyn}, Kronecker's theorem",
}
SENTENCE_LABEL = re.compile(r"\\label\{(" + "|".join(map(re.escape, SENTENCES)) + r")\}\s*(?:%\s*(.*))?")
ENVS = ("theorem", "lemma", "proposition", "corollary", "example", "result", REMARK)  # also their dagger forms (a trailing d)
BEGIN = re.compile(r"\\begin\{(" + "|".join(ENVS) + r")d?\}(?:\[[^\n]*?\])?(?:\\label\{([^}]*)\})?(?:\\label\{[^}]*\})*\s*(?:%\s*(.*))?$")
GENERAL = "General."  # names of lean/SignedDifferenceSets/General/
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|nonrec)\s+)*(?:theorem|lemma|def|abbrev)\s+(\S+)", re.M)

# (claim, name in _claims.md) -> name in the namespace SignedDifferenceSets: ambiguous short names and a module used as namespace
RENAME = {
    ("C41", "TomographyQuot.not_hasSDS_grp"): "Tomography.not_hasSDS_grp",
    ("C44", "not_hasSDS_sq"): "Tomography.not_hasSDS_sq",
    ("C55", "not_hasSDS_of_quot"): "QuotSplit.not_hasSDS_of_quot",
    ("C61", "not_hasSDS_of_quot"): "FibreQuot.not_hasSDS_of_quot",
    ("C83", "not_hasSDS_quot"): "RuleTQuot.not_hasSDS_quot",
    ("C83", "not_hasSDS_quot_sc"): "RuleTQuot.not_hasSDS_quot_sc",
    ("C79", "not_hasSDS_sc"): "RuleT.not_hasSDS_sc",
    ("C75", "not_hasSDS_pigeon"): "CosetOwnership.not_hasSDS_pigeon",
    ("C75", "not_hasSDS_of_not_dvd"): "CosetOwnership.not_hasSDS_of_not_dvd",
    ("C47", "not_hasSDS_of_modQ"): "ModQSplit.not_hasSDS_of_modQ",
    ("C62", "not_hasSDS_of_orbLat"): "OrbitLattice.not_hasSDS_of_orbLat",
    ("C101", "false_of_resSearch_fixed"): "FibreResidue.false_of_resSearch_fixed",
    ("C86", "not_hasSDS_sc_exempt"): "KroneckerExempt.not_hasSDS_sc_exempt",
    ("C52", "not_hasSDS_of_cycSearch"): "CyclicSearch.not_hasSDS_of_cycSearch",
    ("C103", "not_hasSDS_of_lift"): "LiftSearch.not_hasSDS_of_lift",
    ("C95", "not_hasSDS_of_w2qRow"): "WilbrinkQuot.not_hasSDS_of_w2qRow",
    ("C56", "not_hasSDS_of_inertiaRow"): "InertiaDescent.not_hasSDS_of_inertiaRow",
    ("C18", "exists_isSDS_rMinusN_affine_iff_sq"): "IsRDS.exists_isSDS_rMinusN_affine_iff_sq",
    ("C30", "isSDS_rMinusN_semiregular"): "IsRDS.isSDS_rMinusN_semiregular",
    ("C30", "isSDS_gMinusRMinusN_semiregular"): "IsRDS.isSDS_gMinusRMinusN_semiregular",
    ("C30", "isSDS_gMinusTwoRMinusN_sq"): "IsRDS.isSDS_gMinusTwoRMinusN_sq",
    ("C30", "isSDS_gMinusRMinusTwoN_sq"): "IsRDS.isSDS_gMinusRMinusTwoN_sq",
}
# label -> the library theorems that state the statement as printed, the general form first
CLOSER = {
    "rem:pds": ["General.IsPDS.isSDS_twoPMinusG", "General.IsPDS.hasSDS_twoPMinusG"],
    "lem:square": ["IsSDS.sum_sq"],
    "rem:fold": ["IsDS.isSDS_fold", "HasDS.hasSDS_fold_of_addEquiv", "HasDS.hasSDS_fold"],  # Lemma (folding)
    "res:mcfarland": ["exists_translate_fixed_of_autocorr'"],  # the Result as published; its corollaries follow
    "lem:translate": ["IsSDS.translate", "IsSDS.neg"],
    "lem:contraction": ["abs_contract_le", "card_fibre_eq", "sum_fibre", "IsSDS.contract_sq", "IsSDS.contract_autocorr",
                        "IsSDS.sum_abs_contract_le", "IsSDS.sum_abs_contract_parity"],
    "thm:turyn": ["IsSDS.contract_congr_pow"],
    "thm:ma": ["General.ma_dvd_contract_sub", "General.ma_le", "Ma.dvd_contract_sub", "maRule"],
    "prop:maedge": ["General.ma_dvd_lam_mul", "IsSDS.dvd_lam_mul_of_ma"],  # split off thm:ma (step C3)
    "ex:ma-noncyclic": ["Tests.sds981_isSDS", "Tests.MaNonCyclic.sds981_ma_noncyclic_fails",
                        "Tests.MaNonCyclic.sds981_not_modEq_on_coset", "Tests.MaNonCyclic.sds981_chi",
                        "Tests.MaNonCyclic.sds981_eq_subgroup_sum"],
    "thm:modq": ["IsSDS.charSum_mul_charSum_neg"],
    "thm:selfconjvalue": ["SelfConjValue.exists_prim_eq_ram", "ImageSearch.exists_tv_eq"],
    "prop:box": ["boxOk_of_congr", "not_hasSDS_of_compositeModulus", "IsSDS.modulusProd_dvd"],
    "thm:descent": ["DividedDescent.IsSDS.isSDS_of_contract_eq", "DividedDescent.IsSDS.isSDS_divided", "IsSDS.hasSDS_divided"],
    "thm:johnsonA": ["JohnsonA.IsSDS.exists_fixed_of_johnsonM", "JohnsonA.neg_beta_le", "JohnsonA.johnsonM_dvd_W"],
    "thm:mcfarland": ["IsSDS.exists_translate_fixed'"],
    "thm:contracted": ["IsSDS.exists_translate_fixed_contract'"],  # numbered in step C5
    "thm:exempt": ["General.IsSDS.exists_translate_fixed_contract_selfConj", "General.IsSDS.selfConjEven_contract",
                   "IsSDS.exists_translate_fixed_contract_selfConj"],
    "cor:macomb": ["General.ma_comb"],
    "thm:partial": ["MF.exists_multiplier_of_partial"],
    "thm:fbound": ["IsSDS.totient_mul_le_of_chain"],
    "thm:kronecker": ["IsSDS.exists_translate_fixed_of_prime"],
    "thm:wilbrink": ["IsSDS.wilbrink_two"],
    "rem:wilbrinkquot": ["WilbrinkQuot.IsSDS.w2q", "WilbrinkQuot.IsSDS.w2q_counts"],  # Remark (Wilbrink on a quotient)
    "thm:pds": ["IsPDS.isSDS_minusZero", "IsPDS.hasSDS"],
    # sections 3 and 4
    "thm:parity": ["IsSDS.exists_zeros_of_parity"],
    "rem:parity": ["IsSDS.odd_card_zeros_pairs", "IsSDS.existsUnique_zeros_of_planar", "IsSDS.zeros_autocorr"],  # Corollary (the equality case)
    "thm:complement": ["General.complement_bounds", "IsSDS.compBounds"],
    "thm:pdsconverse": ["FullWeight.e_neg", "FullWeight.e_add_N"],
    "cor:fullweight": ["not_hasSDS_of_d2"],
    "thm:slice": ["General.slice_lemma", "General.slice_lemma_twist", "Slice.slice_congr", "Ramified.slice_congr_twist"],
    "cor:ruleW": ["General.slice_weights", "General.slice_weight_class", "SliceW.okK_marked"],
    "thm:ruleR": ["General.ruleR_multiplier", "General.ruleR_slices_fixed", "Ramified.exists_multiplier_ram",
                  "Ramified.exists_translate_slices_fixed"],
    "thm:sylow": ["General.sylow_odd_quot", "General.exists_sq_of_two_quot", "General.sylow_two_dvd_quot",
                  "General.sylow_two_not_dvd_quot"],
    "thm:cube": ["General.cube_rule"],
    "thm:inertia": ["General.no_autocorr_inertia", "General.IsSDS.no_contraction_inertia", "InertiaDescent.false_of_inertia"],
    "thm:confinement": ["General.mul_le_of_confined", "Confinement.mul_le_of_confined"],
    "thm:rigid": ["Rigid.eq_rigid", "FibreBlock.IsSDS.rigid_fibres"],
    "thm:halving": ["hasSDS_half_of_parity", "halves_of_isSDS", "IsSDS.exists_halving_params", "exists_halves_params"],
    "prop:divided": ["General.ma_exists_divided", "General.ma_exists_divided2", "General.ma_dvd_contract_quot_sub",
                     "IsSDS.exists_divided", "IsSDS.exists_divided2", "Ma.dvd_contract_quot_sub", "IsSDS.prod_dvd_divided_sub"],
    "cor:mod8": ["General.ma_mod8"],  # C26's HalfCert.not_hasSDS is thm:halving's
    "thm:block": ["General.block", "FibreBlock.IsSDS.block_cls", "FibreBlock.block"],
    "rem:defect": ["FibreBlock.sum_prim_sq"],  # Lemma (variation along P)
    "thm:epattern": ["General.ma_exists_epattern", "IsSDS.exists_epattern_root", "IsSDS.exists_epattern"],  # C113, normal form along P
    "lem:pointmass": ["General.pointmass", "General.exists_multiplier_of_dvd_W"],
    "thm:defectmult": ["General.exists_fixed_of_defect", "IsSDS.exists_fixed_of_defect"],
    "thm:ramified": ["General.exists_fixed_of_ramified_one", "RM.pow_dvd_cross_ram", "General.pointmass"],
    "rem:ramified": ["General.pow_mul_pow_dvd_cross_ram", "General.exists_fixed_of_ramified"],
    "prop:ruleq": ["RuleQ.mul_le_unforced"],
    # section 6, new in step C5
    "ex:fmt": ["SetRows.N31752.isSDS", "Multipliers.N31752.not_isMultiplier_two", "Multipliers.N31752.not_exists_neg_two", "Multipliers.CW91.isSDS",
               "Multipliers.CW91.not_isMultiplier_two", "Multipliers.CW91.not_exists_neg_two",
               "Multipliers.CW91.not_isMultiplier_three", "Multipliers.CW91.not_exists_neg_three"],
    "ex:smt": ["SetRows.N21455.isSDS", "Multipliers.N21455.not_isMultiplier_seven", "Multipliers.N21455.not_exists_neg_seven"],
    "ex:multconj": ["Answer.N11602.isSDS", "Multipliers.N11602.not_isMultiplier_two", "Multipliers.N11602.not_exists_neg_two",
                    "Multipliers.N11602.isMultiplier_five", "Multipliers.N21455.not_isMultiplier_two",
                    "Multipliers.N21455.not_exists_neg_two"],
    "ex:johnsen": ["Multipliers.Johnsen.N170.counterexample", "Multipliers.Johnsen.N170.hypotheses",
                   "Multipliers.Johnsen.N672.counterexample", "Multipliers.Johnsen.N672.hypotheses"],
    "prop:johnsensigned": ["IsSDS.dvd_card_mul_sub_sum", "IsSDS.dvd_card_and_dvd_sum"],
    "prop:forced": ["IndexQ.two_mul_le_forced", "IndexQ.two_mul_le_forced_minus"],
    "prop:splitsearch": ["IndexQSplit.autocorr_split", "IndexQSplit.abs_shiftDiff_le", "IndexQSplit.shiftDiff_nsmul",
                         "IndexQSplit.false_of_splitCheck"],
    "thm:ils": ["TomographyFlat.sum_contract_flat", "Tomography.sum_contract_lines"],
    "thm:tan": ["IsSDS.exists_channel_twist", "IsSDS.exists_channel_shift"],
    "thm:signedam": ["General.exists_x0", "ArasuMa.exists_x0_of_a1Base", "ArasuMa.two_mul_sub_le"],
    "thm:dichotomy": ["General.dichotomy", "CentreDichotomy.dichotomy", "CentreDichotomy.sq_dvd_of_const_mod"],
    # the technical appendix
    "prop:exp27": ["not_hasSDS_of_d3"],
    "thm:edge": ["General.IsSDS.two_dvd_sub_of_edge", "IsSDS.two_dvd_sub_of_edge", "hasSDS_half_of_parity",
                 "HasSDS.add_le_sq"],
    "cor:edgeblocks": ["General.IsSDS.le_of_edgeBlocks", "EdgeBlocks.not_hasSDS_of_blocks"],
    "thm:rulee": ["RuleE.even_contract"],
    "prop:blockB": ["General.card_le_of_blocking", "false_of_blocking"],
    "prop:blockM": ["General.le_of_mass", "false_of_mass"],
    "prop:blockZ": ["false_of_count3"],
    "prop:levels": ["General.exists_level", "General.mul_le_of_levels", "Confinement.exists_level", "Confinement.uniform"],
    "thm:intchannel": ["General.exists_level_sign", "General.le_of_channel", "IntegerChannel.exists_level_sign",
                       "IntegerChannel.fixed_of_rel", "IntegerChannel.mul_le_of_fixed"],
    "thm:lineblocks": ["General.IsSDS.k_eq_of_lineBlocks", "General.LineBlocks.IsSDS.fibreTypes", "LineBlocks.IsSDS.fibreTypes",
                       "FibreBlock.IsSDS.rigid_fibres"],
    "prop:join4": ["not_hasSDS_of_kleinJoinRow"],
    "prop:join8": ["not_hasSDS_of_klein3Row", "not_hasSDS_of_z4z2Row"],
    "prop:oddfibre": ["not_hasSDS_of_liftJoinRow", "not_hasSDS_of_noTwistRow"],
    "prop:fibreres": ["FibreResidue.false_of_resSearch_fixed", "FibreResidue.false_of_varCheck"],
    "prop:orbitfibres": ["OrbitFibres.not_hasSDS_of_row", "OrbitImage.not_hasSDS_of_f2Row"],
    "prop:ruleD": ["General.RuleD.not_hasSDS", "General.RuleD.not_hasSDS_joint", "General.RuleD.not_hasSDS_vec",
                   "RuleD.not_hasSDS", "RuleD.not_hasSDS_joint", "RuleD.not_hasSDS_vec"],
    "prop:ruleT": ["General.RuleT.not_hasSDS_sc", "General.RuleTQuot.not_hasSDS_quot_sc",
                   "General.KroneckerExempt.not_hasSDS_sc_exempt"],  # then the names of C79, C83, C86
    "prop:ownership": ["General.CosetOwnership.not_hasSDS_pigeon", "General.CosetOwnership.not_hasSDS_of_not_dvd"],
    "prop:halvedjoin": ["General.HalvedJoin.exists_halfPair", "HalvedJoin.exists_halfPair"],
    "prop:twoadic": ["TwoAdicJoin.exists_normal"],
    "prop:spike": ["General.SpikeRule.even_of_spike", "SpikeRule.even_of_spike"],
    # section 9
    "res:onezero": ["General.IsSDS.dvd_of_oneZero", "General.IsSDS.skew_of_oneZero", "IsSDS.sum_eq_zero_or"],
    # constructions
    "ex:doubling": ["Doubling.N448.hasSDS"],
    "thm:rdsminus": ["IsRDS.isSDS_rMinusN_affine_sq"],
    # section 8, new in step C7 (statements without a claim: the Lean names are listed here)
    "thm:transfer": ["Transfer.card_sq_mul_sum", "Transfer.isSDS_comp_symm", "Transfer.hasSDS_of_quotientEquiv",
                     "Transfer.hasSDS_of_flat"],
    "cor:transferbound": ["Transfer.sub_le_card_sq"],
    "ex:twins": ["Answer.N14602.hasSDS", "Answer.N14600.hasSDS", "Answer.N14599.hasSDS", "Answer.N14598.hasSDS"],
    "thm:doubling": ["isSDS_double", "isSDS_double_quot", "isSDS_double_prod", "hasSDS_prod_iff"],
    "prop:skewpds": ["isSDS_skewMinus", "skewMinus_params", "hasSDS_skewMinus"],
    "ex:skewpds": ["Tests.SkewPdsO64.isSkewHadamard_q", "Tests.SkewPdsO64.isPDS_b", "Tests.SkewPdsO64.skewMinus_eq",
                   "Tests.SkewPdsO64.isSDS_sds", "Tests.SkewPdsO64.params"],
    "ex:n49": ["Answer.N49.isSDS", "Answer.N49.hasSDS"],
    # the examples of sections 3 to 7: the Lean theorem of the case (step C10)
    "ex:parity": ["ParityRows.parityRows_not_hasSDS"],
    "ex:complement": ["ComplementRows.N469.not_hasSDS", "ComplementRows.N470.not_hasSDS"],
    "ex:halving": ["HalfRows.n941_not_hasSDS"],
    "ex:sylow": ["sylowTwoRows1_not_hasSDS"],  # the case of the example, (112,84,20) in Z_2 x Z_56 (N2640)
    "ex:cube": ["CubeRuleRows.n14422_not_hasSDS", "TomographyFlatRows.N1227.not_hasSDS"],
    "ex:ruleP": ["G3Rows.n1110_not_hasSDS"],
    "ex:ruleR": ["G3RRows.n884_not_hasSDS"],
    "ex:inertia": ["InertiaRows.n473_not_hasSDS"],
    "ex:tomosq": ["TomographySquareRows.N5091.not_hasSDS"],
    # the technical appendix, new in step C10
    "prop:marked": ["not_hasSDS_of_marked", "not_hasSDS_of_counts"],
    # the audits of 2026-12-05 (R146 M9, R147 O1, R149 O3)
    "thm:defect": ["General.not_hasSDS_of_cosetWeights", "IsSDS.false_of_cosetWeights"],
    "thm:periodpair": ["General.not_hasSDS_periodPair"],  # then the names of C97
    "thm:z3z3": ["LineBudgets.not_hasSDS"],
    "prop:modqsplit": ["QuotSplit.no_vector_of_split"],
    "rem:matower": ["MaTowerCert.not_hasSDS"],
    "prop:sc2": ["TwoPowerSlices.level_of_ac", "TwoPowerRing.two_pow_dvd_of_negacyclic", "TwoPowerSlices.one_active"],
    "prop:klein": ["KleinTomography.klein_demands"],
    "lem:descentbound": ["FieldDescent.totient_mul_le_of_chi"],
    "ex:unram": ["unramifiedRows1_not_hasSDS"],
    "ex:forced": ["IndexQSignRows.n63314_not_hasSDS"],
}
# the first row: the count of settled cases in the Introduction's prose (no numbered statement since 2026-12-05)
CASES_ROW = (r"The settled and verified cases (Section~\ref{sec:intro})",
             r"one theorem for each case: the column \texttt{lean} of \texttt{papers/P2/data/cases.tsv}, and of "
             r"\texttt{instances.csv} for the cases settled here")
# label -> the text of a row that has no single Lean name
NOTE = {
    # a Result as published: formalized in the form of the Corollary after it (Section 11.1)
    "res:turyn": r"in the form of Corollary~\ref{thm:turyn}",
    "res:selfconjvalue": r"in the form of Corollary~\ref{thm:selfconjvalue}",
    "res:descent": r"in the form of Corollary~\ref{thm:descent}",
    "res:ma": r"in the form of Corollary~\ref{thm:ma}",
    "res:modq": r"in the form of Corollary~\ref{thm:modq}",
    "res:fbound": r"not formalized as stated; Corollary~\ref{thm:fbound} is the descent with its chain as a hypothesis",
    "res:partial": r"in the form of Corollaries~\ref{thm:exempt} and~\ref{thm:partial}",
    "res:tan": r"in the form of Corollary~\ref{thm:tan}",
    # statements with a dagger: not formalized; what the library has of them
    "rem:c7c49": r"not formalized",
    "res:ajmp": r"not formalized",
    "rem:nl": r"not formalized; the sets for $m = 3$ and $m = 4$: \lean{Answer.N735.hasSDS}, \lean{Answer.N17201.hasSDS}",
    "prop:lehmer": r"not formalized; the sets at $p = 601$, $1289$ and $4201$: \lean{BeyondSets.O530.hasSDS}, "
                   r"\lean{BeyondSets.O531.hasSDS}, \lean{BeyondSets.O532.hasSDS}",
    "prop:amnoncyclic": r"not formalized; the cyclic forms are Theorems~\ref{thm:signedam}, \ref{thm:intchannel} "
                        r"and~\ref{thm:confinement}",
    "rem:leungschmidtAB": r"not formalized; the library has the cyclic cases with a finite check in place of the "
                          r"descent: Theorems~\ref{thm:confinement} and~\ref{thm:intchannel}, "
                          r"Proposition~\ref{prop:levels} and Theorem~\ref{thm:inertia}",
}
# label -> tests and certificates that apply the statement to cases (printed last, after a semicolon)
TESTS = {
    "cor:mod8": ["not_hasSDS_of_maDescent", "DescentCert.not_hasSDS"],
    "thm:epattern": ["EOnlyCert.not_hasSDS"],
    "prop:forced": ["IndexQ.not_hasSDS_of_forcedRow", "IndexQ.not_hasSDS_of_forcedSignRow"],
    "thm:edge": ["EdgeCert.not_hasSDS"],
    "cor:edgeblocks": ["BlockCert.not_hasSDS"],
    "prop:halvedjoin": ["HalfPairCert.not_hasSDS"],
    "prop:klein": ["not_hasSDS_of_kleinKills", "KleinCert.not_hasSDS"],
    "res:onezero": ["OneZero.not_hasSDS_of_oneZeroRow"],
    "thm:doubling": ["Doubling.N448.hasSDS"],
    "thm:johnsonA": ["JohnsonARows.n31416_not_hasSDS"],
}
# rows whose names are only the soundness of a finite check (R147 O1)
AS_TEST = {"rem:matower", "prop:blockquot", "prop:modqsplit", "prop:fibreres", "prop:crosslink", "prop:orbitfibres",
           "prop:ownership", "prop:ruleD", "prop:join2", "prop:join4", "prop:join8", "prop:oddfibre", "thm:z3z3"}
AS_TEST_TEXT = "as a test"
# label -> a remark in brackets after the row's names, with {0}, {1}, ... for Lean names (checked like the others)
CLAUSE = {
    "rem:pds": (r"a converse for $k = v-1$ and $n\equiv1\pmod 4$ is Theorem~\ref{thm:pdsconverse}", []),
    "prop:box": (r"the first with Result~\ref{lem:contraction}, for coset sums that are not all equal, as $n\neq0$ "
                 r"gives; the next two for a composite $q$", []),
    "thm:selfconjvalue": (r"in the equivalent form on the primitive part of the coset sums", []),
    "thm:modq": (r"in the form for every $\psi$ with $\psi(G) = 0$", []),
    "prop:divided": (r"in~(b) the sum relation is squared, which allows either sign of $s$", []),
    "prop:maedge": (r"the sentence after it: {0}", ["General.IsSDS.prime_dvd_lam_of_cyclic_sylow"]),
    "thm:planar": (r"with $\gcd(v,d-1) = 1$ as a hypothesis, which $d(d-1) = v-1$ gives", []),
    "thm:smallexp": (r"as tests, the contrapositive for both signs of $s$; that $n$ is a square: {0}",
                     ["General.exists_sq_of_two_quot"]),
    "ex:complement": (r"the two cases of the table; the bound holds in every group of order $54$", []),
    "ex:smt": (r"for a translate of the printed set", []),
    "ex:twins": (r"the four sets; the pieces and the transfer between them are not formalized", []),
    "ex:skewpds": (r"for the given $Q$ and $B$; that they are Paley's set and the set of Berlekamp, van Lint and Seidel "
                   r"is not formalized", []),
    "thm:pdsconverse": (r"in the form $E = E^{(-1)}$ and $4(N(g)+e(g)) = \beta$ for $g\neq0$", []),
    "prop:blockZ": (r"with $B = 27\,\delta_{x,0}$ and the fibre sizes as hypotheses, checked for each group", []),
    "prop:sc2": (r"the first states it, the other two are its steps", []),
    "prop:spike": (r"the spike test is the Boolean {0}", ["SpikeRule.spikeOK"]),
}
# the searches of Appendix C (paragraphs, not numbered statements): row heading, claim
EXTRA = [
    (r"Baumert's method (Appendix~\ref{app:searches})", "C52", ["CyclicSpectrum.prim_descent"]),
    (r"Contraction, then lift (Appendix~\ref{app:searches})", "C103", []),
    (r"Relative difference sets $(469,n,\allowbreak 208,\allowbreak 92/n)$ (Section~\ref{sec:beyond})", None,
     ["General.IsRDS.isSquare_card_of_cyclic", "General.not_isRDS_469"]),
]
REPLACED = {"ex:fmt", "ex:smt", "ex:multconj", "ex:johnsen", "prop:johnsensigned", "thm:pds", "thm:pdsconverse", "cor:fullweight", "prop:exp27", "thm:edge", "cor:edgeblocks", "thm:slice", "thm:block",
            "prop:blockB", "prop:blockM", "prop:blockZ", "prop:join4", "prop:join8", "cor:mod8"}


def lean_names() -> dict[str, list[str]]:
    names = {}
    for line in (PROBLEM / "claims" / "_claims.md").read_text(encoding="utf-8").splitlines():
        cells = [c.strip() for c in re.split(r"(?<!" + "\\\\" + r")\|", line)]
        m = re.match(r"\[(C\d+)\]", cells[1]) if len(cells) > 6 else None
        if m:
            c = m.group(1)
            ns = [n.strip().strip("`") for n in cells[5].split(",") if n.strip() and n.strip() != "—"]
            names[c] = [RENAME.get((c, n), n) for n in ns]
    return names


def root_files() -> list[Path]:
    """The git-tracked files of the modules that the library root imports, transitively (R147 W1): a name in a module
    outside the root's closure, or in a file that is not committed, does not count."""
    tracked = set(subprocess.run(["git", "ls-files", "--", "."], cwd=LEAN.parent, capture_output=True, text=True,
                                 check=True).stdout.splitlines())
    seen, stack, out = set(), [ROOT_MODULE], []
    while stack:
        mod = stack.pop()
        if mod in seen:
            continue
        seen.add(mod)
        rel = mod.replace(".", "/") + ".lean"
        if rel not in tracked:
            continue
        p = LEAN.parent / rel
        out.append(p)
        stack += [m for m in IMPORT.findall(p.read_text(encoding="utf-8", errors="replace")) if m.startswith(ROOT_MODULE)]
    assert len(out) > 1, "the root's import closure is empty"
    return out


FILES = root_files()


def declared(rows: bool) -> set[str]:
    """The last components of every declaration of the root's files (General/ included); the case files only if `rows`."""
    out = set()
    for p in FILES:
        if any("Rows" in d for d in p.relative_to(LEAN.parent).parts[1:-1]) != rows:
            continue
        out.update(n.split(".")[-1] for n in DECL.findall(p.read_text(encoding="utf-8", errors="replace")))
    return out


NAMESPACE = re.compile(r"^\s*namespace\s+(\S+)")
SECTION = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:public|private|noncomputable)\s+)*section\b")
END = re.compile(r"^\s*end\b")
DECL_LINE = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|nonrec|public)\s+)*"
                       r"(?:theorem|lemma|def|abbrev|structure|class|inductive)\s+([^\s(:{\[]+)")
LEAN_REF = re.compile(r"\\lean\{([^}]*)\}")


def qualified() -> set[str]:
    """The full names of the root's declarations, from the namespaces they are declared in (comments skipped)."""
    out = set()
    for p in FILES:
        text = re.sub(r"/-.*?-/", "", p.read_text(encoding="utf-8", errors="replace"), flags=re.S)
        stack: list[list[str]] = []  # one entry per open namespace or section
        for line in text.splitlines():
            line = line.split("--")[0]
            if m := NAMESPACE.match(line):
                stack.append(m.group(1).split("."))
            elif SECTION.match(line):
                stack.append([])
            elif END.match(line):
                if stack:
                    stack.pop()
            elif m := DECL_LINE.match(line):
                n = m.group(1)
                out.add(n.removeprefix("_root_.") if n.startswith("_root_.") else ".".join([c for s in stack for c in s] + [n]))
    return out


def statements() -> list[tuple[str, str, list[str]]]:
    out = []
    for sec in SECTIONS:
        lines = (HERE / "sections" / f"{sec}.tex").read_text(encoding="utf-8").splitlines()
        for i, line in enumerate(lines):
            if (s := SENTENCE_LABEL.search(line)) and not BEGIN.search(line):
                out.append((SENTENCE, s.group(1), re.findall(r"C\d+", s.group(2) or "")))
                continue
            m = BEGIN.search(line)
            if not m:
                continue
            env, label, comment = m.group(1), m.group(2), m.group(3) or ""
            if label is None:  # label on the next line
                nxt = re.search(r"\\label\{([^}]*)\}\s*(?:%\s*(.*))?", lines[i + 1] if i + 1 < len(lines) else "")
                if nxt:
                    label, comment = nxt.group(1), comment or (nxt.group(2) or "")
            claims = re.findall(r"C\d+", comment)
            if env == REMARK and label not in CLOSER:
                continue
            if label and (claims or label in CLOSER or label in NOTE):  # a statement without a claim has its names in CLOSER
                out.append((env, label, claims))
    return out


def tex_lean(names: list[str]) -> str:
    return ", ".join(r"\lean{" + n.replace("_", r"\_\allowbreak ").replace(".", r".\allowbreak ") + "}"
                     for n in names) or "---"  # breakable after dots and underscores


def main() -> None:
    names, known, full = lean_names(), declared(rows=False), qualified()
    rows, labels, missing, printed = [f"{{\\raggedright {CASES_ROW[0]}\\par}} & {CASES_ROW[1]}\\\\"], [], [], []

    def qualify(n: str) -> str:
        """The name as it resolves in the namespace SignedDifferenceSets: given, or the one declaration it ends."""
        if "SignedDifferenceSets." + n in full:
            return n
        hits = [f for f in full if f.endswith("." + n)]
        return hits[0].removeprefix("SignedDifferenceSets.") if len(hits) == 1 else n

    for env, label, claims in statements():
        head = (f"{{\\raggedright {SENTENCES[label]}\\par}}" if env == SENTENCE else
                {"theorem": "Thm.", "lemma": "Lemma", "proposition": "Prop.", "corollary": "Cor.", "example": "Ex.",
                 "result": "Result", REMARK: "Rem."}[env] + f"~\\ref{{{label}}}")
        if label in NOTE:
            printed += LEAN_REF.findall(NOTE[label])
            rows.append(f"{head} & {NOTE[label]}\\\\")
            labels.append(label)
            continue
        claims = list(dict.fromkeys(claims))
        groups = [[qualify(n) for n in CLOSER[label]]] if label in CLOSER else []
        tests = [qualify(n) for n in TESTS.get(label, [])]
        cited = {n for g in groups for n in g} | set(tests)
        if label not in REPLACED:
            for c in claims:  # a claim's names, without those CLOSER and TESTS already cite; an empty group is dropped
                rest = [q for n in names.get(c, []) if (q := qualify(n)) not in cited]
                if rest:
                    groups.append(rest)
        if tests:
            groups.append(tests)
        parts = ([(AS_TEST_TEXT, [])] if label in AS_TEST else []) + ([CLAUSE[label]] if label in CLAUSE else [])
        texts = []
        for text, own in parts:
            own = [qualify(n) for n in own]
            printed += own + LEAN_REF.findall(text)
            missing += [(label, n) for n in own if n.split(".")[-1] not in known]
            for i, n in enumerate(own):
                text = text.replace(f"{{{i}}}", tex_lean([n]))
            texts.append(text)
        clause = f" ({'; '.join(texts)})" if texts else ""
        missing += [(label, n) for g in groups for n in g if n.split(".")[-1] not in known]
        printed += [n for g in groups for n in g]
        rows.append(f"{head} & {'; '.join(tex_lean(g) for g in groups) or tex_lean([])}{clause}\\\\")
        labels.append(label)
    for heading, claim, own in EXTRA:
        group = [qualify(n) for n in own + [n for n in names.get(claim, []) if n not in own]]
        missing += [(heading, n) for n in group if n.split(".")[-1] not in known]
        printed += group
        rows.append(f"{{\\raggedright {heading}\\par}} & {tex_lean(group)}\\\\")
    if missing:  # a name of a single case lives in its case file
        in_rows = declared(rows=True)
        missing = [(label, n) for label, n in missing if n.split(".")[-1] not in in_rows]
    assert not missing, missing
    # every printed name must resolve in the namespace SignedDifferenceSets
    unresolved = sorted({n for n in printed if "SignedDifferenceSets." + n not in full})
    assert not unresolved, unresolved
    assert len(labels) == len(set(labels)), [l for l in labels if labels.count(l) > 1]
    keyed = set(CLOSER) | set(NOTE) | set(CLAUSE) | set(TESTS) | AS_TEST
    assert keyed <= set(labels) and REPLACED <= set(CLOSER), (keyed - set(labels), REPLACED - set(CLOSER))
    body = "\n".join(rows)
    (HERE / "sections" / "appendix.tex").write_text(r"""\section{Index of Lean names}\label{app:lean}

The table lists the Lean names of each numbered statement, in the namespace \lean{SignedDifferenceSets} of the library
at the tag \texttt{\baselineTag} (Section~\ref{sec:availability}): first the theorems that state it as printed, then,
after a semicolon, the tests and certificates that apply it to the cases. A row marked ``as a test'' is that of a criterion
formalized as the soundness of its finite check (Section~\ref{sec:conventions}); a remark in brackets names a hypothesis
that the theorems have beyond the printed ones, and how it is discharged. The row of a Result says in which form it is
formalized, and the row of a statement with a dagger what the library has of it. Names beginning with \lean{General.}
are the general forms of the main theorems, in the namespace \lean{General}. For an Example the table gives the theorem
of its case. A row headed by a section gives a known fact that the text of that section states in a sentence. The first
row covers the settled and verified cases of Section~\ref{sec:intro}, and the last rows are the two searches of
Appendix~\ref{app:searches} and the relative difference sets of Section~\ref{sec:beyond}; none of these is a numbered
statement.

\begingroup\small
\begin{longtable}{@{}p{0.16\textwidth}p{0.80\textwidth}@{}}
\toprule
Statement & Lean\\
\midrule
\endhead
""" + body + r"""
\bottomrule
\end{longtable}
\endgroup
""", encoding="utf-8", newline="\n")
    print(len(rows), "statements;", sum(1 for l in labels if any(n.startswith(GENERAL) for n in CLOSER.get(l, []))), "cite General/")


if __name__ == "__main__":
    main()

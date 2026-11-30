"""Writes sections/appendix.tex: every numbered statement of the paper with its Lean names.

A statement's claims are read from the `% C<n>` comment on its \\begin line (or on its \\label line); each claim's Lean names come
from the Lean column of ../../claims/_claims.md, corrected by RENAME and preceded by the statement's own theorems in CLOSER (not
repeated; REPLACED: the claims' names are dropped, as they are not this statement's theorem). Every name is checked to be declared
in the Lean library. Run it after a change to the statements or the claims. How the cited Lean relates to each printed statement is
audited in data/scope.tsv (an internal file, not printed).
"""
import re
from pathlib import Path

HERE = Path(__file__).parent
PROBLEM = HERE.parents[1]
LEAN = PROBLEM / "lean" / "SignedDifferenceSets"
SECTIONS = ["preliminaries", "counting", "characters", "primeonce", "descent", "lines", "constructions", "moved-from-s2", "moved-to-appB", "technical", "census"]
ENVS = ("theorem", "lemma", "proposition", "corollary", "example", "result")
BEGIN = re.compile(r"\\begin\{(" + "|".join(ENVS) + r")\}(?:\[[^\n]*?\])?(?:\\label\{([^}]*)\})?\s*(?:%\s*(.*))?$")
GENERAL = "General."  # names of lean/SignedDifferenceSets/General/
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|nonrec)\s+)*(?:theorem|lemma|def|abbrev)\s+(\S+)", re.M)

# (claim, name in _claims.md) -> name in the namespace SignedDifferenceSets: ambiguous short names and a module used as namespace
RENAME = {
    ("C41", "TomographyQuot.not_hasSDS_grp"): "Tomography.not_hasSDS_grp",
    ("C44", "not_hasSDS_sq"): "Tomography.not_hasSDS_sq",
    ("C55", "not_hasSDS_of_quot"): "QuotSplit.not_hasSDS_of_quot",
    ("C61", "not_hasSDS_of_quot"): "FibreQuot.not_hasSDS_of_quot",
    ("C83", "not_hasSDS_quot"): "RuleTQuot.not_hasSDS_quot",
    ("C47", "not_hasSDS_of_modQ"): "ModQSplit.not_hasSDS_of_modQ",
    ("C62", "not_hasSDS_of_orbLat"): "OrbitLattice.not_hasSDS_of_orbLat",
    ("C101", "false_of_resSearch_fixed"): "FibreResidue.false_of_resSearch_fixed",
}
# label -> the library theorems that state the statement as printed, the general form first
CLOSER = {
    "lem:square": ["IsSDS.sum_sq"],
    "lem:translate": ["IsSDS.translate", "IsSDS.neg"],
    "lem:contraction": ["abs_contract_le", "card_fibre_eq", "sum_fibre", "IsSDS.contract_sq", "IsSDS.contract_autocorr",
                        "IsSDS.sum_abs_contract_le", "IsSDS.sum_abs_contract_parity"],
    "thm:turyn": ["IsSDS.contract_congr_pow"],
    "thm:ma": ["General.ma_dvd_contract_sub", "General.ma_le", "Ma.dvd_contract_sub", "maRule"],
    "prop:maedge": ["General.ma_dvd_lam_mul", "IsSDS.dvd_lam_mul_of_ma"],  # split off thm:ma (step C3)
    "ex:ma-noncyclic": ["Tests.sds981_isSDS", "Tests.MaNonCyclic.sds981_ma_noncyclic_fails",
                        "Tests.MaNonCyclic.sds981_not_modEq_on_coset", "Tests.MaNonCyclic.sds981_chi"],
    "thm:modq": ["IsSDS.charSum_mul_charSum_neg"],
    "thm:selfconjvalue": ["ImageSearch.exists_tv_eq"],
    "thm:descent": ["IsSDS.hasSDS_divided"],
    "thm:mcfarland": ["IsSDS.exists_translate_fixed'"],
    "thm:contracted": ["IsSDS.exists_translate_fixed_contract'"],  # numbered in step C5
    "thm:exempt": ["IsSDS.exists_translate_fixed_contract_selfConj"],
    "thm:partial": ["MF.exists_multiplier_of_partial"],
    "thm:fbound": ["IsSDS.totient_mul_le_of_chain"],
    "thm:kronecker": ["IsSDS.exists_translate_fixed_of_prime"],
    "thm:wilbrink": ["IsSDS.wilbrink_two"],
    "thm:pds": ["IsPDS.isSDS_minusZero", "IsPDS.hasSDS"],
    # sections 3 and 4
    "thm:parity": ["IsSDS.exists_zeros_of_parity"],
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
    "thm:confinement": ["Confinement.mul_le_of_confined"],
    "thm:rigid": ["Rigid.eq_rigid", "FibreBlock.IsSDS.rigid_fibres"],
    "thm:halving": ["hasSDS_half_of_parity", "halves_of_isSDS"],
    "prop:divided": ["General.ma_exists_divided", "General.ma_exists_divided2", "General.ma_dvd_contract_quot_sub",
                     "IsSDS.exists_divided", "IsSDS.exists_divided2", "Ma.dvd_contract_quot_sub", "IsSDS.prod_dvd_divided_sub"],
    "cor:mod8": ["not_hasSDS_of_maDescent", "DescentCert.not_hasSDS"],  # C26's HalfCert.not_hasSDS is thm:halving's
    "thm:block": ["FibreBlock.IsSDS.block_cls"],
    "lem:pointmass": ["General.pointmass", "General.exists_multiplier_of_dvd_W"],
    "thm:defectmult": ["IsSDS.exists_fixed_of_defect"],
    "thm:ramified": ["RM.pow_dvd_cross_ram", "General.pointmass", "General.pow_mul_pow_dvd_cross_ram",
                     "General.exists_fixed_of_ramified"],  # the last two: Remark ramified
    "prop:ruleq": ["RuleQ.mul_le_unforced"],
    # section 6, new in step C5
    "ex:fmt": ["Multipliers.N31752.not_isMultiplier_two", "Multipliers.N31752.not_exists_neg_two", "Multipliers.CW91.isSDS",
               "Multipliers.CW91.not_isMultiplier_two", "Multipliers.CW91.not_exists_neg_two",
               "Multipliers.CW91.not_isMultiplier_three", "Multipliers.CW91.not_exists_neg_three"],
    "ex:smt": ["Multipliers.N21455.not_isMultiplier_seven", "Multipliers.N21455.not_exists_neg_seven"],
    "ex:multconj": ["Multipliers.N11602.not_isMultiplier_two", "Multipliers.N11602.not_exists_neg_two",
                    "Multipliers.N11602.isMultiplier_five", "Multipliers.N21455.not_isMultiplier_two",
                    "Multipliers.N21455.not_exists_neg_two"],
    "ex:johnsen": ["Multipliers.Johnsen.N170.counterexample", "Multipliers.Johnsen.N170.hypotheses",
                   "Multipliers.Johnsen.N672.counterexample", "Multipliers.Johnsen.N672.hypotheses"],
    "prop:johnsensigned": ["IsSDS.dvd_card_mul_sub_sum", "IsSDS.dvd_card_and_dvd_sum"],
    "prop:forced": ["IndexQ.two_mul_le_forced", "IndexQ.two_mul_le_forced_minus", "IndexQ.not_hasSDS_of_forcedRow",
                    "IndexQ.not_hasSDS_of_forcedSignRow"],
    "prop:splitsearch": ["IndexQSplit.autocorr_split", "IndexQSplit.abs_shiftDiff_le", "IndexQSplit.shiftDiff_nsmul",
                         "IndexQSplit.false_of_splitCheck"],
    "thm:ils": ["TomographyFlat.sum_contract_flat", "Tomography.sum_contract_lines"],
    "thm:tan": ["IsSDS.exists_channel_twist", "IsSDS.exists_channel_shift"],
    "thm:signedam": ["ArasuMa.exists_x0_of_a1Base", "ArasuMa.two_mul_sub_le"],
    "thm:dichotomy": ["CentreDichotomy.dichotomy", "CentreDichotomy.sq_dvd_of_const_mod"],
    # the technical appendix
    "prop:exp27": ["not_hasSDS_of_d3"],
    "thm:edge": ["IsSDS.two_dvd_sub_of_edge", "hasSDS_half_of_parity", "HasSDS.add_le_sq", "EdgeCert.not_hasSDS"],
    "cor:edgeblocks": ["EdgeBlocks.not_hasSDS_of_blocks", "BlockCert.not_hasSDS"],
    "thm:rulee": ["RuleE.even_contract"],
    "prop:blockB": ["false_of_blocking"],
    "prop:blockM": ["false_of_mass"],
    "prop:blockZ": ["false_of_count3"],
    "prop:levels": ["Confinement.exists_level", "Confinement.uniform"],
    "thm:intchannel": ["IntegerChannel.exists_level_sign", "IntegerChannel.fixed_of_rel", "IntegerChannel.mul_le_of_fixed"],
    "thm:lineblocks": ["LineBlocks.IsSDS.fibreTypes", "FibreBlock.IsSDS.rigid_fibres"],
    "prop:join4": ["not_hasSDS_of_kleinJoinRow"],
    "prop:join8": ["not_hasSDS_of_klein3Row", "not_hasSDS_of_z4z2Row"],
    "prop:oddfibre": ["not_hasSDS_of_liftJoinRow", "not_hasSDS_of_noTwistRow"],
    "prop:fibreres": ["FibreResidue.false_of_resSearch_fixed", "FibreResidue.false_of_varCheck"],
    "prop:orbitfibres": ["OrbitFibres.not_hasSDS_of_row", "OrbitImage.not_hasSDS_of_f2Row"],
    "prop:ruleD": ["RuleD.not_hasSDS", "RuleD.not_hasSDS_joint", "RuleD.not_hasSDS_vec"],
    "prop:halvedjoin": ["HalvedJoin.exists_halfPair", "HalfPairCert.not_hasSDS"],
    "prop:twoadic": ["TwoAdicJoin.exists_normal"],
    "prop:spike": ["SpikeRule.even_of_spike"],
    # section 9
    "res:onezero": ["IsSDS.sum_eq_zero_or", "OneZero.not_hasSDS_of_oneZeroRow"],
    # constructions
    "ex:pds": ["IsPDS.isSDS_minusZero"],
    "thm:rdsminus": ["IsRDS.isSDS_rMinusN_affine_sq"],
    # section 8, new in step C7 (statements without a claim: the Lean names are listed here)
    "thm:transfer": ["Transfer.card_sq_mul_sum", "Transfer.isSDS_comp_symm", "Transfer.hasSDS_of_quotientEquiv",
                     "Transfer.hasSDS_of_flat"],
    "cor:transferbound": ["Transfer.sub_le_card_sq"],
    "ex:twins": ["Answer.N14602.hasSDS", "Answer.N14600.hasSDS", "Answer.N14599.hasSDS", "Answer.N14598.hasSDS"],
    "thm:doubling": ["isSDS_double", "isSDS_double_quot", "isSDS_double_prod", "hasSDS_prod_iff", "Doubling.N448.hasSDS"],
    "prop:skewpds": ["isSDS_skewMinus", "skewMinus_params", "hasSDS_skewMinus"],
    "ex:skewpds": ["Tests.SkewPdsO64.isSkewHadamard_q", "Tests.SkewPdsO64.isPDS_b", "Tests.SkewPdsO64.skewMinus_eq",
                   "Tests.SkewPdsO64.isSDS_sds", "Tests.SkewPdsO64.params"],
    "ex:n49": ["Answer.N49.isSDS", "Answer.N49.hasSDS"],
}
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


def declared(rows: bool) -> set[str]:
    """The last components of every declaration of the library's files (General/ included); the case files only if `rows`."""
    out = set()
    for p in LEAN.rglob("*.lean"):
        if any("Rows" in d for d in p.relative_to(LEAN).parts[:-1]) != rows:
            continue
        out.update(n.split(".")[-1] for n in DECL.findall(p.read_text(encoding="utf-8", errors="replace")))
    return out


def statements() -> list[tuple[str, str, list[str]]]:
    out = []
    for sec in SECTIONS:
        lines = (HERE / "sections" / f"{sec}.tex").read_text(encoding="utf-8").splitlines()
        for i, line in enumerate(lines):
            m = BEGIN.search(line)
            if not m:
                continue
            env, label, comment = m.group(1), m.group(2), m.group(3) or ""
            if label is None:  # label on the next line
                nxt = re.search(r"\\label\{([^}]*)\}\s*(?:%\s*(.*))?", lines[i + 1] if i + 1 < len(lines) else "")
                if nxt:
                    label, comment = nxt.group(1), comment or (nxt.group(2) or "")
            claims = re.findall(r"C\d+", comment)
            if label and (claims or label in CLOSER):  # a statement without a claim has its names in CLOSER
                out.append((env, label, claims))
    return out


def tex_lean(names: list[str]) -> str:
    return ", ".join(r"\lean{" + n.replace("_", r"\_") + "}" for n in names) or "---"


def main() -> None:
    names, known = lean_names(), declared(rows=False)
    rows, labels, missing = [], [], []
    for env, label, claims in statements():
        ref = {"theorem": "Thm.", "lemma": "Lemma", "proposition": "Prop.", "corollary": "Cor.", "example": "Ex.", "result": "Result"}[env]
        claims = list(dict.fromkeys(claims))
        groups = [CLOSER[label]] if label in CLOSER else []
        if label not in REPLACED:
            for c in claims:  # a claim's names, without those CLOSER already cites
                rest = [n for n in names.get(c, []) if n not in CLOSER.get(label, [])]
                if rest or not names.get(c):
                    groups.append(rest)
        missing += [(label, n) for g in groups for n in g if n.split(".")[-1] not in known]
        rows.append(f"{ref}~\\ref{{{label}}} & {'; '.join(tex_lean(g) for g in groups)}\\\\")
        labels.append(label)
    if missing:  # a name of a single case lives in its case file
        in_rows = declared(rows=True)
        missing = [(label, n) for label, n in missing if n.split(".")[-1] not in in_rows]
    assert not missing, missing
    assert len(labels) == len(set(labels)), [l for l in labels if labels.count(l) > 1]
    assert set(CLOSER) <= set(labels) and REPLACED <= set(CLOSER), (set(CLOSER) - set(labels), REPLACED - set(CLOSER))
    body = "\n".join(rows)
    (HERE / "sections" / "appendix.tex").write_text(r"""\section{Statements and their Lean names}\label{app:lean}

Every statement of this paper that a case or a set rests on is a theorem of the library in~\repo{} at the tag
\texttt{\baselineTag}, namespace \lean{SignedDifferenceSets}. The table lists the Lean names of each numbered
statement: first the theorems that state it as printed, then, after a semicolon, the tests and certificates that apply it to the
cases. For a statement headed \emph{proved on paper} only the tests are in Lean. Names beginning with \lean{General.} are the general
forms of the main theorems, in the library's folder \texttt{General}. Every settled case is a theorem \lean{¬ HasSDS G k λ} or
\lean{HasSDS G k λ} in a case file, listed with the case in the repository's table \texttt{instances.csv}; every set is in
\texttt{objects/}.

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

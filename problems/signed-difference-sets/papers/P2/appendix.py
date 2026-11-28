"""Writes sections/appendix.tex: every numbered statement of the paper with its claims, their Lean names and its scope.

A statement's claims are read from the `% C<n>` comment on its \\begin line (or on its \\label line); each claim's Lean names come
from the Lean column of ../../claims/_claims.md, corrected by RENAME and preceded by the statement's own lemmas in CLOSER (not repeated; REPLACED:
the claims' names are dropped, as they are not this statement's theorem). The scope (how the cited Lean relates to the statement as
printed) comes from data/scope.tsv. Run it after a change to the statements, the claims or the scope.
"""
import csv
import re
from pathlib import Path

HERE = Path(__file__).parent
PROBLEM = HERE.parents[1]
SECTIONS = ["preliminaries", "results", "constructions", "tables"]
ENVS = ("theorem", "lemma", "proposition", "corollary", "example")
BEGIN = re.compile(r"\\begin\{(" + "|".join(ENVS) + r")\}(?:\[[^\n]*?\])?(?:\\label\{([^}]*)\})?\s*(?:%\s*(.*))?$")
SCOPE = HERE / "data" / "scope.tsv"
VERDICTS = ("as stated", "special form", "checker")

# (claim, name in _claims.md) -> name in the namespace SignedDifferenceSets: ambiguous short names and a module used as namespace
RENAME = {
    ("C41", "TomographyQuot.not_hasSDS_grp"): "Tomography.not_hasSDS_grp",
    ("C44", "not_hasSDS_sq"): "Tomography.not_hasSDS_sq",
    ("C55", "not_hasSDS_of_quot"): "QuotSplit.not_hasSDS_of_quot",
    ("C61", "not_hasSDS_of_quot"): "FibreQuot.not_hasSDS_of_quot",
    ("C83", "not_hasSDS_quot"): "RuleTQuot.not_hasSDS_quot",
}
# label -> the library lemmas closest to the statement as printed (data/scope.tsv judges them)
CLOSER = {
    "lem:square": ["IsSDS.sum_sq"],
    "lem:translate": ["IsSDS.translate", "IsSDS.neg"],
    "lem:contraction": ["abs_contract_le", "card_fibre_eq", "sum_fibre", "IsSDS.contract_sq", "IsSDS.contract_autocorr",
                        "IsSDS.sum_abs_contract_le", "IsSDS.sum_abs_contract_parity"],
    "thm:turyn": ["IsSDS.contract_congr_pow"],
    "thm:ma": ["Ma.dvd_contract_sub", "maRule", "IsSDS.dvd_lam_mul_of_ma"],
    "thm:modq": ["IsSDS.charSum_mul_charSum_neg"],
    "thm:selfconjvalue": ["ImageSearch.exists_tv_eq"],
    "thm:descent": ["IsSDS.hasSDS_divided"],
    "thm:mcfarland": ["IsSDS.exists_translate_fixed'"],
    "thm:exempt": ["IsSDS.exists_translate_fixed_contract_selfConj"],
    "thm:partial": ["MF.exists_multiplier_of_partial"],
    "thm:fbound": ["IsSDS.totient_mul_le_of_chain"],
    "thm:kronecker": ["IsSDS.exists_translate_fixed_of_prime"],
    # General.* is not yet imported by the library root
    "thm:leungschmidt": ["General.no_autocorr_inertia", "InertiaDescent.false_of_inertia", "Confinement.mul_le_of_confined"],
    "thm:ils": ["TomographyFlat.sum_contract_flat", "Tomography.sum_contract_lines"],
    "thm:tan": ["IsSDS.exists_channel_twist", "IsSDS.exists_channel_shift"],
    "thm:arasuma": ["ArasuMa.exists_x0_of_a1Base"],
    "thm:wilbrink": ["IsSDS.wilbrink_two"],
    "thm:pds": ["IsPDS.isSDS_minusZero", "IsPDS.hasSDS"],
    "thm:parity": ["IsSDS.exists_zeros_of_parity"],
    "thm:complement": ["IsSDS.compBounds"],
    "thm:pdsconverse": ["FullWeight.e_neg", "FullWeight.e_add_N"],
    "cor:fullweight": ["not_hasSDS_of_d2", "not_hasSDS_of_d3"],
    "thm:rigid": ["Rigid.eq_rigid", "FibreBlock.IsSDS.rigid_fibres"],
    "thm:halving": ["halves_of_isSDS", "Halving.exists_halved", "hasSDS_half_of_parity"],
    "thm:edge": ["IsSDS.two_dvd_sub_of_edge", "hasSDS_half_of_parity", "HasSDS.add_le_sq", "EdgeCert.not_hasSDS"],
    "cor:edgeblocks": ["EdgeBlocks.not_hasSDS_of_blocks", "BlockCert.not_hasSDS"],
    "thm:rulee": ["RuleE.even_contract"],
    "thm:block": ["FibreBlock.IsSDS.block_cls"],
    "lem:pointmass": ["RM.exists_multiplier_of_dvd", "RM.pointMass_zero", "Defect.exists_translate_fixed_of_shift"],
    "thm:defectmult": ["IsSDS.exists_fixed_of_defect"],
    "thm:ramified": ["RM.pow_dvd_cross_ram", "RM.exists_multiplier_of_dvd"],
    "prop:ruleq": ["RuleQ.mul_le_unforced"],
    "thm:confinement": ["Confinement.exists_level", "Confinement.uniform", "Confinement.mul_le_of_confined"],
    "thm:intchannel": ["IntegerChannel.exists_level_sign", "IntegerChannel.fixed_of_rel", "IntegerChannel.mul_le_of_fixed"],
    "thm:inertia": ["InertiaDescent.false_of_inertia"],
    "thm:lineblocks": ["LineBlocks.IsSDS.fibreTypes", "FibreBlock.IsSDS.rigid_fibres"],
    "thm:signedam": ["ArasuMa.exists_x0_of_a1Base", "ArasuMa.two_mul_sub_le"],
    "thm:dichotomy": ["CentreDichotomy.dichotomy", "CentreDichotomy.sq_dvd_of_const_mod"],
    "prop:twoadic": ["TwoAdicJoin.exists_normal"],
    "prop:spike": ["SpikeRule.even_of_spike"],
    "thm:slice": ["Slice.slice_congr", "Ramified.slice_congr_twist"],
    "cor:ruleW": ["SliceW.okK_marked"],
    "thm:ruleR": ["Ramified.exists_multiplier_ram", "Ramified.exists_translate_slices_fixed"],
    "ex:pds": ["IsPDS.isSDS_minusZero"],
    "thm:rdsminus": ["IsRDS.isSDS_rMinusN_affine_sq"],
}
REPLACED = {"thm:pds", "thm:pdsconverse", "cor:fullweight", "thm:edge", "cor:edgeblocks", "thm:slice"}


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


def scope() -> dict[str, str]:
    with SCOPE.open(encoding="utf-8", newline="") as f:
        out = {r["label"]: r["verdict"] for r in csv.DictReader(f, delimiter="\t")}
    assert set(out.values()) <= set(VERDICTS), set(out.values()) - set(VERDICTS)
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
            if label and claims:
                out.append((env, label, claims))
    return out


def tex_lean(names: list[str]) -> str:
    return ", ".join(r"\lean{" + n.replace("_", r"\_") + "}" for n in names) or "---"


def main() -> None:
    names, verdicts = lean_names(), scope()
    rows, labels = [], []
    for env, label, claims in statements():
        ref = {"theorem": "Thm.", "lemma": "Lemma", "proposition": "Prop.", "corollary": "Cor.", "example": "Ex."}[env]
        claims = list(dict.fromkeys(claims))
        groups = [CLOSER[label]] if label in CLOSER else []
        if label not in REPLACED:
            for c in claims:  # a claim's names, without those CLOSER already cites
                rest = [n for n in names.get(c, []) if n not in CLOSER.get(label, [])]
                if rest or not names.get(c):
                    groups.append(rest)
        lean = "; ".join(tex_lean(g) for g in groups)
        rows.append(f"{ref}~\\ref{{{label}}} & {', '.join(claims)} & {lean} & {verdicts[label]}\\\\")
        labels.append(label)
    assert set(labels) == set(verdicts) and len(labels) == len(set(labels)), set(labels) ^ set(verdicts)
    assert set(CLOSER) <= set(labels) and REPLACED <= set(CLOSER)
    body = "\n".join(rows)
    (HERE / "sections" / "appendix.tex").write_text(r"""\section{Statements and their Lean names}\label{app:lean}

Every statement of this paper that a case or a set rests on is a theorem of the library in~\repo{} at the tag
\texttt{signed-difference-sets/p2-baseline}, namespace \lean{SignedDifferenceSets}. The table lists, for each numbered statement, the
repository's claims behind it and their main Lean names, the lemmas closest to the statement first; the claim files give every auxiliary
lemma, the tests and the case files. Its last column says how the cited Lean relates to the statement as printed: \emph{as stated} (up to
harmless extra hypotheses such as $n>0$), \emph{special form} (a narrower or weaker statement, or one with a certificate or a
per-case fact as hypothesis), or \emph{checker} (only the soundness of a check on a row's data); the repository's
\texttt{papers/P2/data/scope.tsv} states each difference. Every settled case is a theorem \lean{¬ HasSDS G k λ} or \lean{HasSDS G k λ}
in a case file, listed with the case in the repository's table \texttt{instances.csv}, which also records its Solution; every set is in
\texttt{objects/}.

\begingroup\small
\begin{longtable}{@{}p{0.14\textwidth}p{0.11\textwidth}p{0.55\textwidth}p{0.10\textwidth}@{}}
\toprule
Statement & Claims & Lean & Scope\\
\midrule
\endhead
""" + body + r"""
\bottomrule
\end{longtable}
\endgroup
""", encoding="utf-8", newline="\n")
    counts = ", ".join(f"{v}: {sum(1 for l in labels if verdicts[l] == v)}" for v in VERDICTS)
    print(len(rows), "statements;", counts)


if __name__ == "__main__":
    main()

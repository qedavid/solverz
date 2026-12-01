"""Curate (run from anywhere) the complete reach scans into papers/P2/data/reach.tsv: statement label, criterion name, settled, reach, note,
own, unique (the `none` cases this criterion kills and no other curated criterion does)."""
import csv
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent / "reach-scan"))
import analyze  # noqa: E402


SRC = Path(__file__).parent / "reach-scan" / "reach.tsv"
DST = Path(__file__).parent / "reach.tsv"

LABEL = {  # criterion name in reach.tsv -> (paper label, paper name, settled override or None)
    "Support parity": ("thm:parity", "Support parity", None),
    "Complement positivity": ("thm:complement", "Complement positivity", None),
    "H2 on 2-rank >= 4": ("thm:twotorsion", "The $(256,246,182)$ case", None),
    "Planar zeros": ("thm:planar", "Planar zero sets", None),
    "C5 or C13 (their shared module)": ("thm:turyn", "Turyn's congruence; moments", None),
    "Box bound": ("prop:box", "Box bound", None),
    "Several self-conjugate primes (CRT)": ("thm:turyn", "Several self-conjugate primes", None),
    "Marked counts, LP form": ("prop:marked", "Marked counts per coset", None),
    "Real characters on C2^r": ("thm:smallexp", "Characters of exponent $2$", None),
    "Gaussian characters": ("thm:smallexp", "Characters of exponent $4$", None),
    "Eisenstein characters": ("thm:smallexp", "Characters of exponent $3$", None),
    "Sylow divisibility (odd p; p = 2)": ("thm:sylow", "Sylow divisibility", None),
    "Ma's lemma": ("thm:ma", "Ma's lemma", None),
    "Ma with extra self-conjugate modulus": ("cor:macomb", "Ma's lemma with a second modulus", None),
    "Ma at its edge": ("thm:ma", "Ma's lemma at its edge", None),
    "Halving at Ma's edge, descent form": ("cor:mod8", "Halving, parity form", None),
    "C26 via the halved row (halved row by C21/C26/C7)": ("thm:halving", "Halving, the halved row", None),
    "Value counts of the divided vector": ("prop:divided", "Divided contraction, value counts", None),
    "Coset-type counts on a Ma quotient": ("thm:defect", "Coset types on a Ma quotient", None),
    "Rule E": ("thm:rulee", "Rule E", None),
    "Field descent without ramification": ("thm:unram", "Unramified field descent", None),
    "Schmidt field descent, one step": ("thm:fbound", "Schmidt's bound, one step", None),
    "Schmidt field descent, chains": ("thm:fbound", "Schmidt's bound, chains", None),
    "Inertia rule": ("thm:inertia", "Inertia rule", None),
    "Confinement (incl. p = 2 form)": ("thm:confinement", "Confinement", None),
    "Integer channels": ("thm:intchannel", "Integer channels", None),
    "Tomography at n = p^2": ("thm:tomosq", "Tomography at $n = p^2$", None),
    "Line blocks S8": ("thm:lineblocks", "Line blocks", None),
    "Z3 x Z3 coset counts S8'": ("thm:z3z3", "$\\mathbb{Z}_3^2$ coset counts", None),
    "Rule Q, plain bound L0": ("prop:ruleq", "Rule Q, the bound", None),
    "Wilbrink at 2": ("thm:wilbrink", "Wilbrink at $2$", None),
    "Slice lemma, rule P": ("cor:ruleP", "Rule P", None),
    "Cube rule": ("thm:cube", "Cube rule", None),
    "SC2 (2-groups, n = 4^e)": ("prop:sc2", "Slice profiles at $n = 4^e$", None),
}
rows = list(csv.DictReader(SRC.open(encoding="utf-8"), delimiter="\t"))
# kills per curated criterion: the union of its rule files' KILL rows on `none` cases (as analyze.py); only complete scans count
RULES = {name: rfiles for name, _, _, rfiles, _, _ in analyze.CRITERIA}
kills = {}
for crit in LABEL:
    data = [analyze.load(f) for f in RULES[crit]]
    assert all(d is not None and d["done"] for d in data), crit
    kills[crit] = set().union(*[d["kills"] for d in data])
out = ["label\tname\tsettled\treach\tnote\town\tunique"]
for r in rows:
    if r["criterion"] not in LABEL:
        continue
    label, name, settled = LABEL[r["criterion"]]
    reach = r["reach_none"].split()[0]
    note = "timeouts" if "timeout" in r["reach_none"] else ""
    assert reach.isdigit() and int(reach) == len(kills[r["criterion"]]), r
    others = set().union(*[k for c, k in kills.items() if c != r["criterion"]])
    unique = len(kills[r["criterion"]] - others)
    out.append(f"{label}\t{name}\t{settled if settled is not None else r['settled']}\t{reach}\t{note}\t{r['reproduces_own'].split()[0]}"
               f"\t{unique}")
missing = set(LABEL) - {r["criterion"] for r in rows}
assert not missing, missing
DST.parent.mkdir(exist_ok=True)
DST.write_text("\n".join(out) + "\n", encoding="utf-8", newline="\n")
print(len(out) - 1, "rows")

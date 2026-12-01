"""A9 deliverable 2: the searches on today's open rows and their kind (decision 5d). python searches.py -> searches.tsv/.md.

One record per (open row, search). KIND is decided per record from the record itself (engine arithmetic, a cut or cap in
its output, an exact independent re-run of that row, the review of its reduction), never from the row's other records:
  EXHAUSTIVE  "an exhaustive computer search finds none; not checked in Lean (certificate too large)"
              = complete enumeration, exact arithmetic (or a float run re-done exactly on this row by an independent
              engine), every reduction a Lean theorem, a published theorem or refuter-reviewed (SURVIVES).
  NO_PROOF    "our search found none, but we have no proof that none exists"
              = cut/capped, a construction or partial search, float-only, or a reduction no review covers.
Sources (all exploration, re-read on every run): the merge of 2026-11-18 (decided.tsv, single_engine.tsv,
still_open_after.tsv), the exact re-checks it folded in (parallel checks 3/4/5, O4, E10/E11), refuter round 2's row
lists (reviews R57-R71, main folder scratch/parallel/round2), round 4's kills-union.tsv (2026-11-23), and late.tsv
(the per-row results of the reviews R73-R91 and E24, 2026-11-21 to 2026-11-30, curated by hand from the review texts).
Audit 1a (2026-12-01): every exhaustive record is traced to its output by trace.py; a record that is not traced becomes
no-proof ("not traced: <reason>"). e-audit.tsv lists every case that had or has the label E, with the reason.
"""
import collections
import os
import re

import common as c
import search_trace as trace

MERGE = os.path.join(c.MAIN, "scratch", "ideator", "merge")
ROUND2 = os.path.join(c.MAIN, "scratch", "parallel", "round2")
ROUND4 = os.path.join(c.MAIN, "scratch", "parallel", "round4", "kills-union.tsv")
LATE = os.path.join(c.HERE, "late.tsv")
E_AUDIT = os.path.join(c.HERE, "e-audit.tsv")
LATE_SOURCE = "late review"
WHY_UNTRACED = "not traced: "

EXHAUSTIVE = "exhaustive"
NO_PROOF = "no-proof"
LABEL = {EXHAUSTIVE: "an exhaustive computer search finds none; not checked in Lean (certificate too large)",
         NO_PROOF: "our search found none, but we have no proof that none exists"}
# why a record is NO_PROOF
WHY_FLOAT = "float-only (no exact re-run of this row)"
WHY_CUT = "cut or time limit (no verdict)"
WHY_PARTIAL = "partial search for a set (constructions, capped orbit exhaust)"
WHY_UNREVIEWED = "reduction not reviewed and not in Lean"

# Exact independent re-runs that the merge folded into `checks` (each one complete and exact on that row).
EXACT_CHECKS = ("parallel 3-join", "parallel 4-ant", "parallel 5-search", "parallel 2-c47", "O4 refuter", "E10/E11 none")
# Refuter round 2 (reviews R57-R71): rows its exact engines did NOT redo, per item.
I25_FLOAT_ONLY = set("N3867 N41438 N44169 N8402 N5072 N20786 N20787 N65587 N2896 N4111 N12456 N12484 N12612 N14942 "
                     "N14945 N45812 N45813 N45814 N69204".split())  # R57 (H89) check 4
O3_UNCONFIRMED = set("N1038 N1228 N1255 N2397 N2415 N22058".split())  # R61 (H90): one exact engine, unconfirmed
F3_FLOAT_ONLY = {"N8810", "N8814"}  # R62 (H95): MILP only
MF_END_TO_END = set("N3079 N3475 N11613 N11930 N16719 N16735 N21482 N21489 N33423 N33424 N39823 N39838 N45481 N51500 "
                    "N55116 N55154 N57852 N59261 N59393 N11627".split())  # R59 (H91)
STRUCT_INDEP_MAX_U = 16  # R58 (H88): S1/S2 rows with |U| <= 16 recomputed by own code; S3 and larger U not

# Source prefix of the merge -> (engine, exact arithmetic?, reduction and its standing)
SOURCE = {
    "join": ("join.py: Tan 2018 Thm 3.4 channel lists + C10, joined", True, "Tan Thm 3.4 (published), C10 (Lean); R53 SURVIVES"),
    "ant": ("ant engine: character-value lists by float LLL (A1-A4)", False, "spectral decision; R54 SURVIVES"),
    "search": ("lattice closing of the mod-q branch tree (oslat, float Gram-Schmidt)", False, "C9/C10/C24 (Lean)"),
    "search-final": ("lattice closing (oslat6) / ant A1", False, "C9/C10/C24 (Lean)"),
    "structure": ("piece/sieve join S1-S3 (pj.py) on the float ANT lists", False, "Tan Thm 3.4, C10; R58 SURVIVES"),
    "F2": ("MF (C50) then lattice closing (oslat9, float)", False, "C50, C9/C10/C24 (Lean); R59 SURVIVES"),
    "F4": ("ant A3 on gcd 1 (float LLL lists)", False, "spectral decision; engine reviewed on gcd > 1 only"),
    "I25": ("I25 mod-q split on quotients (lattice/box)", False, "C55 (Lean); R57 SURVIVES"),
    "O3": ("O3 tower: quotient image or complete DFS (Rust, integer)", True, "R61 SURVIVES"),
    "O2": ("rigidity lemma + lift (RL/RL2)", True, "C54 (Lean); R60 SURVIVES"),
    "transfer-b": ("complement packing / M2 on C9 orbits (packsearch, integer)", True, "C9 (Lean), M2; R55 SURVIVES"),
    "transfer-a": ("T-A7q box / T-A5 / T-A7b (exact re-done by H100, H101, O4)", True, "R68, R71, R55 SURVIVE"),
    "I24": ("I24 Ma tower / counts (x_ma_tower, integer)", True, "C63 (Lean); R63 SURVIVES"),
    "O4": ("one zero + AJMP / trace argument, finite check", True, "R69 SURVIVES"),
    "F1": ("Theorem G + inertia descent, hand proofs and orbit scripts", True, "R65 SURVIVES"),
    "F3": ("F3 block MILP (HiGHS) / fibre rules", False, "C57 (Lean rules); R64, R62 SURVIVE"),
}
O1_WAYS = re.compile(r" \(tried \d+ ways, no set\)")
F4_EXACT = ("index-2 reduction", "index-5")  # wstage.py, integer (R67 SURVIVES)
F3_EXACT = ("rule B", "rule M1", "rule Z2")


def struct_u():
    """H88's rowtable: id -> (S-type, |U|)."""
    out = {}
    p = os.path.join(ROUND2, "H88", "rowtable.txt")
    for line in open(p, encoding="utf-8", errors="replace"):
        m = re.match(r"(N\d+) \S+ (S\d) (\d+) ", line)
        if m:
            out[m[1]] = (m[2], int(m[3]))
    return out


# Independent exact re-runs the merge folded into `checks`: prefix -> (engine, merge sources whose float run it redoes)
CHECK = {
    "parallel 3-join": ("independent exact Rust join (R53)", ()),
    "parallel 4-ant": ("exact character-value lists (R54)", ("ant",)),
    "parallel 5-search": ("Lat5: exact LDL^T lattice closing, integer enumeration", ("search", "search-final", "F2")),
    "parallel 2-c47": ("independent orbit exhaust (C47 check)", ()),
    "O4 refuter": ("O4's second engines (R55)", ()),
    "E10/E11 none": ("E10/E11 orbit exhaust on C9 orbits (Rust)", ()),
}


def merge_records(rid, row, su):
    """Records of one decided-`none` row of the merge: its deciding sources, then its exact independent checks."""
    checks = [x for x in row["checks"].split("; ") if x]
    redone = {s for x in checks for p, (_, srcs) in CHECK.items() if x.startswith(p) for s in srcs}
    recs = []
    for tok in row["sources"].split("; "):
        src, _, how = tok.partition(": ")
        eng, exact, red = SOURCE.get(src, (src, False, "unknown"))
        why, confirmed = "", ""
        if src == "F4" and how.startswith(F4_EXACT) or src == "F3" and how.startswith(F3_EXACT):
            exact = True
        if src == "I25":
            exact = rid not in I25_FLOAT_ONLY  # R57: every other row redone exactly
        if src == "F3" and not exact:
            exact = rid not in F3_FLOAT_ONLY  # R62: 23 of 25 redone exactly on small quotients
        if src == "F2" and rid in MF_END_TO_END:
            exact, confirmed = True, "R59 end to end"
        if src == "structure" and rid in su and su[rid][0] in ("S1", "S2") and su[rid][1] <= STRUCT_INDEP_MAX_U:
            exact, confirmed = True, "R58 own code (|U| <= 16)"
        if not exact and src in redone:
            exact, confirmed = True, "same method redone exactly: " + ", ".join(
                x for x in checks if any(x.startswith(p) and src in CHECK[p][1] for p in CHECK))
        if src == "F4" and not exact:
            why = WHY_FLOAT + "; " + WHY_UNREVIEWED + " (A3 reviewed on gcd > 1 only)"
        kind = EXHAUSTIVE if exact else NO_PROOF
        if kind == NO_PROOF and not why:
            why = WHY_FLOAT
        note = "single exact engine, not independently confirmed" if src == "O3" and rid in O3_UNCONFIRMED else ""
        recs.append(dict(search=f"{src}: {how}", engine=eng, reduction=red, output="none",
                         confirmed_by=confirmed, kind=kind, why=why, note=note))
    for x in checks:
        p = next((p for p in CHECK if x.startswith(p)), None)
        if p:
            recs.append(dict(search="check: " + x, engine=CHECK[p][0], reduction="as the source it checks",
                             output="none", confirmed_by="", kind=EXHAUSTIVE, why="", note="independent exact re-run"))
    return recs


def no_verdict_records(rid, tried):
    return [dict(search=t, engine=t.split(" ")[0], reduction="", output="no verdict", confirmed_by="", kind=NO_PROOF,
                 why=WHY_CUT if re.search(r"cut|time|undecided|CUT", t) else "not rechecked", note="second engine")
            for t in tried if t and t != "O4 not rechecked"]  # not rechecked = never run


def still_open_records(notes):
    out = []
    for t in notes.split("; "):
        if t == "E10/E11 cut":
            out.append(dict(search="E10/E11 orbit exhaust on C9 orbits (Rust)", engine="E10/E11", reduction="C9 (Lean)",
                            output="cut at cap, no set", confirmed_by="", kind=NO_PROOF, why=WHY_PARTIAL, note=""))
        elif t == "E10/E11 none":
            out.append(dict(search="E10/E11 orbit exhaust on C9 orbits (Rust)", engine="E10/E11", reduction="C9 (Lean)",
                            output="none (complete)", confirmed_by="", kind=EXHAUSTIVE, why="",
                            note="merge counted E10/E11 only as confirmation"))
        elif t.startswith("O1 tried"):
            out.append(dict(search="O1 constructions (" + t[3:] + ")", engine="O1", reduction="", output="no set",
                            confirmed_by="", kind=NO_PROOF, why=WHY_PARTIAL, note=""))
    return out


ROUND4_AGENT = {  # agent -> (search, standing of its rule today)
    "b-index-q": ("Rule Q / Q2 pair count + sign-aware DP", None, "C91 (Lean) if its mirror kills the row; Q2 and the narrow/relax variants unreviewed"),
    "a-gcd": ("RM ramified multiplier + orbit exhaust", True, "C92 (Lean); R89 SURVIVES"),
    "b-long-round": ("SC0/SC/SC2 slice masses, slice enumeration", False, "SC2 = C93 (Lean); SC0/SC unreviewed"),
    "a-field-descent": ("K1 confinement / K4 Galois-share count", False, "unreviewed"),
    "b-construct": ("exact column DP on 2-groups (coldp.py)", True, "two engines agree with SC2"),
}


def main():
    R = {r["id"]: c.params(r) for r in c.open_rows()}
    su = struct_u()
    dec = {r["id"]: r for r in c.read_tsv(os.path.join(MERGE, "decided.tsv")) if r["id"] in R}
    single = {r["id"]: r for r in c.read_tsv(os.path.join(MERGE, "single_engine.tsv")) if r["id"] in R}
    after = {r["id"]: r for r in c.read_tsv(os.path.join(MERGE, "still_open_after.tsv")) if r["id"] in R}
    r4 = [r for r in c.read_tsv(ROUND4) if r["id"] in R]
    c91 = collections.defaultdict(set)
    for rule in ("C91L0", "C91S"):
        p = os.path.join(c.HERE, "rules_open", rule + ".tsv")
        for line in open(p, encoding="utf-8") if os.path.exists(p) else []:
            f = line.split("	")
            if len(f) > 1 and f[1] == "KILL":
                c91[f[0]].add(rule)
    recs = []
    for rid, row in dec.items():
        if row["outcome"] == "none":
            recs += [dict(id=rid, source="merge", **x) for x in merge_records(rid, row, su)]
        if rid in single:
            recs += [dict(id=rid, source="merge", **x)
                     for x in no_verdict_records(rid, single[rid]["tried without a verdict"].split("; "))]
    for rid, row in after.items():
        recs += [dict(id=rid, source="merge (still open)", **x) for x in still_open_records(row["notes"])]
    for r in r4:
        for a in r["agents"].split(","):
            s, ok, red = ROUND4_AGENT.get(a, (a, False, "unknown"))
            if ok is None:  # Rule Q: exhaustive only where the verified C91 mirror reproduces the kill
                ok = bool(set(c91.get(r["id"], ())))
            recs.append(dict(id=r["id"], source="round 4", search=f"{a}: {s}", engine=a, reduction=red, output="none",
                             confirmed_by="", kind=EXHAUSTIVE if ok else NO_PROOF,
                             why="" if ok else WHY_UNREVIEWED, note="exploration rule; per-row finite check"))
    old_e = {x["id"] for x in recs if x["kind"] == EXHAUSTIVE}  # the labels before audit 1a
    tr = trace.Tracer()
    for x in recs:
        x["evidence"] = ""
        if x["kind"] == EXHAUSTIVE:
            ok, ev = tr.trace(x["id"], x["search"])
            x["evidence"] = ev
            if not ok:
                x["kind"], x["why"] = NO_PROOF, WHY_UNTRACED + ev
    recs += late_records(R)
    recs.sort(key=lambda x: (int(x["id"][1:]), x["source"], x["search"]))
    write_audit(R, recs, old_e)
    cols = ["id", "key", "source", "search", "engine", "reduction", "output", "confirmed_by", "kind", "why", "note",
            "evidence"]
    with open(os.path.join(c.HERE, "searches.tsv"), "w", encoding="utf-8") as f:
        f.write("\t".join(cols) + "\n")
        for x in recs:
            x["key"] = R[x["id"]]["key"]
            f.write("\t".join(str(x[k]) for k in cols) + "\n")
    write_md(R, recs)


def late_records(R):
    """late.tsv: one record per (open row, review). An exhaustive one must name the row in its review."""
    out = []
    for r in c.read_tsv(LATE):
        if r["id"] not in R:
            continue
        kind, why, ev = r["kind"], r["why"], r["evidence"]
        src = r["review"]
        path = os.path.join(trace.REVIEWS, src + ".md") if src.startswith("R") else \
            os.path.join(c.PROB, "experiments", src, "README.md")
        if kind == EXHAUSTIVE and not re.search(r"\b" + r["id"] + r"\b", open(path, encoding="utf-8").read()):
            kind, why = NO_PROOF, WHY_UNTRACED + f"{src} does not name the row"
        out.append(dict(id=r["id"], source=LATE_SOURCE, search=f"{src}: {r['search']}", engine=src,
                        reduction=f"reviewed ({src})" if src.startswith("R") else src, output=r["output"],
                        confirmed_by="", kind=kind, why=why, note="", evidence=ev))
    return out


def write_audit(R, recs, old_e):
    """e-audit.tsv: every case labelled E before or after audit 1a, its new label and the reason."""
    by_row = collections.defaultdict(list)
    for x in recs:
        by_row[x["id"]].append(x)
    rows = sorted(old_e | {i for i, xs in by_row.items() if any(x["kind"] == EXHAUSTIVE for x in xs)},
                  key=lambda i: int(i[1:]))
    with open(E_AUDIT, "w", encoding="utf-8", newline="\n") as f:
        f.write("id\tkey\told\tnew\twhy\n")
        for i in rows:
            xs = by_row[i]
            good = [x for x in xs if x["kind"] == EXHAUSTIVE]
            if good:
                why = "; ".join(f"{x['search'].split(' (')[0]}: {x['evidence']}" for x in good)
            else:
                why = "; ".join(sorted({f"{x['search'].split(' (')[0]}: {x['why'][len(WHY_UNTRACED):]}"
                                        for x in xs if x["why"].startswith(WHY_UNTRACED)}))
            f.write("\t".join([i, R[i]["key"], "E" if i in old_e else "-", "E" if good else "N", why]) + "\n")


def cost_bands(rows):
    cost = {r["id"]: r["est_hours"] for r in c.read_tsv(os.path.join(c.PROB, "scratch", "kernel-cost", "cost.tsv"))}
    bands = collections.Counter()
    for i in rows:
        h = cost.get(i, "")
        bands["not measured" if h == "" else "<= 1 h" if float(h) <= 1 else "1-60 h" if float(h) <= 60 else "> 60 h"] += 1
    return [[b, bands[b]] for b in ("<= 1 h", "1-60 h", "> 60 h", "not measured")]


def table(header, body):
    return "\n".join(["| " + " | ".join(header) + " |", "|" + "---|" * len(header)] +
                     ["| " + " | ".join(map(str, b)) + " |" for b in body])


def write_md(R, recs):
    by_row = collections.defaultdict(list)
    for x in recs:
        by_row[x["id"]].append(x)
    none_rows = {i for i, xs in by_row.items() if any(x["output"] == "none" for x in xs)}
    exh_rows = {i for i, xs in by_row.items() if any(x["kind"] == EXHAUSTIVE for x in xs)}
    nothing = {i for i, xs in by_row.items() if i not in none_rows}
    kinds = collections.Counter(x["kind"] for x in recs)
    whys = collections.Counter(x["why"] for x in recs if x["kind"] == NO_PROOF)
    src_kind = collections.Counter((x["source"], O1_WAYS.sub("", x["search"].split(":")[0]), x["kind"]) for x in recs)
    srcs = sorted({(s, e) for s, e, _ in src_kind})
    gcd1 = lambda S: sum(R[i]["g"] == 1 for i in S)  # noqa: E731
    md = ["# Searches on the open cases and their kind (A9, generated by `searches.py`; do not edit)", "",
          f"Open rows: {len(R)}. Rows with at least one search record: {len(by_row)}. Records: {len(recs)} "
          f"({kinds[EXHAUSTIVE]} {EXHAUSTIVE}, {kinds[NO_PROOF]} {NO_PROOF}). Per record: `searches.tsv`.", "",
          "Labels (decision 5d): **exhaustive** = " + LABEL[EXHAUSTIVE] + "; **no-proof** = " + LABEL[NO_PROOF] + ".",
          "A record is exhaustive only if that search on that row is complete, in exact arithmetic (or re-done exactly "
          "on that row by an independent engine), with every reduction in Lean, published, or reviewed (SURVIVES).", "",
          "## Rows", "",
          table(["rows", "count", "gcd(v,n) = 1"], [
              ["a search returns none (some record)", len(none_rows), gcd1(none_rows)],
              ["... with at least one exhaustive record (computer proof, not in Lean)", len(exh_rows), gcd1(exh_rows)],
              ["... only no-proof records (float-only, unreviewed)", len(none_rows - exh_rows), gcd1(none_rows - exh_rows)],
              ["searched, nothing found and nothing ruled out (cut, partial)", len(nothing), gcd1(nothing)],
              ["no search record at all", len(R) - len(by_row), sum(R[i]["g"] == 1 for i in R if i not in by_row)]]), "",
          "Kernel cost of the exhaustive rows (scratch/kernel-cost/cost.tsv, estimated hours for a Lean certificate; "
          "the label's \"certificate too large\" holds only for the large ones):", "",
          table(["exhaustive rows", "count"], cost_bands(exh_rows)), "",
          "## Records by kind", "",
          table(["kind", "records", "label"], [[k, kinds[k], LABEL[k]] for k in (EXHAUSTIVE, NO_PROOF)]), "",
          table(["no-proof because", "records"], whys.most_common()), "",
          "## Records by source and search", "",
          table(["source", "search", EXHAUSTIVE, NO_PROOF],
                [[s, e, src_kind[(s, e, EXHAUSTIVE)], src_kind[(s, e, NO_PROOF)]] for s, e in srcs]), "",
          "## Audit 1a (2026-12-01)", "",
          "Every exhaustive record is traced to its output (`search_trace.py`): a complete `none` for that row, exact or "
          "re-done exactly, by an engine with validation runs. Records that are not traced are no-proof with the reason "
          "\"not traced: ...\". `e-audit.tsv` lists every case labelled E before or after the audit. Searches of "
          "2026-11-21 to 2026-11-30 (the reviews R73-R91 and E24) come from `late.tsv`, curated by hand from the review "
          "texts; an exhaustive one there is a kill that its review recomputed with independent exact code. Not parsed: "
          "the w19 Lean lanes (their rows count as Lean rows, `typology.md`) and rule mirrors (`rules_open/`, rules, "
          "not searches). A per-node audit of each engine was not redone.", ""]
    open(os.path.join(c.HERE, "searches.md"), "w", encoding="utf-8").write("\n".join(md) + "\n")


if __name__ == "__main__":
    main()

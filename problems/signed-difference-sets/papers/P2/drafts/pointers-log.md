# Stale pointers in P2 (open-items "Open next" item 2), 2026-11-29

Not committed. Concurrent agents (tables, figures) edited P2 at the same time; every edit here was an exact replacement on a
line re-read just before, except data/scope.tsv (see below).

## Fixes (old → new)

- **Baseline tag.** No macro existed. `numbers.py` now writes `\baselineTag` from `BASELINE`
  (`signed-difference-sets/p2-baseline-3`).
  - `sections/method.tex` (Reproduction) and `appendix.py`'s template → `sections/appendix.tex` (intro):
    `\texttt{signed-difference-sets/p2-baseline}` → `\texttt{\baselineTag}`. `python appendix.py` rerun: 81 statements,
    11 cite General/, every cited name declared; its only change to appendix.tex is this line.
  - `drafts/method.tex` (not `\input`, to be merged): the same.
  - `main.tex` line 1 comment: "baseline tag signed-difference-sets/p2-baseline" → "baseline tag: numbers.py's BASELINE".
- **"root import pending"** (`sections/results.tex`): all nine `% Lean: … (General/, root import pending)` comments →
  `(General/)` (thm:complement, slice, ruleW, ruleR, sylow, cube, inertia, pointmass, ramified). General/ (10 modules) is
  imported by `lean/SignedDifferenceSets.lean`.
- **Old Ma condition (C).** `sections/results.tex` comment after thm:block: "takes the cyclotomic fact (C) for the pair (p, r)
  as a hypothesis" → "takes CycloFacts p r as a hypothesis, for any r > 0; for r a power of p it is
  General.cycloFacts_pow". No other "(C)" in `sections/*.tex`.
- **§2 intro** (`sections/preliminaries.tex`): "collects the known results we use." → "…we use; those that only one technique
  needs (the identity of Iiams, Liebler and Smith, Tan's channel theorem, the theorems of Leung and Schmidt and of Arasu and
  Ma) are quoted in Section~\ref{sec:results}, next to their use."
- **§1** (`sections/introduction.tex`), same stale claim: "We state these in Section prelim with their sources" → "We state
  these with their sources in Section prelim, tomography and Tan's channels next to their use in Section results".
- **tables.tex** (tab:settled, Statement column):
  - Marked counts: Thm turyn, §method → Prop. marked.
  - Slice profiles: §res-pgroup → Rem. sc2.
  - Ma's lemma; second modulus; edge: Thm ma → Thm ma, Cor. macomb.
  - Halving; even contraction: Thm halving, Ex. n464 → Thm halving, Cor. mod8, Prop. divided, Ex. n464.
  - Divided contraction: Thm ma, §method → Prop. divided.
  - Coset types; tower; blocks: + Props. blockB–blockquot.
  - Fixed subgroups, cross-link; orbit fibres: Prop. crosslink, §multipliers (§2's subsection) → Props. crosslink, orbitfibres.
  - Line blocks…rule D: + Prop. ruleD. Tan's channels; rule T…: + Prop. ruleT. Joins: eq:join → + Props. join2–oddfibre.
    Mod-q split: + Prop. modqsplit.
- **method.tex** (tab:tests, Statement column): + Prop. marked (self-conjugacy); + Prop. orbitfibres (multipliers);
  + Props. divided, blockB–blockquot (Ma); + Prop. modqsplit; field descent: Thms fbound–inertia (a range across §2 and §3)
  → Thms fbound, kronecker, inertia, intchannel, Prop. levels; + Props. ownership, ruleD (lines); + Thm signedam,
  Props. join2–oddfibre, twoadic (channels); + Rem. sc2 (p-groups). The lengthened cells (and three in tables.tex) are set
  `{\raggedright …\par}`, so the narrow column adds no underfull boxes.
- **data/reach.tsv**, its source `data/curate_reach.py` (LABEL) and the generated `sections/reach.tex` (`reach_table.py`,
  which got `"rem": "Rem."`): Marked counts thm:turyn → prop:marked; Ma with a second modulus thm:ma → cor:macomb; Divided
  contraction, value counts thm:ma → prop:divided; Halving, parity form (C26, mod 8) thm:halving → cor:mod8; Slice profiles
  sec:res-pgroup → rem:sc2. The tables agent meanwhile replaced `\input{sections/reach}` by Table tab:overview
  (`overview.py`, which reads these labels from the working reach.tsv; its REF has "rem").
- **data/scope.tsv.** Read by `drafts/numbers_method.py` (`scope_macros`: the `\scope*` counts of drafts/method.tex's
  "Criteria" paragraph); decision 31 keeps it as the internal audit file "cited Lean vs printed statement". So updated, not
  marked as a snapshot (a comment line would break its DictReader). Every row changed, so it was written anew from a script
  (guarded by the file's hash at reading), one row per numbered statement of the appendix table, in its order (81):
  thm:leungschmidt, thm:arasuma dropped; 19 new labels (cor:macomb, prop:divided, cor:mod8, prop:exp27, prop:marked,
  prop:blockB/M/Z, prop:blockquot, prop:orbitfibres, prop:levels, prop:ruleD, prop:ruleT, prop:join2/4/8, prop:halvedjoin,
  prop:oddfibre, prop:modqsplit). Differences from drafts/prelims-lean.md, results-lean.md, results-lean-d.md as fixed by
  batch 35, decisions 38 and 39 (batch35-log.md): prop:ownership is now the exact form of its two Lean theorems,
  prop:fibreres the residue search with Lean's r. Verdicts: 64 as stated, 0 special form, 17 checker (the numbered
  statement is a finite test; Lean proves the soundness of its check). `scope_macros()` runs: 81 / 64 / 0 / 17; §2's 15 all as
  stated.

## Checked, nothing to fix

- Every `\lean{…}` name in `sections/*.tex` (205 distinct) is declared in `lean/SignedDifferenceSets/` with a matching
  namespace (scratch script; appendix.py's own check also passes). Lean names in TeX comments (RuleT.not_hasSDS_sc,
  not_hasSDS_nsc, RuleTQuot.not_hasSDS_quot(_sc), IsSDS.false_of_planarZeros, DividedDemands, GaussKills, EisKills,
  not_hasSDS_of_realChars, General.cycloFacts_pow) exist.
- Paths: `instances.csv`, `objects/`, `lean/SignedDifferenceSets/General`, `papers/P2/data/reach-scan` exist (and are tracked).
- No draft is `\input` by the paper (drafts/open.tex and drafts/constructions.tex only input their own build files).

## Found, not fixed

- drafts/method.tex "Criteria" sentence assumes three nonzero scope counts; with the rewrite it reads "0 … in a special
  form". Its wording is for whoever merges the draft.
- `drafts/numbers_method.py` stops at `assert st["baseline"] == nb.BASELINE`: `data/method/stats.json` is from
  `p2-baseline`, numbers.py at `p2-baseline-3`. Rerunning stats.py at the tag is open-items' "fresh numbers" work.
- cor:mod8's appendix row cites `HalfCert.not_hasSDS` (halving) and not the general `not_hasSDS_of_maDescent`
  (results-lean.md; left out of decisions 35–39). Recorded in scope.tsv.
- open-items.md item 2 still lists this work as open; not edited (the researcher's list).

## Build

`latexmk -outdir=build/pointers` (clean; one earlier run was cut off mid-pass and left a truncated aux): OK, no undefined
references, no LaTeX warnings. Box messages against the build before the fix (`build/pointers-before`): method.tex 3 → 1
(the ragged-right cells also removed two old ones), tables.tex unchanged (its three reach-table lines are the old reach.tex
ones, moved there by the tables agent), appendix.tex 27 → 28 (an underfull \vbox at a page break, from other agents'
content).

# Notes on drafts/method.tex (2026-11-28)

Draft of P2's short Method section (decisions 11, 20, 24, 26 in `../revision.md`). Nothing existing was edited; no build, no commit.
Test-compiled alone (LuaLaTeX, scratch): 2 pages at the paper's layout, no missing glyphs.

## Files

- `method.tex`: the section (`\label{sec:method}` kept, as results.tex and constructions.tex point to it).
- `numbers_method.py`: patch for `numbers.py` (`out += method_macros()`); alone it writes `build/numbers_method.tex`.
- `../data/method/`: `stats.py` and `stats.json` copied from `scratch/p2-work/a10a/` (only change: `PROBLEM = HERE.parents[3]`);
  `build_times.py` -> `build_times.tsv` (newest lake job time per module from the git-ignored logs in `scratch/`, same rule as
  `stats.log_times`), so the build numbers read a committed file.

## Sources of the numbers

| Macros | Source |
|---|---|
| `scope*` | `data/scope.tsv` (the appendix's scope column) and the labels of `sections/preliminaries.tex` |
| `leanRoot*`, `leanRowModules`, `cert{Cases,MedianBytes,NinetyBytes,MaxKB,MaxCase}`, `build{TimedModules,Hours,MedianSeconds,Longest*}`, `searchMax{Nodes,Case}` | `data/method/stats.json` (a10a's run at the tag) |
| `searchMaxMinutes`, `certExSeconds` | `data/method/build_times.tsv` |
| `leanCaseTheorems` | `instances.csv` at the tag: distinct Lean names of `ourRows` |
| `certExRows`, `certExBytes` | `lean/.../BoxRows/Part01.lean` at the tag |
| `reachCriteria` | `data/reach.tsv`; the script also asserts that no `matrix/` file holds an `exists` case |
| `leanVersion`, `mathlibRev`, `baselineCommit`, `dbCommit` | root `lean-toolchain`, `lakefile.toml`, the tag, `instances.csv`'s source column |

The worked example's arithmetic (45, 37, 21, n = 16, s = 31, N = 9, c = 5, q = 4, 121, the eight pairs, six failing the
congruence, the S1, S2, l, u, bound values) stays literal in the text, as a computation the reader repeats by hand;
`numbers_method.py` re-evaluates `ScCert.BoxKills` (MomentsOk, BoxOk as in Moments.lean, Box.lean) on the entry read from the
tag and asserts every printed value. a10a's hand evaluation is confirmed.

## Open points

1. **Scope counts.** The draft reads `data/scope.tsv` (committed in ee0747a with the appendix's scope column): 24 as stated,
   35 special form, 5 checker. a10a's `scope.md` says 15 / 18 / 31; the difference is the closer lemmas the appendix now cites.
   Known results: 7 of 19 as stated.
2. **Decision 26 sentence.** "Each statement of this paper is printed in the form Lean proves; ... remark proved on paper" is
   true only once the rewrite of sections 2-3 does it; until then it is a promise.
3. **Axioms.** The only all-constants check (11,236 constants, `scratch/e11/AllAxioms.lean`) is from 2026-11-07, before the tag;
   later batches were checked per batch. Rerun it at the tag and commit the script (marked `\todo` in the text).
4. **Cross-check (decision 20)** is pending and marked `\todo`; the text describes the planned check (key strings verbatim, a Lean
   parser, the kernel comparing each row with its key, invariant-factor chain, product v). The present sentence "the reviews of
   the generated batches compared the rows with the keys" is backed by several reviews (e.g. R24 with a kernel check of the
   keys), not shown for every batch; tighten or drop it once the Lean check exists.
5. **Tool errors (decision 24).** Lean refused only the generator's certificate (`halfrows.py`, N9540/N9542, understanding.md).
   R57, R60, R63 were found by reviews, not by Lean; the text says so ("reviews found ...") and claims only that none reached a
   settled case. Its last clause ("a criterion's predicate tests every hypothesis on the case's data") is general: confirm it
   for the mod-q split checker (R57's missing `q | n`, quotient and `|H| | v` tests).
6. **Build numbers.** No log of one clean root build exists; the 81 h is the sum of lake job times over 2,397 of 2,817 modules
   (a lower bound, two artefact times of ~7.8 days excluded). A timed clean build at the tag would give wall time and peak
   memory (only pre-tag logs record memory: 8.34 GB peak). The example's 38 s is from `box-parts.log` (2026-11-06).
7. **Certificate sizes** are measured over all 19,017 cases with a Lean name (17,953 attributable), not only the paper's 18,983.
8. **Displaced content.** The old Searches subsection and Table `tab:tests` are not in the draft; the text still cites
   `Table~\ref{tab:tests}`, assuming the table moves to the appendix (decision 7). The old "Cases and normal forms" (sign and
   translate normalization, multiplier orbits) is dropped; move it next to the search table if wanted.
9. **Example uses an internal id** in the Lean literal (`⟨290, …⟩` is the database row id); the text calls it "database id".
   Fine per 7c (Lean data, not a citation), but check.
10. **Title.** Renamed "Searches, certificates and the Lean check" to "Verification"; the Organization paragraph and main.tex's
    comment need the new name.

## References

Cited, all in `refs.bib`: `lean4`, `mathlib`, `gordon-db`. Not cited, would fit (missing from `refs.bib`):
- G. Gonthier, Formal proof: the four-color theorem, Notices AMS 55 (2008); T. Hales et al., A formal proof of the Kepler
  conjecture, Forum Math. Pi 5 (2017): precedents for kernel-checked computation.
- An independent kernel re-check (lean4checker, or a second kernel such as nanoda) if one is run; it would need an install.
- The archived snapshot (Zenodo DOI, decision 20b), when it exists.

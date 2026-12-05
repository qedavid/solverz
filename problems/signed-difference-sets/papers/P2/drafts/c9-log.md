# C9 log: §10 Formalization (2026-12-01)

Scope: `sections/method.tex` (label `sec:method` kept), new scripts and data under `data/method/`, `method.py`, the lines
of `latexmkrc` and `main.tex` that wire them. No commit. Build: `latexmk -outdir=build/c9`.

## Log

- Read frame.md (§10 contents, late notes), completeness-decisions/-a/-b, lean-outside-inventory, P1 "How to check it",
  drafts/method.tex + method-notes.md + numbers_method.py, data/method/ (stats.py, stats.json at p2-baseline, the axiom
  check at p2-baseline-2), Statement.lean.
- HEAD at start: 1c753606 (p2-baseline-4 + 49 commits). instances.csv at HEAD: 19,124 cases with a Lean name, 19 name shapes.
- `lean/` and `instances.csv` are identical at HEAD (1c753606) and at the baseline tag p2-baseline-4 (172c0393;
  `git diff --stat` empty), so every count is taken at the tag: the numbers stay deterministic and match "at HEAD".
- A10b: `data/method/keycheck.py` -> `keycheck.json`. 19,124 cases with a Lean theorem: 8,069 state the group and
  parameters themselves (`HasSDS (ZMod .. × ..) k λ`, or `@HasSDS (Grp [..]) _ inst k λ`), 11,055 through 59 row lists.
  **0 mismatches.** Controls (asserted): k + 1, λ + 1 and a reversed answer rejected for all 19,124; the cyclic group
  instead of the key's for all 9,040 non-cyclic cases. Also checked: v = product, divisibility chain, no extra
  hypotheses (the statement must match one of three exact shapes), the theorem's module is in the root's closure, the
  name is unique there. Two runs give the same file.
- A10a: `data/method/size.py` -> `size.json` (reuses stats.py's git and log helpers). Sources at the tag; build times
  from the git-ignored logs in scratch/ (newest log per module, as stats.py); peak memory from the README's table at
  the tag (12.3 GB, HalfRows.Part10), since the logs hold only 119 peak measurements.
- Worked case: N290 (45,37,21) in Z3 x Z15, BoxRows.Part01 (the draft's choice; values re-asserted by method.py from the
  Lean file at the tag). `data/method/example.lean` run with `lake env lean` on the existing build outputs (no build):
  output `example.out`; it also proves the per-case statement from the list theorem (`n290`). Note: `nice -n 19` made
  Lean take > 10 min here (idle I/O priority); BelowNormal took about 2 min.
- N58697: recomputed which conjunct of `CosetRow [2,2,114] [1,1,57] 8 116 16 5 86` is false: t = 5 must be a power of
  p = 2 modulo 57 (2 | n = 100); the powers of 2 mod 57 do not contain 5. All other conjuncts hold.
- `method.py` (new generator, wired in latexmkrc after census/opencases, before figures.py; `\input{build/method}` and
  `\usepackage{fancyvrb}` in main.tex): build/method.tex, build/method-statement.lean (IsSDS, HasSDS cut from
  Statement.lean at the tag, so the print is verbatim), build/method-axioms.txt.
- `sections/method.tex` rewritten: Formalization, seven subsections.
- Trust rule at the tag: size.py also scans the root's sources (comments stripped) for `sorry`, `admit`,
  `native_decide`, `+native`, `ofReduceBool` and axiom declarations: 0 (regex tested on a synthetic file: 4 of 4 found).
- Build: `latexmk -outdir=build/c9` exit 0, no undefined references, no warnings inside §10. §10 is pp. 50-53
  (lower half of 50 to the top third of 53, about 2.9 pp). size.json, keycheck.json and build/method.tex are identical
  over two runs.

## Macros (build/method.tex)

leanRootFiles 2,948; leanOutsideFiles 112; leanRootLines 838,751; leanRootTheorems 43,952; leanTheoryFiles 325;
leanTheoryLines 106,454; leanTheoryTheorems 3,667; leanCaseFiles 2,623; leanCaseLines 732,297; buildTimedModules 2,510;
buildHours 92; buildMedianSeconds 38; buildLongestHours 3.1; buildLongestModule RigidRows.Part15.S19; buildPeakGB 12.3;
buildPeakModule HalfRows.Part10; keyCases 19,124; keyDirect 8,069; keyListed 11,055; keyLists 59; keyTheorems 8,128;
keyMismatches 0; axiomScanTag p2-baseline-2; axiomScanModules 2,933; axiomScanConstants 114,731; certExRows 500;
certExSeconds 38; leanVersion 4.35.0; mathlibRev 4.35.0; baselineCommit 172c0393. Reused from numbers.py: leanFiles,
leanMB, baselineTag.

## Unresolved / for later steps

- The scan of all constants (`#print axioms` over the library) is from p2-baseline-2 (2,933 modules); the root has
  2,948 now. The text says so; D2 reruns it at the final tag (then update AXIOM_SCAN_TAG in method.py).
- Build time is a sum of logged single builds (2,510 of 2,948 modules, a lower bound); peak memory is the README's
  figure. No clean timed build of the whole library exists; the text says so.
- A10b is a text-level check by a Python script, not the Lean-side parser decision 20 sketched; the text says "not a
  proof". Not covered: Johnson's sets (johnson_certified.tsv was empty when this ran; they are not in instances.csv) and
  the comparison of instances.csv with Gordon's sds.json at e3bf810.
- size.py, keycheck.py results are tied to the baseline tag (method.py asserts it): after a new baseline tag, rerun
  `python data/method/size.py` and `python data/method/keycheck.py`.
- Experiments: there is no E22; the text names E20, E21, E23 to E25.
- "What the check caught": the halfrows.py incident is told from understanding.md and I21 (no primary log found); the
  two review-found errors (R57, R63) are taken from drafts/method.tex without re-reading the reviews.
- Pointers `Section~\ref{sec:method}` for "the search" in §4-§7 and App. B (about 20) now land on Formalization, which
  only points on to Appendix C: retarget them to `app:searches` when those sections are next edited.
- drafts/numbers_method.py is superseded by method.py (left in place).
- No DOI: the text says an archived copy will be deposited at release.

# §9 number pipeline: log (2026-11-30)

Brief: build the number pipeline for §9 (drafts/s9-outline.md, ⚑ numbers), no paper text, no commits. Not touched
(another agent's files): solutions.md, sections/*, data/existence/*, existence.py, refs.bib, credit-fix logs.

## Start

- HEAD c6285206 (the R121 credit fix is committed). Old build macros saved to scratch/s9-pipeline/old/ for the
  old -> new comparison (numbers_open.tex there is the 2026-11-28 run on 3,437 open cases).
- Gordon v2.0: main folder scratch/crosstables/data/signed-difference-sets (git clone, HEAD 0363d5b8, 2026-11-12,
  LICENSE CC BY 4.0). Johnson v1.1: scratch/johnson/raw (record.json: licence cc-by-4.0, 2026-11-29).

## Part 1: data and scripts

- `data/census/derive.py` (run by hand, `python -I`): `gordon-v2.tsv` (70,543 cases; v2.0 keys normalized to
  invariant factors, so [5,5,19] matches our [5,95]) and `johnson-v1.1.tsv` (22,325 cases). `SOURCES.md` beside them.
- Johnson's version proxy: undated records (7 decided cases) count as v1.1, as R121 does; with that, 4ndrxxs is first
  for 26 of our cases (R121: 24 by the proxy + 2 certain), Johnson for 2,251.
- `numbers.py`: reads `data/census/johnson_certified.tsv` (id, lean; header only now); its cases leave `\stillOpen`
  and `\leanOther`; new macro `\johnsonCertified`. `sieve.py`: `\sieveElsewhere` adds it; writes
  `data/census/open.tsv` (the open set after the flow). `figures.py`: such cases are "other". Assertions kept.
- With the empty file: build/numbers.tex differs from the old one only by `\johnsonCertified{0}`; sieve.tex,
  figures.tex, fig-sieve.dat and data/sieve.tsv unchanged.
- `census.py` (after sieve.py): build/census.tex, build/tab-smallest-open.tex, data/cases.tsv. Checks: v2.0's keys are
  exactly ours; 0 conflicts with every source; data/gordon-0363d5b.tsv = v2.0's decided cases of ours; the cases
  decided in v2.0 after He-Wu split exactly into ours 105 + Gordon-first 20 + Gordon-only 6 + corrections 3 (134);
  `\sieveElsewhere` = corrections + Gordon-first + Gordon-only + Johnson certified; every certified case is a Johnson set;
  for our sets the source of data/existence/first_public.tsv (read at run time) must be among the case's records.
- Found: 2 of our cases have Gordon v2.0 (2026-11-12) as their first public record (N385 Z44, N3867 Z47: not in our
  pushes before 11-12). 12 of our cases have no public record before this paper.

## Part 2: open cases

- `data/open/common.py`: `open_rows()` reads `data/census/open.tsv`; `PROB` pointed at papers/ (one level short since
  the scripts moved into data/open/), fixed. typology.py and searches.py rerun: typology.tsv 3,437 -> 3,330 rows,
  searches.tsv 3,190 -> 2,916 records; only deletions (the per-case rows of the remaining cases are unchanged).
  Kernel cost not rerun: its per-case estimates (scratch/kernel-cost/cost.tsv, carried in typology.tsv's est_hours)
  do not depend on the open set. rules_open.py (30 s per case) not rerun: per-case results, superset.
- `opencases.py` replaces drafts/numbers_open.py (same output build/numbers_open.tex, same macro names, plus the
  union column per type and the Johnson check of our searches); reads the open set from data/census/open.tsv and
  the claims from data/cases.tsv. drafts/open.tex still `\input`s build/numbers_open: drop that line when it becomes
  a section (main.tex now inputs it).
- main.tex: inputs build/sieve, census, numbers_open, crosstables; defines `\opentype`. latexmkrc: census.py and
  opencases.py after sieve.py, crosstables.py after figures.py.

## Old -> new (stale macros of build/numbers_open.tex: 3,437 open cases of 2026-11-28 -> 3,330)

openCoprime 1,139 -> 1,038; openTrivialMultFixed 202 -> 200; openGcdQuotientMult 1,371 -> 1,369;
openSearchExh 648 -> 553 (coprime 244 -> 151); openSearchNoProof 494 -> 487 (154 -> 147); openSearchCut 1,077 -> 1,072
(741 -> 740); openSearchNever 1,218 (same); openSearched 2,219 -> 2,112; openExhCertSmall 353 -> 323, Mid 162 -> 158,
Large 71 -> 69, Unmeasured 62 -> 3; openRuleFires 72 -> 3; openLeanOutside 86 -> 52. Per type (cases): TrivialMult
263 -> 261, NoSelfConj 495 -> 437, SelfConjEven 381 -> 340, TwoPrimes 666, PSimple 25, PSquareCyclic 158, PSquareRank
765 -> 764, PHighEven 648 -> 644, PHighOdd 36 -> 35. wk* unchanged.

Outline ⚑ values -> generated: union open 937 -> 934 (4ndrxxs' three further cases, R121), triples 490 -> 487,
4ndrxxs on our open 18 -> 21, first public of our cases "≈ 16,7xx ours / 2,275 Johnson" -> 13,771 ours, 2,251
Johnson, 2,967 Gokanakonda, 44 Masselot, 26 4ndrxxs, 10 A, 3 B, 2 Gordon v2.0, 12 this paper (R121 counted).

## Tests (scratch/s9-pipeline/chain.sh runs latexmkrc's scripts and snapshots their outputs)

- `latexmk -outdir=build/s9`: exit 0 (twice; the second after the last census.py change). No undefined or
  duplicate macros.
- Two runs (runA, runB): every generated file identical (numbers, sieve, census, numbers_open, figures, crosstables,
  existence, tab-smallest-open .tex; fig-sieve.dat, fig-open.dat; data/sieve.tsv, census/open.tsv, cases.tsv).
- Fake johnson_certified.tsv with N2381, N2387 (two Johnson sets, (108,44,8) and (108,52,16) on Z6 x Z18): runC moved
  \johnsonCertified 0 -> 2, \stillOpen 3,330 -> 3,328, \sieveElsewhere 43 -> 45, \sieveFlow ends 3,328, the waterfall
  (fig-sieve.dat, \figSieveLabels) and Figure open (\figOpenOther 43 -> 45, band 100-199 347 -> 345), \openBandB,
  \openGcd, \openSquare, \openNonCyclic, \openTriples, \openClaimSetVerified 232 -> 230, the open-case macros
  (TwoPrimes 666 -> 664, \openSearchCut, \openSearched) and cases.tsv (both rows `exists` with their Lean names);
  data/sieve.tsv unchanged; \unionOpen and \johnsonOurOpenExists (232, counted before the move) unchanged. Emptied
  again (header only): runD identical to runA.

## Not generated (no committed data)

- C111's numbers (107 D15x cases, 94/13, 9, 2; "274 of the open cases on such G"): only in claims/C111.md.
- C112's seven cases, R114's DS(4606,1536,512) counts (9 orbits, 4,240 candidates), R120's 15 Theorem-A cases, the
  three (243,177,96) twins: lists in reviews/claims only; a macro needs a committed id list.
- The per-criterion "Credited" column and the exp27 placement (D2: overview.py), cross-table class (ii) partition
  (E22): outside this brief.
- He-Wu's own count (I6: 22,462 vs our 22,459) and Gordon v2.0's Zenodo DOI (named only in Johnson's licence file).
- Johnson v1.0 vs v1.1 per case: a proxy (record dates); the v1.0 zip would settle it (a download: the user's call).

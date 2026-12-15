# Evidence log: support audit 1a-1d (2026-12-01)

Agent for the support audit's decisions 1a-1d (`completeness-decisions.md`, "Audit 1a" to "Audit 1d"). Nothing
committed. Computations at below-normal priority, <= 4 threads, >= 4 GB RAM free. Not touched: `sections/*`, `sieve.py`
(B1). Paper wording goes to the B2 list at the end.

## 1a. The E labels

### What "check" was (found 2026-12-01)

`searches.py` turns the merge's `checks` column (main folder `scratch/ideator/merge/decided.tsv`, built by `merge.py`
`load_checks()`) into one "check: ..." record per independent re-run. `merge.py` writes a check only from an output line
with a verdict: `parallel/3-join/checked.tsv` my_verdict `none...` (brief 3, recorded as R53), `parallel/4-ant/checked.tsv`
kind `row`, verdict EQUAL, mine `none...` (brief 4, R54), `parallel/5-search/{main_A,main_B,retry_A,nosym}.tsv` status NONE
(brief 5, Lat5; **no report, no Review**: the agent stopped at a usage limit; findings only in its `handoff.md`),
`parallel/2-c47/scripts/{targets,gtargets}.out` NONE (R52), `ideator/deeper/O4-refuter/checked.tsv` verdict none (R55), and
E10/E11 `none` (worktree). So the 533 "check" records are the exact second engines of the parallel run of 2026-11-16
(204 join, 204 Lat5, 85 ant, 6 C47 orbit exhaust), 21 O4-refuter re-runs and 13 E10/E11 none verdicts.

So "check" is not one engine but the exact re-runs: brief 3's Rust join (`ind`, no floats; R53), brief 4's exact lists
plus own search (`xeng`/`xrow`; R54), brief 5's Lat5 (C#, BigInteger LDL^T, integer enumeration; validated in its folder:
394 + 40 brute-force comparisons equal, 87 of 107 known sets found, 0 wrong `none`, 103 of 103 `none` without the
symmetry cut; **no Review**), C47's orbit exhaust (R52), O4's second engines (R55) and E10/E11.

### The trace (`data/open/search_trace.py`, called by `searches.py`)

Every exhaustive record is traced to an output line for that row; if none shows a complete exact `none`, the record
becomes no-proof with "not traced: <reason>" (column `why`; the evidence of a traced record in the new column
`evidence`). Per source:

| Record | Output read | Kept when |
|---|---|---|
| check 3-join, merge join | reviews/R53/checked.tsv | some line of the row says `none` (a row can have a Thm-3.4 line and a theorem-free line) |
| check 4-ant, merge ant | reviews/R54/checked.tsv | kind `row`, EQUAL, mine `none` (exact lists + own search) |
| check 5-search, merge search/search-final | main scratch/parallel/5-search/{main_A,main_B,retry_A,nosym}.tsv | status NONE |
| check O4 refuter, transfer-b | reviews/R55/checked.tsv | `none` by orbsearch/cp.py/hand (not by specmilp, HiGHS) |
| check E10/E11 none | scratch/e10.out, e11.out | `none` |
| check 2-c47 | - | never alone: R52's orbit exhaust tests the character norm in floats (tolerance 1e-6 n); all 6 rows also have Lat5 |
| structure | R58 | never: R58's own join ran on the engine's channel lists (float Fincke-Pohst, not redone exactly), and was cut on 13 rows |
| O3 | reviews/R61/verdicts.tsv | `confirmed` (own exact quotient search) |
| I25 | reviews/R57/exact_*.out | "exact NONE" |
| O2 | reviews/R60/out/o2pairs.out, rl2.out | every job NONE |
| F2 | reviews/R59/rows_os.tsv | NONE (exact meet-in-the-middle) |
| I24, F1, F3, transfer-a | R63, R65, R62/R64, R68/R71 (row lines) | the row's line says KILL / exact none / hand proof |

Bug found on the way: in the first draft of the trace a row with two R53 lines kept the last; seven rows (N1838, N3399,
N9057, N12194, N12208, N12277, N12278) have `none` with Thm 3.4 and `undecided` without it. Fixed (a `none` line wins);
`merge.py` had it right.

### Searches after 2026-11-23 (and from 11-21): `data/open/late.tsv`

searches.py parsed nothing after round 4. The reviews R73-R94 (rounds of 2026-11-21 to 11-24) and E24 name 90 open
cases that had no E. From the review texts (`scratch/evidence-audit/late_ctx.txt`, every line naming such a case with
context) I recorded 66 records in `late.tsv`: **exhaustive** only where the review says it recomputed the kill with its
own exact, complete code and the rule SURVIVES (R76 Rule U and E1_d; R77 B1/B2 and T6; R78 A3/B3; R80 Z4; R82 Angle 2;
R84 Angle 1; R85 Lemma M and weave; R86; R88 SC0 and Q2): 41 cases. **No-proof** where the review did not reproduce it
(R82 "not checked", R83 HiGHS only, R85 B4 "not kills", R91 partly or one engine, R73 "leads"), R89's N51446/N53236
(refuter's run only; WP1.20's own re-run pending) and E24's (243,177,96) building-set search (partial, HiGHS). Rows the
reviews only call even, alive or reduced (R79, R90, R93, R94) get no record. Not parsed: w19 (Lean lanes: their rows are
Lean rows, counted in typology.md) and rules_open/ (rules). Note: these "exhaustive" late records are rule kills with a
finite exact check, a computer proof not in Lean like the rest of E, but not searches in the narrow sense.

### Result

`python searches.py` (below-normal priority), then `python opencases.py` (build/numbers_open.tex).

| | before | after |
|---|---|---|
| E (\openSearchExh) | 553 (151 coprime) | **529** (149 coprime) |
| N (\openSearchNoProof) | 487 (147) | **536** (156) |
| N cut (\openSearchCut) | 1,072 | 1,065 |
| not searched (\openSearchNever) | 1,218 | 1,200 |
| records | 2,916 (1,148 exhaustive) | 2,982 (1,099 exhaustive) |

553 = 488 kept + 65 downgraded; +41 from late.tsv. Per case: `data/open/e-audit.tsv` (old, new, why: the evidence that
keeps E, or the reasons each record failed). Downgraded (65):
- structure (S1-S3), lists built in floating point, R58's own join on them, not exact: 35 (N24870 N24895 N24896 N24955
  N24956 N25000 N25001 N30801 N35235 N43586 N43587 N43598 N43599 N49366 N49464 N52050 N54532 N58764 N58878 N60736
  N60751 N60845 N61688 N69017 N69161 N69219 N69339 N69365 N69383 N69553 N69554 N69578 N69579 N69688 N69689);
- structure, R58's independent join cut at 600 s (only the same code reproduced it): 13 (N10666 N14058 N14132 N20646
  N24871 N24954 N25930 N26337 N30802 N58877 N60734 N60749 N60844);
- join.py alone (float Fincke-Pohst value lists), R53's exact engine undecided: 12 (N16297 N27530 N29670 N31358
  N31656 N49463 N52090 N52420 N54352 N54397 N60399 N69738);
- O3 tower on one engine, R61 UNCLEAR: 5 (N1038 N1228 N1255 N2397 N2415). searches.py had them exhaustive with only a
  note.

Judgment call for the researcher: the 35 + 12 rest on float enumeration with a 1e-6 slack that R53/R58 judged far above
rounding; strictly they are not "exact arithmetic", so N. If the slack argument is accepted, 35 + 12 return to E (576).

What E now rests on (traced support per case): R53 exact join 170 (+33 with others), Lat5 alone **141** (no Review: the
brief-5 agent stopped at a usage limit before its report; its controls are in the folder), R54 51 (+33), R61 20, late
reviews 41, the rest R55/R57/R59/R60/R63-R71 and E10/E11. The 141 Lat5-only cases are the weakest E: an exact,
validated engine, but no Review. A refuter pass on brief 5's folder (or its own report) would close that.

Label changes among small cases: N1038 (75,53,22) E -> N (if it is in tab:smallest, its label changes when census.py
runs: B2). census.py's label column reads searches.tsv; I did not run census.py (B1 is changing sieve.py, whose outputs
it reads); the next build regenerates it.

Later change: brief 5's Lat5 run is now recorded as **E32** (code and outputs copied from main scratch/parallel/5-search
into experiments/E32/); `search_trace.py` reads `experiments/E32/out/`. Still no Review.

## 1b. The reach scan

Recorded as **E26** (`experiments/E26/README.md`): code `papers/P2/data/reach-scan/` + `solver/*.py` at e8e2b707, table
9c13ce0e (66,460 none, 646 exists), validation (no exists fire; own Lean rows reproduced), limits (RuleT v <= 110, RuleT79
v <= 291, C91S v <= 242, C26halfOrb v <= 485; Q variants not scanned; 12 + 8 + 5 + 2 timeouts and 77 node caps inside
prefixes; 103 none rows settled after the scan's table never scanned; exists rows beyond a prefix untested).

Rule Q's variants, from the code (`solver/ruleqsignnarrow.py`, `ruleqrelaxrows.py`, `ruleqbitsrows.py`): narrow widths
and the relax projection (a, t) only add reachable DP states, and bits keeps the verdict, so none of them excludes a case
C91S does not. Only Q2 (`ruleq2rows.py`, a mask on top of the sign DP) can add reach; added as decider `C91Q2` in
`newrules.py` (every cyclic P of prime-power order, C9 or C73 mode, as C91S).

Examples run as **E27** (`experiments/E27/examples.py`): verdicts from the matrix where complete, the unknown ones
(beyond a prefix, timeout/cap, not scanned, rows new since the scan) run per (case, rule), cap 600 s.

First findings, from the matrix alone (no run needed):
- **ex:parity** (11,9,4) in Z11 (N7): C91S (Rule Q with signs, complete at v = 11) also kills it. "Only this bound" is false.
- **ex:ruleP** (35,15,1) in Z35 (N155): C91S and RuleT also kill it. False.
- **ex:ruleR** (69,64,25) in Z69 (N884): C91S kills it besides rule T. "No other criterion" is false.
- **ex:sylow** "for an odd prime the smallest such case is (275,126,1)": read as "smallest case part 1 (odd p) excludes",
  false: (90,85,4) in Z3 x Z30 (N1605) is smaller (p = 3, 3^2 | s needed, s = 21); also (99,29,2) etc. Read as "smallest
  case that only part 1 excludes", (275,126,1) is the smallest in the matrix, pending the rules unknown on it
  (C91S, RuleT, RuleT79 beyond their prefixes or capped; Q2).
- ex:inertia: all 58 C56 kills of the matrix have another killer (C69 rule P etc.). Rows new since the scan: E27 checks.
- ex:complement (N3), ex:cube (N1227), ex:halving (N941): only their criterion in the matrix; Q2 pending.

**Incident (03:5x).** E27's second pass ran 4 workers; Q2 (`C91Q2`) on the rule P candidates N785 (65,36,10), N789
(65,49,23), N839 (68,21,4), N851 (68,55,38) grew to about 5 GB each (20 GB together, 1.3 GB left); the coordinator stopped
it. From here: one worker, a free-RAM check before each case (stop when less than 8 GB would remain), a 4 GB cap per case
(over it: killed, listed as a night item), below-normal priority.

### E27 results (examples.tsv, run.out; validation validate.out)

Validation of the new Q2 decider: it kills 28 of its 28 Lean rows (RuleQ2Rows) and none of 526 `exists` cases with
v <= 300 (4 timeouts at 600 s: N4642, N9959, N11602, N22837).

| Example | Claim | Verdict | Replacement / note |
|---|---|---|---|
| ex:parity | (11,9,4) in Z11 smallest case only the bound excludes | **false**: C91S (Rule Q with signs) excludes it too | (43,37,2) in Z43 (N252): only C8, every rule decided incl. Q2; no smaller only-C8 case. Not settled by a database search (instances: He-Wu Thm 3.2), so "the database had settled it by a search" goes |
| ex:complement | (9,8,1) in Z3^2 only, smallest | **exact** | Q2 does not fire; nothing smaller |
| ex:halving | (72,48,12) in Z72 only via halving | **exact** | only C26half/C26halfOrb; Q2 does not fire |
| ex:sylow | "for an odd prime the smallest such case is (275,126,1)" | as "smallest case part 1 excludes": **false**, (90,85,4) in Z3 x Z30 (N1605). As "smallest case only part 1 excludes": **exact up to rule T**, which hit its 2M-node cap on all six v = 275 rows in Z5 x Z55 (C91S, Q2 do not fire) | if rule T is counted open: the first fully decided only-part-1 case is (297,249,6) in Z3 x Z99 (N23841) |
| ex:cube | (81,20,1) in Z3^4 excluded by no other criterion | **exact** | Q2 does not fire |
| ex:ruleP | (35,15,1) in Z35 smallest only rule P (among database-searched) | **false**: C91S and RuleT also exclude it | candidates by v: N160 (35,26,5), N264 (44,35,2), N265 (44,35,2), N840 (68,21,4) all excluded by Q2 too; N785 (65,36,10), N789 (65,49,23), N839 (68,21,4) Z2 x Z34, N851 (68,55,38) need Q2, which needs about 5 GB each: **night item**. Among database-searched cases (evidence "Gordon: ..."): only N160 and N265 were only-C69 in the matrix, both excluded by Q2: none left |
| ex:ruleR | (69,64,25) in Z69: no other criterion | **false**: C91S excludes it | the text can say rules R, W, T and Rule Q with signs settle it |
| ex:inertia | every case thm:inertia settles is excluded by another criterion | **exact**: 58 of 58 C56 kills have another killer; C56 excludes none of the 103 cases new since the scan's table | - |

Night item (1b): Q2 on N785, N789, N839, N851: about 5 GB and > 10 min each (stopped at about 5 GB); one at a time.

## 1c. The four Z110 sets (E28)

Every decider of E26's registry plus C91Q2 (42 rules) on N14598, N14599, N14600, N14602: 168 runs, **0 KILL, 0
undecided** (`experiments/E28/z110.out`). So "rules out none of the 650" holds for these four. Remaining gap (found on the
way, not in the audit): E26's four stopped rules ran on the `exists` cases only inside their prefixes (RuleT 503,
RuleT79 130, C91S 312, C26halfOrb 5 cases with a set never tested); E28's `gaps` mode closes it: night item (about
1,000 runs, one worker; most seconds, RuleT up to its node cap at about 12 s; Q2 for v > 300 may need several GB).
Until then, "none of the 650" is exact for every rule except those four beyond their prefixes.

## 1d (computations so far)

- **E29 noloss:** independent recount agrees with `noloss.analyse` on all 70,543 cases; 445 reproduced; control: the
  cyclic form (thm:ma, Lean) fires on 0 cases with a set. 15 of the 445 have no Lean-checked set in instances.csv
  (N2, N19, N53, N74, N360, N669, N1327, N3106, N3242, N3377, N6796, N15234, N16937, N22648, N35872).
- **E31 transfer scan** (the constants 330 and 116 typed into existence.py): code and outputs copied from scratch/transfer,
  R111's recount re-run: 410 reached, all exists; 330 from another group's set; 116 of the 142 transfer-class sets.
- **E33 worked case:** brute force equals worked.contractions on Z3 (6), Z5 (20), Z3^2 (144).
- **E30 R101's PDS search:** running (controls first).

## 1d. The scripts P2's computed claims rest on

**(i) Bookkeeping: counting over committed data, deterministic. They stay the paper's number scripts.**

| Script | What it counts | Its inputs (recorded where) |
|---|---|---|
| `sieve.py` | the census sieve: credits, reach, only-it, overlap | `instances.csv` (Lean names), E26's matrix |
| `census.py` | the state of the table, sources, first public, smallest open | `data/census/*`, `cases.tsv`, `searches.tsv` |
| `existence.py` | our sets per method, credits, triples, non-multipliers | `data/existence/*.tsv`; the two typed constants 330/116 now from E31 |
| `data/open/searches.py` (+ `search_trace.py`, `late.tsv`) | the labels E / N per open case | the search records: Reviews R53-R91, E10/E11, E32 (1a) |
| `opencases.py`, `data/open/typology.py` | open-case types and search classes | keys; `searches.tsv`; `rules_open/` (see below) |
| `numbers.py`, `overview.py`, `appendix.py`, `figures.py`, `method.py` | macros, tables, figures | committed data; numbers.py's noloss part is E29's code path |

**(ii) Real computations whose outcome is evidence: experiments.**

| Computation | Experiment | Validation |
|---|---|---|
| reach scan (only-it, reach, "none of the 650") | E26 (+ E27 examples, E28 cases with a set) | no exists fire; own Lean rows; Q2 vs its 28 rows and 526 exists |
| the searches behind E | Reviews R53, R54, R55, R57, R59-R65, R68, R71, R76-R88 (late.tsv); E10/E11; **E32** (Lat5, new record) | per engine in its Review; E32's controls |
| noloss.py | **E29** | independent recount; thm:ma control (0 exists) |
| R101's PDS search | **E30** | C8 x C8 256 (Malandro-Smith) by two programs, C64 0, C2^4 x C4 split controls 275 / 7680 |
| transfer scan (existence.py's 330, 116) | **E31** | lr.py vs brute force; R111's independent re-derivation |
| worked.py's quotient counts | **E33** | brute force |
| the twins' integer program | E24 (done) | as recorded |

Found on the way, (ii) but not recorded (listed for the researcher, not done here): `data/existence/structure.tsv` and
`prime_detail.tsv` come from scratch/p2-work/a8/structure.py, prime_detail.py (multiplier groups of every stored set:
P2's non-multiplier and structure counts); `data/open/rules_open/` is E26's deciders run on the open cases (part of E26
in substance; its partial prefixes C91S 704, RuleT 2,063, RuleT79 3,016 of 3,330 make \openRuleFires a lower bound);
`scratch/kernel-cost/cost.tsv` (kernel-time estimates for the E cases, \openExhCert*, \wkCertHours) is scratch only.

## B2 list: paper wording (not edited here)

1. **§10 Reproduction (method.tex l.149-150):** replace "the recorded computations behind the claims labelled as
   computed (\texttt{experiments}: E20, E21 and E23 to E25)" by: "the recorded computations behind the claims labelled
   as computed (\texttt{experiments}: E10, E11, E20, E21 and E23 to E33; for each case labelled E, the output that
   shows its search complete is named in \texttt{papers/P2/data/open/e-audit.tsv}). The counts come from the scripts in
   \texttt{papers/P2}."
2. **§9.4 searches (census.tex l.356-360):** after the definition of "exhaustive" add: "Each case labelled E is traced to
   the output of its search (\texttt{e-audit.tsv}); a search whose candidate lists were enumerated in floating point and
   not recomputed exactly counts as floating point." The table's macros now give E 529 (149), N 536 (156), cut 1,065,
   not searched 1,200 (opencases.py rerun). l.390-391: "Every search and its label, per case, is in ...
   (\texttt{papers/P2/data/open/}: \texttt{searches.tsv}, and \texttt{e-audit.tsv} for the label E)".
3. **tab:smallest:** N1038 (75,53,22) changes E -> N when census.py runs (its O3 kill is on one engine, R61 UNCLEAR).
4. **§9.2, one label for every only-it / smallest sentence:** "(computed from the reach scan, not checked in Lean;
   experiments E26, E27)" once, with the examples pointing to it.
5. **ex:parity:** "The smallest case of the table that only this bound excludes is (11,9,4) ... the database had settled
   it by a search" is false (Rule Q with signs also excludes (11,9,4)). New: "The smallest case of the table that only
   this bound excludes among the criteria of Table reach is (43,37,2) in Z_43" (with its d; drop "settled it by a
   search": the case is He-Wu's).
6. **ex:complement, ex:halving, ex:cube, ex:inertia:** exact as printed (E27); only the label of item 4.
7. **ex:sylow:** "For an odd prime the smallest such case is (275,126,1)" is false as "smallest case part 1 excludes":
   (90,85,4) in Z3 x Z30 is smaller (n = 3^4, quotient Z3^2 gives 9 | s, but s = 21). Either print that case, or say
   "the smallest case that only part 1 excludes" and keep (275,126,1) with "(rule T's search stops at its node limit
   on it)".
8. **ex:ruleP:** "(35,15,1) is the smallest that only rule P excludes among the database's searched cases" is false:
   Rule Q with signs and rule T exclude it too; among database-searched cases none is left once Q2 is counted. Until
   the night run (Q2 on N785 (65,36,10), N789, N839, N851): drop the sentence, or say "the smallest case rule P
   excludes is (15,11,1) in Z_15" (N13, the first C69 kill; also excluded by C20 and C91S, so not "only").
9. **ex:ruleR:** "No other criterion of Table reach excludes it" is false: Rule Q with signs (C91) excludes (69,64,25)
   too. New: "Rule Q with signs also excludes it."
10. **§9.2 "rules out none of the \tableExists{} cases that have a set":** now checked on the four Z110 sets (E28, 0
    fires). Until E28's night run: "(the four tests that the scan stopped early were run on the cases with a set up to
    their stopping point)", or keep the sentence after the night run.
11. **rem:ma-noncyclic (\noLossExists):** add "(experiment E29; 430 of them with a set checked in Lean)".
12. **§8 transfer counts (330, 116):** cite experiment E31.
13. **§9.4 worked case:** the quotient counts are E33; the cost estimate (\wkCertHours, \openExhCert*) still rests on
    scratch/kernel-cost (not recorded): label it an estimate or record it.
14. **App. C searches / §9.4:** the exact re-run behind 141 E cases is E32 (Lat5), which has no Review; say "an exact
    re-run (experiment E32)" where the paper names the second engines.
15. **§9.5 WP1.17 clause** (scans partial, counts lower bounds): E26's Limits give the prefixes for it.

### E30 (R101's PDS search) result

Controls: C8 x C8 256 by pds_dfs.py and by the independent bf.py (= Malandro-Smith Table 2); C64 0; C2^4 x C4 split
controls 275 and 7,680 equal to subgroups8.py's brute force. The six groups: 0 in C4 x C16, C2^2 x C16, C2 x C4 x C8,
C2^3 x C8 (node counts equal R101's), C2^4 x C4 (448 admissible B_E, 0); bf.py also 0 on C4 x C16, C2^2 x C16. Not re-run
now (CPU budget, one worker): C4^3 (56 M nodes, about an hour; R101's dfs_big.out 0) and bf.py on C2 x C4 x C8 (millions
of unions): `python experiments/E30/run_all.py 1` resumes both (night, < 50 MB RAM).

## Night items (estimates; nothing of this was started)

1. **E26 completion** (cost sample `experiments/E26/cost.out`): RuleT (64,250 cases left, about 0 s each), RuleT79,
   C26halfOrb (3,933, about 1 s): about 2 h, < 100 MB. C91S (53,068 left, median 0.4 s, mean 23 s, max seen 554 MB) and
   Q2 (66,563, median 0.1 s, mean 15 s, 1.7 GB seen, about 5 GB on four cases): about 600 process-hours in full. Proposed
   night: C91S and Q2 on the 15,140 `none` cases that exactly one criterion excludes in the matrix, 60 s and 4 GB per
   case, 4 processes (at most 2 running Q2): about 40 process-hours, about 10 h. RAM: keep 8 GB free; peak about
   4 x 4 GB worst case.
2. **E27 / ex:ruleP:** Q2 on N785 (65,36,10), N789 (65,49,23), N839 (68,21,4) Z2 x Z34, N851 (68,55,38) Z2 x Z34:
   about 5 GB and > 10 min each, one at a time.
3. **E28 gaps:** about 1,000 runs (RuleT 503, RuleT79 130, C91S 312, C26halfOrb 5 `exists` cases, Q2 on `exists` with
   v > 300); mostly seconds; Q2 cases may need several GB.
4. **E30:** pds_dfs on C4^3 (about an hour, < 50 MB) and bf.py on C2 x C4 x C8 (millions of unions, about an hour):
   `python experiments/E30/run_all.py 1`.
5. **E32 Review:** a refuter pass on brief 5's Lat5 (141 E cases rest on it alone).

## Summary (2026-12-01, end of the session)

- 1a: E 553 -> 529 (151 -> 149 coprime), N 487 -> 536, cut 1,072 -> 1,065, never 1,218 -> 1,200; 65 downgraded (35
  structure on float lists, 13 structure cut in R58, 12 join.py alone, 5 O3 one engine), 41 added from late reviews.
  "check" = the exact second engines of 2026-11-16 (R53 join, R54 ant, brief 5 Lat5 = E32, C47 orbit exhaust), O4's
  re-runs (R55), E10/E11. Macros rebuilt (opencases.py). Per case: data/open/e-audit.tsv.
- 1b: E26 recorded; E27: exact complement, halving, cube, inertia; false parity (-> (43,37,2) in Z43), ruleP, ruleR
  (C91S); sylow exact only as "only part 1", up to rule T's node cap; ruleP's replacement and the full scan are night items.
- 1c: E28, 0 fires on the four Z110 sets; prefix gap for four rules on exists cases: night.
- 1d: classification above; new experiments E26-E33.
- Executor note: `newrules.py` now registers C91Q2, so `rules_open.py` or `run.py` without rule names would also run Q2
  (RAM: give it a per-case cap first).

Addendum (after the report): E30's C4^3 DFS finished at 05:24 (run started by another session, scratch/agent4/lowrun.py):
0 PDS, 56,202,132 nodes, equal to R101. That session is also running bf.py on C2 x C4 x C8 (out/bf_2_4_8.out); I left it
alone. Night item 4 is down to that one run.

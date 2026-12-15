# Audit B: content items decided for P2, done or open (2026-12-03)

Read-only audit of the current text (`sections/*.tex`, `refs.bib`, `build/*.tex`, scripts, `data/`) against the
recorded decisions. Section numbers are the current ones: 1 Introduction, 2 Preliminaries, 3 Counting, 4 Characters,
5 Prime once, 6 Field descent, 7 Multipliers, 8 Lines (combining quotients), 9 Constructions, 10 Application to
Gordon's table, 11 Lean formalization, 12 Open problems; App. A Further criteria (`technical.tex`), B Searches,
C Tables, D Lean index. "Confirmed" = seen in the current text; "report" = only from a writer's report.

Status: DONE, SUPERSEDED, PARTLY, OPEN, DEFERRED (Intro / Lean / later step / release), UNCLEAR.

## 1. completeness-decisions.md (WP1-WP4, later decision lines, candidate queue)

| Item | What was to happen | Status | Where / evidence | Note |
|---|---|---|---|---|
| WP1.1 C42 | Own Proposition (mod-4 tomography) next to the joins; sieve labels its cases with it | DONE | `technical.tex` l.909 `prop:klein` (App. A.6); `sieve.py` l.140, 230 label `klein`; index row in `appendix.py` l.158 | Credit: iiams, turyn Lemma 8/Thm 12, tan26 (l.934-935). Confirmed. |
| WP1.2 C52 | "Baumert's method" paragraph in the searches appendix, listed in index; one sentence in field descent pointing there | DONE | `searches.tex` l.63-73; `appendix.tex` l.154; `fielddescent.tex` l.206-207 | "11 cases" not printed (counts rule). Confirmed. |
| WP1.3 C103 | "Contraction, then lift" paragraph, credit Gordon 2023 §5 after AGZ Alg. 1; Masselot first | DONE (Masselot: by rule moved) | `searches.tex` l.75-81; index l.155 | "Masselot first" is a priority claim, dropped by the credit rule (appBC-report part 3 A); case credit lives in the data. Confirmed. |
| WP1.4 C45 | Example after C42's Proposition; sieve label; remove `% C45` hint at `thm:turyn` | DONE | `technical.tex` l.937 `ex:twist`; `sieve.py` l.142; index `appendix.tex` l.146; hint gone (s04-report l.70, grep confirms) | No explicit credit sentence "Turyn Lemma 3 + twist"; the proof cites Result `res:turyn`. Minor. |
| WP1.5 C7 | One sentence in `prop:marked`: (320,306,162) needs integer counts | DONE | `technical.tex` l.169-171 | Confirmed. |
| WP1.6 C86 | Exemption sentence in `prop:ruleT` with Gordon-Schmidt (9)(ii), Tan Thm 3.4; index row moved | DONE | `technical.tex` l.863-867; `appendix.tex` l.143 | Confirmed. |
| WP1.7 C63 | Label the Ma-tower statement; criteria table cites it | DONE | `technical.tex` l.213 `rem:matower`; `overview.py` l.506; index l.120 | Confirmed. |
| WP1.8 | FMX series remark, "proved in [fmx]"; refs fmx -> JACo 2016; credits.tsv | DONE | `constructions.tex` l.311-319 ("Sets from cyclotomy"); `refs.bib` l.492; `tables.tex` l.29-31 | Confirmed. |
| WP1.9 | v = 343 twins clause at `rem:c7c49`; pointer from the twins problem | DONE (pointer SUPERSEDED) | `lines.tex` l.250-253 (sets on Z7^3 exist, so no quotient condition gives it) | The proposition covers all n = 196 cases incl. the twins; old twins problem is now `prob:twins` on (243,177,96) only, so no pointer. |
| WP1.10 C11/I7 | Sentence on the PDS route for the open targets, after the PDS lookup | OPEN (user) | WP2.9 result: 58 rows, 2 PDS exist, 43 not, 13 unknown; no sentence in `constructions.tex` §9.2 | N28227 (Koval PDS) is an approved Solution not yet in `solutions.md` or the paper: see item 6 of the handoff. Whether to print a sentence on the 13 unknown targets is undecided. |
| WP1.11 E6 | Clause on (361,316,141) method; labelled sentence on the beyond-table sets | SUPERSEDED by `prop:lehmer` | `constructions.tex` l.321-370 (Prop.† `prop:lehmer` and the paragraph after it; (361,316,141) at l.369-370) | Lehmer's (26041,3256,407) is case (b), not named. Lean check of (601,225,9), (1289,...), (4201,...) as objects: see night1 table. |
| WP1.12 | Existence frontier sentence with macro | DONE | `census.tex` l.159-162, `\openSamePrime` | Confirmed. |
| WP1.13 (doubling) | "What doubling does not reach" with macros | DONE | `searches.tex` l.153-160 (`\doublingCases` etc.); pointer `constructions.tex` l.274 | Pointer says App. B "lists the cases"; it gives counts and two examples, not a list. Wording nit. |
| WP1.13 (plain contraction) | Clause: integer counts on the plain contraction kill 0 of 3,428 (I22) | OPEN | not in text (grep) | No writer report mentions it; fell through. |
| WP1.13 (Z_{p^a} x Z_p) | Clause: level-by-level tomography kills 0 of 609 (I23) | OPEN | not in text | Fell through. |
| WP1.13 (8 \| d) | Clause: field descent at p = 2 needs 8 \| d (C35: 4 \| d would exclude 4 more) | OPEN | s06-report l.39: "open, a clause if wanted" | The condition is in Cor. 6.3; only the negative remark is missing. |
| WP1.13 (mod-q split) | Clause on the reach/limits of the mod-q split (C47) | OPEN | not in text near `prop:modqsplit` (`technical.tex` l.425-446) | Fell through. |
| WP1.13 (sharpness) | Clause: p^j > 2c is sharp, (v,v,v-4) sets sit at p^j = 2c (C5, C21) | OPEN | not in text; `thm:edge` intro l.333 uses the equality case but does not state sharpness | Fell through. |
| WP1.14 | `rem:fold` and the (9,8,-1) sentence with Lean names; `rem:sc2` numbered if it matches | DONE | `preliminaries.tex` l.116 Lemma `rem:fold`; `characters.tex` l.437 `ex:ma-noncyclic`; `technical.tex` l.401 `prop:sc2`; index rows | Confirmed. |
| WP1.15 | Lander problem: Gordon 2020 t <= 15, both LMS p = 2 families | DONE | `problems.tex` l.12-21 | Confirmed. |
| WP1.16 / R122 | §7 sentence: failures concern theorems using nonnegativity; McFarland's general form carries over, credit thesis via LMS 2014 §5 and Miller Thm 6; add miller25; thesis theorem number | DONE, one nit | `multipliers.tex` l.3-10, l.89-97; `refs.bib` l.402 `miller` | The thesis is cited without "Thm 6, p. 68" (open-items bib list asked for it); the text cites Miller Thm 6 instead. |
| WP1.17 | §10.6: scans partial, counts are lower bounds | DONE | `census.tex` l.231-232 | Confirmed. |
| WP1.18 | Christian-Shader credit for the lambda = 0 equality case | DONE | `counting.tex` l.50-52; `refs.bib` l.805 | Placed after `thm:parity`'s corollary, not at `thm:planar`. Confirmed. |
| WP1.19 | (27,14,5) on Z3 x Z9: Masselot first | DONE (in data) | `data/cases.tsv` N68 credit `masselot`; sentence removed from `ex:n464` (appA1-report part 3, "for the Introduction or the sources table") | Narrative credit, if wanted, is for the Introduction. |
| WP1.20 | Own exhaustive re-run of N51446, N53236 as an Experiment; label E | DONE | `experiments/E37`; `data/open/e-audit.tsv` l.462, 482 | N51446 is also in an approved Solution (with N60368), not yet in `solutions.md` (item 6). |
| WP1.21 | Batch: Wilbrink proof refuter; C95 macro; `ex:ruleR` stale sentence; rule P count; 276 vs 278; `thm:lineblocks` forward ref; 163 vs 162 | PARTLY | Wilbrink: the written-out proof is gone, `primeonce.tex` l.53-61 now says Pott's proof applies (a "carries over" claim, item 8 refuter). C95 count gone (`rem:wilbrinkquot` l.63). `ex:ruleR`, rule P count, forward ref: gone (s05/s08 reports). 276/278 and 162: macros | Remaining: the refuter check of the Wilbrink "carries over" sentence (handoff item 8); its sources `wilbrink`, `arasu-wilbrink` are secondary only (item 5). |
| WP2.1 | Johnson's 232 sets in Lean | DONE | `data/census/johnson_certified.tsv` (232 rows); `census.tex` l.61-63 `\ifJohnsonCertified` | keycheck re-run with these at the final night (item 9). |
| WP2.2 | Builds of the 52 open cases with Lean outside the root | PARTLY, PAUSED | handoff "Beside the paper": heavy lane stopped 2026-12-02 (N36257 rerun, QuotSplitRows.Part30, MFGRows 10/09/03); Klein3Rows 05-10, RigidRows 16/17; 20 heavy not feasible | Lean/compute. Paper: `method.tex` l.128 `\openLeanOutside`. |
| WP2.3 | Line tomography on the open Z_p^2 cases (E38) | OPEN | open-items: 17 rows generated, none built; 12 need a stronger reduction | Lean/compute. |
| WP2.4 | Theorem A orbit tests; remark | DONE (tests E35, remark); Lean OPEN | `multipliers.tex` l.395-411 `rem:johnsonA` with `\theoremAExcluded` | Lean lemma + 4 cases: HIGH on the Lean list. |
| WP2.5 | C113 E-pattern theorem | DONE in paper; Lean PARTLY | `technical.tex` `thm:epattern`; 4 cases approved (Solution pending, item 6); N341 row + 18/23 more cases open | Lean/compute. |
| WP2.6 | Ramified Turyn lemma in Lean (N10153, N33149) | OPEN | open-items Lean list | Low priority. |
| WP2.7 | C112 in Lean | OPEN | `lines.tex` l.167 `rem:c7c49` is Prop.† | Lean list priority 2. |
| WP2.8 | McFarland M-form | DONE | see WP1.16 | No Lean for P2 (decided). |
| WP2.9 | PDS lookup | DONE (lookup); N28227 approved; N28317 waits for a download | `scratch/pds-lookup/report.md` | Koval: no `refs.bib` entry yet; needed when N28227 enters (item 6). |
| WP2.10a/b, 2.11, 2.12 | C34, C58, C41; C78 G2, C57, C50, C54; doubling targets, N24175; C88/C76/C72 non-cyclic, C71 B rows | OPEN (C115 proved, R127; Lean open) | open-items Compute list; `prop:amnoncyclic` Prop.† `technical.tex` l.871 | Lean/compute. "One-minus-sign" sentence: DONE as `prob:oneminus` (`problems.tex` l.27-31). |
| WP2.13 | C62 out of P2; split stated in proved scope; §12 points to the follow-up | PARTLY | `prop:modqsplit` in proved scope (`technical.tex` l.425); no pointer in `problems.tex` | Pointer probably superseded by St12 (tasks are not problems); user to confirm. |
| WP2.14 | NL m = 7 in Lean | SUPERSEDED (skipped by decision) | - | - |
| WP4.1 | Gordon's stored sets: nothing in P2; tell Gordon | DEFERRED (release) | decision line "WP4.1 result" | Release contact. |
| WP4.2 | Johnson v1.0 credits | DONE | `data/census/johnson-v1.1.tsv`, `first_public` data (item 4) | - |
| WP4.3 | DS(4606): cite the commit e936aab | DONE | `refs.bib` l.786-790; `census.tex` l.234-243 | Confirmed. |
| WP4.4 | Hall wording in §1 and §6 (now §7) | PARTLY: §7 DONE, §1 DEFERRED (Introduction) | `multipliers.tex` l.3-10, `rem:johnsonA` | - |
| WP4.5 | Slice lemma credit wording | SUPERSEDED by the 2026-12-02 credit decision | `primeonce.tex` l.147 ("also in [4ndrxxs]") | "Found independently" narrative is for the Introduction. |
| WP4.6 | RDS(469, n, 208, lambda) sentence with its label | DONE | `census.tex` l.219-223 ("not formalized") | Also on the Gordon contact list (release). |
| WP4.7 | F15 "a rule's edge is a rich source": one sentence closing §10.2, marked heuristic | OPEN | not in `census.tex` §10.2 (l.24-63); no writer report carried it | Writing guide's "no counts" does not forbid a heuristic sentence; user may drop it. |
| WP4.8 | 4ndrxxs compiled; 21 cases as theirs, checked by us | PARTLY | compiled, R130 SURVIVES; census sub-class not yet in `census.py` | Handoff item 6. Also `method.tex` l.129 "We have not compiled the formal proofs ... of other sources" becomes false once the 21 enter. |
| WP4.9 | Untracked Lean files; generator scripts committed | UNCLEAR (repository) | not checked here (audit D covers the repository) | - |
| WP4.10b / R125 | DDG sentence in §10.6 with Panasenko-Shalaginov, Goryainov-Shalaginov | DONE | `census.tex` l.245-253; `refs.bib` l.823, 831 | `kabanov-shalaginov` (open-items bib list) has no entry and no citation; probably not needed. |
| WP4.10d | Release (Zenodo, co-author approach, cover email) | DEFERRED (release) | - | - |
| E6 objects | Record (601,225,9), (1289,484,20), (4201,2625,65) as objects and Lean-check | UNCLEAR | `prop:lehmer` is daggered; sets re-checked by direct correlation (handoff item 1) | Whether objects/Lean rows exist: not confirmed here (repository audit). |
| C114 / R126 | Signed-Lehmer as Prop.† in §9.4; bib lehmer53, Huczynska-Kalayci, Li-Momihara, Huczynska-Johnson | DONE, one bib nit | `constructions.tex` l.323-370; `refs.bib` l.815, 839, 845 | `huczynska-johnson` not in `refs.bib` and not cited (R123 asked to cite Lehmer "via Li-Momihara / Huczynska-Johnson"); probably fine since Li-Momihara and Huczynska-Kalayci are cited. |
| C115 / R127 | Non-cyclic Arasu-Ma | DONE in paper (Prop.†); Lean OPEN | `technical.tex` l.871 | Lean list priority 4. |
| R129 | thm:pds credit He-Wu (proof of Thm 5.3) besides Koval | DONE (He-Wu); Koval DEFERRED | `preliminaries.tex` l.141 | Koval enters with N28227 (item 6). |
| Solutions approved 2026-12-01 | 10 cases into `solutions.md` after Batch11.lean and a root build | OPEN | not in `solutions.md` (grep N28227: none) | Handoff item 6 (Lean + records), then baseline and numbers regenerate. |
| Audit 1a-1d | E records re-audit; reach scan as experiment; skipped rules on the 8 examples; Z110 re-run; scripts named in §11 | PARTLY | `data/open/e-audit.tsv` exists; `method.tex` l.137 names the scripts | The "only this criterion" examples: see evidence-log table. |
| §10 open points | Final night: timed build, axiom scan; numbers printed | DEFERRED (item 9) | `method.tex` l.93-95 states a lower bound | - |
| 47 float-enumerated cases | N now; exact re-run on the night list | OPEN (compute) | open-items | - |
| E34 / E26 / E28 | Q2 runs, E34's 12 undecided, E28's 10 pairs, Reviews of E26, E28, E32 | OPEN (compute, paused) | open-items; E26 pool stopped 2026-12-02 | - |
| CW(42,36) | Nothing new | SUPERSEDED | decision line | - |

### Candidate queue (the user, 2026-12-01 evening), with status today

| # | Candidate | Status |
|---|---|---|
| 1 | C115 in Lean (4-5 days, 5 cases) | OPEN (not started); now priority 4 on the 2026-12-02 Lean list |
| 2 | C113 step 2 continued (N341's split row; 23 remaining cases; full-criterion controls need node cap and caching) | PARTLY: check and soundness built; N341 row never ran (needs 9 GB free); 4 cases approved as a Solution |
| 3 | Remaining heavy builds (Klein3Rows 05-10, RigidRows 16/17) | OPEN, PAUSED (also N36257 rerun, QuotSplitRows.Part30, MFGRows 10/09/03) |
| 4 | C112 in Lean (3-6 days, 7 cases) | OPEN; priority 2 |
| 5 | Reviews of E26, E28 | OPEN (E26's pool stopped with two Q2 cases left) |
| 6 | C78 G2, C57 N38249, C50 N3079, C54 N10825 | OPEN |
| 7 | C34 (N8416, N8422), C58 (12 rows), C41 (larger multiplier group) | OPEN |
| 8 | Doubling targets, N24175 via an RDS in Z5 x Z60 | OPEN |
| new (2026-12-02) | Johnson's Theorem A key lemma + 4 cases (HIGH); `thm:lineblocks` in printed generality; small batch of 3 paper-only claims | OPEN (Lean list in handoff) |

## 2. source-check.md (all decided to go in; review-decisions "Source check")

| Item | What was to happen | Status | Where / evidence | Note |
|---|---|---|---|---|
| D1 | Section intro: "covering extended building sets" | DONE | `constructions.tex` l.3-5 | Confirmed. |
| D2 | `thm:transfer` heading with DJ Thm 2.4, Dillon §4 | SUPERSEDED | heading is now plain "transfer"; the credit moved into the paragraph `constructions.tex` l.89-100 (part (d) is the signed form of DJ Thm 2.4) | Part letters changed: old (c)(ii) is now (d). |
| D3 | Paragraph after `cor:transferbound`: DJ pp. 22-23, Thm 2.4, Thm 9.1; Dillon; DJ p. 24 contains the bound; "not opened" sentence out | DONE | `constructions.tex` l.89-100 | DJ Thm 9.1 not cited (optional detail); "ours" sentence removed by the credit rule. |
| D4 | credits.tsv `building-sets` row and the methods label "covering extended building sets" | DONE | `data/existence/credits.tsv` l.23; `build/existence-methods.tex` l.23 | `searches.tex` l.101 still says "signed building sets" without defining the short name (D4 allowed defining it once). Nit. |
| Dl1 | Dillon goes dihedral -> abelian, not abelian -> abelian | DONE | `constructions.tex` l.95-96 | - |
| Dl2 | "Dillon's trick" sentence in `sec:setsfound` | SUPERSEDED | the sentence left with the methods table (`census.tex` §10.3) | - |
| A1 | Doubling credit: mentioned by Arasu-Dillon, stated by ALMNR Thm 2.3 | DONE in text; PARTLY in data | `constructions.tex` l.263-266 | `data/existence/credits.tsv` l.19 (row `doubling`, printed in `tab:credits`) still lacks "mentioned by Arasu and Dillon". |
| A2 | "we quote the first from the second, not having opened it" out | DONE | `constructions.tex` l.264-266 | - |
| A3 | Join's even branch = ALMNR Type II, cite almnr06 Thm 2.3 and p. 114 | SUPERSEDED | the sentence is gone from App. A (no "Type II" in the text); `almnr` (FFA) stays uncited in `refs.bib` l.448 | `almnr` is on the handoff's list of ten uncited entries kept for the Introduction. |
| A4 | refs.bib almnr06 note removed | DONE | `refs.bib` | - |
| F1 | FLSS credit: proof of Thm 5.1, Rem 5.2 | DONE | `characters.tex` l.307 | - |
| X1 | FMX §4.3 is the O35/O36 series; first public FMX | DONE | `constructions.tex` l.311-319; `credits.tsv` l.22; `data/census/literature.tsv` N3486, N11650 = fmx 2016; `tables.tex` l.29-30 | - |
| X2 | O34 (79,61,38) in FMX Table 1 | DONE | `credits.tsv` l.7 `fmx-79`; `literature.tsv` N1164; `tables.tex` l.29 | - |
| X3 | (399,313,192) in FMX Table 1 | DONE | `literature.tsv` N44153; `tables.tex` l.30-31 | - |
| X4 | Seven FMX sets: first public FMX, not Johnson | DONE | `literature.tsv` (handoff item 4: `\johnsonFirst` -7) | - |
| X5 | Method label "FMX 2016" | DONE in print; nit in data | printed label `Three-valued Gauss periods~\cite{fmx}`; the internal key in `existence.py` l.54 and `methods.tsv` still says "FMX 2015" | Not printed. |
| G1 | gordon20 Lemma 1 as "cf." | DONE | `multipliers.tex` l.421; `technical.tex` l.558 | - |
| G2 | Orbit-pair counts: Arasu 1989, general form gordon20 Thm 2 | DONE | `multipliers.tex` l.455 | - |
| G3 | (optional) gordon-ds-db title "La Jolla Difference Set Repository" | OPEN (optional) | `refs.bib` l.788 title unchanged | Source-check itself left it unchanged. |
| Pott §1.1, Thm 2.2.12, Lemma 1.1.12 | RDS definition and Bose construction with the projection lemma | DONE | `constructions.tex` l.144, 168-173 | - |
| Pott §5.2 / p. 125 | Pointer for the 2 \|\| n, 3 \|\| n planar results | SUPERSEDED | the sentence left with `rem:planar` (appA1-report part 3) | - |
| Pott Prop 6.3.6 | Precise pointer for the unramified case | DONE | `primeonce.tex` l.54, 146 | - |
| P0 | `res:modq` heading: Pott §6.3 p. 160, not Prop 1.2.16; Wilbrink proof follows Pott 6.3.6 | DONE | `primeonce.tex` l.17, 54-56 | - |
| P1 | Turyn's G/P passage credited at the divided contraction | DONE | `characters.tex` l.303-307 | - |
| P2 | `rem:defect`: ADJ's identity and bound for Hadamard sets | DONE | `characters.tex` l.403 | adj95 itself not read (content via Pott). |
| P3 | Rule B: cf. Pott Thm 2.4.12 (ADJ) | DONE | `technical.tex` l.326-327 | - |
| P4 | (optional) Ma's lemma via Pott Cor 1.2.14; Turyn step via Lemma 1.2.15 | DONE | `characters.tex` l.16, 187 | - |
| P5 | Not a fix | - | - | - |
| Lander (§8) | Nothing checkable; Lander §4.4 for the user | OPEN (user) | handoff item 5 (sources never read) | - |
| refs.bib changes | fmx journal; almnr06 note; dillon85; flss; adj95, arasu89 added | DONE | adj95 and arasu89 are now cited | - |

## 3. evidence-log.md (audit 1a-1d; its B2 wording list)

| Item | What was to happen | Status | Where / evidence | Note |
|---|---|---|---|---|
| 1a | E labels traced; 65 downgraded; per-case `e-audit.tsv` | DONE (data) | `data/open/e-audit.tsv`; macros in `build/numbers_open.tex` | The 47 float-enumerated cases stay N until an exact re-run (open compute item). |
| 1b / E26-E27 | Reach scan recorded; examples run | DONE (records) | `experiments/E26`, `E27` | E26 completion pool stopped 2026-12-02 (Q2 on two cases left); runs.tsv committed. |
| 1c / E28 | Z110 sets and gaps | DONE (records) | `experiments/E28/README.md`: 0 KILL; 10 undecided pairs + 4 Q2 timeouts | See B2-10. |
| 1d | Scripts classified; computations as experiments E29-E33 | DONE | `method.tex` l.134-140 | - |
| B2-1 | §11 availability: name experiments and `e-audit.tsv` | DONE | `method.tex` l.137-140 | Experiments not listed by number (style). |
| B2-2 | Searches appendix: E traced; float lists count as float | DONE | `searches.tex` l.115-123 | - |
| B2-3 | N1038 label in `tab:smallest` | SUPERSEDED | N1038 (75,53,22) is not among the 15 smallest (`build/tab-smallest-open.tex`) | Its data label is N (`searches.tsv` l.54). |
| B2-4 | One "computed, E26/E27" label for every only-it sentence | SUPERSEDED | the "only this criterion" sentences left the text (s05-report; open-items 2026-12-02 06:40) | `tables.tex` l.15-16 labels the reach columns "computed, not formally verified". |
| B2-5 | ex:parity: (11,9,4) false, use (43,37,2) | SUPERSEDED | `counting.tex` l.54-57: `ex:parity` is now (47,41,20) in Z47, with no "only" claim | Confirmed. |
| B2-6 | ex:complement, ex:halving, ex:cube, ex:inertia exact | DONE (no claim left needing a label) | - | - |
| B2-7 | ex:sylow: (275,126,1) wording | SUPERSEDED | `ex:sylow` is now (112,84,20) (appA-carry) and makes no smallest claim | - |
| B2-8 | ex:ruleP: drop the false "only rule P" sentence | SUPERSEDED | sentence gone (s05-report l.25) | Q2 on N839, N851 still unrun; nothing in the text depends on it. |
| B2-9 | ex:ruleR: "no other criterion" false | SUPERSEDED | sentence gone | - |
| B2-10 | "rules out none of the 650 cases that have a set": caveat until E28 gaps | PARTLY | `tables.tex` l.12-14 states it flatly | E28 gaps ran: 0 KILL, but 10 (case, rule) pairs and E27's 4 Q2 timeouts are undecided. A clause ("where the test finished") is missing. Also the "Only it" column counts complete scans only; where a second rule's run stayed undecided it is an upper bound (E26 README l.68), and the table note does not say so. |
| B2-11 | `\noLossExists` with E29 | SUPERSEDED | macro defined (`build/numbers.tex` l.22) but not used in any section | - |
| B2-12 | Transfer counts 330, 116 cite E31 | SUPERSEDED | counts not printed | - |
| B2-13 | Worked case: cost estimate labelled or recorded | SUPERSEDED | `\wkCertHours`, `\openExhCert*` not used in the text | - |
| B2-14 | Name E32 where the second engines are named; one-engine caveat (R128) | DONE in substance | `searches.tex` l.121-123 (one-program caveat) | E32 still has no Review (open: E32 Review, open-items). |
| B2-15 | WP1.17 clause | DONE | `census.tex` l.231-232 | - |
| E30 | R101's PDS search, controls and the six groups | DONE | `experiments/E30/README.md`: all jobs done, 0 PDS | Backs `tables.tex` l.33-35. |

## 4. support-audit.md (U items, P items and list L, unread sources, mismatches)

| Item | What was to happen | Status | Where / evidence | Note |
|---|---|---|---|---|
| U1 | Lander: Gordon 2020 instead of "no later progress" | DONE | `problems.tex` l.16-17 | = WP1.15. |
| U2 | "Only this criterion" claims labelled or fixed | SUPERSEDED | the claims left the text | See evidence-log B2-4 to B2-9. |
| U3 | "none of the 650 cases with a set" | PARTLY | `tables.tex` l.12-14 | E28 ran (0 KILL) but 14 runs undecided; no caveat. Same as B2-10. |
| U4 | §10.5: "Ma's congruences have solutions on these cases": label and point to the computation | PARTLY | `census.tex` l.155-157 now says "a computation shows"; no record named | The computation (typology.py?) is not named and has no experiment record; style forbids experiment numbers, but the claim is unlabelled as computed-not-verified. |
| U5 | "Eades' proof as given by Seberry" | DONE (removed) | `counting.tex` l.28-31 | - |
| U6 | `thm:cube` sharpness: print the two checks | DONE | `characters.tex` l.599-601 | - |
| U7 | Cite the twin prime power difference set | DONE | `method.tex` l.100 (`pott` Result 2.1.9) | - |
| U8 | CW(195,100) from CW(65,25): not "halving" | DONE | `characters.tex` l.251-253 (Cor. `thm:descent` with m = 2) | - |
| U9 | Cost statements softened | DONE (removed) | s10-report row 47 | - |
| U10 | Footnote items: §5 rule P summary hypotheses; `prop:spike` Tan citation; intro bullet pointer; "each criterion proved once for every finite abelian group" | DONE except the Introduction | `primeonce.tex` l.7-9 (p does not divide w is implied by w <= p-2); `method.tex` l.45 "proved once, in general" | `introduction.tex` l.57 still says "Each nonexistence criterion is proved once in Lean for every finite abelian group" (App. A has per-group criteria). DEFERRED to the Introduction (C11). |
| P1 / list L | `rem:c7c49` (C112) | DEFERRED (Lean) | Prop.† `lines.tex` l.167; `method.tex` l.120-126 | Lean list priority 2. |
| P2 | `rem:localglobal` (a): pairs of quotients add a kill only if K1 cap K2 = 0 and K1 + K2 != G | PARTLY | stated as fact, unnumbered, in `census.tex` l.195-199; not formalized, not marked | Neither on the Lean list nor marked "proved on paper". For the user: mark, number with a dagger, or keep as prose. Its count `\localGlobalCases` is a computed claim without a named record. |
| P3 | `rem:sliceh` (slice congruences over Z[zeta_h]) | DONE (decision 2026-12-02) | `primeonce.tex` l.139 one sentence | No Lean for this paper (decided). |
| P4 | `rem:defect` | DONE | Lemma `characters.tex` l.378 (identity formalized); bound is derived prose l.396-402 | - |
| P5 | `rem:planar` general form | DEFERRED (Lean, low) | reduced to one sentence `technical.tex` l.28; general claim removed | On the Lean list as the "three small paper-only claims" batch (review-decisions, end). |
| P6 | `rem:pdsconverse` (plus set is a PDS) | DEFERRED (Lean, low) | claim removed from the text (appA1-report part 3) | Same batch. |
| P7 | `rem:smallexp` side notes | DEFERRED (Lean, low) | remark deleted (s04-report l.109) | Same batch. |
| P8 | `rem:leungschmidtAB` derivation | DONE (removed) | appA2-report l.36 | - |
| P9 | `prop:divided`'s cyclic-Sylow corollary (p \| lambda) | DONE | `characters.tex` l.303-304, one-line proof inline | Not formalized as stated; it is a direct specialization. |
| P10 | §12 Lander argument (even fibres empty the family) | DONE | `problems.tex` l.17-21, via Lemma `rem:fold` | - |
| List L leftovers | Items now in Lean come off list L; Lean-backed remarks become statements | DONE | `rem:fold` Lemma, `rem:parity` Corollary, `prop:sc2` Proposition, `ex:ma-noncyclic`; index rows present | - |
| Mismatch: "not in Lean" labels | `rem:fold`, (9,8,-1), `rem:sc2`, `rem:smallexp`; unlabelled `rem:parity`, `rem:halving` | DONE | En2 applied (appA1/appA2 reports); index rows for `rem:parity`, `thm:halving` | - |
| Mismatch: statements vs Lean | `prop:divided` part 1 form; `thm:lineblocks` hypotheses; `thm:planar` extra gcd hypothesis | PARTLY | `thm:lineblocks` now has a dagger and an index note (`appendix.tex` l.95) | `prop:divided` and `thm:planar` comparisons are for the refuter pass (handoff item 8). `thm:lineblocks` in the printed generality is on the Lean list (priority 3). |
| Mismatch: numbered statements with no index row | `thm:main`, `res:onezero`, the examples | DONE | `appendix.tex` has rows for all of them | `rem:johnsonA` has no row; handoff item 1 asked for one ("prop:lehmer and rem:johnsonA in the index"). |
| Unread sources (section 3 of the audit) | Read or remove ("read or removed", Cv7) | DEFERRED (user, item 5) | `drafts/item5-sources.md` lists them with DOIs (e.g. AJMP Thm 1.1 at `technical.tex` l.85, `counting.tex` l.115). Ebert 1985, flagged by the audit, has since been opened (`refs.bib` l.761 comment, 2026-12-01), so `constructions.tex` l.113 is backed | The user decides: fetch, or accept "see" citations for classics. |
| Ten uncited bib entries | almnr, dissett, gordon-26, hall47, jedwab-li, kohnert, mcfarland-ma90, mcfarland-rice, mcfarland89, polhill08 | DEFERRED (Introduction) | handoff item 4 | Remove those the Introduction does not use. |

## 5. findings.md (F1-F25) and night1-results.md

Findings were a draft for the user; their placement is in `placement.md` (decision 6's "discussion" lost its home;
F15 got WP4.7). Body status only; the Introduction's use of them is C11.

| Item | What was to happen | Status | Where / evidence | Note |
|---|---|---|---|---|
| F1 | Multiplier conjecture and Hall's First MT fail; only McFarland survives | DONE | `multipliers.tex` §7.2 (`ex:fmt`, `ex:smt`, `ex:multconj`) | Intro mention DEFERRED. |
| F2 | No CW(195,100) | DONE | `characters.tex` `thm:cw195`; `census.tex` l.217-218 | - |
| F3 | What carries over; G - D with mu' | DONE in body | `multipliers.tex` l.3-10, §7.4 | Transfer overview table `drafts/fix/intro-material.tex` DEFERRED to the Introduction. |
| F4 | Ma's lemma needs a cyclic Sylow; (9,8,-1); no-loss count | DONE (count SUPERSEDED) | `ex:ma-noncyclic`, `prob:ma` | `\noLossExists` no longer printed. |
| F5, F6, F8, F13, F14 | Slice congruences and consequences; inertia theorem; Sylow and cube; counting; halving and doubling | DONE | §5, §6, §4, §3, §4/§9 | - |
| F7 | Johnsen: parity part carries over, counting conditions fail | DONE | `multipliers.tex` l.227-270 | - |
| F9 | Global argument; pairs of quotients too weak | DONE, see P2 | `census.tex` l.195-203 | The pair claim is unmarked paper-only (support-audit P2). |
| F10 | Why the cases stay open (types) | DONE | `census.tex` l.139-162, `tab:opentypes` | - |
| F11 | ~83% of nonexistence results are classical tools | DEFERRED (Introduction) or dropped | not in the body | User/C11 decides. |
| F12 | Reach is not necessity (reach, only-it) | DONE | `tables.tex` §C.1, `tab:reach` | See B2-10 on "Only it" as an upper bound. |
| F15 | A rule's edge is a rich source | OPEN | = WP4.7 | - |
| F16 | New sets all genuinely signed; mostly trivial multiplier group | DONE | `census.tex` l.67-71; `build/existence-nonmult.tex` in §7 | - |
| F17 | Transfer reaches no open case (330 other cases) | SUPERSEDED | removed with the counts (s09-report part 3 "Counts"); frozen `constructions.tex` l.96-97 | Could return as one Introduction clause; not required. |
| F18 | Existence frontier; NL family open from m = 7 | DONE / SUPERSEDED | `census.tex` l.159-162; `rem:nl` now covers all m >= 3 (Polhill) | - |
| F19 | Searches on open cases; worked case | DONE | `searches.tex` §B.3; `census.tex` l.184-193 | - |
| F20 | Corrections; agreement with v2.0 | DONE | `census.tex` §10.4 | - |
| F21 | What Lean proves; three kinds of claim | DONE | `method.tex` l.34-42 | - |
| F22 | Tool errors caught (Lean and reviews) | PARTLY / SUPERSEDED | `method.tex` l.97-105 (two Lean-caught errors); the frozen sentence on review-caught errors (frozen `method.tex` l.124-126) is gone | Inferred: removed in the trim; no report line found. |
| F23 | Cost and limits | DONE | `method.tex` l.88-95 (macros); final timed build DEFERRED (item 9) | - |
| F24 | Beyond SDS (Butson etc.) | SUPERSEDED | decision 2026-12-02: "no claim on Butson matrices" | - |
| F25 | Spike rule contains an open LMS case | DONE | `problems.tex` `prob:lander` | - |
| N1 E30 | C4^3 and bf on C2 x C4 x C8 | DONE | `experiments/E30/README.md` | - |
| N1 E35 | Theorem A orbit tests; 4 cases | DONE (remark), Lean OPEN | `rem:johnsonA`, `\theoremAExcluded` = 4 | N33766 rests on one engine (night1, agent 4); the remark says "would exclude", fine. |
| N1 E36 / R125 | DDG sentence | DONE | `census.tex` l.245-253 | - |
| N1 E37 | N51446, N53236 exhaustive by two engines | DONE | `e-audit.tsv` | - |
| N1 objects O529-O532 | N28227 set; (601,225,9), (1289,484,20), (4201,2625,65) in Lean | DONE (O530-O532 in root, index row `appendix.tex` l.110); N28227 OPEN (Solution) | `lean/SignedDifferenceSets.lean` l.1824-1826 | N28227 waits for item 6 (with Koval's bib entry). |
| N1 generator fixes, KleinJoinRows Part05/16, JoinCosetRows 36/37 | Built and in the root; 5 new cases | OPEN (records) | approved as Solutions 2026-12-01 evening; not in `solutions.md` | Item 6. |
| N1 E34 | 35 of 47 float cases back to E; 12 undecided | DONE (data); 12 OPEN | `e-audit.tsv`; open-items | Compute. |
| N1 E26 completion | Second criterion on single-criterion cases | PARTLY (pool stopped) | `experiments/E26/complete/` | "Only it" counts complete scans only (see B2-10). |
| N1 Q2 runs | Q2 on N785, N789, N839, N851 | PARTLY | N789 (2026-12-01) and N785 (2026-12-02, `experiments/E27/night_q2b.tsv`) excluded; N839, N851 not run | No text depends on them (the ex:ruleP sentence left). |
| N1 signed-Lehmer | Claim C114, Prop.† | DONE | `constructions.tex` l.323-370 | Three family members are probable primes only; the text names only proved ones (601, 1289, 87641, 4201). |
| N1 C113 Lean | E-only end built, 4 cases; step 2 built, N341 row queued | PARTLY | `thm:epattern` in App. A; index row has "---" for rows | Rows enter with item 6; N341 and 18 more need the build (Lean list). |
| N1 C88 bundle (C115) | Non-cyclic Arasu-Ma, 5 cases | DONE in paper (Prop.†); Lean OPEN | `technical.tex` l.871; `method.tex` l.120-126 | - |
| N1 E38 line tomography | 17 rows generated, none built; 12 need a stronger reduction | OPEN (Lean/compute) | open-items | Nothing in the paper depends on it. |
| N1 4ndrxxs / R130 | 21 cases into the census sub-class "formal proof elsewhere, compiled here" | OPEN | `census.py` has no sub-class; `census.tex` l.125-127 and `tables.tex` l.46-47, `method.tex` l.129-130 say "which we have not compiled" | Handoff item 6. These three sentences become false when the sub-class lands; `tab:state` row for 4ndrxxs too. |

## 6. completeness.md, completeness-a.md, completeness-b.md: items marked for action and not covered above

| Item | What was to happen | Status | Where / evidence | Note |
|---|---|---|---|---|
| completeness.md WP1 "§10 material" | Halfrows leaf-count check; size statistics; case statements vs keys | DONE | `method.tex` l.88-118 | - |
| completeness.md WP5 C10 | Index lacks `res:onezero` | DONE | `appendix.tex` row present | - |
| completeness.md WP5 credit checks | FLSS number; C106; Leung-Schmidt Result 2.5; He-Wu Thm 3.2; `thm:rigid` wording; rule B folklore | DONE | FLSS `characters.tex` l.307; `fielddescent.tex` l.110; `census.tex` l.146; rule B `technical.tex` l.326 | Priority words ("ours") removed by the rewrite's credit rule. |
| The fold's credit | Find the first source of the fold (Arasu-Dillon 1999 suspected) | OPEN (user: source to fetch) | `preliminaries.tex` l.115-135 cites only the RDS analogues (Pott Lemma 3.3.1, ALMNR Thm 2.1); open-items "Sources to fetch" | - |
| completeness-b cat. 1 item 4 | Sentence on Gordon's failing stored sets | SUPERSEDED | WP4.1 result: nothing in P2; one line to Gordon at release | - |
| completeness-b cat. 1 item 9 | DS(4606) search and the twins' integer program as Experiments | DONE | `experiments/E23`, `E24` | - |
| completeness-a C35 / I22 / I23 / C5 negatives | see WP1.13 | OPEN | section 1 | - |
| completeness-a I20 | Recount the 163 "Ma at equality" rows before any mention | SUPERSEDED | no mention in the text | - |
| completeness-a C12 | NL m = 7 member in Lean | SUPERSEDED (WP2.14 skipped) | - | - |

## 7. Summary: everything not DONE or SUPERSEDED

Rough counts over all rows above: DONE about 105, SUPERSEDED about 22, PARTLY about 16, OPEN about 29 (9 of them the
candidate queue), DEFERRED about 10, UNCLEAR 2.

### (a) For the paper's text now
1. WP1.13, five negative clauses never written: plain-contraction counting excludes nothing (I22); level-by-level
   tomography on Z_{p^a} x Z_p excludes nothing (I23); field descent at p = 2 needs 8 \| d (C35, after Cor. 6.3);
   the limits of the mod-q split (C47, after `prop:modqsplit`); sharpness p^j = 2c by the (v,v,v-4) sets (C5, after
   Cor. `thm:ma`). Or the user drops them.
2. WP4.7 / F15: the heuristic sentence closing §10.2, or the user drops it.
3. `tables.tex` l.12-14: "rules out none of the 650 cases with a set" needs "where the test finished" (14 runs
   undecided, E28 and E27); the "Only it" column of `tab:reach` is an upper bound where a second rule's run stayed
   undecided; its note does not say so.
4. `census.tex` l.155-157: "a computation shows" (Ma's congruences solvable): unlabelled computed claim, no record.
5. `census.tex` l.195-199: the pairs-of-quotients claim is paper-only and unmarked (support-audit P2).
6. Small: `rem:johnsonA` has no index row (handoff item 1 asked for it); `credits.tsv` row `doubling` lacks the
   Arasu-Dillon mention (A1); `searches.tex` l.101 "signed building sets" undefined short name (D4); `constructions.tex`
   l.274 says App. B "lists" the doubling cases (it counts them); McFarland thesis without "Thm 6, p. 68" (optional).

### (b) Deferred to the Introduction (C11)
WP4.4's Hall wording in §1; the transfer overview table (`drafts/fix/intro-material.tex`); `introduction.tex` l.57
"every criterion proved once for every finite abelian group" (overstated); priority and "found independently"
narratives (Masselot's (27,14,5), 4ndrxxs' slice case, Gokanakonda); F11 (classical-tools share) if wanted; the ten
uncited bib entries to use or delete.

### (c) Lean or compute
Johnson's Theorem A key lemma + 4 cases (HIGH); C112 (Z7 x Z49); `thm:lineblocks` in printed generality; C115; C113
rows (N341 + 18 + N27293/4); the three small paper-only claims (planar general form, plus-set PDS, smallexp notes);
ramified Turyn lemma; heavy builds (N36257, QuotSplitRows.Part30, MFGRows 10/09/03, Klein3Rows 05-10, RigidRows 16/17);
E38 line tomography (17 rows); E34's 12 undecided; Q2 on N839, N851; E26 completion; Reviews of E26, E28, E32;
C78 G2, C57, C50, C54, C71 B rows; C34, C58, C41; doubling targets, N24175; the 47 float cases' exact re-run.
Item 6 (records + Lean): the ten approved cases into `solutions.md` after Batch11.lean and a root build; 4ndrxxs'
21 cases into the census sub-class (then `census.tex` l.125-127, `tables.tex` l.46-47, `method.tex` l.129-130 change);
N28227 with a `refs.bib` entry for Koval; new baseline. Item 8: refuter checks (Wilbrink "carries over", `prop:divided`
part 1 and `thm:planar` against Lean). Item 9: final timed build and axiom scan.

### (d) For the user to decide
WP1.10 (a sentence on the PDS targets: 2 exist, 43 not, 13 unknown); WP2.13 (pointer to the C62 follow-up, likely
dropped by St12); whether WP1.13's five clauses and F15 go in; the fold's first source (Arasu-Dillon 1999) and the
other unread sources (handoff item 5, `drafts/item5-sources.md`; Lander §4.4); N28317 (download); optional G3 bib title.

### (e) Release
Gordon: the v1.2 stored sets, RDS(469), the 14 corrections, cross tables, co-authorship; Johnson, Masselot,
Gokanakonda, 4ndrxxs contacts; Zenodo, venue, push, merge (WP4.1, WP4.10d).

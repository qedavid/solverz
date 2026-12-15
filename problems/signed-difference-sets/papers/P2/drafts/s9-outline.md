# §9 "Census and open cases": outline for review (C8, before any text)

2026-11-30. Outline only: no paper text is written and nothing in `sections/` changes until the user has reviewed this.
Sources read: frame.md (all, incl. the "§9 decisions" of 2026-11-30), sections/tables.tex, sections/open.tex,
drafts/open.tex, drafts/constructions-gordon-for-s9.tex, sections/method.tex, drafts/method.tex, the introduction,
figures/open.tex, figures/sieve.tex, build/{numbers,sieve,existence,figures}.tex, data/{reach,sieve}.tsv,
data/existence/first_public.tsv, data/open/, data/gordon-0363d5b.tsv, R104, R107, R110, R112, R113, R114, R116, R117,
R118, R119 (+ its TSVs), R120, scratch/xcheck-rs (progress, out/, out3/, out5/), scratch/crosstables2/stage2/progress.md,
the stage-0 hits summary, drafts/literature-sweep-2026-11-30.md, drafts/credit-fix-log.md, corrections.md, solutions.md,
claims C31, C107, C111, C112 (via R116), Gordon's sds.json at 0363d5b (main folder copy).

`build/` is current: built 18:27 by latexmk, after the last data change (the scripts' inputs at the baseline tag
`signed-difference-sets/p2-baseline-4` have not changed since). Not rerun. `drafts/numbers_open.py` was run as a test:
it stops ("typology.tsv does not list exactly the open cases at the baseline"), so every number of the old open
section is stale (see Inconsistencies, I1).

## How to read this

**Labels**, one per claim, as the paper will print them:

| Label | Meaning (plain) | Printed wording |
|---|---|---|
| **L** | a Lean theorem, checked by the kernel | (no label; "Lean" where it helps) |
| **R** | a published result, used as stated | "Result (Author [ref])" |
| **P** | proved on paper, reviewed by a refuter, not in Lean | "proved on paper" |
| **E** | computed; the search is complete | "an exhaustive computer search finds none; not checked in Lean" |
| **N** | computed; the search is not complete | "our search found none, but we have no proof that none exists" |
| **C2** | computed by two independent programs; the criterion itself is Lean | "a computational proof: the criterion is a Lean theorem, its hypotheses were checked by two independent programs, not in Lean" (new label, decision D7) |
| **X** | claimed by others; we checked it | "found by [X]; checked here (Lean / by an independent program)" |
| **O** | claimed by others; public evidence we did not check | "claimed in [X] (Lean there, not built here)" / "(a replay script there, not run here)" |
| **O0** | claimed by others; no public evidence | "claimed in [X], with no public proof" |

**Numbers** carry their current value and their source. ⚑ = no generating source yet (a number the paper must not type).

**Proposed structure change** (explained under "Structure"): the open cases move up to 9.2 and "Beyond signed
difference sets" becomes 9.3. If the user keeps the frame's order, only the numbering changes.

---

## Structure

```
9   Census and open cases                       ≈ 12.5 pp as sketched (frame: ≈ 6; see D1)
9.1 The census                                   ≈ 6.5 pp  (of it the combined reach table ≈ 2.5 pp)
    (a) Gordon's table: versions, cases, normal forms
    (b) The sieve: Figure fig:sieve + Table tab:reach (all families)
    (c) The flow 22,459 → 3,330 (the bottom of the waterfall; no table of its own)
    (d) Corrections (Table tab:corrections; Result res:onezero = C107)
    (e) Gordon's update (105 agreeing cases)
    (f) The state of the table (Table tab:state; Table tab:smallest; the per-case data file)
9.2 The open cases                               ≈ 3.8 pp
    (a) By type (Table tab:opentypes)
    (b) Our searches (the labels E and N)
    (c) A worked case: (45,33,2)
    (d) Local versus global (Remark, C111)
    (e) Seven cases on Z7 × Z49 (Remark, C112, proved on paper, not counted)
    (f) Open problems
9.3 Beyond signed difference sets                ≈ 2.2 pp
    (a) CW(195,100) (Theorem thm:cw195, Lean)
    (b) Other tables: computational proofs (Table tab:crosstables)
    (c) The Lander case DS(4606,1536,512)
    (d) Where the code and the hit lists are (experiments E20–E23, proposed)
```

Why the reorder: 9.1(f) ends with the open cases by source and the smallest open cases; 9.2 continues with exactly those
cases (type, searches, the worked case). "Beyond" is about other tables and reads best last, as an outlook, next to the
open problems it shares (the Lander case). Frame's other changes, kept: `tab:settled` (old tables.tex) is dropped — the
combined reach table carries its counts per criterion; "Results by criterion" (old §-title) and the five reach tables
of §3–§7 go.

Two more structural notes:
- The NL question of the old open section is closed in print (Polhill 2009, R117) and already stated as `rem:nl` in §8.
  §9 drops it (no open problem, no sentence). frame.md's "§9's open NL question is answered" holds; the answer is not ours.
- The Lean side of "normal forms" (how a key becomes `Grp ms`, the transcription check) stays in §10 (`sec:method-db`);
  §9.1(a) keeps only what a reader needs to read a case: key format and the counting unit.

---

## 9.1 The census

### (a) Gordon's table

**Purpose.** Say what a "case" is and which table version every count refers to, so a reader can recount.

**Content.**
- The repository: for each admissible (v, k, λ) in its range and each abelian group of order v, the status Yes / All /
  No / Open (plain: does a signed difference set exist on this group).
- Version 1.2 (`sds.json` at e3bf810, 2026-04-24): the version all our counts start from: 70,543 cases, 67,823 Open.
- Version 2.0 (`0363d5b`, 2026-11-12, "Final update to SDS dataset"): includes He–Wu's results and Gordon's own searches
  and constructions; 22,325 Open. Range: 5 ≤ v ≤ 883, λ ∈ [−1, 454] (from the inventory; ⚑ check against Gordon's README
  before printing).
- Counting unit: a case is (v, k, λ) with one group, written by invariant factors, key `SDS(45,33,2,[3,15])` =
  Z₃ × Z₁₅. All counts are cases, not parameter triples (3,330 open cases are 1,774 triples ⚑).
- Normal forms used throughout (one sentence each): s = ΣD ≥ 0 (replace D by −D); a translate may be fixed
  (Result `lem:translate`); groups by invariant factors (the version-2.0 rename [5,95] → [5,5,19] is the same group).
- He and Wu settled 45,364 of the 67,823, leaving 22,459: "open after He and Wu", the start of the waterfall.
- Pointer: the Lean statement of a case and the transcription check are in §10.

**Numbers.**

| Printed | Value | Source |
|---|---|---|
| cases in v1.2 | 70,543 | `\tableRows` (numbers.py) |
| Open in v1.2 | 67,823 | `\sourceOpen` |
| v1.2 No / Yes / All | 2,574 / 87 / 59 | ⚑ (instances.csv `source` column; no macro) |
| settled by He–Wu | 45,364 | `\heWuSettled` |
| open after He–Wu | 22,459 | `\openAfterHeWu` |
| Open in v2.0 | 22,325 | ⚑ (sds.json @0363d5b; P2 has only `data/gordon-0363d5b.tsv`, 105 rows) |
| v2.0 No / Yes / All | 48,042 / 124 / 52 | ⚑ (same) |
| range of v, λ | 5–883, −1–454 | ⚑ (inventory.md; check README) |
| triples among the open cases | 1,774 | ⚑ (my count) |

**Tables/figures.** None.

**Credit sentences (draft, exact).**
- "Gordon's La Jolla Signed Difference Set Repository~\cite{gordon-db} lists, for each admissible parameter set
  $(v,k,\lambda)$ in its range and each abelian group of order $v$, whether a signed difference set exists, does not
  exist, or is open. We count from its version~1.2 (file \texttt{sds.json} at commit \texttt{e3bf810}, 24 April 2026):
  \tableRows{} cases, \sourceOpen{} of them open. He and Wu~\cite{he-wu} settled \heWuSettled{} of these with four general
  obstructions and three constructions, leaving \openAfterHeWu{} open; we call these the cases open after He and Wu.
  Version~2.0 (commit \texttt{0363d5b}, 12 November 2026)~\cite{gordon-db-0363d5b} includes their results and Gordon's
  own searches and lists \gordonVtwoOpen{} cases as open."

**Labels.** Table facts: data (no label). He–Wu's count: R (their theorems; our count of rows their evidence marks).

### (b) The sieve

**Purpose.** Credit every settled case once, to the first method family that settles it, and show each criterion's
reach (how far it goes beyond the cases it is credited with).

**Content.**
- Rule of the sieve (plain: the cases go through the families in the paper's order; a case stops at the first family
  that kills it): order §3 → §4 → §5 → §6 → §7 → App. C (direct search) → §8; a family "kills" a case if its Lean
  certificate is in the family or a complete reach scan of one of its criteria kills it; sets go to §8.
- Figure `fig:sieve` (waterfall) with the flow; Table `tab:reach` (combined) beside it.
- How many credits rest on a scan vs on the Lean certificate's own family: `\sieveByScan` by a scan (of them
  `\sieveScanEarlier` in a family before the certificate's), `\sieveLeanOnly` by the certificate alone, `\sieveLeanUntested`
  of these where the criterion has no scan test.
- The reach is computed, not Lean: each scan reproduces every case its criterion settles in Lean (one exception, marked)
  and fires on none of the `\tableExists` cases with a set.
- One sentence on Baumert's spectral search (C52; from moved-from-s2.tex) as a search of App. C, with its row in the table.

**Numbers.**

| Printed | Value | Source |
|---|---|---|
| per family settled / left: §3 | 808 / 21,651 | `\sieveCounting`, `\sieveLeftCounting` (sieve.py) |
| §4 | 10,762 / 10,889 | `\sieveCharacters`, `\sieveLeftCharacters` |
| §5 | 771 / 10,118 | `\sievePrimeOnce`, `\sieveLeftPrimeOnce` |
| §6 | 5,686 / 4,432 | `\sieveDescent`, `\sieveLeftDescent` |
| §7 | 573 / 3,859 | `\sieveLines`, `\sieveLeftLines` |
| App. C | 5 / 3,854 | `\sieveSearch`, `\sieveLeftSearch` |
| §8 | 481 / 3,373 | `\sieveConstructions`, `\sieveLeftConstructions` |
| ours in all | 19,086 (18,605 none, 481 sets), 85.0 % | `\ourRows`, `\ourNone`, `\ourExists`, `\ourShare` |
| credited by a scan / earlier family | 12,949 / 968 | `\sieveByScan`, `\sieveScanEarlier` |
| by the certificate alone / no scan test | 5,656 / 5,650 | `\sieveLeanOnly`, `\sieveLeanUntested` |
| cases with no set / with a set (reach legend) | 66,563 / 650 | `\tableNone`, `\tableExists` |
| per criterion: Settled, Reach, Only it | e.g. Turyn 6,073 / 10,469 / 0 | overview.py from data/reach.tsv + instances.csv |
| per criterion: credited in the sieve | e.g. Turyn 5,907 | ⚑ (data/sieve.tsv has it; overview.py does not read it) |
| Baumert: Lean / credited | 11 / 2 | `\zrows{Z76}`; ⚑ sieve count |
| direct search: Lean / credited | 14 (Z1 1, Z2 1, Z26 2, Z41 1, Z33 9) / 5 | `\zrows`; `\sieveSearch` |

**Figure `fig:sieve`** (exists, `figures/sieve.tex`, data `build/fig-sieve.dat`): horizontal waterfall, 10 rows —
Open after He–Wu 22,459; §3 … §8 (settled here, blue; left open, grey); Decided elsewhere 43 (orange); Open after this
paper 3,330 (black). Change proposed with (c): split "Decided elsewhere" into its parts (17 corrections, 26 Gordon's
update, and, after tonight, 232 Johnson sets), see D3.

**Table `tab:reach`** (new, combined; replaces `tab:reach-s3` … `tab:reach-s7` and `tab:settled`), longtable,
scriptsize, ≈ 85 rows, ≈ 2.5 pp:

| Criterion, ref | Hypothesis | Settled | Credited | Reach | Only it | Example | Lean name |
|---|---|---|---|---|---|---|---|
| **§3 Counting conditions** (family row: Credited = `\sieveCounting`) | | | | | | | |
| Support parity, Thm parity | v odd, λ even … | 377 | 553 | 1,902 | 648 | (47,41,20) | `IsSDS.exists_zeros_of_parity` |
| … (all main rows of the five old tables, unchanged) | | | | | | | |
| *In App. B* (lower block per family, as now) | | | | | | | |
| **App. C Direct search** (new block: exhaustion Z1, contraction Z2/Z26/Z41, lift Z33, Baumert Z76) | | 14 + 11 | 5 + 2 | — | — | | |
| **§8 Constructions** (new block: ex:pds 7, thm:rdsminus 1, thm:rdscomb 19, the sets found 454) | | 481 | 481 | — | — | | |

Columns: Settled = cases whose Lean certificate is this criterion's; Credited = cases the sieve gives it (new; reconciles
the family rows with the waterfall); Reach / Only it as now (computed); "—" = no scan test (a search too slow for the
whole table). "All columns" (frame) kept; if the page budget forbids, drop Hypothesis and Example (D2).

What `overview.py` needs for it (from reading the script):
1. One function `reach_table_all()` looping `FAMILIES` with a family header row each, writing `build/reach.tex`
   (`tab:reach`); `reach_table()` and `reach_inputs()` and the `tab:reach` alias hack go.
2. Two new blocks: App. C searches and Baumert (now `UNPLACED = ("Z1","Z2","Z26","Z33","Z41","Z76")`, so
   `check_placement` must place them) and §8 (four rows, reach "—").
3. The Credited column: read `data/sieve.tsv` (column `criterion`) and map sieve keys to table rows; the map is not 1:1
   (sieve keys `halving` + `halvingother` + `mod8` → Halving; `divided` + `dividedcounts` + `even` (+ `matower`, C63) → the
   divided rows; `turyn` + `composite`; `ruleqplain` + `ruleq`; `ils` + `twist`?). Needs an explicit key → row table in
   overview.py, asserted to cover all 19,086.
4. Family header cells take `\sieve<Family>` (build/sieve.tex input first, as for families.tex).
5. Fix the one placement mismatch: overview lists "Exponent 27, prop:exp27" (4 cases) in §3, sieve.py credits those
   rows to `fullweight` (§3, Z67) and the split search to §6 (Z104, 2 cases); frame line 90 says exp27/C106 belong to
   App. B.4 (§6). Decide once, in both scripts.
6. Remove `\input{build/reach-s<n>}` from counting, characters, primeonce, descent, lines (5 inputs) and retarget the
   16 references to `tab:reach-s<n>` (counting 3, characters 4, primeonce 3, descent 3, lines 2, tables 1) to
   `tab:reach`: a mechanical edit in approved sections (D2).

**Credit sentences.** The sieve and the reach are ours (method of counting). Caption of fig:sieve as drafted in
figures/sieve.tex. Table caption: "The criteria and their reach, by family. Settled: cases whose Lean certificate is the
criterion's; Credited: cases the sieve of Figure~\ref{fig:sieve} gives it; Reach and Only it: computed, not
Lean-certified."

**Labels.** Settled, Credited: L (each case a Lean theorem; the crediting rule is bookkeeping). Reach, Only it: computed
(scans, not exhaustive searches: they are complete tests of a finite criterion; "computed, not checked in Lean").

### (c) The flow

**Purpose.** One line a reader can check: where every one of the 22,459 cases went.

**Content.**
- 22,459 → ours 19,086 → 3,373 → decided elsewhere 43 → 3,330 open.
- The 43, split (proposed; today one orange bar): 17 corrections (settled by published results, Lean-checked here: (d));
  20 decided first in Gordon's version 2.0, for which we also have Lean (N207, N319, N320, N491, N2996 (120,51,2), N6435,
  N7156, N29863, N32504–N32571 (6), N44062, N44153, N51459, N51489, N51497, N62263); 6 decided only in version 2.0
  (N1797, N2714, N3844, N3846, N6434, N11104; "Character search (Gordon 2026)"; no Lean here; our exploration found no set).
- After tonight (Johnson's 232 sets in Lean, recorded as his): a fourth part, 232, and the open count 3,098 (D3).
- Headline consistency: §1 and the abstract use the same macros.

**Numbers.**

| Printed | Value | Source |
|---|---|---|
| flow string | 22,459 → 21,651 → … → 3,373 → 3,330 | `\sieveFlow` |
| decided elsewhere | 43 | `\sieveElsewhere` = `\leanOther` 37 + `\gordonOwn` 6 |
| corrections among them | 17 | `\correctionsOpen` |
| Gordon-first with our Lean | 20 | ⚑ (= `\leanOther` − `\correctionsOpen`; no macro) |
| Gordon-only, no Lean | 6 | `\gordonOwn` |
| open after this paper | 3,330 | `\stillOpen` |
| Johnson's sets (after tonight) | 232 | ⚑ (R119/they_settle_we_open.tsv; needs instances.csv rows + numbers.py) |
| open after tonight | 3,098 | ⚑ (same) |

**Labels.** 19,086: L. 17: L (sets, instances of the one-zero rule) on R. 20: L (ours) but credited to Gordon. 6: X/O
(Gordon's database; his searches, not checked by us). 232: X (his sets, checked here in Lean).

**Credit sentence.** "Of the \sieveElsewhere{} cases decided elsewhere, \correctionsOpen{} are settled by published
results (Section~\ref{sec:corrections}), \gordonFirst{} were decided first in version~2.0 of Gordon's repository and are
checked here in Lean as well, and \gordonOwn{} are decided there by Gordon's character searches only; we count none of
them as ours."

### (d) Corrections

**Purpose.** List the cases the table had wrong or behind, with the published result that settles each.

**Content.**
- 17 cases listed Open in v1.2 that published results settle: 14 by constructions (we give Lean-checked sets), 3 by a
  nonexistence theorem (C107 as a Result; Lean checks its instances, the Lean proof is ours).
- 1 case listed Yes in v1.2 that has no set: (475,241,120) in Z₄₇₅ (Lean; v2.0 corrected it).
- Status in v2.0: N67, N73 decided there; N63319 renamed [5,5,19] and Yes; the other 14 still Open in v2.0 (⚑ count).
- The corrections for (27,14,5), (27,17,8) are also in ProofXiv A, Prop. 4.6.
- Result `res:onezero` (C107), stated as R: "Let D be a signed difference set (v, v−1, λ) with n ≡ 1 (mod 4). Then
  ΣD = 0, or n = m² with m | ΣD." Proof reference: Delsarte–Goethals–Seidel Thm 2.1 and §2 remark (ii) (symmetry and
  the trace step) with Arasu–Jungnickel–Ma–Pott 1994 (the resulting PDS), per R105. Lean: `not_hasSDS_of_oneZeroRow`
  (OneZero.lean). Plain: a signed set with exactly one zero is symmetric, and then its sum is forced.

**Numbers.**

| Printed | Value | Source |
|---|---|---|
| corrections of Open | 17 | `\correctionsOpen` |
| of them by constructions / by C107 | 14 / 3 | ⚑ (corrections.md; no macro) |
| corrections of Yes | 1 | `\correctionsOther` |
| still Open in v2.0 | 14 | ⚑ (sds.json @0363d5b) |

**Table `tab:corrections`** (exists in sections/tables.tex): Cases | Construction or result. Rows: Paley sets with zero
(10 cases) [gordon, Prop 2.3]; prime power pairs (2) [gordon, Thm 4.1]; quartic residue classes (421,316,25) [hcg, Prop
5.5(2)]; (243,82,1) [hcg, Thm 4.1 at m = 2, x₁ = 0]; new row: the one-zero rule, (243,242,49) Z₃⁵, (244,243,74) on
Z₂×Z₁₂₂ and Z₂₄₄ [dgs71, ajmp94; Result res:onezero]. A column "v2.0" (Open / decided) is optional (D6).

**Credit sentences (draft, exact).**
- "\correctionsOpen{} cases listed as open in version~1.2 of~\cite{gordon-db} are settled by published results:
  \correctionsConstr{} by the constructions of Gordon~\cite{gordon} and of He, Chen and Ge~\cite{hcg} in
  Table~\ref{tab:corrections}, for each of which Lean checks a set, and three by Result~\ref{res:onezero}, whose instances
  Lean checks. One case listed as existing, $(475,241,120)$ in $\mathbb{Z}_{475}$, has no signed difference set (Lean);
  version~2.0 corrects it. \correctionsStillOpen{} of the \correctionsOpen{} are still listed as open in version~2.0. The
  corrections for $(27,14,5)$ and $(27,17,8)$ in $\mathbb{Z}_3^3$ are also in~\cite[Prop.~4.6]{proofxiv-a}."
- Result heading: "Result (Delsarte, Goethals and Seidel~\cite[Thm.~2.1, \S2~(ii)]{dgs71}; Arasu, Jungnickel, Ma and
  Pott~\cite{ajmp94})".

**Labels.** Constructions: R + L (the set). C107: R (statement) + L (instances and our Lean proof of the rule).
(475,241,120): L.

### (e) Gordon's update

**Purpose.** Show that the independent update agrees with us everywhere it overlaps.

**Content.**
- v2.0 also decides 105 of our 19,086 cases: 87 none (by "Character search" 56 (all none), "Noncyclic exhaust" 40,
  "Cyclic exhaust" 4, "Orbit exhaust" 1 — mixed none/exists), 18 with a set (2 of them by projections of Singer
  difference sets ("ADS construction from Singer projection")). All agree with ours.
- We credit these to Gordon's forthcoming paper, found independently; we keep them in our count (our sets and Lean
  stand). Our public repository had 103 of them (Z1–Z33) before 12 Nov (R119: Z1–Z33 pushed 7–9 Nov).
- The cyclic (120,51,2) set: Gordon's first; not counted as ours (it is one of the 20 in (c)).
- Triples: 9 of our 156 new triples have a set in v2.0 too (from the §8 draft).
- Full agreement with v2.0 overall: every v2.0 No is ours none (48,042), every Yes/All ours exists; 0 conflicts (my
  check of sds.json @0363d5b against instances.csv; ⚑ no script in P2).

**Numbers.**

| Printed | Value | Source |
|---|---|---|
| decided by v2.0 among ours | 105 (87 / 18) | `\gordonDecided`, `\gordonDecidedNone`, `\gordonDecidedExists` |
| by Singer projections | 2 | `\exGordonSinger` (existence.py) |
| sets among them | 18 | `\exGordonDecided` (= `\gordonDecidedExists`; two macros for one number, keep one) |
| new triples also in v2.0 | 9 | `\exTriplesNewGordon` |
| of the 22,459 decided by v2.0 | 134 (= 105 + 20 + 6 + 3) | ⚑ |
| conflicts with v2.0 | 0 | ⚑ (needs a script) |

**Credit sentence (from drafts/constructions-gordon-for-s9.tex, adapted).** "Gordon's repository has since been
updated (version~2.0, 12 November 2026)~\cite{gordon-db-0363d5b}. The update decides \gordonDecided{} of the cases we
settle, \gordonDecidedNone{} without and \gordonDecidedExists{} with a set, by his own exhaustive, character and multiplier
searches and, for \exGordonSinger{} of them, by projections of Singer difference sets; it agrees with ours in every case.
We credit these to his forthcoming paper~\cite{gordon-26}, found independently of ours, and keep them in our count, as
our sets and their Lean checks stand. The update also lists a cyclic $(120,51,2)$ set before we found one; that case is
Gordon's, and we do not count it."

**Labels.** Agreement: computed (a comparison of two data files). Gordon's verdicts: X/O (his searches).

### (f) The state of the table

**Purpose.** What a specialist wants: who decided what, on which evidence, who was first; what is open in every source;
the smallest open cases; everything per case in a data file.

**Content.**
- Table `tab:state` (sources × cases × evidence × first), below.
- 0 conflicts between any two sources on any case where both decide (v2.0: 0; Johnson: 0 on 18,901 common cases;
  ProofXiv A: 0 on 62; ProofXiv B: 0 on 557).
- Johnson's 232 sets for our open cases: checked by an independent program (R119: 701/701 pass) and certified in Lean
  here as his sets (tonight; D3); they are not our Solutions.
- The 3,330 cases open here, by what others claim (Table `tab:openclaims`): it ends in the union open count, 937 cases
  (490 triples) open in every source we know.
- Below v = 200 every case open here is claimed decided by Johnson, mostly without public evidence; the smallest case
  open in every source is (200,124,24) on Z₁₀ × Z₂₀.
- The smallest open cases listed (Table `tab:smallest`).
- Per case, one data file (proposed `papers/P2/data/cases.tsv`, archived on Zenodo with a DOI, as Johnson and Gordon
  do; D8): key, our status, our Lean theorem, the sieve family and criterion, reach families, Gordon v1.2 / v2.0 status,
  Johnson verdict and evidence tier, ProofXiv A/B, first public record; for open cases also type, search label.

**Table `tab:state`** (sketch; one row per source; "cases" = of the 67,823 open in v1.2):

| Source | Public | Decides | Of our 3,330 open | Conflicts with ours | Evidence | First public record for (of our 19,086) |
|---|---|---|---|---|---|---|
| He–Wu [he-wu] | Aug 2026 | 45,364 | 0 | 0 | theorems (paper) | — (before the 22,459) |
| This paper (repo public from 6 Nov) | 2026-11-06 … 19 | 19,086 | — | — | Lean, every case | ≈ 16,7xx ⚑ |
| Gordon v2.0 [gordon-db-0363d5b] | 2026-11-12 | 45,498 ⚑ (incl. He–Wu's) | 0 | 0 | searches, constructions (database) | 0 (105 decided independently; ours public first for 103) |
| ProofXiv A [proofxiv-a] | 2026-11-16 | 62 (45 sets, 17 none) | 0 | 0 | Lean (46), computer (16) | 10 (Z96 5, Z101 5) |
| ProofXiv B [proofxiv-b] | 2026-11-19 | 557 none | 0 | 0 | Lean (501 via 370 triples), literature (13) | 3 (Z97) |
| Johnson v1.0/v1.1 [johnson-sds] | 2026-11-25/29 | 21,294 of v2.0's 22,325 (701 sets, 20,593 none) | 2,393 (232 sets, 2,161 none) | 0 | sets checked; Lean 16,585 rows (package never fully built); records | ≈ 2,275 |
| 4ndrxxs (GitHub, archived) | 2026-11-28 | 2,329 (Johnson's census) | 18 | ⚑ not compared | Lean (not built here) | ⚑ |
| Masselot [masselot] | 2026-08-12 | 68 small cases, v ≤ 36 (16 sets, 52 none) | 0 | ⚑ not compared | DRAT proofs (not checked here) | ⚑ possibly some of Z1–Z5 |
| Gokanakonda [gokanakonda] | 2026-09-13 | 38 none + hyperoval families | 0 | ⚑ not compared | paper | ⚑ (Johnson's census: 40 rows of ours) |

**Table `tab:openclaims`** (the 3,330 by claim; sums exactly):

| What others claim for the case | Cases | Label |
|---|---|---|
| a set (Johnson), checked here in Lean | 232 | X |
| no set, Lean in Johnson's package (not built here) | 70 | O |
| no set, a replay script in Johnson's bundle (not run here) | 98 | O |
| no set, a sketched criterion only | 3 | O0 |
| no set, Johnson's private records only (18 of them also in 4ndrxxs' Lean) | 1,990 | O0 |
| open in every source | 937 | — |
| total | 3,330 | |

**Table `tab:smallest`** (the 15 smallest cases open in every source; columns v, k, λ | group | n | type | our search):

| (v,k,λ) | group | n | type | search |
|---|---|---|---|---|
| (200,124,24) | Z₁₀×Z₂₀ | 100 | two primes in gcd | — |
| (200,140,40) | Z₁₀×Z₂₀ | 100 | two primes | — |
| (216,40,4) | Z₆³ | 36 | two primes | N |
| (216,165,84) | Z₃²×Z₂₄ | 81 | p^2b, b ≥ 2 | N |
| (216,176,32) | Z₆×Z₃₆ | 144 | two primes | — |
| (217,73,23) | Z₂₁₇ | 50 | trivial multiplier group | N |
| (240,150,50) | Z₄×Z₆₀ | 100 | two primes | — |
| (240,192,48) | Z₂×Z₁₂₀, Z₂²×Z₆₀, Z₄×Z₆₀ (3 cases) | 144 | two primes | — |
| (243,130,57) | Z₃³×Z₉ | 73 | trivial multiplier | N |
| (243,146,55) | Z₃⁵ | 91 | trivial multiplier | N |
| (243,157,66) | Z₃⁵ | 91 | trivial multiplier | N |
| (243,166,85) | Z₃×Z₉² | 81 | p^2b | N |
| (243,174,3) | Z₃×Z₉² | 171 | p² Sylow rank ≥ 2 | — |
| (243,177,96) | Z₃×Z₉² | 81 | p^2b (a twin, 9.2(f)) | N |

Alternative (D5): the 15 smallest of our 3,330, with a Johnson column (they start (45,33,2), (45,36,5), (48,42,6),
(60,20,4)×2, (60,48,32)×2, (63,38,1), …; of the first 16 (v ≤ 72), Johnson claims all, 14 on private records only and
(71,50,5), (71,51,21) with Lean there; the 18 rows 4ndrxxs excludes start at (133,100,23)).

**Numbers.**

| Printed | Value | Source |
|---|---|---|
| Johnson: rows, sets, none, open | 22,325 / 701 / 20,593 / 1,031 | ⚑ (R119; reviews/R119 TSVs committed, no macro) |
| Johnson vs ours: agree none / agree set / we open they decide / we decide they open / both open | 18,432 / 469 / 2,393 / 94 / 937 | ⚑ (reviews/R119/*.tsv) |
| their evidence on our open: Lean / replay / sketched / records | 70 / 98 / 3 / 1,990 | ⚑ (R119/they_settle_we_open_methods.tsv) |
| 4ndrxxs on our open | 18 | ⚑ (same file, `novelty` column) |
| union open cases / triples | 937 / 490 | ⚑ |
| union open by v: 200–299 / 300–399 / 400–499 | 159 / 346 / 432 | ⚑ |
| ProofXiv A: 62 (45/17), first for 10; B: 557, first for 3 | | ⚑ (R118 TSVs + credit-fix-log; scripts in scratch/credit-fix) |
| first public, ours / Johnson / A / B | ≈ 16,7xx / 2,275 / 10 / 3 | ⚑ (scratch/credit-fix/notes.py; solutions.md notes) |
| smallest cases | list above | ⚑ (numbers.py's `\openSmallest` gives 6 of ours, not the union) |
| open cases by v band (ours) | 57 / 347 / 747 / 996 / 1,183 | `\openBandA`–`E` |

**Credit sentences (draft, exact).**
- Johnson: "Johnson's dataset~\cite{johnson-sds} (version~1.0 of 25 November, version~1.1 of 29 November 2026, produced
  by AI systems as the deposit states) decides \johnsonDecided{} of the \gordonVtwoOpen{} cases open in version~2.0. It
  agrees with ours in all \johnsonCommon{} cases both decide. For \johnsonSetsOurOpen{} cases open here it gives a set; an
  independent program confirms each, and Lean checks them here as Johnson's sets. For \johnsonNoneOurOpen{} more it
  claims that no set exists: for \johnsonLean{} with a Lean proof in its package, which we did not build, for
  \johnsonReplay{} with a script we did not run, and for \johnsonRecords{} on its private records only. For about
  \johnsonFirst{} of the cases we settle, Johnson's version~1.0 is the first public record."
- ProofXiv: "Of the cases we settle, \proofxivBOverlap{} were also excluded in~\cite{proofxiv-b} (19 November 2026) and
  \proofxivAOverlap{} settled in~\cite{proofxiv-a} (16 November 2026); they agree with ours in every case. Our repository
  had all but \proofxivBFirst{} and \proofxivAFirst{} of them public before."
- Masselot, Gokanakonda, 4ndrxxs: ⚑ no sentence until a per-case comparison exists (D9). Placeholder: "Masselot's
  certified census~\cite{masselot} decides \masselotCases{} small cases with DRAT proofs; Gokanakonda~\cite{gokanakonda}
  gives hyperoval families of sets in $2$-groups and \gokanakondaNone{} exclusions; the repository 4ndrxxs (Lean,
  28 November 2026) excludes \fourndrxxsOpen{} of the cases open here, which we did not check."
- Union: "\unionOpen{} cases (\unionOpenTriples{} parameter triples) are open in every source we know; the smallest is
  $(200,124,24)$ in $\mathbb{Z}_{10}\times\mathbb{Z}_{20}$. Below $v = 200$, every case open here is claimed decided
  in~\cite{johnson-sds}, for most of them on its private records only."

**Labels.** Johnson's sets: X (independent checker; Lean tonight). His exclusions: O / O0 by tier. ProofXiv: X (R118
recomputed both papers' rows). 4ndrxxs, Masselot, Gokanakonda: O (not checked). Union count: computed.

---

## 9.2 The open cases

### (a) By type

**Purpose.** Say why the remaining cases resist: which hypothesis of our tools fails first.

**Content.** The split by gcd(v, n) (McFarland's theorem needs it 1), then within each side by the first failing
hypothesis (old drafts/open.tex, kept): trivial multiplier group; no self-conjugate prime; self-conjugate primes with even
exponents | two primes divide gcd(v, n); p ∥ n; p² ∥ n with cyclic / non-cyclic Sylow p-subgroup; p^e, e ≥ 4 even;
e ≥ 3 odd. One bullet each (one-line plain explanation each, as drafted). New column: union-open per type (which types
stay open everywhere).

**Table `tab:opentypes`** (as drafted, plus a column): Type | Cases | Smallest | E | N | open in every source.
Values on today's 3,330 (my recount from data/open/typology.tsv restricted to the open cases; ⚑ the script must be rerun):

| type | cases | union-open |
|---|---|---|
| gcd = 1: trivial multiplier group | 261 | 73 |
| no self-conjugate prime | 437 | 50 |
| self-conjugate primes, even exponents | 340 | 23 |
| gcd > 1: two primes divide gcd(v,n) | 666 | 306 |
| p ∥ n | 25 | 7 |
| p² ∥ n, Sylow cyclic | 158 | 22 |
| p² ∥ n, Sylow not cyclic | 764 | 203 |
| p^e, e ≥ 4 even | 644 | 238 |
| p^e, e ≥ 3 odd | 35 | 15 |
| total | 3,330 (1,038 / 2,292) | 937 |

**Numbers.** All `\opentype{…}{…}` macros, `\openCoprime`, `\openTrivialMultFixed/Meet`, `\openGcdQuotientMult` from
drafts/numbers_open.py: ⚑ STALE (computed on 3,437 open cases of 2026-11-28; the script now refuses to run). `\openGcd`
2,292 (numbers.py) is current. Union column ⚑.

**Labels.** Classification: computed (arithmetic of the parameters). Statements about what a tool needs: the theorems'
hypotheses (no label).

### (b) Our searches

**Purpose.** Report every search on an open case honestly, with the two labels; none counts as settled.

**Content.** The admission rule for E (complete, exact arithmetic or exactly repeated by an independent program, every
reduction Lean / published / reviewed), the labels, the table by outcome, the kernel-time estimates for E cases, the
per-case file. New: a consistency check against Johnson — none of our E cases has a set in his dataset (0 of the E cases;
87 N cases have one, as expected of non-exhaustive searches).

**Numbers.**

| Printed | Value now (drafts) | Today (my recount) | Source |
|---|---|---|---|
| E cases (exhaustive) | 648 | 553 | ⚑ STALE (`\openSearchExh`, data/open/searches.tsv on 3,437) |
| N cases | 494 | ⚑ (needs the script's split of N) | ⚑ STALE |
| searched / never searched | 2,219 / 1,218 | 2,112 / 1,218 | ⚑ STALE |
| E by kernel estimate ≤ 1 h / 1–60 h / > 60 h / not measured | 353 / 162 / 71 / 62 | ⚑ | ⚑ STALE (scratch/kernel-cost) |
| E cases Johnson calls set / none / open | — | 0 / 535 / 18 | ⚑ |
| N cases Johnson gives a set for | — | 87 | ⚑ |

**Table** (as drafted): Label | Outcome | Cases | gcd(v,n) = 1.

**Credit.** Our searches; Baumert's method credited to Baumert [baumert] where used.

**Labels.** E and N as defined. Johnson cross-check: computed.

### (c) A worked case: (45,33,2) on Z₃ × Z₁₅

**Purpose.** Show on one small case where each tool stops.

**Content.** As drafted (n = 31 prime, s = 11, 22 plus / 11 minus; trivial multiplier group since 31 ≡ 1 mod 15;
no self-conjugate prime; no prime dividing v and n; images exist on Z₃ (6), Z₅ (20), Z₃² (144); the line identity holds
for all of them; the searches: mod-31 branch tree stopped 3× at 600 s, spectral searches in floating point say none,
not repeated exactly). New, one sentence: Johnson's dataset claims no set for it and its twin (45,36,5), on two private
records ("multiple"), with no public proof; 4ndrxxs does not cover it.

**Numbers.** `\wk*` macros (drafts/numbers_open.py): values listed in build/numbers_open.tex (45, 33, 2, 31, 121, 11,
22, 11, 15, 45 orbits, 8 primes, Z₃ 6 / 15, Z₅ 20 / 9, Z₃² 144 / 5, 3 cuts at 600 s and 6.0·10⁸ nodes, 9.6·10⁷ nodes,
22 lattices of rank 8 in 3.6 s, 0.4 h). These come from data/open/worked-N280.tsv, a fixed case: probably still valid,
but the script refuses to run as a whole (I1): split the worked-case part off so it can run (D10).

**Labels.** Facts about the case: computed (exact) or Lean where a criterion is named. Search outcomes: N.

### (d) Local versus global (Remark, C111)

**Purpose.** Explain why many open cases survive every quotient test: tests on two quotients add little.

**Content.** Remark: (a) a pair of quotients G/K₁, G/K₂ can exclude more than each alone only if K₁ ∩ K₂ = 0 and
K₁ + K₂ ≠ G (plain: the two quotients must see "independent directions" of G) — proved on paper; (b) on the 107 D15x
cases every pair passes — computed; contrast: all p + 1 lines of Z_p² together kill all 9 Z_p² cases among them (2 in
Lean: N354, N35656).

**Numbers.** 107, 94/13, 9, 2: from C111.md ⚑ (no script in P2; claim file only). "274 of the 3,334 open rows on such G"
⚑ stale (C111 says 3,334; today 3,330).

**Labels.** (a) P (R110 SURVIVES). (b) computed, complete per pair (a pass is a found witness), not in Lean; 5 cases
rest on an unreviewed solver (R110). Contrast: L for the 2, N/exploration for 7.

**Credit.** Ours.

### (e) Seven cases on Z₇ × Z₄₉ (Remark, C112)

**Purpose.** A new argument that settles seven open cases on paper, shown but not counted.

**Content.** Remark (proved on paper): no signed difference set with n = 196 exists on Z₇ × Z₄₉; this covers the seven
open cases (343, 196+λ, λ) with λ = 3, 11, 20, 36, 51, 75, 96. Sketch in five steps (R116): every character value is
7·u·ζ with u ∈ {±2, ±β², ±β̄²}; Fourier inversion along the seven classes of order-49 characters; at most two classes per
line; two is impossible (a hand argument mod 7); one per line forces σ constant on lines, against the order-7 characters.
Why existing rules miss it (each reads one quotient). Not counted until Lean (3–6 days, R116's plan).
Johnson's dataset claims all seven on single private records (agreement, no evidence).

**Numbers.** 7 cases (N31881, N31890, N31908, N31956, N31995, N32046, N32097): ⚑ (R116; no macro).

**Labels.** P (R116 SURVIVES, each step; step 4 computer-free). Not L.

**Credit sentence (from R116).** "We found this argument in no source (searched 30 November 2026); the seven cases are
open in version~2.0 of~\cite{gordon-db-0363d5b} and after~\cite{he-wu}. Its ingredients are classical: Turyn's ideal
argument with Kronecker's theorem and Schmidt's field descent~\cite{schmidt-lnm} show that each class of characters of
order~$49$ lives on one coset of $7H$; the line counting on $\mathbb{Z}_7\times7\mathbb{Z}_{49}$ and the statement for
signed difference sets are ours."

### (f) Open problems

**Purpose.** The questions the paper leaves, each with its evidence and what would settle it.

**Content (numbered list).**
1. **The three (243,177,96) twins** on Z₃²×Z₂₇, Z₃×Z₉², Z₉×Z₂₇ (N14830, N14831, N14833): the elementary-abelian
   twin has a set (semilinear cyclotomy); the four (243,121,40) twins were found (Z110, §8); for (243,177,96) no index-3
   building set exists on Z₉² (so none for Z₉×Z₂₇ by that route) and on Z₃²×Z₉ — E-type computations (MILP verdicts,
   "exhaustive up to the solver's piece verdicts", not reviewed) ⚑ label to settle; Johnson claims two of the three
   (records only); N14831 is open in every source.
2. **The Lander case H0** (F25): the spike rule in its full form H0 would settle the Leung–Ma–Schmidt case (i) for
   difference sets (p = 2, v ≡ λ ≡ 2 mod 4, n = 4^t, t ≥ 3); H0 ⇒ case is proved on paper (R114); open since LMS 2010
   (R107: still open). Note OU (a modest sharpening of Gordon 2020) only if the user wants it.
3. **Ma–Schmidt's form for signed difference sets** (R110): does the non-cyclic form (Ma–Schmidt 1995 Lemma 3.2 =
   Schmidt 1997 Lemma 4.2) hold without D ≥ 0? The (9,8,−1) set satisfies it (Lean: `sds981_eq_subgroup_sum`).
4. **Johnson's Theorem A in Lean, and its 15 open cases** (R120): clause (a) is the signed form of Gordon–Schmidt Thm 3.1
   with λ replaced by β = λ + min(k, v−s) − s; it gives extra multipliers in 15 cases open here (orbit tests not run);
   all 15 are claimed by Johnson (1 search from the key, 1 closed form, 1 certificate, 2 search, the rest records).
   Problem: prove it in Lean and run the orbit tests.
5. **A multiplier theorem when two primes divide gcd(v, n)** (the largest type: 666 cases, 306 open everywhere).
6. **A criterion on G itself when the multiplier group is trivial and no prime of n is self-conjugate** (as for (45,33,2)).
7. **The spectral decision on non-cyclic groups in Lean, in exact arithmetic** (would turn the cheapest N searches into
   certificates).
8. **Smaller certificates for exhaustive searches** (the E cases with > 60 h estimated kernel time).
9. **Public proofs for the claimed decisions**: 1,990 of the cases open here are claimed decided with no public proof
   (Johnson's private records); certifying them is open work for anyone (D11: include or not).
Dropped from the drafts: "conditions mod p beyond Ma for p² ∥ n, non-cyclic Sylow" (folded into 3), the NL family
(closed: Polhill 2009), and the "ten twins" (now three; four found, two on Z₇×Z₄₉ in (e), one not open).

**Numbers.** 3 twins (instances.csv; ⚑ no macro); 666 / 306 (⚑); 15 (R120; ⚑); 1,990 (⚑).

**Labels.** 1: computed (MILP, ⚑ E or N); 2: P (H0 ⇒ case), R (LMS); 3: L (the example) + open; 4: O (Johnson,
informal proof, refuter SURVIVES, not Lean); 5–8: open; 9: O0.

**Credit sentences (draft).**
- Twins: "The set on $\mathbb{Z}_3^5$ comes from the semilinear cyclotomy of~\cite{…} ⚑ (source of O65 to confirm)."
- Lander: "Leung, Ma and Schmidt~\cite[Thm.~1.3]{lms10} leave open the difference sets with $p = 2$,
  $v\equiv\lambda\equiv2\pmod4$ and $n = 4^t$, $t\ge3$; no later progress is known to us (searched 28 and 30 November 2026).
  The full spike rule would settle it; we prove this implication on paper, not the rule."
- Theorem A: R120's one-sentence form (already in §6): "Johnson~\cite{johnson-sds} sharpens the size condition of
  Lemma~\ref{lem:pointmass} to $n_1>\lambda+\min(k,v-s)-s$ by counting the negative products in $D$ itself, and states
  the resulting signed form of~\cite[Thm.~3.1]{gordon-schmidt}; it is not checked in Lean. On the parameters alone it
  gives further multipliers in \thmAOpen{} cases open here."
- Ma–Schmidt: as `rem:ma-noncyclic` (§4) says; §9 points there.

---

## 9.3 Beyond signed difference sets

### (a) CW(195,100)

**Purpose.** The one cross-table result checked in Lean; it opens the subsection.

**Content.** Theorem `thm:cw195` with its proof (exists in sections/tables.tex): contract to Z₆₅, 2 self-conjugate
mod 65 makes all values even, Ma's lemma at 5 mod 13 makes differences ≡ 0 mod 5, so Y is constant on cosets of the
order-5 subgroup, contradiction. Plus the second route by halving to CW(65,25) (Arasu 1998 Thm 4).

**Numbers.** None beyond the parameters.

**Labels.** L (`cw195_100_not_hasSDS`, C31; R37 SURVIVES).

**Credit sentence (per C31/R96).** "Arasu, Gordon and Zhang list $\mathrm{CW}(195,100)$ as open~\cite[Table~10]{agz}, and
so does Gordon's table of circulant weighing matrices (12 November 2026). The argument is Turyn's~\cite[Thm.~6]{turyn}
and Ma's; it also follows from the nonexistence of a $\mathrm{CW}(65,25)$~\cite[Thm.~4]{arasu98} by halving. The method
is not new; the statement with its Lean proof is."

### (b) Other tables: computational proofs

**Purpose.** Report what our Lean criteria decide in four other tables, as computational proofs with honest credit.

**Content.**
- The bridges (plain: how an entry of another table becomes a signed-difference-set question): a difference set is a
  signed one with no −1; a G-invariant weighing matrix is a signed difference set with λ = 0; a difference set on Z₂ × H
  folds to a signed difference set (v/2, n, 0) on H (`rem:fold`, now Lean: Fold.lean). CW bridge: definitional for
  circulant; AH/Tan's G-developed matrices: one lemma (⚑ in Lean? R112 F12 says not yet).
- The four targets, the two implementations, the validation, the credit classes (Table `tab:crosstables`).
- What is printed and how: per R112 "What could be printed": hits whose rules both implementations cover; credit
  classes in this order: (i) a published theorem applied directly — Geramita–Geramita–Seberry Wallis's odd-order bound
  (F4, 8 CW entries), the multiplier theorem of Arasu–Gordon–Zhang (Thm 4.1) with orbit sizes (F7, 407 CW entries),
  Turyn's self-conjugacy on a quotient (F9: t1 4, t2 113, t4 3,249, t5 ≈ 1,888), halving to a CW Gordon lists as No (F6,
  231); (ii) our Lean criteria (signed forms and new ones) where no published theorem gives the entry; (iii) hits of one
  implementation only (RuleT 303, C26halfOrb 168+31, C7, C76, C89, C46, C72two) — not printed (D7).
- "New" means: open in the table and in no source we searched; per R112, the Turyn-class exclusions are "valid and, as
  far as found, unpublished as individual exclusions" — printed as corrections by a published theorem, not as new.
- The stage-0 RDS entries: RDS(469, n, 208, λ), n = 2, 4, 46, 92, open in Gordon's RDS table; 208 is not a square, so the
  fold excludes them (elementary; Gordon marks 212 similar entries No) — one sentence, or drop (D7).

**Table `tab:crosstables`** (sketch):

| Target (version) | Open entries | Hits: Python / Rust / both | Validation: cases with a set, no rule fires | (i) published theorem | (ii) our criteria | (iii) one program only |
|---|---|---|---|---|---|---|
| t1 Arasu–Hollon Table 14 minus Tan Table 4 | 68 | 14 / 22 / 14 | 281 | 4+ (Turyn; incl. AH-[2,2,17]-36) | ⚑ | 7 Rule-Q cells not re-derived |
| t2 Gordon CW table (cwm.json a0b0e52) | 2,622 | 1,176 / 668 / 664 | 1,108 (+59 improper) | 8 + 407 + 231 + 113 | ⚑ | 512 (RuleT 303, C26halfOrb 168, C26half 31, C72two 5, C46 3, C7 2) |
| t4 Gordon DS table, v ≤ 100,000 (ds.json e936aab) | 24,431 rows ⚑ (open part ⚑) | 3,790 / 3,779 ⚑ / 3,746 | 5,563 + 604 (Python), 31,551 (Rust, all v) | 3,249 (Turyn) | ⚑ | 44 (C7 28, C89 10, C76 6) |
| t5 DS fold, Z₂ × H | 35,310 | 4,140 / 4,261 / 4,127 | 728 | ≈ 1,888 (Turyn) | ⚑ | 13 (C76 11, C89 2) |
| total | | 9,120 / — / 8,551 (93.8 %) | ≈ 8,800 + R112's 995 λ = 0 sets | | | 569 |

Plus, Rust only: ≈ 17,800 DS hits with v > 100,000 never scanned by the Python pipeline (uncompared; D7: print as one
sentence or not at all). "Rust-only" hits re-derived by a third check: C29 extras (369, verify_c29.py), C91S extras
(4 CW + 4 DS, verify_c91s.py).

**Numbers.** All ⚑: scratch/xcheck-rs (out/, out3/, out5/, progress.md), scratch/crosstables2/stage2 (progress.md,
t*/summary.txt), R112. Nothing in P2's data. Columns (ii) and the exact (i) per target have no partition anywhere:
a script must assign each hit to one class in the order (i) → (ii) → (iii) (a "credit sieve" like sieve.py; D7, E22).
t4's "Rust" count 3,779 is my reading of 3,734 + 45; the progress note's final figure is "3,746/3,790 reproduced".

**Labels.** C2 for (i)+(ii) with both programs; the bridge: L (fold), P/definitional (CW, AH); (iii): N-like ("one
implementation, not independently checked"), not printed.

**Credit sentences (draft, from R112).**
- "Of these, \xtOddBound{} entries of Gordon's table of circulant weighing matrices are excluded by the odd-order bound of
  Geramita, Geramita and Seberry Wallis (see~\cite[\S2]{wallis-whiteman}), of which Theorem~\ref{thm:parity} is the
  signed form, and \xtAGZ{} by the multiplier theorem of Arasu, Gordon and Zhang~\cite[Thm.~4.1]{agz} with orbit sizes;
  \xtTuryn{} entries of the four tables follow from Turyn's self-conjugacy argument~\cite{turyn} on a quotient. These are
  corrections to the tables by published theorems, not new results."
- "Gordon's tables list these entries as open (versions of 12 November 2026); Arasu and Hollon~\cite[Table~14]{arasu-hollon}
  leave the cells open; Tan~\cite[Table~4]{tan} settles 11 of them, which we removed."

### (c) The Lander case DS(4606,1536,512)

**Purpose.** One difference-set entry the Lander exploration settled that Gordon's DS table lists open.

**Content.** DS(4606,1536,512) on Z₂ × Z₇² × Z₄₇ (key [7,658]): Leung–Ma–Schmidt case (ii), t = 5. Proof: 2 is a
multiplier of the contraction to G/Z₂ (contracted multiplier theorem, classical); the contraction equation on
Z₇ × Z₄₇ has no 2-invariant integer solution (an exhaustive enumeration, 9 orbits, 4,240 candidates; three independent
programs agree). Cyclic [4606]: No in the table ("Schmidt2").

**Numbers.** 9 orbits, 4,240 candidates, 3 implementations: R114 ⚑.

**Labels.** E (exhaustive enumeration, three programs, not Lean) on R (contracted multiplier theorem). Better: Lean it
(small certificate; D7).

**Credit sentence (per R114).** "Gordon's difference set repository lists $(4606,1536,512)$ on
$\mathbb{Z}_7\times\mathbb{Z}_{658}$ as open (12 November 2026) and the cyclic group as excluded. It is the case $t = 5$ of
the family of Leung, Ma and Schmidt~\cite[Thm.~1.3(ii)]{lms10}. The contracted multiplier theorem~\cite[Cor.~VI.5.13]{bjl}
and an exhaustive enumeration on $\mathbb{Z}_7\times\mathbb{Z}_{47}$ exclude it; the enumeration is ours, not checked in
Lean." ⚑ Before printing: check the live repository (R114 used a clone of 12 Nov).

### (d) Where the code and the hit lists go

**Purpose.** Make the computations reproducible as recorded experiments (Files: an Experiment is stated before it runs,
on committed, validated code).

**Note (found at the end of this outline's run, 18:50):** another session has started this: untracked
`experiments/E20/` and `papers/P2/data/crosstables/crosstables.py` ("E20 (the Python scan) and E21 (the independent Rust
re-check)", writing `build/crosstables.tex`, macros `\xt{<key>}`, not wired into latexmkrc). Its numbering is the
reverse of the table below (E20 = Python, E21 = Rust); follow that session's IDs, and read this table with E20 ↔ E21
swapped. The credit-sieve idea (E22 below) matches that script's R112 class constants.

**Proposed experiments** (IDs: E20 onward; ⚑ confirm the highest ID in use — E19 appears in state.md):

| ID | What | Tests / decides | Commit |
|---|---|---|---|
| E20 | Rust `xcheck_tables` on t1–t5, from committed code | the hit list per target; validation: no fire on any case with a set | `solver/src/bin/xcheck_tables.rs` (b803ac7f, done); row builders; t1 transcription `ah_table.tsv`; SHA-256 and commit ids of ds.json, cwm.json (CC BY 4.0: a copy may be committed with attribution, or pinned only; D8); `compare.py`, `cover.py`, `verify_c29.py`, `verify_c91s.py`; outputs (hit rows only, ≈ 1–2 MB) |
| E21 | The Python pipeline (stage 2), rerun from committed code on the hit rows of E20 ∪ the old hit rows ∪ all rows with a set | the second implementation's verdict per hit; validation | `scan.py`, `common.py`, `make_rows.py` (t1–t5), `data/reach-scan/registry.py` (in P2 already), outputs |
| E22 | (not an experiment: a P2 script) `crosstables.py`: the credit sieve over E20/E21 → `build/crosstables.tex` and `data/crosstables.tsv` | classes (i)/(ii)/(iii) per hit; the macros of 9.3 | the script |
| E23 | DS(4606,1536,512): the enumeration on Z₇ × Z₄₇ | none / found | scratch/lander code + R114's `z329.py`; or replace by a Lean certificate (preferred) |

Not needed: CW(195,100) (Lean), C112 (hand proof, R116), the RDS(469,…) sentence (arithmetic).

---

## Page estimate

| Part | pp |
|---|---|
| 9.1 (a) table and counting | 0.7 |
| 9.1 (b) sieve text + Figure fig:sieve | 0.9 |
| 9.1 (b) Table tab:reach (≈ 85 rows, all columns) | 2.5 |
| 9.1 (c) flow | 0.3 |
| 9.1 (d) corrections + Result + table | 0.7 |
| 9.1 (e) Gordon's update | 0.3 |
| 9.1 (f) state: tab:state, tab:openclaims, tab:smallest, text | 1.2 |
| 9.2 (a) types + table | 0.9 |
| 9.2 (b) searches + table | 0.6 |
| 9.2 (c) worked case | 0.7 |
| 9.2 (d) C111 remark | 0.3 |
| 9.2 (e) C112 remark | 0.5 |
| 9.2 (f) open problems | 0.8 |
| 9.3 (a) CW(195,100) | 0.4 |
| 9.3 (b) cross tables + table | 1.3 |
| 9.3 (c) DS(4606,…) | 0.3 |
| 9.3 (d) reproduction pointer | 0.2 |
| **total** | **≈ 12.6** (frame ≈ 6) |

Ways down (D1): tab:reach to an appendix (−2.5); drop Hypothesis/Example columns (−1); tab:openclaims merged into
tab:state (−0.3); worked case to App. C (−0.7); split §9 into "Census" and "Open cases and beyond" (no saving, but each
near the frame's size).

---

## Decisions for the user

- **D1 Length.** §9 sketches to ≈ 12.6 pp against ≈ 6. Keep, move tab:reach to an appendix, trim its columns, or split §9 in two?
- **D2 Combined reach table.** Add the "Credited" (sieve) column? Keep all seven columns? Approve the mechanical retarget of 16 `tab:reach-s<n>` references and 5 `\input`s in the approved §3–§7. Where do exp27 and the split search sit (§3 or App. B.4 / §6)?
- **D3 Johnson's 232 sets in the count.** After tonight they are Lean-checked as his: do they enter the flow as "decided elsewhere" (open count 3,098, a new baseline tag), or stay outside the flow with the headline 3,330? (§1, abstract and Figure open follow the choice.)
- **D4 Order of 9.2 and 9.3.** Open cases before "Beyond" (proposed) or as in frame?
- **D5 Smallest open cases.** List the 15 smallest open in every source (from (200,124,24)), or the 15 smallest open here (from (45,33,2)) with a Johnson column?
- **D6 Corrections table.** Add a "v2.0" column (still open / decided there)?
- **D7 Cross tables.** (a) New label C2 ("computational proof", two programs, criterion in Lean) — accept the wording? (b) Print only classes (i)+(ii) covered by both programs, drop one-program hits? (c) The ≈ 17,800 Rust-only DS hits with v > 100,000: one sentence or nothing? (d) Lean the DS(4606,1536,512) case (small) or print as E? (e) The RDS(469,…) sentence: in or out? (f) Rerun the Python pipeline as E21 (hours) or rely on R112's recorded run?
- **D8 Data and archive.** A per-case file `data/cases.tsv` and a Zenodo deposit with DOI (sharing outside the repo: the user's call); commit copies of Gordon's ds.json/cwm.json (CC BY 4.0) or pin by commit and hash?
- **D9 Masselot, Gokanakonda, 4ndrxxs.** A per-case comparison (and a refuter on 4ndrxxs' Lean for the 18 open cases) before the state table prints them? Masselot (12 Aug 2026, v ≤ 36) may predate our small Solutions (Z1–Z5 rows, the (25,12,1) set marked "ours first").
- **D10 Stale open-case data.** Rerun A9 (typology.py, searches.py, kernel-cost) on the 3,330 and merge numbers_open.py into numbers.py?
- **D11 Open problem 9** (public proofs for the claimed decisions): include, or leave the 1,990 to the state table only?
- **D12 Twins label.** Are the (243,177,96) building-set verdicts (HiGHS MILPs, "exhaustive up to the solver's verdicts") E or N? A refuter pass, or print N.

## Inconsistencies found

- **I1 Open-case data are stale.** data/open/typology.tsv and searches.tsv list 3,437 open cases (A9, 2026-11-28); the baseline has 3,330 (107 settled since). drafts/numbers_open.py refuses to run; all `\opentype`, `\openSearch*`, `\openExhCert*`, `\openCoprime` (1,139 vs 1,038 today), `\openRuleFires`, `\openLeanOutside` are old. E is 553 on today's cases (my recount), not 648.
- **I2 Frame headline.** frame.md says 19,082 settled and 3,334 open (twice); the macros give 19,086 and 3,330 (Z110's four sets). C111.md also says 3,334.
- **I3 "Ten twins" (frame, findings F18) vs three.** Four (243,121,40) twins are now Z110, two (343,·,·) twins fall under C112 (on paper), N14829 was never open: three (243,177,96) remain.
- **I4 NL question.** frame.md §9 lists "the NL question (O33)" and the old open section poses it; R117 shows Polhill 2009 contains the family for all m ≥ 5; `rem:nl` (§8) already says so. §9 drops it.
- **I5 ProofXiv priority.** R118 says A first for 27 rows and B first for 557; the credit-fix log (after R119's dating of our pushes) gives A first for 10 and B first for 3. R118's report is not corrected; the paper must use the log's numbers (and a script, not the log).
- **I6 He–Wu's own count.** Their repository (4 commits, 2026-08-24) reports 67,823 → 22,462 (44,872 + 456 + 29 + 4 = 45,361); our `\heWuSettled` is 45,364 (22,459). Three cases differ; unexplained.
- **I7 Lean certificate vs sieve credit.** The old reach tables' "Settled" (by certificate) and the sieve's family totals differ (§3: 447 by certificate, 808 credited; line blocks 75 vs 77; Rule P 41 vs 104; Turyn 6,073 vs 5,907). Not an error, but the combined table must say which it prints (D2).
- **I8 exp27.** overview.py puts "Exponent 27, prop:exp27" (4 cases) in §3; sieve.py credits those rows to full weight (§3); frame line 90 says App. B.4 (§6).
- **I9 Line tomography.** §7's sentence says 264 + 12 = 276, the table 278 (Z109); known from frame, still open.
- **I10 Gordon-decided sets.** `\gordonDecidedExists` and `\exGordonDecided` are both 18 (two scripts, one number).
- **I11 Corrections still open in v2.0.** corrections.md says N14604 and N31832 are still Open in v2.0; in fact 14 of the 17 are (all but N67, N73, N63319).
- **I12 Johnson first-public count.** R119: "about 2,300 rows of Z46–Z110"; credit-fix log: 2,275 over Z34, Z46–Z110 (incl. Z34's two sets, which R119 lists as the exception to "Z1–Z45 first"). Use the script's 2,275.
- **I13 "163 triples"** (frame §8 note) vs `\exTriples` 162 (N2996 is Gordon's since baseline-3; the c7 log says so).
- **I14 Cross-table t4 counts.** progress.md's "both 3,734" (v ≤ 1e5, QVMAX 2000) then "3,746/3,790 reproduced" after the C91L0 rerun; out3/t4_summary covers all v (21,536 open hits). Which number is "Rust hits on t4, v ≤ 100,000" needs one definition (E20 fixes it).
- **I15 Bridges for AH/Tan.** frame/§2 present the weighing-matrix bridge as immediate; R112 F12 lists the G-developed matrix bridge as not in Lean. Fine for a computed result, but the text must not call it Lean.

# P2 completeness audit (2026-11-27)

Target: `papers/P2/main.tex` and `papers/P2/sections/*.tex` (draft at the worktree head, data at tag
`signed-difference-sets/p2-baseline`, fc9b1cd, 2026-11-26 20:05). Question: what the project has established that the paper
lacks or under-represents. Correctness is out of scope. Method: every `% C<n>` comment, `\zrows{Z<n>}` and citation in the
sections was matched by script against `claims/_claims.md`, `solutions.md`, `objects/_objects.md`, `corrections.md`,
`instances.csv` and `papers/P2/build/numbers.tex`; prose was read where a claim appears only in a comment.

## 1. Verified claims

102 of the 103 claims are verified (C6 superseded, C12 open). Every claim is named in some `% C<n>` comment or the
appendix table (`sections/appendix.tex`) except: C6, C7, C12, C23, C38, C39, C47, C55, C62, C78, C103.

| Claim | Status | Cases (Z) | In the paper | Verdict |
|---|---|---|---|---|
| C6 | superseded by C13, C14 | — | absent | fine |
| C12 (NL family) | open | — | `open.tex`, the open question | fine |
| C7 marked counts per coset (A2), LP form | verified, origin "ours" | Z16 236 + Z38 1 | only as a phrase: `method.tex` Table tab:tests row "Self-conjugacy"; `tables.tex` l.25; `reach.tex` l.12 (largest reach of all, 13,098) | **under-represented**: the criterion with the largest reach in Table tab:reach has no statement; a reader cannot tell what "marked counts" are (m_h with \|a_h\| <= m_h <= c, m_h = a_h mod 2, sum m_h = k) |
| C23 composite modulus (CRT) | verified | Z22 132 | phrase "several moduli by CRT" (tab:tests, tab:settled, tab:reach) | acceptable as auxiliary; one sentence after Thm turyn would do |
| C38 divided vector + Turyn residue | verified | part of Z43 (14) + Z63 | phrase only ("residue class ... on the divided coset sums", tab:tests) | under-represented, see C34/C36 below |
| C39 value counts of the divided vector | verified | part of Z43 (52) | tab:reach l.16 "Divided contraction, value counts" (reach 9,613, 5th largest) | **under-represented**: no statement of the divided demands (C34: W/p on H' with square sum (k + lambda(pc-1))/p^2; C36: W/p^2 two levels down); only the sentence `preliminaries.tex` l.61-63 "Applied level by level ... divides the contraction ... by p^b" with the comment `% C28, C29, C34, C36, C63` |
| C47, C55, C62 mod-q split (exact relations; on a quotient; on orbits) | verified | Z79 1 + Z80 41 + Z81 45 = 87 | tab:tests row "Mod-q vanishing ... verified Fincke-Pohst lattice enumeration"; Thm modq (C24) is only Pott's vanishing lemma | **under-represented**: the reduction from C24 to linear rows mod q per branch, and the Lean-verified Fincke-Pohst enumeration (LDL^T checked over Q) are a distinctive formal-methods contribution with no description |
| C78 orbit fibres on an enumerated image (F2) | verified | 191 of Z56's 350 | tab:tests "orbit fibres on an image"; tab:settled cites `\S sec:multipliers` (prelim l.114-117, comment `% C66, C67`) | **under-represented**: 350 cases rest on C67/C78, described by one sentence on orbit congruences; no statement of C67 (rigid image) or C78 (chain of quotients with signed orbit-size tables) |
| C103 contraction then lift | verified | Z33 9 | tab:tests "Small cases" | fine (small cases) |

Claims that appear only as comments on prose (not a numbered statement) and whose prose was checked to describe them:
C10, C16 (prelim l.91-96), C28 (Thm halving, general c), C29 (only "with a second modulus" in tab:settled/tab:reach, Z48 11
cases; the CW(195,100) proof uses it), C34, C36, C63 (prelim l.61-63; "the Ma tower" appears only in tab:settled l.36, Z64 2
cases, never explained), C52 (Baumert sentence), C66, C67 (prelim l.114-117), C74, C85 (rule D, results l.796-804), C90, C93
(SC2, results l.424-431), C98, C99, C102 (join list, results l.855-863). Of these, C29 (Ma x Turyn, `maCombRule`), C63 (Ma
tower) and C66/C67 have no statement anywhere; C29 is stated only implicitly inside the proof of Thm cw195.

Lean rules with no claim (so rightly not presented as results): `IndexQ`, `IndexQSign`, `OneZero` (not in the library root
`lean/SignedDifferenceSets.lean`; state.md "Decisions pending (4)" lists them with reach 7,144). Nothing to add unless they
are claimed and imported.

Verdict part 1: no verified real result is wholly absent; five are present only as a phrase in a table (C7, C39 with
C34/C36/C38, the mod-q split C47/C55/C62, C78 with C67, C29), together about 820 settled cases (237 + 135 + 87 + 350 + 11), and C7 and C39 are the 1st and 5th largest reach in tab:reach.

## 2. Solutions Z1-Z101

Every Z except Z100 appears through `\zrows{Z<n>}`: the 84 nonexistence Solutions in `tables.tex` tab:settled, the 16
existence Solutions (Z3-Z7, Z12-Z14, Z20, Z21, Z23, Z34, Z49, Z50, Z96, Z101) in `constructions.tex` tab:sets. Z100 (no
CW(195,100)) is Thm cw195 in `tables.tex`; correct, since it is outside the SDS table. No Z is missing.

Existence Solutions whose construction is not described:
- **Z49 (16 sets): the doubling is absent.** tab:sets row "Cyclotomy on products of fields, semilinear cyclotomy, and
  transported constructions" hides 8 doubling sets (N448, N463, N3539, N931, N933, N934, N449, N939; objects O79-O84, O101,
  O104). The doubling D = (1+u)Z + (1-u)T from a halved SDS Z and a weight-n/4 element T inside Z's zeros (twisted for r >= 2)
  is `ideas/I21.md`; its credit (Arasu-Leung-Ma-Nabavi-Ray-Chaudhuri 2006 Thm 2.3 for weighing matrices; the extension to
  lambda != 0 and the twisted form ours) was fixed by `reviews/R34.md` (verdict FLAWED, credit). It is the converse of
  Thm halving's c = 1 split, which the paper does state; `almnr` is cited only for the odd-fibre split (results l.866).
- Z49's other two methods are only named: "generalized cyclotomy on products of fields" (X3: N236, N1008, N11602) and
  "semilinear cyclotomy" (X1, unions of Frobenius orbits of cyclotomic classes: N14597, N14828, N31880, N31994), `ideas/I19.md`.
  Credit facts not in the paper: O64 (N14597) is the Paley set of GF(243) minus the Berlekamp-van Lint-Seidel PDS
  (243,22,1,2) (`objects/_objects.md` O64, R34); N14472 (243,82,1) in C3^3 x C9 is He-Chen-Ge Thm 4.1 transported to a
  non-split index-3 subgroup (O103) -- the credit paragraph names only the different set (363,122,1) (O504, in Z96).
- Z14: of the 7 PDS sets only the two Calderbank-Kantor ones get a source; the PDSs behind N672, N678 (3-subgroup partial
  congruence partition), N738, N744 (NL_8(5) in C2^2 x C4^2, C8 x C8) and N16957 (L_16(7) in C16 x C16) are uncited (objects
  O26, O27, O29-O31; credited in `reviews/R9.md`).
- Z13: N352 (49,33,1) is a union of order-16 cyclotomic classes of GF(49) (O24) but sits in the row "Search with a prescribed
  automorphism group".
- Z12: N130, N132, N137, N139 also come from a (4,4,4,1) relative difference set in C4 x C4 and N170 from the rook-graph PDS
  (Z12 origin, O17-O20, O22); not said.
- Z20: `reviews/R96/summary.md` section 4 identifies N3486 and N11650 as G - Y for the Singer set of PG(2,q), q = 19, 25,
  contracted to the index-3 quotient; the paper says only "search with a prescribed automorphism group".
- Z50 + Z96 + Z101 (410 sets): the methods paragraph names five methods but gives no count per method; the block family
  (c q^2, q^2 + c - 2, c - 2) that generalizes He-Chen-Ge (S6: O140, O141, O202-O205, O208; for c != 3 no source, R96) is not
  mentioned.

**Case accounting does not close (numbers.py vs the text).** `build/numbers.tex`: openAfterHeWu 22,459 = ourRows 18,983 +
stillOpen 3,437 + 39. The text accounts for 14 of the 39 (correctionsOpen). The other 25 are not mentioned anywhere:
- 19 rows we settled in Lean but did not make Solutions because Gordon's update `0363d5b` (2026-11-12) had them first
  (`scratch/solutions-draft/unplaced.tsv`, the user 2026-11-25): 13 none (N207, N491, N6435, N7156, N32504, N32514, N32521,
  N32530, N32537, N32571, N51459, N51489, N51497) and 6 exists (N319, N320, N29863, N44062, N44153, N62263);
- 6 rows Gordon decided upstream that we did not prove (N1797, N2714, N3844, N3846, N6434, N11104; "Character search
  (Gordon 2026)").
`numbers.py` already computes `\leanOther` (33) and `\gordonOwn` (6) but no section uses them. A reader adding the
introduction's numbers finds 25 cases missing.

## 3. Lean-checked objects

Of the 524 objects, 476 are the sets of the existence Solutions and are covered by section 5's counts. The rest:

| Objects | What | In the paper | Should it be |
|---|---|---|---|
| O1-O5 | classical test sets (Singer (7,3,1), CW(7,4), CW(4,4), N1, N2) | no | no |
| O28 (N735), O32 (N17201) | NL_8(5), NL_16(9) sets, m = 3, 4 of the NL family | `open.tex` l.21-26 and Ex. pds ("Lean checks the two resulting signed difference sets") | yes, done |
| **O33** | (4096, 2146, 1122) SDS in C2^12 from an NL_64(33) PDS, m = 6, Lean `O33.hasSDS`, `O33.isPDS` (`lean/SignedDifferenceSets/O33/Set.lean`, in the root, commit e8028fa, 2026-11-27) | **no**: `open.tex` says m = 6 is known only from Kohnert's search, as the complementary NL_64(30) | yes, one clause in `open.tex`: Lean now checks m = 3, 4 and 6, so the open part is m = 5 (not Lean-checked) and m >= 7. Note O33 postdates the baseline tag (fc9b1cd, 2026-11-26), so the tag must move or the clause cite the commit |
| O59, O60, O68-O70, O85-O100 (21) | valid Lean-checked witnesses (`Answer.N<id>.hasSDS`) for 21 of the 22 rows Gordon lists as existing whose every stored set fails the SDS check; 148 of 279 stored sets fail (journal.md 2026-11-07 00:50; state.md "Needs the user", proposed corrections) | **no** | yes once the user approves the correction (it is not in `corrections.md`); it belongs next to tab:corrections |
| O236 (N7891) | the 22nd such row; no witness of ours; fixed upstream in 0363d5b (R96 section 4) | no | only as part of the item above |
| O9, O11, O71-O78, O102, O105-O107 | the corrections' sets | tab:corrections | done |
| O109, O110, O498, O511, O512, O519 | sets for rows Gordon's update 0363d5b had before our find (not Solutions) | no | as part of the 25-case accounting gap (section 2) |

Records side note (not a paper gap): the Lean column of `objects/_objects.md` is stale for O13-O32, O34-O37 and O39 ("—" or
"— (pending)") although their rows are Lean-checked (`Answer.N<id>.hasSDS`, Z12, Z13, Z14, Z20, Z21 in `solutions.md`).

## 4. Corrections

All of `corrections.md` is in `tables.tex` tab:corrections or its lead sentence: the 7 cyclic Paley-and-zero rows, N67, N73,
N49624, N14471 (with the Example 4.2 note), N14604, N31832, N63319, and N63320 ("since corrected" upstream). Nothing missing.
Two related items that are not in `corrections.md` and therefore not in the paper: the invalid stored sets (section 3, pending
the user) and the fact that the corrections were reported to Gordon with P1 v1 on 2026-11-09 (`corrections.md` column Sent);
the paper never mentions P1 or that report.

## 5. Understanding and Reviews

### Credit and priority (Reviews that changed credit)

- **Gordon's repository update 0363d5b (2026-11-12) is never mentioned.** `refs.bib` pins `gordon-db` to e3bf810 and the
  text says only "In the version we started from" (`introduction.tex` l.12) and, for N63320, "the repository has since corrected
  it". `reviews/R96/summary.md` section 4: about 100 of our Solution rows changed status upstream; Z3-Z6 and all of Z12 are now
  "Yes (Noncyclic exhaust)"; Z20's N1164, N11991, N3486, N11650 appear there "after our email of 2026-11-09 (our dates
  earlier)". A reader comparing with the live repository will see these as Gordon's; the paper should state the dates (P1 v1
  sent 2026-11-09, `papers/_papers.md`; the update three days later).
- **N2996 (120,51,2), O149, is counted as ours although Gordon had it first.** It is in Z50 and in `\ourExists`; Z50's origin
  in `solutions.md` says "N2996 (O149) was in Gordon's update 0363d5b before our find, so not new (credit Gordon 2026)". The
  analogous rows N319, N320, N29863, N44062, N44153, N62263 were kept out of the Solutions for exactly this reason
  (`scratch/solutions-draft/unplaced.tsv`). The credit paragraph of `constructions.tex` (l.97-104) does not mention it.
- R96 section 4 also credits O498, O511, O512, O519 to Gordon 2026 (O511/O512 there as "ChatGPT Oct 2026: Singer-subgroup
  construction") and O512, O498, O519 to the FMX family; they are not Solutions, so only the accounting gap (section 2) applies.
- R34 (doubling = ALMNR 2006 Thm 2.3): the method itself is absent (section 2), so the corrected credit is absent too.
- Checked and reflected: R2 (N67, N73 -> corrections), R38/R103 (rdscomb; n = 0 mod 4 stated), R51 (Arasu-Ma 2001 Thm 3.1 on
  Thm defect), R65 and R82 (Tan Thm 3.4), R100 (McFarland thesis on Thm mcfarland), R101 (no (64,21,8,6) PDS, constructions
  l.101-103), R102 (credits of Thm leungschmidt, Thm pds, Thm ramified, Thm planar), R104 (NL family, `open.tex`).

### Why the open cases resist (`understanding.md`, Blocks)

`open.tex` explains only the 2,298 open cases with gcd(v,n) > 1 (`\openGcd`). Absent:
- the other **1,139 open cases with gcd(v,n) = 1**, where Thm mcfarland applies but the orbit search is cut (`understanding.md`
  "search power"; `experiments/E10.md`: 850 cut at <= 50 orbits; `experiments/E11.md`: 3,473 cut at 10^5 nodes, both before
  later rules shrank the set);
- the **existence side**: p-groups with n a power of p where sets probably exist but no construction is known, e.g. the ten
  non-elementary twins of the semilinear-cyclotomy sets (N14598-N14600, N14602, N14829-N14831, N14833, N31881, N31995;
  `ideas/I19.md`) that need a Galois-ring or lifting construction;
- the **core K** characterisation: no usable multiplier, every congruence modulus below c, quotient vectors exist on every
  quotient (`understanding.md`); and the negative result below (section 6, D14x);
- a count for "For some of them our searches find no signed difference set" (`open.tex` l.17): state.md (P2 section, 2026-11-25)
  speaks of 1,121 "A rows with computational proof only"; the paper gives no number and no pointer to the data;
- 98 still-open rows already have generated Lean row theorems outside the library root (`scratch/w19/settle-*-new.tsv`:
  `IndexQRows` 63, `IndexQSignRows` 23, `RigidRows` Parts 04-17 9, `OneZeroRows` 3). IndexQ/IndexQSign is R67's index-q
  reduction (SURVIVES) with no claim; state.md lists it as pending decision (4) with reach 7,144. Either claim and build it, or
  the open section should say these certificates exist but are unchecked (kernel cost). UNCLEAR whether they build.

### Other understanding points

- "The element of order 2 splits an SDS ... conversely a known halved set plus a weighing element inside its zeros builds new
  sets (I21)": only the first half is in the paper (Thm halving).
- "The smallest open rows yield to exhaustion ... up to v = 36; at v = 39-49 the same search already times out": `open.tex` lists
  the smallest open cases (v = 45, 48, 60) without saying why exhaustion stops there.
- "Generators are untrusted like solvers": Lean rejected a `halfrows.py` certificate that cited an orbit proof by its leaf
  count, and the cited rows were exactly the ones with a set (N9540, N9542). With R57 (x_modq_split gave false NONE on invalid
  tasks), R60 (a two-engine agreement that was not one) and R63 (float ILP kills), this is concrete evidence for the paper's
  trust model; `ai.tex` is still a `\todo`, `method.tex` gives none of it.
- Represented: the table counts, "every none rule is local" (introduction, method), the database lags (corrections), kernel
  memory as the bottleneck (`open.tex`, one clause), tomography as the global argument (Thm ils, section res-lines).

## 6. Major lines of work and negative results

Ideas I1-I25 (`ideas/_ideas.md`) against the paper: I1, I2, I3-I6, I7, I8, I9-I18, I22-I25 are represented (as statements,
the tests table or the open question). Not represented or only named:
- **I21 doubling** (8 sets, the converse of Thm halving): absent (section 2).
- **I19 cyclotomic and Singer constructions** (X1 semilinear cyclotomy, X2 signed projected Singer RDS with d >= 3, X3
  generalized cyclotomy on products of fields; O61-O70): one table label, no description (X2 gave only O68, a witness for an
  invalid stored set, so its absence is consistent).
- I20 (Ma at equality as a filter) and I24's Ma tower: the tower is one word in tab:settled.

Negative results a reader would expect (none is in the paper):
- **D14x** (`scratch/d14x/report.md`, journal 2026-11-09 22:22, `understanding.md` Blocks): no published Ma-type exponent bound
  for non-cyclic Sylow subgroups transfers to SDS (Ma-Schmidt 1995 Lemma 3.2 and the Hadamard descents need D >= 0 or a +-1
  array), and the "no-loss" Ma lemma is false for SDS: it would rule out 70 cases that have a set (e.g. N2, N127, N658). This
  explains why Thm ma is stated only for H = Z_{p^j} x K and why the core open cases resist; fits as a remark after Thm ma or
  in `open.tex`.
- **D15x** (`scratch/d15x/report.md`): pairs of quotients kill none of the 107 core rows, even with Ma's constraints; only all
  quotients at once (line tomography) does. A one-line motivation for Thm ils in `preliminaries.tex` section fourier or
  `results.tex` section res-lines.
- "Counting the plain coset sums adds nothing beyond C7's LP (`x_counts`, 0 kills on 3,428 rows)" (`understanding.md`).
- Redundancy between criteria (`state.md` P2 section, theorem map: C21 in C29, C32 in C35, C59 in C95, C77 in C82, C87 = C50 at
  H = G, C15/C16 in C9/C10, C17/C19 in C22; coverage map: C5, C13, C14 inside C7): the paper notes one case (Thm sylow contains
  part 1 of Thm smallexp); a short paragraph before tab:reach would let readers read Settled vs Reach correctly.

Lesser leads, optional:
- K3 (R94 SURVIVES, R95: not in Leung-Ma-Schmidt 2004 or Leung-Schmidt 2005, adds at most two LMS 2009 parameter sets up to
  t = 8): a remark on difference sets of order 4^e on Z2 x A x B; not in Lean, so only as an open question.
- E6 (`experiments/E6.md`): octic cyclotomy for every q = 1 mod 8 up to 10^5 found sporadic sets beyond the table besides O12;
  could be labelled computed data.
- The multiplier theorem for non-squarefree n was formalized through Witt vectors (I13, C9/C10); `method.tex` does not say
  how Thm mcfarland was proved in Lean, though it is the base of 4,223 cases (Z15 + Z27).
- `ai.tex` is a `\todo`: the workflow (ideator rounds, refuter Reviews R1-R104, exploration rounds of 2026-11-15/17 deciding
  about 3,087 rows before Lean) has no description yet; tab:sets uses "Searches of 2026-11-15/17" as a method name.

## Literature and sources opened

- Gordon's repository, `gh api repos/dmgordo/signed-difference-sets/commits`: 0363d5b dated 2026-11-12 ("Add files via upload")
  follows e3bf810 (2026-04-24). Its `sds.json` (fetched into the session scratchpad, not the repo) checked against
  `instances.csv`: **106 of our Solution rows are no longer Open upstream** (87 No, 19 Yes/All), by Z: Z28 17, Z30 17, Z33 9,
  Z11 8, Z15 7, Z8 6, Z10 6, Z24 5, Z27 4, Z26 2, Z1, Z2; Z12 10, Z20 4, Z3, Z4, Z5, Z6, Z50 1. Comments there: "Character
  search (Gordon 2026)" 56, "Noncyclic exhaust" 40, "Cyclic exhaust" 4, "Gordon 2026 character/multiplier search" 3 (including
  N2996 (120,51,2) and N1164, N11991), "ADS construction from Singer projection, q = 19 / 25" 2 (N3486, N11650). None names our
  work. N58470 (455,71,7) is still Open there. This confirms R96 section 4 and makes the missing priority statement concrete.
- No literature search beyond that: the question was completeness, and the credit literature is covered by R34, R95, R96,
  R100-R102, R104, whose conclusions were checked against the text above.

## Ranked: what a reader would miss first

1. Priority and the upstream update: 106 of our settled cases are now listed as decided in Gordon's repository (0363d5b,
   2026-11-12, credited to Gordon's own searches) three days after P1 v1 reached him; the paper never mentions the update, P1,
   or the dates. -> `introduction.tex` after Thm main, or a short "History" paragraph; cite P1 and 0363d5b in `refs.bib`.
2. N2996 counted as ours though Gordon had it first (Z50 origin says so), inconsistent with the six rows excluded for the same
   reason. -> drop from Z50/`\ourExists` or credit Gordon in `constructions.tex` l.97-104 (needs the user: Solutions).
3. The case arithmetic does not close: 25 of the 22,459 cases (19 we proved but Gordon decided first, 6 Gordon decided alone)
   are nowhere. -> one sentence in `introduction.tex` using `\leanOther`/`\gordonOwn` from `numbers.py`.
4. The doubling construction (8 sets, I21, ALMNR 2006 extended to lambda != 0) is not described or credited. -> its own row in
   tab:sets and a paragraph after Thm halving or in `constructions.tex`.
5. Why the open cases resist: the 1,139 open cases with gcd(v,n) = 1, the existence side (p-groups, n = p^e; the ten twins of
   the semilinear-cyclotomy sets), the computational-only count, and the 98 open rows with generated but unbuilt Lean
   certificates (IndexQ, OneZero, RigidRows 04-17). -> `open.tex`.
6. Negative result D14x: the no-loss Ma lemma is false for SDS (70 counterexamples among existing cases), and the published
   non-cyclic bounds need D >= 0. -> remark after Thm ma or in `open.tex`.
7. Criteria with large effect but no statement: C7 marked counts (largest reach, 237 cases), the divided contraction's demands
   C34/C36/C38/C39 (135 cases, 5th reach), the mod-q split with verified Fincke-Pohst (C47/C55/C62, 87 cases), orbit fibres
   C67/C78 (350 cases), C29 (11). -> short propositions in `results.tex` sections res-ma and res-multipliers, or in `method.tex`.
8. O33 (m = 6 of the NL family) is now Lean-checked; `open.tex` still says m = 6 is known only from Kohnert. -> one clause in
   `open.tex` (needs a baseline move; O33 is after the tag).
9. Invalid stored sets in Gordon's repository (148 of 279 fail; 21 Lean-checked witnesses O59, O60, O68-O70, O85-O100) --
   pending the user's approval as a correction. -> next to tab:corrections once approved.
10. Construction details and credits for Z49's cyclotomic sets (BvLS PDS in O64; N14472 transported HCG), Z14's PDS sources
    (R9), Z13's N352 (cyclotomic, not search), Z20's Singer-projection structure, Z12's RDS/PDS alternatives. -> tab:sets and
    the credit paragraph.
11. D15x (pairs of quotients too weak; tomography needed), criterion redundancies (theorem map), the untrusted-tool incidents
    (halfrows.py, R57, R60, R63) for the trust model and `ai.tex`, Witt vectors for Thm mcfarland's Lean proof, K3, E6.

## Verdict

FLAWED (as a completeness check): no verified result is wholly absent and every Solution and correction is covered, but the
paper omits the priority/credit facts of the upstream update (items 1-3, verified against Gordon's 0363d5b), one construction
method with its credit (item 4), and the explanation of the open remainder and its negative results (items 5-6).

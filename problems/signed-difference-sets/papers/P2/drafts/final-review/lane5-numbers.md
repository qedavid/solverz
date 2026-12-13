# Lane 5: numbers and consistency (P2 final review)

Reviewer: lane 5 (numbers, internal references, Lean names, defined terms, captions).
PDF: `drafts/final-review/P2-review.pdf` (125 pages). Data read in the working tree at commit dcc0cf3f
(`papers/P2/data/`, `instances.csv`, `lean/SignedDifferenceSets/`). Scripts: `lane5-numbers/`.
Status: complete.

Summary: every count I recomputed from the data matches the print, and every sum adds up. Findings: wrong 4 (a false
sentence about Table 7, two wrong cross-references, the internal tag named as the public one), overclaimed 1 (Table 9's
Total counts overlapping rows), unclear 6, minor 6.

## 1. Numbers recounted

All counts below were recomputed by my own scripts from the data files named, not read from the generators.
"OK" means the printed value equals my recount.

### Abstract and Section 1 (pp. 1, 3-6)

| Printed (page) | Recount | Source | |
|---|---|---|---|
| 22,325 cases open in v2.0 (p. 1, 3) | 22,325 | cases.tsv `gordon_v2.0 = Open` | OK |
| 19,012 settled (85.2%) (p. 1, 3) | 19,012; 19,012/22,325 = 85.16% | `census = ours` | OK |
| 457 with a set, 18,555 without (p. 1, 3) | 457 / 18,555 | `census = ours` by `status` | OK |
| 13,834 cases and 51 sets with our first public record (p. 1) | 13,834 / 51 | `first_public = ours` on ours, and on ours with a set | OK |
| 252 verified (p. 1) | 252 = 231 Johnson + 21 published | `census` | OK |
| 457 sets have 146 parameter sets (p. 6) | 146 | keys of the 457 | OK |
| settled + verified + not settled = 19,012 + 252 + 3,061 = 22,325 | 22,325 | | OK |

### Section 10 (pp. 64-71)

| Printed (page) | Recount | Source | |
|---|---|---|---|
| v1.2: 70,543 cases, 5 <= v <= 883, lambda from -1 to 454 (p. 64) | 70,543; v 5..883; lambda -1..454 | cases.tsv keys | OK |
| v1.2: 67,823 open, 2,574 none, others with a set (p. 64) | 67,823 / 2,574 / 146 (87 Yes + 59 All) | `gordon_v1.2` | OK |
| He and Wu decide 45,364 = 45,361 by four criteria + 3 constructions (p. 64) | 44,872 + 456 + 29 + 4 = 45,361 (Thms 3.2, 4.2, 4.4, 4.7); 3 constructions | instances.csv `evidence` | OK |
| 22,459 left open by He and Wu (p. 64) | 22,459 | | OK |
| v2.0 decides 134 of them; we settle 124 as well, verify 4 more; 60 of the 124 first public in our repository (p. 64) | 134; 105 with a Solution + 19 with our own Lean answer = 124; 4 with a Lean theorem of a published set (first_public `literature`); 6 without a Lean theorem; first_public `ours` 59 + 1 = 60 | cases.tsv | OK |
| 22,459 - 134 = 22,325 | 22,325 | | OK |
| Figure 4 bars: 22,325; -793; 21,532; -10,749; 10,783; -778; 10,005; -5,645; 4,360; -590; 3,770; 0; 3,770; -457; 3,313; -252; 3,061 (p. 65) | families 3/4/5/6/7/8 = 793/10,749/778/5,645/590/457; every difference checks | sieve.tsv `family` | OK |
| 141 of 146 parameter sets have no set on another group in v2.0 or literature (p. 65) | 141 (the 5 others: (48,24,8), (64,22,6), (125,28,3), (243,82,1), (256,106,42), the 5 asterisks of Table 14) | cases.tsv | OK |
| All 146 have lambda > 0 and none satisfies k(k-1) = lambda(v-1) (p. 65) | true | | OK |
| Table 4, Sets column, sum 457, and every row (p. 66) | 142/133/38/36/31/20/13/9/8/8/4/4/3/3/2/1/1/1 | existence/methods.tsv `method_class` | OK |
| Table 4, Found column (p. 66) | 175/141/42/57/151/20/44/9/8/8/4/4/3/3/2/1/1/9 | methods.tsv `method_class` + `also_classes` | OK (see finding M3 for a method that is missing) |
| Table 5 (p. 67): 19,012; 252 = 21 + 231; 3,061 = 87 + 92 + 15 + 1,943 + 924; total 22,325 | 87 (66 Johnson Lean + 21 4ndrxxs Lean, compiled), 92 (best evidence replay), 15 (written), 1,943 (claim), 924 (no claim) | cases.tsv `claims`, `compiled_here` | OK |
| Table 6: 21 cases (p. 67) | 21 (18 sets, 3 none) | `census = published` | OK (count of rows: 7 + 2 + 1 + 1 + 7 + 3 = 21) |
| 924 open cases have 479 parameter sets; smallest (200,124,24) in Z10 x Z20 (p. 67) | 479; smallest v = 200, (200,124,24) [10,20] | | OK |
| all 386 cases not settled here with v < 200 claimed decided in [56] (p. 67) | 386, all with a Johnson claim | | OK |
| searches found no set for 2,006 cases not settled here, all 1,027 with gcd(v,n) = 1 (p. 67) | 2,006 searched (2,005 with output none/no set, 1 with "no verdict" only); 1,027 gcd 1, all searched | open/searches.tsv, open/late.tsv | OK |
| 532 labelled E (p. 67) | 532 | `kind = exhaustive` on not-settled | OK |
| Johnson gives an answer for 519 of the 532, always none (p. 67) | 519 (504 Johnson only + 15 Johnson and 4ndrxxs; 1 more has only a 4ndrxxs claim; 12 none) | | OK |
| 12 of the 924 open have an exhaustive search (p. 67) | 12 | | OK |
| 3,061 cases: 1,720 parameter sets, v <= 499, 2,334 non-cyclic, 727 cyclic, 2,136 with n a square (p. 68) | 1,720; 499; 2,334; 727; 2,136 | | OK |
| trivial multiplier group: 200 by q = 1 (mod e), 58 by meeting groups (p. 68) | 200 / 58 | own classifier (`types.py`) | OK |
| Corollary 2.12 gives a nontrivial multiplier on G/U in 1,285 cases (p. 68) | 1,285 of the 2,034 with gcd(v,n) > 1 | own computation (`cor212.py`) | OK |
| two primes divide gcd: 1,261 settled, 556 not settled (p. 68) | 1,261 / 556 (110 verified) | | OK (but see finding W1) |
| 50 cases with G a p-group and n a power of p (p. 68) | 50 | | OK |
| Table 7, every cell (p. 68) | 258/46/73; 431/272/44; 338/178/23; 556/40/306; 25/20/4; 152/117/20; 729/0/202; 538/45/237; 34/9/15; smallest cases as printed | own classifier, independent of `open/typology.tsv` | OK |
| Table 7 columns sum to 3,061 / 727 / 924; gcd-1 block sums to 1,027 | yes | | OK |
| Table 8: the 15 smallest cases, n, type, E/N, claims (p. 69) | rows N280 ... N915 as printed; next is (72,27,2) | | OK |
| (4606,3070,2046): n = 1,024; kernel of order 14; 9 orbits of sizes 69 x4, 23 x2, 3 x2, 1; n + 14 lambda = 29,668 (p. 70-71, 101) | all hold (329 = 4·69 + 2·23 + 2·3 + 1) | arithmetic | OK |
| RDS (469, n, 208, 92/n): 208^2 > 469 · 92 (p. 70) | 43,264 > 43,148 | arithmetic | OK |
| Table 9 totals 8,551 / 569 / 183 (p. 70) | column sums 14 + 664 + 3,746 + 4,127; 0 + 512 + 44 + 13; 0 + 4 + 45 + 134. Against experiments/E20/README.md: first program hits 14 of 68, 1,176 = 664 + 512 of 2,622, 3,790 = 3,746 + 44 of 18,868, 4,140 = 4,127 + 13 of 35,310; 8,551 of 9,120 reproduced by E21 | arithmetic; E20 README | OK (but see finding O1 on the Total row) |
| 107 cases in the local-global computation (p. 69) | 107 | census/constants.tsv `localGlobalCases` (not recomputed) | OK as data |

### Section 11 (pp. 71-74)

| Printed (page) | Recount | Source | |
|---|---|---|---|
| 133,406 constants in 3,259 modules, no other axiom (p. 72) | 133,406; 3,259; 0 offenders | data/method/axioms/AxAll.out | OK as data |
| (45,37,21) in Z3 x Z15: n = 16, s = 31, row 290, 500 rows, 38 s, c = 5, q = 4, 31^2 = 37 + 21·44 (p. 72) | N290 = SDS(45,37,21,[3,15]); BoxRows/Part01.lean has 500 rows and line 19 is the printed row; build_times.tsv 38 s; 961 = 961 | lean/, data/method/build_times.tsv | OK |
| 3,492 Lean files (60 MB); 3,259 root files; 925,047 lines; 52,209 theorems; 514 + 2,745; 233 others (p. 73) | 3,492 `.lean` files in the working tree; size.json 60,180,806 bytes, 3,259, 925,047, 52,209, 514 + 2,745 = 3,259 | find, data/method/size.json | OK |
| 19,393 cases with a Lean theorem cite 8,397 distinct theorems (p. 73) | 19,393 / 8,397 (19,012 ours + 231 + 21 + 128 decided by v2.0 + 1) | cases.tsv `lean` | OK |
| 2,692 modules, 110 hours, 12.3 GB (p. 73) | 2,692; 394,876 s = 109.7 h; 12.3 | size.json | OK as data |
| 87 cases with a formal proof elsewhere, compiled (p. 74) | 87 | | OK |
| 12 cases with a Lean file outside the root (p. 74) | 21 cases have stage `lean-row-outside-root` in open/typology.tsv; 12 of them have their file tracked in git (the other 9 point to the untracked Klein3Rows Parts 13 to 15) | git ls-files | OK |
| six daggered statements listed in 11.5 (p. 73) | Results 3.7, A.20; Props 8.5, 9.12, A.34; Cor 9.5: exactly the six statements printed with a dagger | PDF text | OK |

### Section 12 (pp. 74-75)

| Printed | Recount | |
|---|---|---|
| Problem 1: (243,177,96) exists in Z3^5, Z3^3 x Z9; none in Z3 x Z81, Z243; Johnson claims none for Z3^2 x Z27 and Z9 x Z27 | as printed | OK |
| Problem 4: 93 cases not settled here with abs(s) = k - 2, 25 of them open | 93 / 25 | OK |
| Problem 5: 306 open cases of the type "two primes divide gcd" | 306 | OK |

### Appendix B (pp. 97-101)

| Printed | Recount | |
|---|---|---|
| Table 11: 532 (142), 496 (153), 978 (732), 1,055 (0); sums 3,061 and 1,027 | 532 (142) / 496 (153) / 978 (732) / 1,055 (0), best label per case from open/searches.tsv (`table11.py`) | OK |
| 114 of the 532 E cases with a reduction on a review only; 138 with the exact recomputation by one program (p. 100) | 114 / 138, disjoint | OK |
| 1,760 cases not settled here with v < 384 (Section 4, p. 20; outside my scope, checked in passing) | 1,760 | OK |
| (243,177,96): s = 153 = 54 + 54 + 45; 3 cases | s^2 = 81 + 96·243 = 23,409 = 153^2; 3 open cases | OK |
| Theorem 9.8(c) applies to 26 cases not settled here: 6 with Z not settled, 18 with Z in the table, 2 at v = 198 (p. 100) | 26 = 6 + 18 (7 ours + 11 Johnson's) + 2 | own computation (`doubling.py`) | OK |

### Appendix C (pp. 101-112)

| Printed | Recount | |
|---|---|---|
| Table 12: credited 793 / 10,749 / 778 / 5,645 / 590 / 0 / 457 | sieve.tsv `family` | OK |
| Table 12: settled by its tests 793 / 11,122 / 897 / 7,640 / 703 / 1 / 457 | sieve.tsv `reach_families` | OK |
| Table 12: settled by no other 291 / 9,312 / 227 / 5,618 / 590 / 0 / 457 | sieve.tsv `reach_families` of size 1 | OK |
| 16,495 by one family, 2,517 by several, 84 by three, largest overlap 1,357 (families 4 and 6) | 16,495 / 2,433 + 84 / 84 / 1,357 | OK |
| Table 13, column "Settled by proof", all rows | from sieve.tsv `lean_criterion`: every row matches; sums 439 + 10,982 + 243 + 6,249 + 641 + 1 + 457 = 19,012 | OK (see finding M4 on the two Z2-twist cases) |
| Table 14: 146 rows, 14 with a cyclic group, 5 asterisks | 146; 14; 5 | OK; rows spot-checked (group lists of (243,121,40), (256,70,6), (256,106,42)) |
| Table 3 (Section 7): 29 sets with p \| n, p not dividing v, p not 1 mod exp G; 12 not a multiplier up to sign; 59 with multiplier -1, 15 in elementary abelian 2-groups | 29 / 12 / 59 / 15 over the 455 stored sets | existence/prime_detail.tsv, structure.tsv | OK (see finding U2 on "455") |
| Table 16, every cell | Masselot 5/5/0/0, 5, 0; Gokanakonda 2,968/2,968, 2,966 + 2, first 2,966/2; this paper 19,012, 13,834/51; ProofXiv A 27, 26 + 1, 10/10; ProofXiv B 557, 544 + 13, 5/0; Johnson 21,383 = 18,997 + 252 + 2,134, 701 + 16,585 + 1,078 + 15 + 3,004, 2,156/394; 4ndrxxs 342 = 321 + 21, 36/0 | own script (`table16.py`) from `claims` | OK |
| First record columns sum to 19,012 and 457 | yes | OK |
| No claim of another source conflicts with our answer | 0 conflicts | OK |


## 2. Findings

Ranks as in ADRIAN.md. Source paths are relative to `problems/signed-difference-sets/papers/P2/`.

### Wrong

**W1. A false comparison of the types of the cases not settled here.** PDF p. 68, `sections/census.tex` l. 152-154.
The text says that where two primes divide gcd(v, n), "556 are not settled here, the type with the most cases not
settled here". Table 7 on the same page has 729 cases of type "p^2 || n, Sylow not cyclic", more than 556 (my own
classifier, `lane5-numbers/types.py`, gives the same 729 and 556). The type "two primes divide gcd(v, n)" has the most
cases decided in no source we know (306 of 924), which is what Problem 5 (p. 75) says. Why it matters: a false sentence
next to the table that refutes it. Fix: "... but 556 are not settled here, and 306 of them are decided in no source we
know, the most of any type (Table 7)."

**W2. "Sections 3–8.1" in the opening of Appendix A.** PDF p. 76, `sections/technical.tex` l. 3-4. The range is
`Sections~\ref{sec:family3}--\ref{sec:lines}`, and `sec:lines` is the label of Subsection 8.1 (`sections/lines.tex`
l. 11), so the PDF prints "Sections 3–8.1". The criteria of Section 8.2 (Tan's channels, the join) are among those
Appendix A goes beyond. Fix: `Sections~\ref{sec:family3}--\ref{sec:family7}`, printed "Sections 3–8".

**W3. Proposition 8.5's cases are pointed to the wrong subsection.** PDF p. 52, `sections/lines.tex` l. 259: "the cases
with lambda > 0 that it alone excludes are not settled here (Section 10.4)". Section 10.4 does not mention Proposition
8.5 or these cases; they are in Section 10.5 ("Local and global conditions", p. 69: "the 7 cases with n = 196 in
Z7 x Z49 ... remain among the cases not settled here") and in Section 11.5. I recounted the 7 cases (n = 196 in
[7,49], all not settled here; the eighth, (343,324,128), is settled by Theorem A.1). Fix: `Section~\ref{sec:open}`
(prints "Section 10.5").

**W4. The paper sends the reader to an internal tag.** PDF p. 72 (11.1), p. 74 (11.6), p. 112 (Appendix D intro),
p. 119 (end matter); `numbers.py` l. 17 (`BASELINE = "signed-difference-sets/p2-baseline-8"`), used by
`sections/method.tex` l. 132, `sections/appendix.tex` l. 4, `sections/ai.tex` l. 17. The decision of 2026-12-13 in
`drafts/review-decisions.md` (Send plan, points 3 and 4) is that the public tag is `signed-difference-sets/P2-v1` on a
clean snapshot and that the `p2-baseline-*` tags stay internal. The PDF still names `p2-baseline-8` four times, and that
tag is not in a clone of the repository (`git tag` lists no P2 tag here). Also, the two data files behind Section 11
disagree on what that tag is: `data/method/size.json` records `p2-baseline-8` at commit 52e2d1fa, `data/method/keycheck.json`
records `p2-baseline-8` at commit 803d46db (52e2d1fa is an ancestor of 803d46db), so the tag has moved or one file was
made at another commit. Why it matters: Section 11.6 is the reader's only route to the data, and the numbers of 11.3 and
11.4 are said to hold "at the tag below". Fix: set `BASELINE` to `signed-difference-sets/P2-v1` for the final build and
regenerate `size.json`, `keycheck.json` and the axiom scan at that commit (or print the commit hash once in 11.6).
If this is already planned for the final build, the PDF under review does not show it yet.

### Overclaimed

**O1. Table 9's Total adds rows that overlap.** PDF p. 70, Table 9 (generated by the census/crosstables scripts;
caption "Open entries of other tables that the criteria exclude"). The Total row adds the rows "Difference sets,
v <= 100,000" (3,746 + 44 + 45) and "Difference sets in Z2 x H, folded" (4,127 + 13 + 134), but the same open
difference-set entry can be excluded in both rows. `experiments/E20/README.md` (t5 note): "of the 4,140 open DS
entries behind the killed keys, 800 are also killed in t4". So for the first program the distinct open entries
excluded are 14 + 1,176 + 3,790 + 3,340 = 8,320, not 9,120; the Total 8,551 ("both programs") also counts some entries
twice. Why it matters: the caption and the sentence "Table 9 gives the counts" read the Total as the number of open
entries excluded. Fix: drop the Total row, or give distinct entries and add to the note: "An entry of the table of
difference sets can be excluded both directly and through the fold; the last two rows overlap in 800 entries (first
program)."

### Unclear or unidiomatic

**U1. "the 455 signed difference sets of Section 10.3".** PDF p. 41 and p. 42, `sections/multipliers.tex` l. 238 and
l. 289 (`\exStored`). Section 10.3 counts 457 sets. 455 is the number of stored sets: the sets (343,99,1) and
(343,100,2) on Z7^3 (N31751, N31757) have no stored object and exist only in Lean (existence/methods.tsv, object "—").
I recounted 29, 12, 59 and 15 over the 455 stored sets; they are right. Fix: "A computation over the 455 stored sets of
Section 10.3 (the two sets on Z7^3 exist only as Lean terms) finds ...", and the same at p. 42.

**U2. Figure 4's legend uses "left open" for a defined term.** PDF p. 65, `figures/sieve.tex` l. 30. "Open" is
defined (Table 5) as "decided in no source we know", but the grey bars labelled "left open" include cases decided
elsewhere (the bar "Constructions 3,313" contains the 252 verified cases). Fix: legend "remaining".

**U3. Appendix D does not say that Theorem 6.4's Lean theorem takes the fixed contraction as a hypothesis.** PDF
p. 115, `sections/appendix.tex` (row of `thm:unram`). Theorem 6.4 (one of the five highlighted results, p. 5) assumes
gcd(u, n) = 1 and that every t = 1 + Fj lies in M(n, u). The Lean theorem `IsSDS.totient_mul_le`
(`lean/SignedDifferenceSets/UnramifiedDescent.lean`) is about a function f on Z_u with the autocorrelation identity,
|f(h)| <= c and the hypothesis `hfix`: f(th) = f(h) for every t = 1 + Fu. The step from the printed hypotheses to `hfix`
is Corollary 2.12 (a translate of the contraction is fixed by all t), which is formalized separately but not combined
in a stated theorem. The index's introduction (p. 112) promises "a remark in brackets names a hypothesis that the
theorems have beyond the printed ones, and how it is discharged"; this row has none. Fix: row text "IsSDS.totient_mul_le
(for the contraction, with its translate fixed by the t as a hypothesis; Corollary 2.12 gives it)".

**U4. The words "settle" and "verified" outside their definitions.** The Introduction defines "settle" (our answer as a
Lean theorem) and "verify" (another source's answer checked in Lean). Three places use them otherwise:
(a) Table 12, column "Settled by its tests" and the text above it (PDF p. 101, `sections/tables.tex` l. 9-13): these are
computed tests; Table 13 calls the same kind of count "Excluded by its test". Fix: "Reached by its tests" (and
"reached by no other").
(b) PDF p. 70, `sections/census.tex` l. 228: "less those that Tan settles [85, Table 4]". Fix: "less those that Tan
decides".
(c) PDF p. 111, Table 15's note, `existence.py` l. 282: "Every set is verified formally." These are our sets. Fix:
"Lean checks every set."

**U5. Theorem A.1's Lean theorem has a hypothesis the statement does not print.** PDF p. 76 and p. 116,
`sections/appendix.tex` (row of `thm:planar`). `IsSDS.false_of_planarZeros` assumes `hcop`: gcd(v, d - 1) = 1. The
printed theorem does not (the proof derives it from d(d - 1) = v - 1). By the index's own rule the row should say so.
Fix: row text "IsSDS.false_of_planarZeros (with gcd(v, d - 1) = 1 as a hypothesis, which d(d - 1) = v - 1 gives)".

**U6. The note to Table 13 says "the 651 cases that have a signed difference set".** PDF p. 102, `sections/tables.tex`
l. 43-44 (`\tableExists`, `numbers.py` l. 137, counted in instances.csv). After this paper the table has 882 cases with a
set (cases.tsv: 457 ours, 231 Johnson's, 18 published, 31 decided by v2.0, 145 earlier); 651 is the count in our copy of
the table, in which Johnson's 231 verified sets are still "open". Fix: "none of the 651 cases with a set in our copy of
the table (Johnson's 231 sets not among them)".

### Minor

**M1.** PDF p. 52, `sections/lines.tex` l. 262: "(343,199,3) and (343,247,51) (Section 10.3)". Section 10.3 lists no
parameters; they are in Table 14. Fix: "(Table 14)".

**M2.** PDF p. 99, `sections/searches.tex` l. 99: "Some methods produced only sets that another method produced first
(column Found of Table 4). An exhaustive search ...; spectral annealing ...; iterated projections ...". Table 4 lists
only methods credited with at least one set; spectral annealing (13) and iterated projections (3) are credited with
sets. The one method in the data that produced only sets found first by others, the "Fourier-side tower" (15 found,
`data/existence/methods.tsv`, column `also_classes`), is not in Table 4. Fix: "Column Found of Table 4 counts the sets
a method produced, also those another method produced first; one further method, a Fourier-side tower, produced 15 sets,
all found first by others."

**M3.** PDF p. 6, `sections/preliminaries.tex` l. 7: "Every numbered Theorem, Proposition, Lemma and Corollary without a
dagger is formalized." The three numbered Remarks 5.4, 7.13 and A.9 are formalized too (Appendix D has their rows), and
Remark A.9 settles 2 cases (Table 13). Fix: "... Lemma, Corollary and Remark ...".

**M4.** PDF p. 101, `sections/tables.tex` l. 13: Table 12's caption "The families of results in the order of Figure 4"
does not say what the table counts. Fix: "Cases credited to each family, reached by its tests, and reached by no other
family."

**M5.** PDF p. 100, `sections/searches.tex` l. 165: "In 6 of them the case of Z in K is itself not settled." Fix: "is
itself not settled here" (the six Z cases are not settled here; I recounted 26 = 6 + 18 + 2).

**M6.** Table 13 (PDF p. 102) counts the 2 cases of the Z2-twist (Example A.36, `ex:twist`) in the row "Turyn's
congruence" (6,067; my count by criterion is 6,065 + 2), while Table 12 credits them to Section 8
(`overview.py` l. 680-682 says so in a comment). Example A.36 has no row. Fix: a footnote to the Turyn row: "including
the 2 cases of Example A.36".

## 3. Cross-references

- Mechanical check of all 835 references of the form "Theorem / Proposition / Lemma / Corollary / Result / Example x.y"
  (including plural and abbreviated forms) in the PDF text: every number exists and has the kind the text gives it
  (`xref` run on the PDF text; the only mismatches are citations of other papers, like "[9, Thm. 4.1]").
- Numbering: Sections 2-9 and Appendix A are numbered without gaps (2.1-2.12, ..., A.1-A.43); the six daggered
  statements are exactly those listed in 11.5.
- Every "Section x.y", "Appendix X", "Table n" and "Figure n" reference points to an existing target. I read the
  context of all 141 Section and Appendix references; the wrong ones are W2, W3 and M1. Spot checks that hold:
  Table 1's section column (all 17 entries), Section 1.3's five theorem numbers, Table 10's "Statements" column (all
  rows), Table 13's statement names and Example column (all rows with an Example: the Examples cited, else the smallest
  case settled by that criterion, recomputed from sieve.tsv), Section 10.5's account of (45,33,2) (Corollaries 2.11,
  4.2, 4.5, Lemma 4.3, Theorems 4.8, 4.21, 5.3, Result 2.5), Section 11.5's daggered list, Problem 5's "Table 7".
- Tables and figures: every table is mentioned in the text of its own section (Table 1 in 1.2, 2 and 3 in 7.2, 4 in
  10.3, 5 and 6 in 10.4, 7 and 8 in 10.5, 9 in 10.6, 10 in B.1, 11 in B.3, 12 and 13 in C.1, 14 in C.2, 15 in C.3, 16 in
  C.4 and 1.1); every figure is mentioned before or on its page. Captions say what is shown, except Table 12 (M4).

## 4. Lean names and 40 statements

- All 372 Lean names printed with `\lean{}` in `sections/*.tex` (Appendix D, Section 10.6, Section 11) are declared in
  `lean/SignedDifferenceSets/` (my parser of namespaces and declarations, `lane5-numbers/leannames.py`, 109,523
  declarations) and all lie in modules imported by the root `SignedDifferenceSets.lean` (closure of 3,259 modules, as
  11.3 says). The 16 other `\lean{}` arguments are not names (`SignType`, `sorry`, code fragments of Section 11).
- The two definitions printed in 11.1 are character for character those of `Statement.lean`.
- The worked case of 11.2 matches `BoxRows/Part01.lean` (line 19, 500 rows, the two theorems as printed) and every
  number of the walk-through (S1 = S2 = 1, l- = -2, l+ = 0, six and two failing pairs) recomputes.
- Every numbered statement other than Definitions has an Appendix D row (145 statements, 138 rows, `stmtmap.py`).
- I compared the printed statement with the Lean statement for these 40: Lemma 2.6, Corollaries 2.11, 2.12,
  Theorems 3.1, 3.4, Proposition 3.6, Corollary 4.2, Lemma 4.3, Corollary 4.5, Theorem 4.8, Corollary 4.10,
  Theorem 4.12, Proposition 4.14, Theorems 4.16, 4.22, 4.24, 5.3, 5.6, Corollary 5.7, Theorems 5.10, 6.4, 6.7,
  Corollaries 7.2, 7.3, Theorems 7.10, 7.12, Proposition 7.15, Lemma 8.1, Theorems 8.2, 8.4, 8.9, 9.2, 9.6, 9.8,
  Theorems A.1, A.2, A.5, A.17, Propositions A.26, A.43. Hypotheses and conclusions agree for 38. Two differences are
  not marked in the index: Theorem 6.4 (U3) and Theorem A.1 (U5). Differences that are harmless and need no remark: the
  Lean form is more general (Corollary 4.5 allows primes dividing d; Proposition 3.6(a) needs no n > 0; 8.4 and A.17
  need no separate "p does not divide |V|", which the self-conjugacy hypothesis implies; 9.8(c) needs no "|K| odd").
  Theorem 8.2 is stated with q^2 = 1 + lambda c and Lean with s = pq; these are equivalent since s^2 = p^2(1 + lambda c).
  Lemma 4.3's extra hypothesis (coset sums not all equal) is marked in its row.

## 5. Defined terms

- "settled here", "verified here", "not settled here": used as defined in Sections 1, 10, 11, 12 and Appendices B and C,
  except U4 and M5. 10.1's "We settle 124 of them as well, and verify 4 more" agrees with the definition and the data
  (105 with a Solution + 19 own answers in Lean = 124; 4 published sets in Lean; 6 cases v2.0 decides without a Lean
  theorem of ours).
- "open": the defined sense (decided in no source) is used for the 924 and in Problem 4; "open in version 2.0" always
  carries the version. Figure 4's legend is the exception (U2).
- "case", "first public record", "computed", "not formalized", the dagger, E and N: used as defined. Every daggered
  statement's row says "not formalized"; Example 9.11 is labelled "(not formalized)"; every place that states a
  computed result says so (10.6, 10.5, Problem 2, B.3, C.1).

## 6. Checked and found correct

- Every number of the abstract, Section 1, Section 10, Section 11, Section 12, Appendix B and Appendix C that rests on
  the case data, recounted from `cases.tsv`, `instances.csv`, `sieve.tsv`, `data/census/`, `data/open/`,
  `data/existence/` with my own scripts (listed in Part 1). All agree with the print, and the same number is printed
  the same everywhere (I listed every number of three or more digits by page and compared repeats: 22,325, 19,012,
  18,555, 457, 252, 3,061, 924, 532, 146, 141 and the others agree wherever repeated; the one different-looking count,
  455, is U1).
- All sums: settled + verified + not settled = 22,325; Figure 4's chain; Tables 5, 7, 11, 12, 13 (19,012), 16 (both the
  "Decides" splits and the first-record columns); Table 4 (457); Table 6 (21).
- Independent classification of the 3,061 cases into Table 7's types (not using `open/typology.tsv`): every cell agrees.
- Section 10.5's 1,285 (Corollary 2.12 on G/U) and B.3's 26 = 6 + 18 + 2 (Theorem 9.8(c)) recomputed from the
  definitions in the paper.
- No claim of another source contradicts any of our answers (0 conflicts over all claims in `cases.tsv`).

## 7. Not covered

- Numbers inside Sections 2-9 and Appendix A (examples, printed sets, computations of the proofs): lane 1's scope; I
  checked only Table 3 and the 29 / 12 / 59 / 15 counts of Section 7 and the 1,760 of p. 20.
- Table 9's rows rest on experiments E20 and E21; I compared them with E20's README, not with the raw outputs.
- The 107 cases of the local-global computation (`census/constants.tsv`), the 651 of Table 13's note (U6) and the
  "Excluded by its test" and "Excluded by no other" columns of Table 13 (from `data/reach.tsv` and the reach scans): read
  as data, not recomputed.
- Size, build-time and axiom numbers of Section 11 (`data/method/*.json`, `AxAll.out`): compared with those files; no
  Lean build was run (ADRIAN.md).
- The Lean statements of the other 105 numbered statements were checked only for existence, not compared.
- Zenodo DOIs and the GitHub repository's public state: not opened.

## Scripts (in `lane5-numbers/`)

- `types.py` (Section 10.5, Table 7, 15 smallest cases), `cor212.py` (1,285), `table11.py` (Table 11, 10.4's search
  numbers, the 114 / 138), `table14.py` (Table 14), `table16.py` (Table 16, conflicts), `doubling.py` (Theorem 9.8(c)),
  `leannames.py` (Lean names, root closure; writes `decls.tsv`, 10 MB, deleted after the run: rerun it before
  `stmtmap.py`), `stmtmap.py` (statement numbers, Appendix D rows, Lean signatures). Other recounts (headline numbers, 10.1, Table 4, Table 5, Table 12, Table 13 column 1, Problem 4) were
  run inline with the same data files; their results are in Part 1.

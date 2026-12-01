# P2 frame

The plan the rewrite follows; read it first. Decided with the user in `revision.md` decisions 44–49 (2026-11-29). The draft
before the reframe is at tag `signed-difference-sets/p2-old-frame` (`git show <tag>:<path>`).

## Title

Signed difference sets in abelian groups: classical methods, new nonexistence criteria and constructions, formally verified in Lean

"Formally verified" in the title, Lean in the abstract; Gordon's table named in the abstract, not the title.

## Main claim

1. We extend the classical nonexistence theory of difference sets and weighing matrices to signed difference sets: most
   results hold with changed hypotheses, a few fail (Hall's First and Second Multiplier Theorems, Johnsen's theorem on −1
   as a multiplier), and we add new criteria.
2. Applied to Gordon's table they decide 19,082 of the 22,459 cases left open after He and Wu, each by a Lean-checked
   proof; 3,334 remain open.

Never "all but 3,334 of 67,823": He and Wu's 45,364 are theirs. Numbers in the text come from `numbers.py`, never typed.

## Frame

The classical theory extended to SDS; Gordon's table is the testbed; Lean is the guarantee, not the topic. The body follows
the classical method families, from elementary to deep; the census (§9) sieves the table in the same order.

## Sections

| § | Title | Purpose |
|---|---|---|
| 1 | Introduction | main claim; results table by family; one list of all new results and of the failures; Figure 3 (open cases by v); relation to He–Wu and Gordon |
| 2 | Preliminaries | definitions; SDS beside DS, CW, PDS; the bridges (DS → SDS, CW → SDS, fold); Gordon's table and how cases are counted; ends with the carry-over principle (1–2 pages): character arguments transfer verbatim, steps needing nonnegative coefficients return only through G ∓ D at a cost |
| 3 | Counting conditions | parity, complement bounds, forced zeros |
| 4 | Characters and self-conjugacy | Turyn and the box, Sylow divisibility, small exponents, cube rule, Ma's lemma (with a remark: the (9,8,−1) set breaks the naive single-subgroup extension, consistent with Ma–Schmidt's non-cyclic form, R110), the divided contraction, halving, composite moduli (split in two if too long) |
| 5 | A prime dividing n once | the classical results for p ∥ n, then the slice lemma with rules P, W, R (a topic of its own, not a showcase) |
| 6 | Field descent and multipliers | Schmidt's bounds, inertia; McFarland's theorem with the failures of the multiplier theorems and of Johnsen |
| 7 | Lines and channels | Iiams–Liebler–Smith, line tomography, Tan's channels |
| 8 | Constructions | transfer theorem, doubling, families, the sets found |
| 9 | Census and open cases | the sieve by family; totals; corrections; comparison with Gordon's update; the 3,334 open; local versus global (C111) as a remark |
| 10 | Formalization | how the Lean library is built, the trust base, how to reproduce |
| A | Lean map | every numbered statement → its Lean names |
| B | Special criteria | case-specific criteria, grouped by the same families, each exact with Lean name and counts |

Each family section: the classical result (labelled Result, cited), its signed version (Lean), where it fails (with the
counterexample), our new theorems (marked ours), what it settles (counts from the data).

## Rules

- Every numbered statement says exactly what Lean proves; general forms not in Lean are remarks marked "proved on paper"
  or "proved in [source]" (decisions 26, 31).
- Computed claims are labelled: exhaustive "an exhaustive computer search finds none; not checked in Lean";
  non-exhaustive "our search found none, but we have no proof that none exists".
- New results sit in their family, marked as ours; known results are labelled Result with their source; the introduction
  lists all new results and all failures in one place.
- Each failure sits next to the theorem it limits (multiplier theorems and Johnsen in §6, with the signed analogue m | gcd(v, s) of Johnsen's gcd theorem, R110); the non-cyclic Ma example is a remark next to Ma's lemma in §4, not a failure.
- Credit on every statement: classical DS, CW literature, earlier SDS work (He–Wu, Gordon, Tan), or ours.
- Every number comes from the data at the baseline tag through `numbers.py`, `overview.py`, `figures.py`.

## Readers

Gordon (or He and Wu) as prospective co-author who reads and vouches (decision 45): the introduction and §9 must stand on
their own; the per-case data ships beside the paper. P1 (approved note) went to Gordon on 2026-11-09.

## Section contents

From step 4 (`drafts/placement.md`), reviewed with the user section by section. Conventions for all sections: a signed
form of a classical result is numbered as ours with the source in the heading ("Theorem 4.6 (signed form of Ma's lemma,
cf. [Ma])"); a result used unchanged is a Result with its citation. The introduction's results table (family | classical
results | signed versions | our new results | cases settled) replaces Table known.

### §2 Preliminaries (≈ 4 pp; decided 2026-11-29)

1. Notation: group rings, characters, Fourier inversion, D^(t), self-conjugacy (definitions only; the results go to §4).
2. Basics: s² = k + λ(v − 1) (Gordon), translates and −D, the contraction lemma with Figure contraction.
3. SDS beside DS, CW and PDS, with the bridges: DS → SDS, CW → SDS (λ = 0), the fold, PDS with λ_P − μ_P = 2 (He–Wu,
   `thm:pds`), PDS with λ_P − μ_P = −1 (`rem:pds`, proved in Hollon–Rangaswamy–Setlur).
4. How classical arguments transfer (1–2 pp, ours): character-only proofs transfer verbatim; steps needing nonnegative
   coefficients return only through G ∓ D at cost μ′ = v ∓ 2s + λ (with `eq:complement`); points to the failures in §6.
   The non-cyclic Ma forms are open for SDS, not a failure (R110).

Gordon's table: two sentences in §1, in full in §9 (not §2). The known results §2 states now move to §4–§6.

### §3 Counting conditions (≈ 1.5 pp; decided 2026-11-29)

1. Support parity (`thm:parity`, ours: signed form of Wallis–Whiteman's λ = 0 condition), `rem:parity`, `ex:parity` (47,41,20).
2. Complement bounds (`thm:complement`, ours; first use of positivity via the complement, as §2's principle says),
   `ex:complement` (54,52,16).

To App. B: `thm:planar` + `rem:planar`, `thm:pdsconverse` + `rem:pdsconverse` + `cor:fullweight`, `thm:twotorsion`,
`prop:exp27` (C106, the split search, goes to App. B.4 with the forced zeros, not B.1; `overview.py` still lists it in family 3: move it at C5). Forced zeros (C104, C105) move to §6 beside rule Q (they need McFarland's theorem);
their credit is in §6 (c) (R111).

### §4 Characters and self-conjugacy (≈ 6.5 pp, one section, three subsections; decided 2026-11-29)

(a) Turyn's congruence: `thm:turyn` (Result; Turyn, He–Wu) with one sentence for C23 (composite modulus, ours with the
box); `prop:box` (ours); `thm:selfconjvalue`, `thm:descent` (Results, with their remarks); `thm:rigid` (ours: signed form).
(b) Ma's lemma: `thm:ma` (Result) with `rem:ma-general`; C33 split off as our Proposition (Ma at its edge; ours: Ma's
lemma plus the G/P passage of Feng–Leung–Schmidt–Smith, with the autocorrelation of the contraction for their 0/1 step; no
Pott credit; R111); the (9,8,−1) set as an Example (Lean: `Tests.MaNonCyclic.*`) and a Remark (breaks the
single-subgroup form, has Ma–Schmidt's form, open for SDS; R110 wording); `cor:macomb` as Result (Turyn Thm 6, R96);
`thm:halving` (ours: signed form), `rem:halving`, `ex:halving`, `cor:mod8`; `prop:divided` (ours).
(c) p-group quotients: `thm:smallexp` (ours; exponent 2 extends He–Wu), `rem:smallexp`; `thm:sylow`, `ex:sylow`;
`thm:cube`, `ex:cube`.

To App. B: `prop:marked`, `thm:defect` (with a row in §4's reach table: 1,008 only-it), `thm:block` + `rem:defect` +
`prop:blockB/M/Z/quot`, `thm:rulee`, `thm:edge` + `cor:edgeblocks`, `rem:sc2`, `ex:n464`, C63 (one sentence; Lean name to
confirm).

### §5 A prime dividing n once (≈ 2.5 pp; decided 2026-11-29)

Classical first: `thm:modq` (Result; Pott, Lander), `thm:wilbrink` (Result; Wilbrink 1985, Arasu 1987; our proof of the
signed form; C95 one sentence). Then ours: `thm:slice`, `cor:ruleP` + `ex:ruleP`, `cor:ruleW`, `thm:ruleR` + `ex:ruleR`,
`rem:sliceh` (proved on paper; the Butson part credited as known, R106). To App. B: `prop:modqsplit`. Inertia stays in §6
(method: field descent); §5 is the one section organized by hypothesis, because p ∥ n is where §4 fails.

### §6 Field descent and multipliers (≈ 5.5 pp, one section, three subsections; decided 2026-11-29)

(a) Field descent: `thm:fbound` (Result; Schmidt), `thm:unram` (ours), `thm:kronecker` (Result), `thm:inertia` (ours) +
`ex:inertia`, `rem:leungschmidt` shrunk to two sentences.
(b) Multipliers, told as survives → fails → repaired: `thm:mcfarland` + `rem:mcfarland` (Result); the contracted multiplier
theorem numbered (Result; Lean names of C10); the failures as Lean Examples right after McFarland: Hall's First Multiplier
Theorem (Hall–Ryser 1951, not Hall 1947; (343,99,1), and CW(91,36) at λ = 0, Arasu–Seberry Cor. 1), Hall's Second
((285,213,17), t = 7), the multiplier conjecture ((217,112,12)), Johnsen ((36,11,2), (64,22,6); counts 60/60/49/10, labelled
computed); the signed Johnsen gcd condition m | gcd(v, s) as a Remark proved on paper (a Proposition if Lean proves it);
then the repair: `lem:pointmass`, `thm:defectmult` (ours: Second Multiplier Theorem on G − D), `thm:ramified` +
`rem:ramified`; `thm:exempt` + `rem:exempt`, `thm:partial` + `rem:partial` (Results in signed form).
(c) Orbit counting: `prop:ruleq` (ours on Arasu, Gordon); forced zeros C104 + C105 (from §3; R111: the structure is
Arasu–Ma 2001 Prop. 2.3, odd q only, the DS bound Arasu–Ma 2001 Thm 2 and Miller 2025; the signed counting forms are ours; no
Lander or Pott citation).

To App. B: `thm:confinement` + `prop:levels`, `thm:intchannel`, `prop:fibreres`, `prop:crosslink` (with C66),
`prop:orbitfibres`, `thm:periodpair`. Baumert's spectral method to §9 (searches).

### §7 Lines and channels (≈ 3 pp; decided 2026-11-29)

(a) Lines: `thm:ils` + `rem:ils` (Result; Iiams–Liebler–Smith) with line tomography as our global search (Figure lines);
`thm:tomosq` + `ex:tomosq` (ours); `thm:lineblocks` (ours, moved up from App. B: closed form, all 75 cases only-it).
(b) Channels: `thm:tan` + `rem:tan` (Result; Tan); `thm:signedam` + `rem:arasuma` (ours: signed form of Arasu–Ma 2001,
kept as a signed classical result); the join idea (`eq:join` and its paragraph, no numbered statement).

To App. B: `thm:z3z3`, `prop:ownership`, `prop:ruleD`, `thm:dichotomy`, `prop:ruleT`, the five joins (`prop:join2`,
`join4`, `join8`, `halvedjoin`, `oddfibre`), `prop:twoadic`, `prop:spike` (its link to the open Lander case, F25, goes to
§9's open problems).

### §8 Constructions (≈ 4.5 pp; decided 2026-11-29)

Numbered: the transfer theorem (Lean `Transfer/Basic`, in the root; reviewed R111, F17), stated in three parts as R111 §3e
gives it: (a) the coset-sum identity, (b) the carried form along β, (c) (i) same N and quotient, (ii) flat coset sums; heading
"signed form of Davis–Jedwab's building sets; cf. Dillon, Hagita–Schmidt"; (b) and (c)(i) are ours: R117 (2026-11-30) read
Hagita–Schmidt, DCC 24(3) (2001) 243–254 (Thms 4.5–4.6 a different transfer; cite as cf.); with the remark |N|² ≥ n (proved on paper; list L); its uses as
R111 counts them: it carries a stored set to 330 other existence cases and reaches no open case (computed; not checked in
Lean), and the 142 transfer-class sets come from the E4 search (it reaches 116 of them); `thm:rdsminus` and `thm:rdscomb` (ours); doubling as a Theorem (ours: signed form of ALMNR 2006; Lean
`Doubling/General`, in the root; the converse of halving, §4); `ex:pds` (the PDS bridge at work); `rem:skewpds` (proved on
paper). Reporting: the methods and credits tables; the (25,12,1) set in Z5² as an Example (`Answer.N49.hasSDS`); the
(64,22,6) credit sentence with the computed-search label; at the end, labelled computed: the sets are genuinely signed,
most without symmetry. The 163-triples table goes to an appendix; the comparison with Gordon's update to §9 (one sentence
here). The multiplier and Johnsen paragraphs and the non-multiplier table move to §6.

### §9 Census and open cases (≈ 6 pp; decided 2026-11-29)

(a) Gordon's table (contents, counting, normal forms; from §2 and `method.tex`); the census by family: each settled case
credited to the first family in section order (§3 → §8) that settles it (the sieve; computed by a script still to be
written; the per-case Lean theorem in the data file), regrouping `tab:settled` (add Z105–Z109) and the reach chart; the flow
22,459 → 19,082 → corrections → 43 elsewhere → 3,334 (headline in §1); corrections (17), with C107 as a Result
(Delsarte–Goethals–Seidel, AJMP); the comparison with Gordon's 2026-11-12 update (105 agree); beyond SDS: `thm:cw195`.
(b) The open cases: by order and by type (`tab:opentypes`); searches with the two labels (exhaustive: 648; non-exhaustive:
494); the worked case (45,33,2); C111 as a Remark (lemma (a) proved on paper, (b) computed); the NL question (O33);
open problems at the end: the ten twins (F18), the Lander case H0 (F25, with the spike rule), which classical results hold
for SDS (e.g. Ma–Schmidt's non-cyclic form, R110).
No separate discussion section: its items live in §2 (carry-over), §9 (local/global, reach chart, open problems), §10
(method findings).

### §10 Formalization (≈ 2 pp, no numbered statements; decided 2026-11-29)

From `drafts/method.tex`: what Lean proves and what is only computed (with the two search labels); how a case is
certified, with one tiny worked certificate; from the database to the statements; the size of the check; what the check
caught (one or two sentences); reproduction (tags, database commit, archive). The AI statement follows §10 as a short
unnumbered section before the references; written last (depends on the co-author and the journal).

### Appendices and tables (decided 2026-11-29)

A: the Lean map (every numbered statement → its Lean names). B: special criteria by family, B.1 (§3) … B.5 (§7), in the
main sections' order; its opening says what qualifies (a certificate template, a per-case hypothesis, a narrow family,
a single case); `thm:lineblocks` and `thm:signedam` are not in B (§7). C (new): searches (exhaustion, contraction then
lift C103, Baumert's spectral method C52, orbit searches) and the table of the 163 new triples.
One reach table per family section, at its end (main results, then its B criteria in a lower block, with Settled for
those without a reach test), replaces the single `tab:overview`; the introduction's family table summarizes them.

### §1 Introduction (≈ 4 pp; decided 2026-11-29)

1. The object and why it matters: SDS generalize DS (no −1) and circulant weighing matrices (λ = 0); Gordon's database;
   He and Wu settled most open cases.
2. The main claim (the two sentences above), with Figure 3 (open cases by v, before and after).
3. The flow: 22,459 open after He and Wu → 19,082 here → corrections → 43 elsewhere → 3,334 open.
4. The results table by family: family | classical results | signed versions | our new results | cases settled
   (replaces Table known).
5. Two lists with pointers: our new results (≈ 10: slice lemma with rules P and R, Sylow divisibility, cube rule, inertia,
   halving and doubling, Ma at its edge, box bound, divided contraction, line tomography, transfer theorem); the failures
   (Hall's First and Second Multiplier Theorems, the multiplier conjecture, Johnsen), each with its counterexample.
6. Verification: every numbered statement and settled case is a Lean theorem; trust base in §10; data and library.
   One sentence on AI here ("developed with substantial AI assistance; every statement formally verified in Lean"),
   the full statement after §10.
7. Relation to prior work: Gordon's database and update, He–Wu, Tan, Arasu et al.; what is theirs, what is ours.
8. Organization.

### Abstract (≈ 150–200 words, plain text; decided 2026-11-29; written last, from §1)

1. The object: SDS, generalizing difference sets and circulant weighing matrices. 2. We carry the classical nonexistence
theory over: most results hold with changed hypotheses; Hall's multiplier theorems and Johnsen's restrictions fail (explicit
sets). 3. New criteria in a few words (a prime dividing n once, Sylow divisibility, halving and doubling, a transfer
theorem). 4. Applied to Gordon's database: 19,082 of the 22,459 cases left open after He and Wu decided; 3,334 remain.
5. Every statement and decided case formally verified in the Lean proof assistant. No AI mention in the abstract.

## Rewrite plan (agreed 2026-11-29; done one by one with the user, who says what to batch)

Each step: state → done (commit). Status lives here.

**A. Checks and small Lean work**
- [x] A1 (R111). Refuter on credits: C33 (Ma at its edge) vs Pott 1995 Thm 4.1.3; C104/C105 (forced zeros) vs Lander 1983,
  Pott 1995; review of the transfer theorem (F17, `Transfer/Basic`).
- [x] A2 (see commit below). Fixes in the sources: Hall's First Multiplier Theorem cited as Hall–Ryser 1951 (refs.bib); Johnsen counts
  60/60/49/10 (or "exp G > 2").
- [x] A3. Deferred (the user, 2026-11-29): the signed Johnsen gcd condition stays a Remark proved on paper; on list L.

**B. Scripts**
- [x] B1 (a61c64b2, 67212290). The sieve script `sieve.py`: each settled case to the first family in section order; rows §3, §4, §5, §6, §7, App. C direct search (5), §8; C106 counted in §6 with the forced zeros (so C106 goes to App. B.4, not B.1).
- [x] B2. `overview.py` → `build/reach-s3.tex` … `reach-s7.tex` (`tab:reach-s<n>`) and `build/families.tex` (`tab:families`, cases from the sieve macros; input `sieve.tex` first); old `overview.tex`/`known.tex` kept until the rewrite. Labels the rewrite must create: `prop:maedge`, `prop:forced`, `thm:contracted`, `prop:splitsearch`, `thm:doubling`, `thm:transfer`, `sec:family3`…`sec:family8`.
- [x] B3. Absorbed: the census by criterion is replaced by the sieve and the reach tables (Z105–Z109 counted there); the existence script's row order is fixed with the §8 merge (C7).

**C. The rewrite, section by section along this frame**
- [x] C1. §2 rewritten (pp. 2–5; log `drafts/c1-log.md`): Result environment added; known results held in `sections/moved-from-s2.tex` (input at the start of results) until C3–C5 place them; pick-ups for later steps in the log (rem:ma-cyclic wording vs §2.4 at C3; failure pointer to §6 at C5; stale 'Section 2' sentences at C11; drafts' Result references at C7–C9).
- [x] C2. §3 (pp. 5–7, `sections/counting.tex`, log `drafts/c2-log.md`). [x] C3. §4 (pp. 8–16, `sections/characters.tex`, log `drafts/c3-log.md`). [x] C4. §5 (pp. 16–19, `sections/primeonce.tex`, log `drafts/c4-log.md`). [x] C5. §6 (pp. 19–26, `sections/descent.tex`, log `drafts/c5-log.md`). [x] C6. §7 (`sections/lines.tex`, log `drafts/c6-log.md`; old overview table gone, results.tex removed) (moving and relabelling; new idea paragraphs; the §6 multiplier story).
- [x] C7. §8 (pp. 34–42, `sections/constructions.tex`; App. C `sections/data.tex`; log `drafts/c7-log.md`) (from `drafts/constructions.tex` + patch).
- [x] C8. §9 (pp. 40–50, `sections/census.tex`; App. D `sections/reach.tex`; log `drafts/c8-log.md`) (from `tables.tex`, `open.tex`, `drafts/open.tex`).
  C9. §10 (from `drafts/method.tex`); the `drafts/drafts-lean.md` fixes applied as each is merged.
- [ ] C10. Appendices A, B (by family), C (searches, triples).
- [ ] C11. Introduction, then abstract; the AI statement after §10.

**D. After the draft**
- [ ] D1. Full refuter pass: every numbered statement against its Lean, every number against its file.
- [ ] D2. Fresh axiom check at the final tag.
- [ ] D3. The user's read-through and approval (P2 → checked → approved).
- [ ] D4. The cover email to Gordon (the user decides when).

**L. Proved on paper; Lean only if time and agents allow** (printed as remarks "proved on paper" until then)
- Signed Johnsen gcd condition: −1 a multiplier, n = m² ⇒ m | gcd(v, s) (R110) — would become a Proposition in §6.
- C111 (a): a pair of quotients adds a kill only if K₁ ∩ K₂ = 0 and K₁ + K₂ ≠ G (R110).
- `rem:parity`: the equality case d(d − 1) = v − 1 (planar zero set).
- `rem:sliceh`: the slice lemma over Z[ζ_h] (R106).
- `rem:skewpds`: skew Hadamard difference set minus a PDS with λ − μ = −1.
- `rem:ramified`: the ramified theorem at a second prime.
- `rem:defect`: coset defects (App. B).
- `rem:sc2`: one active slice per direction at n = 4^e (App. B).
- `rem:fold` (§2): folding a difference set over a Z₂ factor gives an SDS (v/2, k − λ, 0); checked on 5,553 sets, not reviewed.
- Transfer theorem remark: for an SDS with n > 0 cross-constant over N ≠ 0, each nontrivial character of N is nonzero on
  exactly one coset piece, so |N|² ≥ n (R111 §3b) — §8.

**Open credit points** (before the affected statements print)
- Closed (R117, 2026-11-30): Hagita–Schmidt, DCC 24(3) 2001 243–254 contains neither transfer part (b), (c)(i) nor |N|² ≥ n; ours, HS cited as cf.
- FLSS, J. Algebra 403 (2014): check the theorem number of the G/P step in the journal version (R111 read the preprint).
- C106: credit still open from R96.

**Before the section refuters** (the user, 2026-11-30: each section is approved "for now", then checked together before the
refuter passes, section by section or finer)
- §2: table `tab:carryover` hard to read (row labels in words, a reading sentence, a caption that states the conclusion);
  the fold (`rem:fold`): credit and Lean; §2.4's lists of what transfers, fails and is open against Lean and R109/R110,
  and its credit wording (synthesis, partly folklore); the self-conjugacy and D^(t) conventions against the Lean definitions.
- §3: `ex:complement` prints (9,8,1) first and (54,52,16) as the certificate case; the user chose (54,52,16) as the example (decision 41): lead with it.
- §4: FLSS theorem number for `prop:maedge` (printed without a number); C23's credit (C23.md names Leung–Schmidt Result 2.5, which `thm:kronecker` cites for a different result: check both); the 'ours' wording of `thm:rigid` ('the form for every λ') and of the §4.3 opening; R111's 'for difference sets the hypotheses cannot hold' was rewritten as 'coefficients 0 and 1 force D = PZ, which is impossible' (check); the C63 row still cites `prop:divided`; §4 is ≈ 7 pp against ≈ 6.5.

## State at the end of 2026-11-30 (resume here)

- Done today: A1 (R111), A2, A3 deferred (list L), B1 (sieve), B2 (reach tables), B3 absorbed, C1 §2, C2 §3, C3 §4
  (cab75793), table of contents (d97a6fa0).
- Waiting for the user: read §4 (build/main.pdf pp. 8–16); then the go for C4 (§5, a prime dividing n once), Fable 5.2 as
  for §2–§4. Rewrite rule: one section at a time, the user's go after each.
- Cross tables (stage 2): R112 SURVIVES (data, fold, scan code; ~700 hits re-derived, 0 errors; many hits are corrections
  via published theorems: Turyn on quotients, AGZ Thm 4.1 + orbit sizes, the odd-order CW bound). The independent Rust
  checker `xcheck_tables` (b803ac7f) reproduces 8,551 of 9,120 old hits, no fire on any existing case, extra C29 and C91S
  hits re-derived; ~17,800 DS hits with v > 100,000 uncompared; rule T, the halving searches, C7, C76, C89, C46 not
  re-implemented. Scope (a §9 subsection or a separate paper) decided at C8. Not in P2 yet; nothing counts until Lean or
  labelled computed.
- Overnight 2026-11-30: to be chosen with the user (options listed in the conversation; none started).

## Overnight 2026-11-30 → 12-01 (the user: run until everything is done and the queue is empty)

Plan (agreed): slot 1 Lander (Fable 5.2 xhigh, rounds while a real lead remains; a claimed proof goes to a Fable xhigh
refuter; a lead that takes about a day OR is unlikely: stop, record it, tell the user in the morning; never stop early while
a checkable idea remains); slot 2 NL family (Fable 5.2 xhigh); slot 3 the ten twins (Opus xhigh; each set found →
independent check + Lean existence proof, Opus medium). Queue as slots free: (1) Tier 1 Lean: Ma–Schmidt decomposition,
k′/λ′, parity equality (Opus medium); (2) literature: signed Johnsen for symmetric circulant weighing matrices (Opus
medium); (3) signed Johnsen in Lean unless (2) shows it known (Opus high); (4) the fold in Lean (Opus medium); (5) Tier 3:
ramified second prime, skew minus PDS, |N|² ≥ n (Opus high). Lander and NL: exploration in scratch/ (separate candidate
problems). Nothing in the paper changes.

Log:
- 2026-11-30 05:38: started slot 1 Lander round 1 (Fable xhigh), slot 2 NL family (Fable xhigh), slot 3 twins (Opus xhigh). 11.5 GB free.
- 2026-11-30 06:23: NL family done: claims an explicit construction of NL_n(n/2-2) (complement NL_n(n/2+1)) for every m >= 3, incl. the open m = 7, with an SDS (16384, 8386, 4290); hand proof + computer checks; novelty uncertain (Polhill 2008, Polhill-Davis-Smith 2013 paywalled: needs the user). Slot 2 -> refuter on it (Fable xhigh).
- 2026-11-30 06:35: the user (going to sleep): NL family up to Lean only (refuter, full novelty check incl. Brouwer's SRG/two-weight tables, records C12 + m = 7 object + review), then wait; discuss tomorrow. Papers obtained: Polhill 2008, Polhill-Davis-Smith 2013, Calderbank-Kantor 1986 (F:/WIN_DATA/Downloads/New folder (150)/), passed to the NL refuter; Kohnert 2007, Dissett 2000 not obtained.
- 2026-11-30 06:43: Lander round 1 done: open case not settled; H0 => case proved; new lemmas P, M, Q, O/U'/OU (on paper, unreviewed); small t closed at exploration level (t = 2-4, 7-9; t = 5, 6 nearly; case (ii) for t <= 10, 12); Gordon 2020 (small lambda) missed by R94/R107. Leads: L3 all t: STOPPED (< 2%, a day or more) -> for the user; L1 finite extension t <= 4/5 and L2 OU conditional theorem: checkable in hours -> round 2 = Fable xhigh refuter. For the user: the 1-3 day solver work on the undecided t = 5, 6 sets. RAM dipped to 3.3 GB once in round 1.
- 2026-11-30 06:54: NL refuter R113: construction, m = 7 set, variant, SDS step SURVIVE; but for m >= 4 it is the union of two published NL_n(n/4-1) sets (Polhill 2008; Jedwab-Li 2021) + the union lemma, so the family follows from print in two lines; family not found stated (BVM 2022 lists m = 5, 6 as sporadic). C12 -> proved on paper (a8f66b8b). Slot 2 -> forward-citation novelty check (Opus medium); then NL waits for the user (no Lean).
- 2026-11-30 07:06: NL forward-citation check: family and the two-line derivation not stated anywhere reached (all citers of Polhill 2008, Jedwab-Li 2021, Kohnert 2007; Brouwer's tables and two-weight chapter list m = 5, 6 as sporadic). For the user: Polhill, J. Combin. Des. 17 (2009) 266-282, doi 10.1002/jcd.20206 (paywalled, the main gap). NL now waits for the user (no Lean). Slot 2 -> queue 1, Tier 1 Lean (Opus medium).
- 2026-11-30 11:27: Lander round 2 (R114): lemmas survive; t <= 4 not new (La Jolla); one possibly new DS entry (4606,1536,512) in Z2 x Z7^2 x Z47; OU modest. STOPPED (no lead worth another round; all t < 2%). Tier 1 Lean done (eafe5d25). Usage limit hit ~early morning (twins agent stopped; reset 10:00). 11:26 user back: twins resumed (3 sets found: N14598, N14600, N14602 (243,121,40)); verification + Lean of the 3 sets started; queue 2 (signed Johnsen literature) started.
- 2026-11-30 11:48: twins done: 4 sets found and Lean-certified (N14598, N14599, N14600, N14602; 0ec362da, 28f212f9; records prepared in scratch/twins-lean/records, not applied); N14830, N14831, N14833 (243,177,96): no building set exists (exhaustive), still open; N14829 was not open; NEW: proof that no SDS with n = 196 exists on C7 x C49 (settles N31881, N31995, N31890, N31908, N31956, N32046, N32097; unreviewed) -> refuter (Fable xhigh). Queue 3 signed Johnsen Lean and queue 4 fold Lean running. Credit refuter for the 4 sets next.
- 2026-11-30 15:57: OVERNIGHT DONE (the user: no new agents). Signed Johnsen in Lean (a6785bed, C109 verified); the fold in Lean (66ea309e); Tier 3 in Lean (be373ded); twins: 4 sets Lean-certified, R115 SURVIVES, the user APPROVED them as Solutions (records prepared in scratch/twins-lean/records, NOT yet applied); C7 x C49 n = 196 nonexistence: R116 SURVIVES, claim C112, settles 7 rows once in Lean (3-6 days). Queue empty.

## After the overnight session (decided with the user, 2026-11-30)

- Twins: the four (243,121,40) sets approved as Solutions (Z110; records applied by an agent). They go into §8 (constructions)
  and the §9 census.
- C112 (no SDS with n = 196 on C7 × C49, seven rows): Lean later (3–6 days); until then a Remark "proved on paper" in §6
  or §7 is possible, but the seven rows are not counted as settled.
- NL family (C12): a Remark in P2 only (no separate note, no Lean for now): §8 gets the infinite family of SDS from it,
  §9's open NL question is answered; credit exactly as R113 (Polhill 2008 Thm 2.1; Jedwab–Li 2021 Thm 6.8, Cor 6.13(i);
  the union lemma Brouwer–Van Maldeghem 2022 §7.1.8 / van Dam 2003; the observation ours). Polhill, J. Combin. Des. 17
  (2009) 266–282 read by R117 (2026-11-30): it states the family (Thm 5.2 with Cor 6.1, p. 276); C12 known.
- Lander leftovers (the user): DS(4606,1536,512) on Z2 x Z7^2 x Z47 is decided together with the cross-table results at C8 (§9); the t = 5–6 solver work is dropped.
- Now in Lean (overnight), so the paper's 'proved on paper' remarks become Lean-backed statements when their sections are (re)written: rem:fold (§2, Fold.lean), rem:parity equality case (§3, PlanarZeros), rem:halving k', lambda' (§4, HalvingParams), the Ma-Schmidt decomposition in rem:ma-noncyclic (§4), the signed Johnsen condition (§6, JohnsenSigned; a Proposition), rem:ramified second prime (§6, General/RamifiedTwo), |N|^2 >= n (§8, Transfer/Bound), rem:skewpds (§8, SkewPds). List L shrinks accordingly. Still open from the night: N14830, N14831, N14833 (243,177,96; no building set exists), no further action decided.
- §5: Wilbrink's written-out proof (from WilbrinkTwo.lean's doc) and its credit sentence (C59) need a refuter; the C95 sentence (no macro for its 20); §5 is ≈ 3 pp against ≈ 2.5; `ex:ruleR` still ends with the old tab:reach sentence (retarget at C6); rule P's count sentence sits after thm:ruleR, not next to cor:ruleP.
- Layout (the user, 2026-11-30): option 2, a clean first page: title, authors, abstract, keywords, MSC 2020 (05B10, 05B20, 68V20), the compact table of contents; the introduction starts on page 2 (shrink the contents rather than spill). Apply after C5 (main.tex is busy). For the journal version the page break comes out.
- §6: the Johnsen counts and tab:nonmult print only once C7 wires the existence generator (guards in descent.tex; refresh data/existence for Z110); prop:splitsearch newly written, credit open (R96); bib entries mcfarland-ma90 and arasu-ma-jspi01 unverified; Hall–Ryser Thm 3.1 and Lander Thm 5.3 cited as instructed (Hall–Ryser checked by A2; Lander read by A2 in the library); thm:kronecker still cites Leung–Schmidt Result 2.5 (open point from §4); §6 is ≈ 6.5 pp against ≈ 5.5; ex:inertia names the old tab:reach; §2.4's last sentence still says 'proved on paper' for the (9,8,−1) decomposition (now Lean).
- §7: ≈ 3.6 pp against ≈ 3; Table known and Figure open print after §7 under the holding heading until C11; the tomography sentence says 264 + 12 = 276 while the reach table has 278 (Z109); thm:lineblocks cites thm:block in App. B (forward reference); the opening's 'published for difference sets / weighing matrices' rests on bib titles; drafts/open.tex still uses dropped sec:res-* labels; overview.py's temporary tab:reach alias can go.
- Reach tables (the user, 2026-11-30): the five per-section reach tables leave §3–§7; the one-line count sentences after the theorems stay; §9 gets one combined reach table (all families, all columns) next to the waterfall figure; the introduction's family table keeps its single cases column. Done at C8 (§9). The leftovers after §7 (Figure open, Table known) stay visible until C11.
- Title changed (the user, 2026-11-30): "Signed difference sets in abelian groups: classical methods, new nonexistence criteria and constructions, formally verified in Lean"; running head "Signed difference sets in abelian groups".
- Johnson's Theorem A (R120, the user 2026-11-30): one sentence in §6 now (after rem:ramified, credited, 'not checked in Lean'). Later: (2) a full remark stating it; (3) our own Lean lemma W >= -(lambda + 2|N|) and the signed Gordon–Schmidt Thm 3.1 with beta, credited to Johnson for the idea (may also close some of the 15 open rows R120 lists).
- §8: ≈ 6.5 pp text + 2 tables against ≈ 4.5; the text says Davis–Jedwab, Dillon not opened and ALMNR quoted via AKKS (read them or drop the sentences); bib unverified: Ebert 1985, polhill08 title, jedwab-li article number; transfer counts 330 and 116 are constants (R111) in existence.py; five 'ours-first' sets (N16295, N19854, N23628, N36168, N44181) are in no public record yet; priority per triple vs Gordon's 12 Nov update unchecked; Appendix C partial until C10; the four Z110 sets were in Johnson's dataset before ours (said in ex:twins).
- §9 decisions (the user, 2026-11-30): (1) a subsection 'Beyond signed difference sets' with the cross-table results as computational proofs (Lean-proved criteria, hypotheses checked by two independent programs), honest credit (many are corrections via published theorems, R112), code and hit lists committed as recorded experiments; Lean maybe later; §9 done carefully (it is the old P1 core). (2) Johnson's 232 sets: cited in the census and state of the table; certified in Lean in tonight's overnight session as his sets (not our Solutions). (3) State of the table as a specialist would: one short summary table (source x cases x evidence x first), the open cases as a distribution (Figure open) plus the smallest open cases listed, everything per case in a data file (Zenodo with DOI). Before writing §9: a detailed outline (drafts/s9-outline.md) for the user's review.
- §9 outline decisions (the user, 2026-11-30): D1 the combined reach table goes to an appendix, §9 split only if still above ~9 pp; D2 combined table with a Credited (sieve) column, the 16 tab:reach-s<n> references and 5 inputs in §3–§7 retargeted; D3 Johnson's 232 sets, once Lean-certified tonight, enter the flow as decided elsewhere (open 3,098; our share 19,086 separate; new baseline tag), his unverified exclusions stay outside; D4 open cases (9.2) before Beyond SDS (9.3); D5 the smallest open cases of our census with a 'claimed by' column, the common frontier (200,124,24) in one sentence; D6 no v2.0 column, one sentence (of the 17 corrections, v2.0 records 3, 14 still open); D7 cross tables: label 'computational proof (Lean criterion, two independent programs)', print the hits both programs agree on, one-program hits as counts, one labelled sentence for the large-v Rust-only hits, DS(4606,1536,512) as computed. Experiments E20/E21 recorded (1609c81a).
- §9 outline decisions, continued (the user, 2026-11-30): D8 data/cases.tsv generated from our records with the §9 work; Zenodo archive (code, Lean, data, DOI) only at release, with the user's go. D9 case-by-case comparison with Masselot, Gokanakonda and 4ndrxxs plus a refuter on 4ndrxxs' Lean for our 18 open cases: started (scratch/r-others/). D10 rerun the open-case statistics (typology, searches, kernel cost) on the final open set after tonight's Johnson certification, and fold numbers_open.py into numbers.py: tomorrow, one agent.
- D11 (the user, 2026-11-30): Johnson's 1,990 private-record claims only in the state table ('claimed, no public evidence'), not as an open problem. Overnight candidates: certify Johnson's 232 sets; read and check his 70 Lean exclusions. R121 (c892f122): Gokanakonda first on 2,972 rows (Z8-Z10, Z2), Masselot on 68; 4ndrxxs Lean (v4.36) for 21 open rows unbuilt: the user decides a Lean bump or our own re-proof. Credit fix for R121 running (drafts/credit-fix-r121-log.md); §1 and §9 framing: 'settled in Lean by us; earlier public answers exist for part'.
- §9 addition (the user, 2026-11-30): a short subsection 'How to attack a case' next to the waterfall (fig:sieve): the tests in sieve order, cheap to expensive (counting, self-conjugacy and characters, p||n, descent and multipliers, lines and channels, constructions and search), one sentence each with its settled / only-it counts from the sieve macros, ending with what the open cases look like (pointer to 9.2). About half a page; it reads the waterfall as a procedure. Also open: D12 (twins label; recommendation: the non-exhaustive label).
- D12 (the user, 2026-11-30): the three open (243,177,96) twins print the non-exhaustive label ('our search (an integer program, HiGHS) found no building set, but we have no proof that none exists'). Level 1 re-check (model validation + second independent method, ~2-4 h) or a DRAT certificate only if these cases become important.
- C8 done (§9 pp. 40-50, sections/census.tex; App. D sections/reach.tex; log drafts/c8-log.md). Pre-refuter notes for §9: bibs lms10, gordon-ds-db, gordon-cw-db unverified, gordon without pages; sources stated from reviews not re-read (DGS, AJMP, AGZ Table 10/Thm 4.1, Turyn Thm 6, Arasu 1998, BJL VI.5.13, LMS Thm 1.3, Arasu-Hollon Table 14, Tan Table 4, GGSW); review constants (C111, R114, R112); DS(4606) and the twins' integer program are not recorded Experiments; 'pushes 5-19 Nov' vs R119 '6 Nov'; He-Wu count differs by 3 (I6); rem:fold in §2 still says 'not in Lean'; the two Z2-twist cases sit in the Turyn row vs the sieve's §7. §9 ~9.6 pp (D1 limit ~9: not split).
- §9 restructure (the user, 2026-11-30, after checking Gordon 2022's own structure): §9 'The status of Gordon's table': 9.1 Gordon's table (2022 paper, repository, v1.2/v2.0, cases, He-Wu start 22,459); 9.2 Settling the cases (the sieve in order, overlap, only-it, waterfall; 'how to attack' merged in as its closing; synthesize, do not repeat the per-theorem count sentences); 9.3 Other sources and corrections (corrections + res:onezero, Gordon's update, state table, who was first; non-refereed sources compact: table + one paragraph); 9.4 The open cases (by order, types, searches, smallest, worked case, C111 and C112 remarks); 9.5 Difference sets and weighing matrices (bridges, thm:cw195, cross-table counts, DS(4606)). §10 Formalization; §11 Open problems (the ten, pointing back to 9.4). 'Census' wording becomes 'the table'.

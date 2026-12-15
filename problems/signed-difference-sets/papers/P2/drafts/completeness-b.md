# P2 completeness check, part B (2026-11-30)

Scope: reviews/ (R1–R121), papers/P2/drafts/, papers/P2/frame.md, papers/_papers.md, papers/P1, scratch/ (index notes only),
toolbox entries. Not a correctness review. Paper read at the worktree head (uncommitted §9 restructure in progress;
`sections/problems.tex` treated as present).

Categories: 1 finished but missing/incomplete in P2; 2 unfinished lead; 3 undecided; 4 deliberately out; 5 present (counted only).

Format per item: **source** — content. *P2:* where. *Cat.* n. *Action.*

## Items

### Batch 1: reviews R1–R52 (side findings)

1. **R4 §8, R7 side finding, state.md l. 285, revision.md decision 3** — 148 of Gordon's 279 stored sets (21–22 keys,
   all cyclic) fail the SDS check; 12 are one sign swap from valid; 7 "exists" keys (N388, N1134, N2215, N2554, N7891,
   N7898, N9807) rest only on broken stored sets. Decision 3: ask Gordon first; P2 only says that our sets are
   Lean-checked witnesses for those cases. *P2:* absent (no "witness"/"stored set" sentence in §9.3; only
   `thm:rdsminus` notes Gordon's sporadic (20,11,2), (51,19,3), (104,29,4)). *Cat.* 1 (the agreed sentence) + 3 (whether
   Gordon was asked; open-items §4 lists it for him). *Action:* one sentence in §9.3 "Corrections" or "The data file":
   for the keys whose stored set does not verify, our Lean-checked sets are witnesses (list in the data file); no claim
   that his sets are wrong. Effort 30 min (count from records).
2. **R16 F3** — `thm:rdsminus` could add N24175 (300,55,6) in Z5×Z60 if a (50,6,49,8) RDS exists there; undecided
   (no obstruction found). N24175 still open. *P2:* absent (it is one of the 3,334). *Cat.* 2. *Action:* optional:
   a small search for the RDS (hours); else nothing. Low value.
3. **R34 F6** — O103's transport (He–Chen–Ge on an index-3 subgroup) fails on N14474 only because no (9,8,−1) SDS in Z9
   is known; "not pursued". N14474 is now `exists` (O293). *Cat.* 4 (moot). No action.
4. **R9 F7, F5** — (64,46,30) in Z8² from Malandro–Smith's PDS (Z14); SDS(1024,562,306) in Z2^10 from Dissett's
   two-weight code, outside the table. *P2:* §8 l. ~1328–1338 (Malandro–Smith, Dissett, Kohnert, NL family). *Cat.* 5.
5. **R35 F3, R37 3b** — C29 excludes 36 "Open" entries of Gordon's CW dataset, CW(195,100) among AGZ's 14; Arasu 1998
   Thm 4 is the closest published argument. *P2:* `thm:cw195` with `arasu98`, tab:crosstables (t2). *Cat.* 5.
6. **R15 F4** — C17 (real characters on Z2^r) extends He–Wu Thm 4.2; new from r = 3. *P2:* §4 l. ~1067/1090. *Cat.* 5.
7. **R38 check 5** — rem:z18's two versions agree on every exponent-4 quotient of every table case (629 = 629), not only
   N ≤ 64; "P2's comment block item 6 can say so". *P2:* the remark's scope wording not checked against this; *Cat.* 5
   unless the remark still says "N ≤ 64" (grep finds no "64" restriction in the remark text). No action.
8. **R61, R68, R79 (rows left UNCLEAR)** — N1038, N1228, N1255, N2397, N2415 (R61: tower rows, one engine only), N3806
   (R68: not in the self-conjugate class), N57503 (R79: B1) are still `open` in instances.csv. *P2:* among the 3,334;
   their "one-engine none" is not mentioned. *Cat.* 2. *Action:* if §9.4's searches list counts non-exhaustive results,
   check these seven are labelled N (our search found none, no proof); else nothing. Settling them needs Lean
   certificates (a day or more each class).

### Batch 2: reviews R53–R72

9. **A9 / `data/open/typology.tsv`, open-items §2** — of the 3,334 open cases, \openLeanOutside{} (52) have a Lean file
   outside the library, 3 have a verified-rule certificate (\openRuleFires{}; RuleT script: N16721, N41357, …), and 11
   Klein3Rows cases (N37218, N37219, N58697, N69551, N69552, N69576, N69577, N69686, N69687, N69736, N69737) need ~16 GB
   free RAM to build. *P2:* §9.4 l. 286–289 states the counts ("open here until the library has them"). *Cat.* 2.
   *Action:* the cheapest way to raise the headline: build/axiom-check the 52 files and import (several were skipped as
   too heavy or broken, open-items §2), Lean for the 3 rule fires; ~1–3 days of builds, Klein3Rows needs a bigger
   machine. Value: up to ~66 cases. Needs Solutions approval by the user.
10. **R57 "For the user"** — N44080 and N44099 reduce to one problem on C21; one certificate could serve both ("not
    pursued"). Both are `none` now (C56). *Cat.* 4 (moot).
11. **R58, R59, R60, R61, R62, R63, R64, R65, R66, R67, R68, R70 "not pursued" ideas** — possible new rules: a
    parity-capped complement test (R60), hand proofs behind identical search-tree sizes on [3,9], [2,12] (R61), C43's
    line identity at p = 5 for N1038 (R61), an exponent lemma for SDS at m = 8 (no rigid set with exp(U₂) ≥ 16; R62),
    "zeros come in cosets" for p ≥ 5 (R64), the converse construction with z ≠ 0 (R65), a p = 3 Wilbrink analogue (R66),
    forced zeros for odd q (R67; later done as C104/C105), a big-cyclic-first chain with the box (R68), a search-free
    Ma+Turyn residue rule strengthening C29 (R70), Muzychuk's n = 2p^a and Qiu's n = 3n₁ theorems for SDS (R59).
    *P2:* absent (none is an established result). *Cat.* 2 (research leads; each hours to days, value unknown).
    *Action:* none for P2; optionally list the two closest to the open cases (R62's exponent lemma, R59's
    Muzychuk/Qiu transfer) under "which classical results hold" in §11 problem 3, or leave them in the records.
12. **R59 "For the user"; R63 "not pursued"** — literature to read for credit: Arasu–Xiang 1995 (partial multiplier MF);
    Arasu–Ma 2001 weight-p² structure without self-conjugacy (Prop. 2.1–2.3, Thm 3.8, 3.11), "whether those transfer to SDS
    is open". *P2:* `arasu-xiang`, `arasu-ma01` cited; the transfer question absent. *Cat.* 2 (small). *Action:* one
    clause in §11 problem 3 ("e.g. Arasu–Ma's structure theorems for weight p² without self-conjugacy") if wanted.
13. **R64 "For the user"** — credit risk: rule B may be folklore in Ma–Schmidt 1995 / Pott 1995; "a library check would
    settle it". *P2:* rule B is in App. B (block lemma); credit wording not verified here. *Cat.* 3 (credit check
    outstanding) — check whether R96 closed it; if not, the D1 refuter pass should.
14. **R67 "For the user"** — N74 (27,17,8) in Z3×Z9 "looks like the same filing error" as N63320; an exhaustive check
    was not run. **Checked now (exploration, /tmp, not recorded):** with the single −1 at 0, 108 of the C(26,16)
    supports give an SDS in Z3×Z9, so Gordon's "Yes" stands. *Cat.* 4 (closed; no correction). No action, or one line in
    the records.
15. **R69 "For the user"** — the trace argument and the rational-class search kill more open rows (N12763, N12764,
    N19585, N24529, N29061; N15236, N15239, N29069), all `none` now by other criteria. *Cat.* 4 (moot). "SDS-form
    necessity credited to DGS could be stated in P2": *P2:* C107 as a Result (DGS, AJMP) in §9.3. *Cat.* 5.
16. **R71 "For the user"** — T-A7q (C14's box with p | |H|) settles 5 rows by two lines each, after a Lean Turyn lemma
    for ramified primes; N10153 and N33149 are still `open` (N25247, N25248, N33150 are `none` by other rules).
    *P2:* absent. *Cat.* 2. *Action:* Lean Turyn lemma for ramified p (a day or more), then 2 cases; low priority
    unless the ramified lemma is wanted anyway (it would also serve `thm:ramified`).
17. **R62/R63 rows** — N341, N1824, N6058, N6059, N20958 (R63: tower kills by two exact engines), N18750, N36332, N49410
    (R58: empty lists, UNCLEAR), N1038, N1228, N1255, N2397, N2415 (R61, one engine), N41274 (R64: M1 kills it) are
    open and carry the E/N labels in `data/open/searches.tsv`. *P2:* §9.4 "Our searches" (counts). *Cat.* 5.
    Note: R64 says "M1 kills N41274", but searches.tsv labels N41274 "no-proof (cut)"; the label may understate it.
    *Action:* reconcile N41274's search label with R64 (5 min).

### Batch 3: reviews R73–R95

18. **R89 T1 finding 4** — RM's Rust exhaustion finishes with no set on N3407, N51446 (429,357,249) and N53236
    (434,416,160) "for the researcher to record as new RM kills only after their own run". N3407 is now `none`; N51446 and
    N53236 are open. `data/open/searches.tsv` labels N51446 "no-proof, float-only" and has no row for N53236.
    *P2:* §9.4 "Our searches" counts (E/N labels) slightly understate. *Cat.* 1 (data reconciliation). *Action:* rerun
    or record the R89 exhaustion as an Experiment and relabel both E (exhaustive, not in Lean); 1–2 h. Same pass:
    N26013, N26014, N26015, N39376, N39377, N19396, N9542 (R89: 1,500 s, unfinished) keep N.
19. **R77 Finding 9** — rule R's conclusion (squares t are multipliers, non-squares not, with the (τ/p)^e twist) holds
    on all four known cyclic sets with p^e ∥ n, e ≥ 3 (odd e): "a generalization of R to odd e is suggested by the data
    and untested". *P2:* absent (rule R stated for p ∥ n; §5). *Cat.* 2 (a conjecture lead; days). *Action:* none for P2
    unless a sentence "we do not know whether rule R extends to odd e ≥ 3; the four known sets are consistent" is wanted
    after `thm:ruleR` (computed). Low effort, modest value.
20. **R93 verdict** — N25247, N50828, N50856 rest on floating-point ILPs for the odd branch; exact check needed. N25247 is
    `none` (spike rule); N50828, N50856 open, labelled N (float-only). *Cat.* 5 (labelled correctly).
21. **R94 F7, R95 Finding 6, R107** — H0 in full implies both p = 2 families (i) and (ii) of LMS Thm 1.3, not only (i)
    (e.g. (286,96,32)); K3 applies on several LMS parameter sets. *P2:* §11 problem 2 names only "the first family
    $v\equiv\lambda\equiv2\pmod4$". *Cat.* 1 (incomplete). *Action:* problem 2: "both $p = 2$ families of
    \cite[Thm.~1.3]{lms10} (e.g. $(286,96,32)$)" — check against R114, which may restrict this; 15 min.
22. **R95 Finding 6** — the landscape for the introduction (Lander/Ryser conjecture status, La Jolla DS repository scope,
    Strassler → Tan 2018 → AGZ 2021 → Tan 2026 CW counts, "only rule sweeps reach thousands, none machine-checked").
    *P2:* introduction not rewritten (C11 open); parts sit in §9.1/§9.5. *Cat.* 2 (planned step C11). *Action:* use R95 F6
    as the source list for §1's "relation to prior work"; the comparison "hand-proved papers settle 2–12 entries" is a
    strong framing sentence for §1.
23. **R81, R82, R84, R86, R88 credit notes** — Angle 1 = AGZ's orbit array / Gordon 2023 §5 generalised to λ ≠ 0 (R81);
    "Δ's multiplier group from n′ is a new claim" (R82); credit for Lemma M unchecked (R85); no source for Rule Q's
    per-coset convexity or Q2 (R88); C82 extends to non-cyclic H on paper (R86). *P2:* App. B statements carry credits
    from R96 (later); not re-verified here. *Cat.* 5 assuming R96 settled them; *Action:* D1 refuter pass to confirm
    the App. B credit lines against R81–R88's notes.
24. **R80 note** — whether better pruning completes some of the 47 cut halving rows is open. *Cat.* 2 (search effort;
    value: a few open cases, unknown). No P2 action.
25. **R73** — leads N13017, N18136 "unreviewed beyond …" (N13017 now `none` by Rule Q; N18136 open). *Cat.* 5/4.

### Batch 4: reviews R96–R121

26. **R109 Finding 5** — the SDS analogue of McFarland's M-function theorem (n₁ | n, gcd(v, n₁) = 1,
    gcd(v, M(n/n₁)) = 1 ⇒ multiplier, with the + sign) "plausibly holds": its second step is Leung–Ma–Schmidt Thm 3.2 /
    Gordon–Schmidt Result 2.7, a statement about every X ∈ Z[G]; 64 tests on stored sets, 0 failures. "The paper should
    say 'McFarland's theorem survives', not 'only', or prove the n₁ < n case." *P2:* §6 opening (descent.tex l. 132–138)
    says "For n₁ < n the classical theorems take the second step from nonnegativity … these theorems fail", which reads as
    if every n₁ < n form fails; `rem:partial` mentions "if S = ±n₂[g]" without the M-function condition. *Cat.* 1
    (precision) + 2 (the proof). *Action:* one clause in §6's opening or after `rem:partial`: the n₁ < n form whose second
    step is a character argument (gcd(v, M(n/n₁)) = 1, LMS Thm 3.2) survives, proved on paper (R109 F5 sketch, 5 lines);
    15 min text + a refuter line; Lean would need LMS Thm 3.2 (days).
27. **R109 Finding 3/4** — the Second Multiplier Theorem fails with gcd(v,n) = 1 (N21455); Hall's FMT fails with
    gcd(v,n) = 1 only at λ = 0 (CW(91,36)); O116 (63,39,3) is a second SMT failure. *P2:* `ex:smt`, `ex:fmt` (§6).
    *Cat.* 5 (O116 not needed).
28. **R110 (C109–C111)** — Johnsen count 60 not 44; m | gcd(v,s) analogue; C110 remark wording; C111 (a)/(b).
    *P2:* `ex:johnsen`, the Johnsen Proposition (now Lean, `IsSDS.dvd_card_and_dvd_sum`), `rem:ma-noncyclic`,
    `rem:localglobal`. *Cat.* 5.
29. **R111 3c/3e** — transfer: 330 and 116, "no open case" after closing the index-≤16 gap via |N|² ≥ n; three-part
    statement. *P2:* `thm:transfer` (§8) with 330/116 as constants in existence.py. *Cat.* 5. Note: the |N|² ≥ n
    remark is now Lean (`Transfer/Bound`, frame "Now in Lean"); check §8 prints it as Lean-backed, not "proved on paper".
30. **R112 F10, "What could be printed"** — the cross-table counts are for the scanned prefix (t4 C7 only rows
    0–7,599; t4h heavy rules except C91L0 not run; t5h never; t5 C19 stops at row 33,000); RuleT-only (303 CW hits), C7,
    C72, C76, C46, C96 hits rest on unread mirrors; stage 3 (Lean bridges + row theorems) not done. *P2:* §9.5
    tab:crosstables prints both-program counts and one-program counts; it does not say the first program's scans are
    partial for some rules. *Cat.* 1 (one clause) + 2 (stage 3 Lean: bridges ~3–5 h, then per-hit rows; the user said
    "Lean maybe later"). *Action:* add "the first program did not finish every criterion on every entry (details in E20)"
    to the paragraph after the table; 10 min.
31. **R113/R117 (NL family)** — family is Polhill 2009; ours only the SDS reading and Lean of members. *P2:* `rem:nl`
    with exactly this credit. *Cat.* 5. (Frame's "§9's open NL question" is thereby closed; O33 = Kohnert's set unknown,
    immaterial.)
32. **R114** — round-1 Lander lemmas; La Jolla lists every family member with v < 10⁵ as No except DS(4606,1536,512) in
    Z₇×Z₆₅₈; OU a modest sharpening of Gordon 2020; t = 5–6 solver work dropped by the user. *P2:* §9.5 "A difference set
    with n = 1024". *Cat.* 5 for DS(4606); 4 for the rest (separate candidate own/lander-lms-2009; frame "Lander
    leftovers"). R114 also asks to check the entry "on the live repository (the local clone is of 2026-11-12)" before any
    claim. *Cat.* 3/1: *Action:* re-check DS(4606,1536,512) on the live La Jolla repository before printing (5 min, needs a
    download: the user).
33. **R114 Finding 8 / lander notes "Refuted / corrected"** — Gordon 2020 (`gordon20`) uses the contracted multiplier 2 on
    exactly the m = 1 (λ = 2) members of the LMS p = 2 family and excludes them in cyclic groups for t ≤ 15; R94/R107
    missed it. *P2:* §11 problem 2 says "We know no later progress (searched 28 and 30 November 2026)" and cites only
    `lms10`. *Cat.* 1 (incomplete, and the sentence is inaccurate). *Action:* "Gordon~\cite[§4]{gordon20} excludes the
    members with λ = 2 in cyclic groups for t ≤ 15" in problem 2; also consider item 21 (both families). 10 min.
34. **R115, R116** — four (243,121,40) sets (Z110, `ex:twins`); C112 on C7×C49 (`rem:c7c49`, §11 problem 6). *Cat.* 5.
    R116 "What a Lean proof needs" (reuse FieldDescent hfix, Kronecker descent inversion, Tomography line sums; 3–6 days)
    is the plan for frame's "C112 Lean (later)". *Cat.* 2 (3–6 days; value 7 cases; the user decided "later").
35. **R117 transfer** — Hagita–Schmidt does not contain (b), (c)(i) or |N|² ≥ n; cite "cf.". *P2:* `thm:transfer` heading
    "cf. … Hagita and Schmidt". *Cat.* 5. Frame's "Open credit points: Hagita–Schmidt" is thereby closed (frame stale).
36. **R118, R119, R121 (priority and credit)** — ProofXiv A/B, Johnson, Masselot, Gokanakonda, 4ndrxxs. *P2:* §9.3
    "Who was first", "The state of the table", §11 problems 4–5, `gokanakonda` in §8. *Cat.* 5 (credit-fix logs say
    applied; not re-verified line by line here).
37. **R120 §6** — Theorem A gives extra multipliers in 15 open rows (N9542, N19291, N26013, N26014, N31416, N31660,
    N31661, N31670, N31671, N33765, N33766, N33768, N39199, N39200, N39376); "orbit tests not run". *P2:* §11 problem 4
    says this and calls tests and Lean "open work"; §6 has one sentence (descent.tex l. 398). *Cat.* 2 (frame "later"
    items (2) full remark, (3) own Lean lemma W ≥ −(λ + 2|N|) and the signed Gordon–Schmidt Thm 3.1 with β).
    *Action/effort:* orbit tests on the 15 rows first (2–4 h, exploration; tells whether the Lean work pays);
    then the full remark (R120 §7 has the text; 30 min) and the Lean lemma (1–2 days).
38. **R120 Finding 5** — Theorem A (a) implies `lem:pointmass`, `thm:defectmult`, `thm:ramified`, `rem:ramified`; for
    a DS with k ≤ v/2 it is Hall's FMT, which "fails with λ, holds with β". *P2:* one sentence; the framing "Hall's
    theorems fail for SDS" (frame main claim) is not qualified by "they hold with λ replaced by β (Johnson, not in Lean)".
    *Cat.* 3 (how strongly the paper states the failure once Theorem A is public). *Action:* decide whether §1/§6 say
    "fail as stated; a signed form with β holds (Johnson, informal)"; R120 §7's remark does exactly that.

### Batch 5: frame.md "later" lists, list L, drafts/

39. **frame list L / "Now in Lean" (fold)** — the fold is in Lean (`Fold.lean`, 66ea309e; R112 F2 proved it), and §9.5
    cites `\lean{HasDS.hasSDS_fold}`. *P2:* `rem:fold` (preliminaries l. 82–87) is still headed "proved on paper" and ends
    "This is not in Lean" (c8-log pre-refuter note). *Cat.* 1 (inconsistent). *Action:* make it a Lean-backed statement
    citing the Lean name; the fold's credit is still open (frame "Before the section refuters"). 15 min + credit check.
40. **frame list L / c4-log, c5-log** — the (9,8,−1) Ma–Schmidt decomposition is in Lean
    (`Tests.MaNonCyclic.sds981_eq_subgroup_sum`). *P2:* `rem:ma-noncyclic` cites it, but §2.4's last sentence
    (preliminaries l. 198) still says "a direct computation, proved on paper". *Cat.* 1. *Action:* cite the Lean name. 5 min.
41. **frame list L, remaining on paper** — C111 (a) (`rem:localglobal`), `rem:sliceh`, `rem:defect`, `rem:sc2`,
    `rem:planar`, `rem:pdsconverse`, `rem:smallexp`, and the "family is empty" step in §11 problem 2. *P2:* all printed as
    "proved on paper". *Cat.* 2 (Lean optional; frame: "only if time and agents allow"). Effort: C111 (a), `rem:sc2` hours
    each; `rem:sliceh` a day or more (Z[ζ_h]). Value low (none settles a case). *Action:* none required; D1 checks the proofs.
42. **frame "Open credit points" and "Before the section refuters"; c3/c5/c7/c8 logs; credit-fix-r121 "Unresolved"** —
    still open: FLSS theorem number for `prop:maedge` (journal version); C106 `prop:splitsearch` credit (R96 "to be
    confirmed"); `thm:kronecker` vs C23, both citing Leung–Schmidt Result 2.5; `thm:turyn`'s header cites He–Wu Thm 3.2
    as the signed Turyn congruence while C5/R121/Gokanakonda describe Thm 3.2 as the odd-valuation test; `thm:rigid`'s
    "ours" wording; the fold's credit; Davis–Jedwab, Dillon, ALMNR 2006, Ebert 1985 unread (§8 says so); bib entries
    unverified (`mcfarland-ma90`, `arasu-ma-jspi01`, `lms10`, `gordon-ds-db`, `gordon-cw-db`, `polhill08` title,
    `jedwab-li` article number, `gordon` pages; 21 entries lack pages). Hagita–Schmidt is closed by R117 (frame stale).
    *Cat.* 3 (each needs a reading or a decision). *Action:* one credit/bib refuter batch before D1 (½ day; some need
    library access, so the user).
43. **credit-fix-r121-log "Unresolved"; credit-fix-log "Not applied"** — Johnson v1.0 (Zenodo 24543368) not fetched:
    first-public for 24 Z75/Z92 rows ("4ndrxxs or Johnson") undecided; whether Johnson states rule P or a slice criterion
    before 4ndrxxs unchecked; R121's optional "also in 4ndrxxs" notes for Z57, Z61, Z76, Z77, Z93 not added;
    `primeonce.tex` opens "Ours is the slice lemma" (the user may prefer "found independently"); App. B l. 92 ((27,14,5) on
    Z3×Z9, Masselot first) not edited; "For \exTriplesNew{} triples no set on any group was known before ours" needs the
    A/Johnson check per triple. *Cat.* 1 (credit lines) + 3 (the slice-lemma wording). *Action:* fetch Johnson v1.0 (a
    download: the user), then a 1–2 h credit pass.
44. **c8-log D3; s9-outline D3; frame §9 decision D3** — Johnson's 232 sets were to be Lean-certified "as his" and enter
    the flow (open count about 3,098); `data/census/johnson_certified.tsv` is empty; the text handles both states via
    `\ifJohnsonCertified`. *Cat.* 2. *Effort:* generate 232 set files from his sets (all pass our checker, R119) and build:
    2–4 h. *Value:* high for the headline (the open count).
45. **c8-log; s9-outline D7(e)** — the RDS(469, n, 208, λ) sentence (n = 2, 4, 46, 92; open in Gordon's RDS table; the
    fold excludes them since 208 is not a square) was left out, "D7(e) undecided". *P2:* absent. *Cat.* 3. *Action:* the
    user decides: one sentence in §9.5, or the Gordon list only.
46. **c8-log pre-refuter notes** — DS(4606,1536,512)'s search and the twins' integer program are not recorded
    Experiments (scripts only in reviews/R114 and scratch/twins); the two Z2-twist cases sit in the Turyn row by
    certificate and in §7 by the sieve; "pushes 5–19 Nov" vs R119 "from 6 Nov"; He–Wu count differs by 3 (I6).
    *Cat.* 1. *Action:* record E-entries for the two computations (1 h); fix the placement and the date (10 min).
47. **frame §5–§8 notes, s9-outline inconsistencies** — Wilbrink's written-out proof (from WilbrinkTwo.lean) and its
    credit (C59) need a refuter; the C95 sentence has no macro for its 20; `ex:ruleR` still ends with the old tab:reach
    sentence; rule P's count sentence sits after `thm:ruleR`; tomography 276 vs 278 (Z109; I9); `thm:lineblocks`
    forward-references App. B's `thm:block`; five "ours-first" sets (N16295, N19854, N23628, N36168, N44181) are in no public
    record; priority per triple vs Gordon's 12 Nov update unchecked; I13 "163 triples" vs `\exTriples` 162. *Cat.* 1 (small
    fixes; the Wilbrink refuter ~1 h). *Action:* one batch before D1.
48. **plan C9 (§10), drafts/method.tex, F21–F23, P1 "How to check it"** — §10 is still the old `method.tex`: no worked
    certificate (N290, scratch/p2-work/a10a/certificate.tex), no build statistics (2,934 files, ≥ 80.5 h, median
    certificate 81 B, longest case 2.8 h, > 8 GB kernel memory; F23), no tool errors Lean caught (F22, decision 24), no
    Lean-side cross-check of case statements vs database keys (A10b, decision 20, not done), no verbatim `IsSDS`/`HasSDS`
    definition and RAM note as P1 printed; fresh axiom check at the final tag (D2). *Cat.* 2 (planned step C9).
    *Effort:* merge ½ day; A10b 2–4 h; stats rerun at the final tag 1 h.
49. **plan C10, C11; ai.tex** — App. A lacks `res:onezero` (appendix.py not rerun); App. C partial (exhaustion,
    contraction then lift C103, Baumert C52, orbit searches); introduction and abstract are the pre-reframe texts (old
    organization paragraph, no family table, no lists of new results and failures, no flow); "How this work was done" is a
    `\todo`; `moved-from-s2.tex` still holds Table known and Figure open. *Cat.* 2 (planned). *Effort:* C10 ½–1 day, C11
    1 day. R95 Finding 6 and placement.md (iii) are ready source lists for C11.
50. **findings.md F15** ("a rule's edge is a rich source": Ma at equality, W/p, self-conjugate primes in the multiplier
    group) — placed in the discussion (revision.md), which the reframe dropped; the frame names no home for it. *P2:*
    absent. *Cat.* 3. *Action:* one sentence in §4's `prop:maedge` lead-in or §9.2, or drop.
51. **findings.md F18, P1 §"What is still open", inventory-quick** — the existence frontier: p-groups with n a power of p
    (~350 open cases, "where a construction seems more likely"); P1 listed it among four kinds of open case. *P2:* §11
    problem 1 covers only the (243,177,96) twins; `tab:opentypes` sorts by nonexistence tools, so this view is not stated.
    *Cat.* 1 (a P1 point not carried over). *Action:* one sentence in §9.4 with a count from opencases.py; 30 min.
52. **scratch/d14x/report.md; inventory-quick "Record but not P2"** — why exponent bounds cannot reach the hard core: the
    published non-cyclic bounds need D ≥ 0 or ±1 Hadamard arrays; a Ma lemma that does not pay |S|/exp S fires on 70 exists
    rows; 1,336 open rows sit where Sylow is non-cyclic and C21's margin is in (½, 1]; 258 open rows (82 K-arith) have
    exactly one minus sign ("near difference sets", nonnegativity might partly apply; unexplored). *P2:* §2.4 and
    `rem:ma-noncyclic` give the D ≥ 0 point and the 441 count; the one-minus-sign rows are absent. *Cat.* 2 (unexplored
    lead, ~a day) / 5 for the rest. *Action:* optional: count the open cases with exactly one minus sign (s = k − 2) for
    §9.4 "Why they are open", or an open problem.

### Batch 6: literature cross-check, scratch, P1, toolbox, remaining decisions

Literature named in reviews whose first author is absent from refs.bib (script over R1–R121): Osifodunrin 2012, Mann
1952, Daza–Martos–Trujillo 2022, Bose 1942, Hamilton 2002, Bamberg–Kelly–Law–Penttila 2007, Yamamoto 1963,
Cossidente–Pavese 2014, Menon 1960, Brouwer–Van Maldeghem 2022, MacWilliams–Mann 1968, Christian–Shader 2004, Camion–Mann
1972, Kibler 1978, Bright 2017, Heimbeck 1998, Kajiura–Matsumoto 2025, Qiu 1994. Checked: Bose via Pott, Menon via LMS
2014, Mann via Baumert are cited indirectly; BVM superseded by Polhill 2009 (R117); the rest are background or not
opened. One gap:

53. **R66 literature** — Christian–Shader, EJC 11 (2004) N1: for an odd-order weighing matrix W(n, w), n ≥ w + √w + 1,
    with equality only if a projective plane of order √w exists: "this is PZ's λ = 0 case". *P2:* `rem:parity`'s equality
    case (planar zero set) and the λ = 0 credit paragraph (counting.tex l. 34–40) cite Wallis–Whiteman, Arasu–Seberry,
    ProofXiv B, not Christian–Shader. *Cat.* 1 (credit). *Action:* add "the equality case for λ = 0 is in
    Christian–Shader" after checking the paper (10 min + bib entry).
54. **scratch/crosstables2/stage2/progress.md, Target 3; R112 "t3 … the DDG remark not re-derived"** — divisible design
    graphs (32,15,6,7,4,8) and (32,17,8,9,4,8) (Brouwer's list, G23): the fold gives an SDS(16,9,0), which our rules exclude
    on every group of order 16, so no abelian Cayley DDG with these parameters has a class subgroup with a split involution
    (219 of 239 abelian (G, N) pairs covered). Unreviewed, unrecorded. *P2:* absent (§9.5 covers four tables). *Cat.* 2
    (a small beyond-SDS result; the 20 remaining pairs and a review: ~half a day). *Action:* record it (E-entry) and decide
    whether §9.5 mentions it in one sentence; low priority.
55. **R106, decision 30** — E1's near-Butson clause (fixed |V| ≥ 2) "looks new"; E2 survives with two leftover cases;
    Duc's BH list downloaded but unused. *P2:* only `rem:sliceh` with the public Butson credit. *Cat.* 4 (decision 30:
    "nothing else from E1/E2/E4").
56. **frame "Lander leftovers", R114, scratch/lander, open-items §5** — OU (a modest sharpening of Gordon 2020), lemmas P,
    M, Q, O, U′, the t = 3–4 closures (all "No" in La Jolla already), t = 5–6 solver work (dropped by the user); NL family
    and Lander case as separate candidate problems. *Cat.* 4.
57. **scratch/transfer, open-items** — the transfer theorem could Lean-certify N669, N3242, N16937 (He–Wu's own sets,
    already `exists`). *Cat.* 4 (no new case).
58. **D12** — a level-1 re-check or DRAT certificate for the three (243,177,96) "no building set" verdicts only if the
    cases become important. *Cat.* 4.
59. **credit-fix-r121 "Unresolved", §11 problem 5** — 4ndrxxs' Lean (Lean/Mathlib v4.36) plausibly settles 21 of our
    open cases (18 decided nowhere else): a Lean bump or our own re-proof. *Cat.* 3 (the user's decision; a bump needs
    the user). *Value:* up to 21 cases.
60. **frame D4, s9-outline D8, open-items §4** — Zenodo archive with DOI (release only), the questions for Gordon
    (stored sets, RDS(469), N63319/N14604/N31832, CW(195,100), the cross-table hits), the co-author approach (decision 45)
    and the cover email. *Cat.* 3 (the user's calls; not paper content).
61. **toolbox** — no entry in `toolbox/` (main folder or worktree) cites signed-difference-sets or SDS. *Cat.* 4 (outside
    P2; the techniques of §3–§8 could seed toolbox entries later).

## Summary

### Counts per category (61 items)

| Category | Count | Items |
|---|---|---|
| 1 finished but missing or incomplete | 13 | 1, 18, 21, 26, 30, 33, 39, 40, 43, 46, 47, 51, 53 |
| 2 unfinished lead | 17 | 2, 8, 9, 11, 12, 16, 19, 22, 24, 34, 37, 41, 44, 48, 49, 52, 54 |
| 3 undecided | 8 | 13, 32, 38, 42, 45, 50, 59, 60 |
| 4 deliberately out (or moot) | 8 | 3, 10, 14, 55, 56, 57, 58, 61 |
| 5 present | 15 | 4, 5, 6, 7, 15, 17, 20, 23, 25, 27, 28, 29, 31, 35, 36 |

No refuter side result was found that is both finished and important and wholly absent from P2. The biggest content
gaps are planned steps (C9–C11) and Lean work that would move cases into the count.

### Category 1, ranked by value (effort)

1. §11 problem 2 (Lander at p = 2) says "no later progress", but Gordon 2020 (`gordon20`, already in refs.bib) excludes the
   λ = 2 members in cyclic groups for t ≤ 15 (R114), and H0 covers both p = 2 families of LMS Thm 1.3, not only the first
   (R94 F7). Items 33, 21. (15 min)
2. Lean-status contradictions: `rem:fold` says "not in Lean" while §9.5 cites `HasDS.hasSDS_fold`; §2.4 says the (9,8,−1)
   decomposition is "proved on paper" while `rem:ma-noncyclic` cites its Lean name. Items 39, 40. (20 min)
3. The multiplier story: R109 F5, the M-function form of McFarland's theorem (n₁ < n, gcd(v, M(n/n₁)) = 1) plausibly
   survives; §6's opening reads as if every n₁ < n form fails. Item 26. (15 min text + a refuter line)
4. Decision 3's sentence on Gordon's 148 failing stored sets ("our sets are Lean-checked witnesses for those cases") is not
   in §9.3. Item 1. (30 min)
5. Credit lines from credit-fix-r121 "Unresolved" (Johnson v1.0 not fetched, 24 Z75/Z92 rows, Z57/Z61/Z76/Z77/Z93 notes,
   the per-triple "known before ours" check, App. B (27,14,5)). Item 43. (1–2 h after a download by the user)
6. The cross-table counts are for a partly scanned first program; one clause saying so (R112 F10). Item 30. (10 min)
7. P1's "p-groups with n a power of p" (the existence frontier, ~350 cases) has no counterpart in §9.4. Item 51. (30 min)
8. Christian–Shader 2004 for the λ = 0 equality case of support parity. Item 53. (10 min)
9. Unrecorded computations behind printed claims: DS(4606,1536,512) search and the twins' integer program as
   Experiments; the Z2-twist placement; the push dates. Item 46. (1 h)
10. Small fixes before D1: Wilbrink's proof refuter, the C95 macro, `ex:ruleR`'s stale sentence, rule P's count placement,
    276 vs 278, `thm:lineblocks` forward reference, 163 vs 162 triples. Item 47. (1–2 h)
11. N51446 and N53236: R89's exhaustive no-set runs are not in `data/open/searches.tsv` (labels N or missing). Item 18.
    (1–2 h)

### Category 2, ranked by value (effort)

1. Lean-certify Johnson's 232 sets "as his" (D3; `johnson_certified.tsv` empty): the open count drops from 3,334 to about
   3,098. Item 44. (2–4 h)
2. The 52 open cases with Lean files outside the library, 3 with verified-rule certificates, and 11 Klein3Rows cases that
   need about 16 GB free: up to about 66 more settled cases. Item 9. (1–3 days of builds; Klein3Rows needs a bigger
   machine; Solutions need the user)
3. Plan steps C9–C11: §10 from drafts/method.tex (worked certificate, statistics, tool errors, A10b, verbatim definitions
   as in P1), Appendices A–C, the introduction, abstract and AI statement (R95 F6 and placement.md (iii) are ready inputs).
   Items 48, 49, 22. (2–3 days)
4. Johnson's Theorem A: orbit tests on the 15 open rows where it gives extra multipliers, then the full remark (R120 §7
   text), then our Lean lemma W ≥ −(λ + 2|N|). Item 37. (2–4 h, then 30 min, then 1–2 days)
5. C112 (no SDS with n = 196 on Z7 × Z49) in Lean: 7 cases. Item 34. (3–6 days)
6. A Lean Turyn lemma for ramified primes: 2 open cases (N10153, N33149) by T-A7q, and useful elsewhere. Item 16. (a day or
   more)
7. Smaller research leads: open cases with exactly one minus sign (258; item 52, a day); N24175 via an RDS in Z5 × Z60
   (item 2, hours); the DDG partial result (item 54, half a day); rule R for odd e (item 19); the not-pursued rule ideas
   of R58–R70 (item 11); Arasu–Ma 2001 structure for SDS (item 12); cut halving rows (item 24); list L remarks in Lean
   (item 41); the one-engine open rows (item 8). (hours to days each; value low or unknown)

### Undecided (needs the user)

1. Gordon's failing stored sets: whether he was asked, and what P2 says (item 1; decision 3).
2. DS(4606,1536,512): re-check the live La Jolla repository before printing (a download) (item 32).
3. How strongly §1 and §6 state the failure of Hall's theorems now that Johnson's β-form (informal, not in Lean) is public:
   R120 §7's remark, or one sentence (item 38).
4. The open credit points: FLSS theorem number, C106, Leung–Schmidt Result 2.5 (`thm:kronecker` vs C23), He–Wu Thm 3.2 in
   `thm:turyn`'s header, `thm:rigid`'s "ours", the fold's credit, unread Davis–Jedwab/Dillon/ALMNR/Ebert, unverified bib
   entries; rule B's possible folklore status (items 42, 13).
5. "Ours is the slice lemma" vs "found independently" (4ndrxxs) (item 43).
6. The RDS(469, n, 208, λ) sentence: in §9.5 or only on the Gordon list (item 45; D7(e)).
7. A home for F15 ("a rule's edge is a rich source"), or drop it (item 50).
8. 4ndrxxs' Lean for 21 open cases: a Lean/Mathlib bump or our own re-proof (item 59).
9. Release matters: Zenodo DOI, the questions for Gordon, the co-author approach, the cover email (item 60).


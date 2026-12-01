# P2 completeness check, part A (records vs paper)

Scope: claims/ (C1–C112, _claims.md), ideas/ (I1–I25), experiments/ (E1–E21), state.md, understanding.md, journal.md,
solutions.md (Z1–Z110), corrections.md, README.md, objects/_objects.md; against papers/P2 main.tex + sections/*.tex
(state 2026-11-30, §9 restructured, sections/problems.tex present). Not a correctness review. frame.md (list L,
decision notes, "After the overnight session") and open-items.md used to mark what was deliberately left out.

Categories: 1 finished but missing/incomplete in P2; 2 unfinished lead; 3 undecided; 4 deliberately out; 5 present and
complete (counted only, listed by ID at the end of each batch).

Placement map used: the `% C<n>` comments in sections/*.tex, the Lean names, and Table tab:reach (build/reach.tex).
Every claim C1–C112 has a comment somewhere in sections/ except C52 and C103 (only via tab:reach and tab:tests rows).

## Batch 1: C1–C12

| ID | Content | Records status | In P2 | Cat | Recommended action |
|---|---|---|---|---|---|
| C6 | Rule SC++: residue class + moments + search | proved; superseded by C13/C14 | via thm:turyn + prop:box (C13 = the moments row inside "Turyn's congruence") | 4 | Superseded in the records (plan C2x); no action. |
| C7 | Marked counts per coset (LP certificate) + N27692's integer count-vector test (MarkedCountsInt) | verified | prop:marked (App. B) prints only the LP form; "settles Z16 + Z38" counts N27692 (Z38) | 1 (incomplete) | prop:marked: add one sentence that N27692 (320,306,162) needs the integer form (LP relaxation feasible, 306.4 ≥ k; integer count vectors give Σ maxm = 300, 304 < 306), Lean `MarkedCountsInt.not_hasSDS_of_counts`; else the count Z38 sits under a statement that does not cover it. ~15 min. |
| C11 | PDS with λ′ − μ = 2 gives an SDS | verified | thm:pds, ex:pds | 1 (side lead) | C11.md: R9/lemma_targets.out lists 49 more open parameter sets it reaches *if* a PDS (v, K−1, L+2, L) exists (state.md search list "C7x (lookup) PDS targets 136 rows"). Not in P2. Either one sentence in §8 after ex:pds ("49 further open parameter sets would follow from a PDS with …; we know none") or an item in §11. Lookup itself is category 2 (hours, literature). |
| C12 | NL family NL_{2^m}(2^{m−1}+1) ⇒ infinite SDS family | known (Polhill 2009, R117); proved on paper; not in Lean | rem:nl (§8), credit as R117 | 5 / 3 | Present. Open: Polhill JCD 17 (2009) unread (frame); "Lean later" for the family (decided: no Lean now). The m = 7 set + SDS (16384,8386,4290) exist in scratch/nl (not objects/, not Lean): no action unless the user wants a Lean member for m = 7 (category 2, ~1 h if XorCube method of O33 reused). |

Present and complete (cat 5): C1, C2, C3, C4, C5, C8, C9, C10 (8).
Note C5: the records' remark "strict p^j > 2c is needed: (v, v, v−4) sets sit at p^j = 2c" is not in P2; optional one-liner after thm:turyn/thm:ma bound (sharpness), cat 1 minor.

## Batch 2: C13–C30

| ID | Content | Records status | In P2 | Cat | Recommended action |
|---|---|---|---|---|---|
| C18 | R − N of an affine RDS is an SDS iff q = (n+1)²; Bose's RDS give it for every prime power n+1 | verified (conditional); Bose existence: literature | thm:rdsminus (§8), Bose cited, (300,55,6) | 5 + 2 | Present and complete as decided (Bose existence cited, not formalized; state.md C4x "C18's family in Lean" never done: optional, cat 2, ~1–2 days of Lean for GF(q²) trace sets). Lead left in C18.md: N24175 (300,55,6) in Z5 × Z60 "stays open (no RDS found there)"; search-list item E10/C4x "(50,6,49,8) RDS in C5 × C60, or direct, days". If still open, it is a natural sentence in §8 after thm:rdsminus ("the same parameters in Z5 × Z60 are open: no affine RDS is known there") and a candidate row of tab:smallest-style lists; cat 2 for the search (days). |
| C18/C30 side | Gordon's stored sets that fail the SDS check (N388, N2215 named in C18.md; 148 of 279 stored sets; N7891 no valid witness anywhere) | recorded in state.md (proposed corrections) | absent | 4 (+3) | Decided out until Gordon answers (plan.md B, decision [3]; open-items §4). Keep out; if Gordon answers before release, one sentence in §9.3 "Corrections". |
| C30 | Signed combinations R − N, G − R − N, G − 2R − N, G − R − 2N | verified (R103) | thm:rdscomb (§8) | 5 + 2 (minor) | Present. Unfinished side remark in C30.md: at n = 3 part 1 gives (27,10,1), (27,17,8) on a group with a semiregular (9,3,9,3) RDS, "which accounts for N62's set (Z5, C3 × C9) if C3 × C9 holds such an RDS (numerical check only)". P2 credits the (27,10,1) sets to He–Chen–Ge (tab:credits). Either check (30 min: enumerate semiregular RDS in Z3 × Z9 relative to a Z3) and add one clause to thm:rdscomb's paragraph, or drop the lead. |
| C26 | Ma at the edge: halved coset sums, mod 8 condition | verified | thm:halving, cor:mod8 | 5 / 3 (minor) | open-items §1: "cor:mod8's CLOSER (not_hasSDS_of_maDescent) left out of the decisions"; appendix Lean map should name the closer. Decide at C10 (5 min). |

Present and complete (cat 5): C13, C14, C15, C16, C17, C19, C20, C21, C22, C23, C24, C25, C27, C28, C29 (15).

## Batch 3: C31–C50

| ID | Content | Records status | In P2 | Cat | Recommended action |
|---|---|---|---|---|---|
| C33 | Ma at its edge, p ∣ λc | verified | prop:maedge | 3 | Present. FLSS theorem number (journal version) still unchecked (frame "Open credit points"); prop:maedge prints "the G/P step of [flss]" without a number. Look it up (15 min, library) or keep unnumbered. |
| C34 | Divided contraction one level below a Ma quotient | verified | prop:divided (1) | 5 + 2 | Present. Unfinished: N8416 (189,65,2), N8422 (189,72,9) on Z3 × Z63 are still **open**; C34's search kills them (10M nodes) but the kernel leaf costs ~5 ms/node (6–10 h per row, >6 GB per batch), parked. Needs a cheaper leaf check (addition table / shift-by-shift) then ~1 day of kernel per row. Cat 2, effort 1–2 days dev + 1 day kernel; +2 cases. P2: they are among the 3,330 open; if listed in tab:smallest-type tables, the label is "E" (exhaustive search in Rust, independent engine for C34: yes, R42). (N8476, N752 have since been settled by other rules.) |
| C35 | Field descent along a chain | verified | thm:fbound | 5 + negative | Present. Negative note in C35.md: relaxing 8 ∣ d to 4 ∣ d at p = 2 would kill 4 more rows (N12202, N12223 now settled by confinement; N56819, N56896 (448,352,96), (448,384,128) on Z2 × Z224 still open) but the step needs 8 ∣ d. Optional remark after thm:fbound; cat 1 minor. N56819/N56896 are open leads (cat 2: try confinement Z78-type at p = 2 on Z224, hours). |
| C38/C39 | Divided vector: residue class; value counts | verified | prop:divided (3) + count sentence | 5 | R46 side fact (seven p = 3 rows of C38 die by C34 alone at 26.7M nodes; residue only shortens the certificate) not needed in P2. |
| C40/C41/C43 | Line tomography on Z_p², on a Z_p² quotient, through hyperplanes of Z_p^r | verified | thm:ils + rem:ils + "line tomography" paragraph (§7) | 5 + 2 | Present. Unfinished leads (state.md Next step 3, C41/C43 Tried): 41 p = 7 quotient rows without a multiplier (0.85M–2·10⁸ listing nodes), p ∣ s rows, N3066 (121,76,1), N6692 (169,28,1), N6718 (169,88,1) on Z_p² (all still open), p = 19 with t of order 3, the U0 = 1 Z_p² rows (lattices), N1333 (now settled by Z67), N4194, N33684, N34227 (open), N31877/N32009 (settled by Wilbrink). Also R47: the explorers' wider multiplier group U0 (skipping self-conjugate q) has no Lean theorem, so of 175 exploration kills only 141 count. And understanding.md: "Z_p² × Z_m (69, unchecked)", "Z_{p^a} × Z_p gave nothing". P2's rem:localglobal says "(49,33,4) and (361,145,8) in Lean; for the others our line search found no solution, but no proof". Action: (a) one sentence in §7 after the tomography count: "a wider multiplier group (self-conjugate primes exempt, as in Result thm:exempt) would add N exploration kills; not in Lean" (cat 2: Lean of C41 with C25's enlarged group, ~1 day; +34 cases if they are still open); (b) the negative "Z_{p^a} × Z_p gave nothing" as one clause (cat 1 minor). |
| C42 | Tomography on Z2 × Z2 × K mod 4: twists d_ε with autocorrelation nδ, d ≡ z (mod 2), z + d1 + d2 + d3 ≡ 0 (mod 4) | verified, 67 rows | **no statement**: only its Lean names are listed under Result thm:ils in App. A, and its 67 cases are counted in Z44 ("settles Z44 + Z90 cases", §7) | 1 (missing) | thm:ils (a linear identity on hyperplane sums) does not contain the mod-4 twist argument. Add a short Proposition "tomography modulo 4 on Z2² × K" to App. B.5 (or a paragraph after eq:join, since the twists are order-2 channels): statement as in C42.md, the n = 169 case (d ≡ ±e_j mod 4, z ≡ 2 mod 4), Lean `not_hasSDS_of_kleinKills`, `KleinCert.not_hasSDS`, count \lrows{KleinTomographyRows} split out of Z44. Credit as C42.md (mod-4 identity elementary; Bright 2017 different). ~1 h. |
| C44 | Tomography at n = p² | verified | thm:tomosq | 5 | — |
| C45 | Z2-twist of a self-conjugate quotient: N1575 (90,18,2), N1593 (90,72,8) | verified, 2 rows (Z45 part) | **no statement**; `% C45` comment at thm:turyn only; frame note: "the two Z2-twist cases sit in the Turyn row vs the sieve's §7" | 1 (missing) + 3 | The argument (z and d each constant mod 2^j by Turyn, z ± d = 2W, then mod 4 / mod 8 box counts) is not printed; a reader cannot see how Turyn alone kills them. Add it as an Example after thm:turyn or in App. B.2 next to C42's proposition (same twist), Lean `not_hasSDS_90_18_2`, `not_hasSDS_90_72_8` (add to App. A). Decide the family (frame: Turyn row vs sieve §7) — cat 3, 5 min decision + 30 min text. |
| C46 | Coset-type counts on a Ma quotient (LP Farkas) | verified | thm:defect, rem:defect (App. B) | 5 | Leads in C46.md (N28776, N28777, N470, N11879, tower rows) are all settled since by other rules; no action. |
| C47 | Mod-q split with exact relations | verified (N60164) | prop:modqsplit | 5 + 2 | Present (Z79). Negative results in C47.md worth one clause in prop:modqsplit's paragraph: N3474 (q outside the multiplier group), N49235, N15689, N17962 (q = 5, 7, 11: no exact relations exist) are out of the method's reach; N592 needed the orbit form (now Z81). Cat 1 minor. |
| C48 | Complement positivity | verified | thm:complement | 5 + 2 | Present. Lead: `PackSearch.lean` (complement packing on C9 orbits) built, but its 6 rows exceed kernel memory (9.5 GB per 8-row part); 6 more cases if split per subtree (state.md long jobs, H121/H142). Cat 2, ~half a day + kernel. Not needed in P2 text. |
| C50 | MF: partial multiplier theorem on a quotient | verified (8 rows; Z52 31 with C87) | thm:partial + rem:partial | 5 + 2 | Present. Leads: N45481 (403,364,220), N11613, N21482, N21489, N39823, N39838 (all still open): need a combined point-mass search (N45481) or a coset search > 3·10⁶ nodes; N3079 (121,81,12) needs MF's norm test in Lean (open). Cat 2: N3079 norm test in Lean ~1 day (+1 case, the smallest of them, v = 121); the others days of kernel. If tab:smallest lists N3079, its label should say "decided by a reviewed computation (R59), not in Lean". |

Present and complete (cat 5): C31, C32, C36, C37, C49 (5).

## Batch 4: C51–C70

Status of lead rows checked against instances.csv (2026-11-30). Long lists in scratch/: `w19/lat/long.tsv` 69 rows, **13
still open** (C55, certificates exist, 29–352 min kernel each); `w19/orb/long.tsv` 799 rows, **249 still open** (C62);
`w19/join-progress.md` 75 rows, **33 still open** (C53/C82 joins); `mf/long.tsv` 7 rows, **6 open** (C50). P2 §9.4 counts
these only collectively (labels E/N, kernel-time estimate, \openLeanOutside = 52 cases with a Lean file outside the root).

| ID | Content | Records status | In P2 | Cat | Recommended action |
|---|---|---|---|---|---|
| C51 | Kronecker descent on a ramified prime quotient + coset search | verified (9 rows) | Result thm:kronecker | 5 + 2 | Present. state.md "For the user": the ramified coset search "is a general rule, rows outside H137 not explored". Cat 2: a scan of all open rows with a prime quotient (hours, Python); not a paper item unless it settles cases. |
| C52 | Baumert's spectral decision on cyclic groups, level by level, as a kernel search | verified (Z76, 11 rows) | only a sentence in §9.2, a row of tab:reach ("Baumert's spectral search, App. C") and tab:tests; **no statement**; App. C (data.tex) has no paragraph on it | 1 (incomplete) | It is a Lean theorem (`not_hasSDS_of_cycSearch`, `CyclicSpectrum.prim_descent`) and problem 9 of §11 refers to it. App. C (step C10, planned): add a paragraph stating the level-by-level test (primitive part P = d·a_d − Σ prim e, Kronecker twist P(te) = εP(e + j), C3/C7 per level), its Lean names and the 11 cases; add it to App. A. ~45 min. Unbuilt CycRows parts (untracked files CycRows/Part10, 15–19 …) belong to the "Lean file outside the root" count. |
| C53 | Order-2 channels (Tan Thm 3.4, u = 2) with a coset search | verified (21 rows) | Result thm:tan, rem:tan | 5 + 2 | 6 long rows: N26036 (312,260,64), N18863 (266,116,16), N18905 (266,250,150) still **open** (N38214, N21545, N21547 settled by Z71). Cat 2, kernel days. |
| C54 | Rigid image + lift (RL) | verified | thm:rigid + count | 5 + 2 | Leads: N6012 (160,123,2) on Z4 × Z40, N27277 (320,181,60) open (2.5–5.5·10⁶ nodes); N10825 (210,177,8) needs RL2 (two contractions; reviewed in R60, not in Lean); N12473 (225,57,8) "none within the cap". Cat 2: RL2 in Lean ~1 day (+1 case); long rows days of kernel. |
| C55 | Mod-q split on a quotient, verified Fincke–Pohst | verified | prop:modqsplit (App. B) | 5 + 2 | **13 open cases with ready certificates** on the long list (`w19/lat/long.tsv`, 29–352 min kernel each) plus QuotSplitRows.Part30 (7 open cases, ~10 GB, skipped, open-items §2). Highest-yield Lean lead after Klein3Rows: ~20 cases for ~1–2 days of kernel time, no new theory. If built before the final tag, they move from §9.4 to the census. |
| C56 | Inertia rule | verified | thm:inertia | 5 + 2 | N44187 (399,357,14) still open (prime channels leave 16 solutions on Z19): long list. Cat 2. |
| C57 | Block structure at n = p^{2a}, rules B, M1, Z2 | verified | thm:block (moved-to-appB), props blockB/M/Z | 5 + 2 | Lead: N38249 (375,26,1) on Z5² × Z15, **open**: rule B on the 31 lines of PG(2,5) + "a 6-point set meeting every line is a line", ~250 lines of Lean, not started. Small v, a named geometric argument: cat 2, ~1 day, +1 case. Could also be a remark in §9.4 ("proved on paper, not reviewed"); needs a refuter first. |
| C58 | Self-conjugate value model, image search | verified (1 row, Z62) | Result thm:selfconjvalue + rem | 5 + 2 | Z62's record: "12 more rows the rule decides are not yet built in Lean" (N2447 (108,92,56), N45034 (400,387,162) among them, open; N331, N16859 settled since). Kernel needs per-check running sums. ~68 rows outside the self-conjugate class need certified value lists ("for the user"). Cat 2, 1 day dev + kernel; up to ~10 cases. |
| C61 | Block program on a quotient | verified | prop:blockquot | 5 + 2 | N9050 (192,184,120) still open (needs cheaper encoding + slicing). Cat 2. |
| C62 | Mod-q split on multiplier orbits, integer lattice enumeration | verified (45 rows), R98 | prop:modqsplit (Z81) | 5 + 2 | Long list 799 rows of which **249 still open** (prime powers, several primes, coset sums, non-cyclic, M < ⟨q⟩); "45 under ~20 min, ~26 at 10 min–3 h (≈ 21 h), 113 without estimate". These feed §9.4's E/N labels. Cat 2: largest single lead by count; needs extensions (prime-power q, several primes) before kernel time. Not a P2 text item beyond §9.4/§11 problem 10. |
| C63 | Ma tower as value lists | verified (Z64, 2 rows) | one sentence in moved-to-appB + tab:reach row "The Ma tower, Prop. prop:divided" | 1 (incomplete) + 2 | frame: "C63 (one sentence; Lean name to confirm)" and "the C63 row still cites prop:divided" — the reach-table row points to the wrong statement. Fix at C10: cite the sentence's own label, Lean `MaTowerCert.not_hasSDS`, `IsSDS.false_of_maTower_flat/_marks`. Lead: N341 (48,42,6), N1824, N6058, N6059, N20958 (all **open**; N16721 too) at j = 1, b = 1, n′ = 4: R63's E-pattern kills N341 in exploration — "a new theorem and 10⁵–10⁷ kernel nodes". N341 is v = 48, among the smallest open cases: cat 2, high value for tab:smallest (~1–2 days incl. refuter). |
| C65 | Second multiplier theorem on G − D, fixed-fibre squeeze | verified (11 rows) | thm:defectmult + sentence | 5 + 2 | 21 more rows of angle A: `orbitExhaust` exceeds kernel memory; leaf counts up to 10⁴². Cat 2, low yield. |
| C66 | Fixed-subgroup congruences | verified | paragraph in App. B (FixedSubgroupRows), no numbered statement | 5 + 2 | Long list: 17 rows with R = 15 (≈ 25 min, 5.6 GB each), 9 with R = 17; three R4 rows need a quotient fibre-weight theorem (R75 Finding 4). Cat 2 (kernel hours; check how many still open). |
| C67 | Orbit fibres on the rigid image | verified | prop:orbitfibres | 5 + 2 | N54160 (440,83,2) still open (20–45 M-bit tables); others settled since. Cat 2. |
| C68 | Edge splitting; k = v − 1 rules | verified | thm:edge, cor:edgeblocks, thm:pdsconverse, cor:fullweight, prop:exp27 | 5 + 2 | Paper already says "(A1) for every non-cyclic U at the edge we have not decided" (good). Records add: rule U (6 rows) needs an F₂-rank theory; N27084 (320,80,16) needs E1 at depth d; N1838 (96,80,16), N6046 (160,148,4) open, "no kill". Cat 2. Also prop:exp27 is the "sporadic case of AJMP Thm 1.1" whose credit C68.md calls open (AJMP 1994 unread, R95) — cat 3 credit check. |
| C70 | S8′ coset counts on Z3² | verified | thm:z3z3 | 5 + 2 | B1 (N57503 (450,328,184), open) needs C53 + C54 with `coset_six`: not started. Cat 2. |

Present and complete (cat 5): C59, C60, C64, C69 (4).

## Batch 5: C71–C92

General note: the "long list" rows of these claims that are still open (checked: N2231, N54296, N341, N3079, N38249 …)
appear in data/open/searches.tsv with label E ("exhaustive", by an independent engine and a Lean-proved criterion) and
feed §9.4's kernel-time estimate and §11 problem 10. So they are deliberately reported collectively, not per claim; below
only leads that need **new theory or a new Lean statement** (not just kernel time) are listed.

| ID | Content | Records status | In P2 | Cat | Recommended action |
|---|---|---|---|---|---|
| C71 | Rule W (slice weights) | verified | cor:ruleW | 5 + 2 | 13 "B rows" need period groups and B2's pair floors; 5 rows without a multiplier on Z_p. Theory lead, cat 2 (≈ 1 day; count unknown). |
| C72 | Confinement on Z_{p²w} | verified | thm:confinement, prop:levels (App. B) | 5 + 2 | N43541 (396,231,6), N54604 (441,224,28) open: need non-cyclic V. Cat 2 (theory). |
| C73 | Rule R + slice orbits T6 | verified | thm:ruleR | 5 | N62969 (473,265,12) open (2·10⁸ nodes): kernel only. |
| C74 | Halving below a cyclic quotient; Klein join | verified | thm:halving remark + prop:join4 | 5 + 2 | Not started: the centred Klein level and the Z4 test (N52042 (432,216,20) open; N7451, N34202 settled since); Z27 rows (N52085, open) at 3.7·10⁷ join tests. Cat 2. |
| C76 | Integer channels on Z_{pw} | verified | thm:intchannel | 5 + 2 | p = 3 and p = 2 rows (pigeonhole needs more levels), non-cyclic N25493, N25503 (308,·,·) open, N60380 open (W search on Z42 missing). Cat 2 (theory). |
| C78 | Orbit fibres on an enumerated image (F2) | verified | prop:orbitfibres | 5 + 2 | "Rule G2 (inner correlations, 6 rows) not formalized" — a reviewed rule (R81) without Lean. Cat 2, ~½–1 day, ≤ 6 cases (check which are still open). |
| C79/C83 | Rule T on (Z_p²) × Z_r and on any Z_p × Z_r | verified | prop:ruleT | 5 + 2 | N31656 (342,273,48) open: needs C77 for composite w and a centre lemma for Fix = {0,19}; N16674 (255,135,35) has 160 generated modules, not built; N20770 (279,255,3) > 1000 modules. N16674 is "build only" (kernel ~days) → counts in \openLeanOutside? check. Cat 2. |
| C86 | Kronecker's step (Tan's channels) with self-conjugate primes exempt; rule T with `ExemptOK` | verified (2 rows + 2 undecided, all 4 now none, Z87) | **only via App. A**: `not_hasSDS_sc_exempt` is listed under Result thm:exempt, which is the coset-sum multiplier theorem (Gordon–Schmidt), not Tan's channel step; prop:ruleT's hypothesis "Tan's condition" does not mention the exemption | 1 (incomplete) | Add one sentence to prop:ruleT (or rem:tan): "the condition at a prime q of n may be dropped when q is self-conjugate modulo the relevant part of m (complex conjugation fixes every prime above q); Lean `KroneckerExempt.not_hasSDS_sc_exempt`, 4 of the Z87 cases", credit Miller 2025 Thm 7 for difference sets (R86). Move the Lean name in App. A from thm:exempt to prop:ruleT. ~15 min. |
| C87 | Partial multipliers on G | verified | thm:partial (H = G form) | 5 | N49189, N49203, N49237 (v = 419, ~6 GB each) open: kernel only (in E list). |
| C88 | Signed Arasu–Ma | verified | thm:signedam, rem:arasuma | 5 + 2 | Non-cyclic rows N25493, N25503, N54221 (open) need S1 on ℤ[ζ_p][H]: theory lead, cat 2. |
| C90 | Order-8 join on Z2³; Z4 × Z2 join | verified | prop:join8 | 5 + 2 | Klein3Rows Parts 12–14 (11 open cases: N37218, N37219, N58697, N69551, N69552, N69576, N69577, N69686, N69687, N69736, N69737) built as files, need ~16 GB free: the single largest "build only" block. Python-only kills N54296, N61078, N2231, N23549, N23579, N52940, N52942 (open; label E). Cat 2: a split per bucket (as done for Z4Z2JoinSplit) would bring 11+ cases into the census; ~1 day + kernel. |
| C91 | Rule Q, signed, relaxed, Q2 | verified | prop:ruleq | 5 | 39 sign rows with DPs over 50M bits: kernel only. The many Lean variants (RuleQSign, Relax, Ram, Q2, bitset) are covered by "refined by exact coset counts and a dynamic programme". OK. |
| C92 | RM: divisibility at a ramified prime + complement exhaust | verified | thm:ramified, rem:ramified | 5 | N53236, N51446 (open), ~22–180 h: kernel only. |

Present and complete (cat 5): C75, C77, C80, C81, C82, C84, C85, C89 (8).
Long-list rows of C81 (N12471 …), C82 (N35426), C84 (N2890, N2891, N63575; N10462 needs an all-directions form — theory, cat 2) are kernel-only or in the E list.

## Batch 6: C93–C112

| ID | Content | Records status | In P2 | Cat | Recommended action |
|---|---|---|---|---|---|
| C93 | SC2: one active slice per direction at n = 4^e; slice profiles + Lagrangian bound | verified (Z73) | rem:sc2 "proved on paper" (App. B) + count | 3 | Inconsistency: rem:sc2 is printed as "proved on paper", but the Lean has `TwoPowerRing.two_pow_dvd_of_negacyclic` (2^e divides every channel coordinate) and `TwoPowerSlices.one_active` (exactly one coordinate is ±2^e), used by `false_of_sc2`. Check whether these two together are the remark (they look like it); if so, turn rem:sc2 into a Proposition with these Lean names and drop it from list L. ~30 min. |
| C94 | Descent D (McFarland's descent) | verified | Result thm:descent, rem:descent | 5 | — |
| C95 | W2Q: Wilbrink on any odd quotient | verified, no open row | sentence after thm:wilbrink ("excluded no case still open") | 5 | Consistent (C95.md: sample of 20 settled rows, no open row). |
| C99 | Odd-fibre split on Z2 × V | verified | prop:oddfibre | 5 + 2 | Lead: N9540 (198,148,48), N9542 (198,150,50) on Z3 × Z66 still **open**; "needs evenness mod 33"; understanding.md: their halved case is the twin-prime-power (99,49,24) set, so the nonexistence attempt became a construction attempt (state.md search list P9: "T with TT* = 25 inside the 50 zeros", days, never run). Absent from P2. Cat 2 (days of search; +2 cases either way). P2 (§8 doubling, or §9.4 open cases): one sentence, it is the one place where doubling (thm:doubling part 3) reduces an open case to a concrete search for a weighing element of weight 25 on the zeros of a known set. |
| C100 | Spike rule | verified | prop:spike; §11 problem 2 (Lander) | 5 + 2 | N57444 needs K1–K3; N57445 reduces to the open N12481; N13516 T search infeasible. K3's corollary (no difference set of order 4^e on Z2 × A × B under K3's hypotheses) touches LMS 2009/2010 open case (state.md "For the user", R94, R107, R114): deliberately outside the SDS baseline; §11 problem 2 now states the Lander link. Cat 4 for K3 itself (decided out; candidate topic own/lander-lms-2009). |
| C103 | Contraction then lift (I16) | verified (Z33, 9 rows) | only tab:reach row "Contraction, then a lift" and a tab:tests line | 1 (incomplete) | App. C (step C10, planned): a paragraph stating the two phases (cover list of coset sums; coset-by-coset lift with the autocorrelation bound and the lex-least affine image), Lean `not_hasSDS_of_lift`, `liftRow_of_slices`, R32, 9 cases (all with v ≤ 36). ~30 min. |
| C104 | Forced zeros (counting form) | verified | prop:forced | 5 | Records stale: C104.md "Rows … untracked, not yet in the root" — root import done (425657c9). Fix the claim file (cat 3, records only). |
| C105 | Forced zeros with minus points | _claims.md "proved (in the root since 425657c9)" | prop:forced | 5 / 3 | Records: in the root, `--wfail`, axioms standard (A2) ⇒ by CLAUDE.md rules this is **verified**; C105.md still says "not yet in the root". Update C105.md and _claims.md status to verified. |
| C106 | Split search at an involution (q = 2), Z140 | as C105 | prop:splitsearch (moved-to-appB) | 3 | Same records fix (→ verified). Credit open since R96 (frame "Open credit points": "C106: credit still open"); prop:splitsearch prints a credit sentence anyway. Decide: a short refuter credit check (Opus medium, 30–60 min) or print "we found no source" only after it. |
| C107 | One-zero rule | as C105 | Result res:onezero (§9.3, corrections) | 5 / 3 | Same records fix (→ verified). P2 consistent (corrections 3 cases). |
| C108 | Hall's First/Second MT, multiplier conjecture fail | verified (R109) | ex:fmt, ex:smt, ex:multconj, tab:nonmult | 5 / 3 | frame §6 note: "the Johnsen counts and tab:nonmult print only once C7 wires the existence generator; refresh data/existence for Z110" — check the build prints the numbers (not guards). C108.md body still says "Not reviewed yet … to be confirmed by the refuter" before the R109 line: stale wording in the claim file. |
| C109 | Johnsen fails; signed Johnsen condition m ∣ gcd(v, s) | verified | ex:johnsen, prop:johnsensigned | 5 | Consistent (now a Proposition with Lean). |
| C110 | (9,8,−1): single-subgroup Ma fails; Ma–Schmidt form holds | Lean in root; _claims "proved (review pending)" but R110 SURVIVES | ex:ma-noncyclic, rem:ma-noncyclic, fig:ma-noncyclic | 3 | Records: status should be verified (Lean in root 17f2b965, R110 SURVIVES); fix C110.md/_claims.md. Paper: §2.4's last sentence still says the Ma–Schmidt form is "a direct computation, proved on paper" while rem:ma-noncyclic cites `Tests.MaNonCyclic.sds981_eq_subgroup_sum` (frame §6 note): fix §2.4 (1 line). |
| C111 | Local vs global: pairs of quotients don't kill; all lines do | proved (computation); R110 SURVIVES | rem:localglobal (§9.4) | 5 + 2 | Present with labels. Records: status line stale ("review pending" vs R110). Lead: the 7 Z_p² rows killed by line tomography in exploration only (N3042, N3066, N6692, N35618, N35688, N35716, N35800, p = 11, 13, 19; all **open**): C40/C41 in Lean exist; what is missing is listing the line vectors (lattices for p ≥ 11, no multiplier). Cat 2, ~1–2 days, +7 cases, and it would upgrade rem:localglobal's "no proof" clause. |
| C112 | No SDS with n = 196 on Z7 × Z49 | proved on paper (R116) | rem:c7c49 (§9.4), §11 problem 6 | 2 (decided: Lean later) | Present as decided (frame "After the overnight session": Lean later, 3–6 days; 7 cases). No action before the user schedules it. |

Present and complete (cat 5): C96, C97, C98, C101, C102 (5).

## Batch 7: ideas I1–I25

Records note (cat 3, hygiene): all 25 ideas are `alive`; none is marked `solved` or `dead`, although I3, I4, I5, I11–I16,
I18, I22–I25 have all their claims verified and their rows settled. Not a paper issue; worth a pass on ideas/ so that
"alive" means "has an unfinished lead".

| ID | Content | Records status | In P2 | Cat | Recommended action |
|---|---|---|---|---|---|
| I2 | Sign vectors on GF(q) constant on the 8 cyclotomic classes and {0} (E6, q ≤ 10⁵) | alive; O12 (N35840) only, other hits sporadic | N35840 counted among the sets (Z7); the method is not named in §8 (it is not "orbit set" in the narrow sense); ex:n49 mentions order-8 classes | 1 (minor) | One clause in §8.6 or tab:methods: "unions of cyclotomic classes of order 8 in GF(q), every choice for q ≤ 10⁵: one new case (361,316,141) in Z19², sporadic hits otherwise (E6)". 10 min. |
| I7 / C11 | PDS with λ′ − μ = 2: 49 open parameter sets reachable if a PDS exists (R9/lemma_targets.out) | alive; targets never worked | absent | 2 | Literature lookup (known PDS families in those groups), then searches over rational classes; hours to days. In P2 at most a sentence (see C11). |
| I8 | NL family | alive; superseded by Polhill 2009 | rem:nl | 5 | The m = 8 norm-class kill test (negative) is moot now. |
| I9 | Symmetry (multiplier / field multiplication) searches for sets | alive; 851 non-cyclic instances 100 ≤ v ≤ 199 cut at 10⁶ nodes | §9.4 search labels (N) | 5 | Covered collectively by tab:searches. |
| I10 | Schmidt's field-descent bound | alive; C27, C32, C35 done | thm:fbound, thm:unram | 5 | Negative side results in I10 (a search over the descended vector on C_F kills none of the 60 smallest uncovered rows; Σ_S Y² ≤ min(…) and C25's larger group add nothing to C27): optional clause after thm:unram, cat 1 minor. |
| I16 | Contraction then lift for v < 50 | done (C103, Z33) | tab:reach row only | 1 | See C103 (App. C paragraph). Class C rows N280, N282 (v = 45), trivial multiplier group: N280 is now §9.4's worked case. |
| I19 | Cyclotomic and Singer constructions; "the ten open twins of X1's sets" | alive | §8 (tab:credits), §11 problem 1, rem:c7c49 | 1 (minor) | The ten twins (F18): N14598–N14600, N14602 → Z110 (ex:twins); N14830, N14831, N14833 → §11 problem 1; N31881, N31995 (343,199,3), (343,247,51) on Z7 × Z49 are twins of our Z7³ sets O65, O66 and are exactly two of rem:c7c49's seven cases. P2 never says that rem:c7c49 answers the twin question for v = 343 (negatively). Add one clause to rem:c7c49 or to problem 1 ("for (343,199,3) and (343,247,51) the twins on Z7 × Z49 do not exist, by Remark rem:c7c49"); N14829 was not open. 10 min. |
| I20 | Ma's lemma at equality, c ≥ 2 (163 rows): Z a halved coset vector | alive; c = 1 done (C26) | partly via prop:divided, thm:defect | 2 | "c ≥ 2 … open" in the records; most of these rows have since been settled by C34/C36/C39/C46/C63. Recount how many of the 163 are still open (minutes, script) before mentioning; probably no paper text. |
| I21 | Doubling | alive; 8 sets | thm:doubling + tab:credits | 1 (negative results missing) + 2 | P2's §8.3 reports only successes. Records have reach and failures worth one paragraph: 37 open rows on Z2 × K whose halved case has a known set; doubling found T for 8; fails on all 648 halved (27,14,5) sets for N464 (now ex:n464); N963 (72,60,24) fails on the complements of 9 halved sets; N16017, N16018, N16152 (n/4 = 25 on K of order 125) need a structured T; N9540, N9542 reduce to T with TT* = 25 inside the zeros of the twin-prime-power (99,49,24) set; N9799, N9829 need a (100,45,20) set in Z4 × Z5², not found by annealing; Singer (85,64,48) has no T in its zeros (N6829, now settled by C46). All seven named rows except N6829 are still **open**. Action: a short "What doubling does not reach" paragraph with the computed labels; cat 2 for the searches (days each; N9540/N9542 and the 125-order rows are the natural targets). ~30 min text. |
| I22 | Ma at its edge and extensions | alive; C33–C39 done | prop:maedge, prop:divided | 1 (minor) + 2 | Not built: the iterated edge p^{min(b, J−1)} ∣ λ (155 vs 151 rows, +4) — check whether the 4 are still open (minutes); Turyn's residue class inside the plain contraction search kills one open row, N45445 (403,328,4), still **open** (cat 2, small: a filtered `noVector` exists from C38). Negative: integer counts on the plain contraction (C7 + residue class) kill 0 of 3,428 open rows, "only the divided vectors gain from counting" (understanding.md): one clause in prop:divided's paragraph (cat 1 minor). |
| I23 | Line tomography | alive; C40–C45 done | §7 | 2 + 1 (minor) | Exploration kills all 52 open Z_p² rows; still **open** in the table (no Lean list): N3042, N3066, N6692, N6718, N35618, N35688, N35716, N35724, N35796, N35800 (10 cases; p = 11, 13, 19; lattices or {0,±1} reasoning for N3066, N35724, N35796). Cat 2, the cleanest bulk gain from existing Lean (C40/C41 + certified lists), ~2 days. Negative results for §7 (one clause each): Z_{p^a} × Z_p level by level kills 0 of 609; mod-p² pruning through sub-quotient vectors gives nothing; p = 3, 5 quotients alone too weak. |
| I24 | Coset-type counts and Ma tower | alive; C46, C63 done | thm:defect, C63 sentence | 2 | See C63 (N341 etc.). |
| I25 | Mod-q split on quotients | alive; C55 done | prop:modqsplit | 2 | See C55 (13 + 7 ready rows). |

Present and complete (cat 5): I1, I3, I4, I5, I6, I11, I12, I13, I14, I15, I17, I18 (12).

Note: I8, I9, I10 are also present and complete (cat 5), so ideas: cat 5 = 15, cat 1 = 4 (I2, I16, I19, I21), cat 2 = 6
(I7, I20, I22, I23, I24, I25).

## Batch 8: experiments, Solutions, objects, state.md, understanding.md, README, journal, corrections, frame

### Experiments E1–E21

| ID | Content | Status | In P2 | Cat | Recommended action |
|---|---|---|---|---|---|
| E6 | All 3⁹ − 1 sign choices on the octic classes of GF(q), q ≡ 1 (8), q ≤ 10⁵ | done | only the outcome (N35840 in the set count); method unnamed | 1 | Besides O12, E6 found SDS **beyond the table**: (601,225,9), (1289,484,20), (4201,2625,65), (87641,32865,1369), and Lehmer's (26041,3256,407) with its complement; none are objects or in Lean. Either one sentence in §8.6 (labelled computed, after a credit check: cyclotomic, possibly known) or leave out explicitly. 20 min + optional credit check. |
| E20 | Cross-tables, Python scan | recorded, R112 | §9.5, tab:crosstables | 3 | t3 (Gordon 2021's six open (v,k,3) DS: 0 hits) and the DDG remark (no abelian Cayley DDG (32,15,6,7,4,8) or (32,17,8,9,4,8) whose class subgroup contains a split involution) are not in P2: a negative result and a side result about another object. The Gordon 2021 fetch was outside the download approval (open-items §3, [user]): decide before citing. |
| E21 | Independent Rust re-check | recorded | §9.5 ("second program") | 3 | E21 itself has no Review; P2 calls the both-program hits computational proofs. A short refuter pass on xcheck_tables.rs, or a sentence that the second program is unreviewed: decide. |

Present and complete (cat 5): E1, E4, E5, E7 (its rows were settled later), E10, E11 (6).

### Solutions Z1–Z110

All 110 are counted in P2 (tab:reach rows, the sieve, §8's tables, thm:cw195 for Z100, ex:twins for Z110). Issues are
where the printed statement does not cover the cases counted under it, the same items as the claims: Z33 (C103: no
statement), Z38 (C7's integer form), Z44 (its 67 C42 cases), Z45 (its 2 C45 cases), Z64 (C63's row cites
prop:divided), Z76 (C52: no statement), Z87 (its C86 exempt cases): cat 1, 7 items. Records inconsistency (cat 3, still
open in state.md "Solutions gap"): the ledger says Z47 = 66 rows and Z39 = 23, instances.csv tags 61 and 22 (e.g. the
H2 row N17823 sits under Z46). P2 uses the Lean row-module counts (\lrows), so the paper is not affected; reconcile
solutions.md before release. Cat 5: 101.

### Objects (objects/_objects.md, 528 entries)

- Cat 3 (records): O13, O34–O37, O39 still show "— (pending)" in the Lean column although their rows are settled with
  Lean (Z12, Z20, Z21). Refresh the index.
- Cat 1 (minor, infinite family): R14 F3 places O35 (127,109,90) and O36 (217,193,168) in the parameter series
  (3t²+3t+1, 3t²+1, 3t(t−1)), with members at t = 2, 4, 5, 6, 8, 10, 12 (N29863, N62263: ours too, Gordon first) and
  none at t = 3, 7, 9, 11. tab:credits now attributes O35/O36 to Gordon's Singer projection (q = 3t + 1 = 19, 25),
  which explains the series: a member whenever q = 3t + 1 is a prime power. P2 does not state the series. One sentence
  in §8.6 makes the infinite family visible and credits it (members met independently by our orbit search; t = 3, 7, 11
  excluded by He–Wu Thm 3.2, t = 9 by E10's orbit exhaustion: check that this one is Lean-settled). 15 min.

### state.md

| Item | Records | P2 | Cat | Action |
|---|---|---|---|---|
| "Needs the user": CW(195,100) "user is checking literature" | stale | thm:cw195 (Z100 approved) | 3 | Remove the stale entry. |
| "Needs the user": proposed Solutions (2026-11-10/11), R75/R76 undecided rows, P2's R38 credit wording, "Decisions pending (1)–(5)" | resolved since (Z35–Z110; 235 rows approved 11-24; rdscomb wording now in §8; decisions of 11-26) | — | 3 | Clean up "Needs the user" so the open list is real (records only). |
| Gordon's stored sets: 148 of 279 fail; N7891 has no valid witness | open | absent (decided) | 4 | Keep out until Gordon answers (plan.md B [3]). |
| Gordon communication: corrections P5 and OneZero not sent; his forthcoming paper's reference; co-authorship (decision 45) | open | §9.3 cites gordon-26 provisionally | 3 | User. |
| K3 corollary vs Lander (R94); Lander rounds (R107, R114) | stopped | §11 problem 2 | 4 | Decided: separate candidate topic. |
| Refuters' notes in the main folder's `scratch/parallel/round2/state.md` (H88's hand proof for 12 S1 rows, H91's extended Mann test at w = 2, H92's stronger lift test k ≤ Σ cap(Ỹ)) | never followed up | absent | 2 | Outside this check's read scope (main folder); look at them later. |
| Johnson's 232 sets to certify in Lean (decision D3) | not done: \johnsonCertified = 0 | the flow uses \ifJohnsonCertified | 2 | Planned overnight job; it changes the flow (open 3,330 → about 3,098) and needs a new baseline tag. |
| 4ndrxxs' Lean proofs (Lean v4.36) for 21 open rows | user decides | §11 problem 5 | 3 | Lean bump or own re-proof: user. |
| Klein3Rows 12–14 (11 cases), QuotSplitRows.Part30 (7), N16721, N41357 (rule T script only) | open | inside \openLeanOutside = 52 | 2 | See C90, C55. |
| 1,290 untracked Lean files (git status: CosetRowsI25, CycRows, ChannelJoinRows parts …) | [user]: clean up or not | §10 says everything is at the tag | 3 | Decide before the archive; files that settle open cases are part of \openLeanOutside. |
| A10b (Lean-side check that case statements match database keys) | [work], not done | method.tex: "independent reviews compared case by case" | 2 | About ½ day; strengthens §10's trust paragraph. |
| D2 fresh axiom check at the final tag | planned | §10 | 2 | Planned. |
| C112, Johnson's Theorem A in Lean (R120), the NL family in Lean | "later" | remarks | 2 | Decided later; no action now. |
| DS(4606,1536,512) search and the twins' MILP | cited in P2 as computed | §9.5, §11 problem 1 | 3 | Not recorded as Experiments (frame §9 pre-refuter notes). Record them (E22, E23): P2 uses them as evidence. About 1 h. |

### understanding.md, README.md, journal.md

- understanding.md (cat 3): stale. "Open 2026-11-19: 5,566 rows"; the no-loss Ma count "70 exists rows" vs P2's
  \noLossExists = 441 (different scope, same claim); nothing on the slice lemma, the multiplier failures, the transfer
  theorem, C112 or the census flow. The rewrite (H176) never happened. Rewrite before the refuter pass (about 1 h).
- understanding.md leads (cat 2): "nonnegativity arguments on the 258 open rows with one minus sign" (D14x, untested);
  "a signed Ma–Schmidt Lemma 3.2 with I20's two-valued cosets on 1,336 open rows at C21 margin (½, 1]" (= §11
  problem 3, present).
- understanding.md findings for §10 (cat 1, at step C9): "generators are untrusted: halfrows.py once cited an orbit proof
  by its leaf count; Lean rejected it, and the halved rows were the ones with a set (N9540, N9542)" is exactly frame §10's
  "what the check caught"; "coding the kernel search over ℕ instead of ℤ makes it several times faster" belongs there too.
- README.md (cat 3): "16,101 open entries settled … 91%", "Solutions (Z1–Z33)": stale against P2's 19,086 and Z1–Z110.
  Refresh from numbers.py before P2 is shared (visitors read it first).
- journal.md (cat 3): last entry 2026-11-25; the approvals Z51–Z110, C104–C112, the baselines p2-baseline-2/-3 and the
  overnight results of 2026-11-29/30 are not logged.

### corrections.md

All 17 open-direction corrections and the reverse correction N63320 are in tab:corrections and §9.3 (cat 5). The
"Sent" column: the P5 and OneZero rows are not sent (user, cat 3).

### P2-internal items found while reading (cat 1 / 3)

- rem:fold (§2) says "This is not in Lean", but `HasDS.hasSDS_fold` exists (Fold.lean, 66ea309e) and §9.5 cites it.
  Make rem:fold a Lean-backed statement (frame, "After the overnight session"). 10 min. Cat 1.
- §2.4, last paragraph: the (9,8,−1) Ma–Schmidt form is "a direct computation, proved on paper", while
  rem:ma-noncyclic cites its Lean name. One line. Cat 1.
- rem:sc2 "proved on paper" vs `TwoPowerSlices.one_active` and `TwoPowerRing.two_pow_dvd_of_negacyclic` (C93). Cat 3.
- frame.md's "Open credit points" are partly stale: R117 (2026-11-30) read Hagita–Schmidt 2001 and Polhill 2009 (it
  cites Polhill p. 276). Strike them if R117 settles thm:transfer (b) and (c)(i). The FLSS theorem number and C106's
  credit remain. Cat 3.
- C23's credit (C23.md names Leung–Schmidt Result 2.5, which thm:kronecker cites for another result): still open in
  frame §4. Cat 3.
- ex:complement leads with (9,8,1); frame decision 41 says lead with (54,52,16). Cat 3 (already on frame's list).
- Introduction (step C11 not done): still the old organization paragraph ("Section 2 … collects the known results", old
  section order), no list of the new results and of the failures (frame §1 items 4–5); the abstract has neither the
  failures nor the transfer theorem. Cat 2 (planned).
- §10 (step C9 not done): method.tex lacks the size of the check (A10a: 2,934 files, ≥ 80.5 h of kernel time, median
  certificate 81 B, longest 2.8 h), the worked certificate (N290, scratch/p2-work/a10a/certificate.tex) and "what the
  check caught". Cat 2 (planned).
- App. C (step C10 not done): only tab:tests; no paragraphs for exhaustion, contraction-then-lift (C103), Baumert's
  spectral decision (C52), the orbit searches. Cat 2 (planned); see C52, C103.

Correction to batch 1, C12: R117 (2026-11-30) did read Polhill, JCD 17 (2009) (credits Thm 5.2 with Cor 6.1 and p. 276);
frame.md's "still unread" is stale. C12 is cat 5.

## Summary

### Counts per category (each item once, by its most actionable category)

| Records | 1 missing/incomplete | 2 unfinished lead | 3 undecided/inconsistent | 4 deliberately out | 5 present and complete | Total |
|---|---|---|---|---|---|---|
| Claims C1–C112 | 8 | 34 | 9 | 2 | 59 | 112 |
| Ideas I1–I25 | 4 | 6 | 0 | 0 | 15 | 25 |
| Experiments (8 files) | 1 | 0 | 2 | 0 | 5 | 8 |
| Solutions Z1–Z110 | 7 | 0 | 2 | 0 | 101 | 110 |
| state / understanding / README / journal / objects / corrections / frame items | 6 | 9 | 18 | 2 | — | 35 |

Cat 2 for a claim mostly means: the claim is in P2, but its records name open cases that a new statement, a cheaper
certificate or more kernel time would settle; P2 reports most of those collectively (§9.4 E/N labels and kernel
estimates, \openLeanOutside = 52, §11 problems 6, 9, 10). No claim, idea, experiment or Solution is absent from P2: every
claim has a `% C<n>` placement or a reach-table row. The gaps are statements that do not cover the cases counted under
them (C42, C45, C86, C7's integer form, C63's row), search methods with no printed description (C52, C103), and side and
negative results that never reached the text.

### Category 1, ranked by value to the paper (effort)

1. C42, tomography mod 4 on Z2² × K: 67 cases counted in Z44 under Result thm:ils, whose statement does not contain the
   mod-4 twist argument. Proposition in App. B.5 (or after eq:join) with Lean names and own count. 1 h.
2. C52, Baumert's spectral decision on cyclic groups (11 cases; §11 problem 9 builds on it): statement/paragraph in
   App. C, Lean names in App. A. 45 min (step C10).
3. C103, contraction then lift (9 cases, v ≤ 36): paragraph in App. C with Lean names and R32. 30 min.
4. C45, Z2-twist of a self-conjugate quotient (N1575, N1593): print the argument (Example after thm:turyn or App. B next
   to C42); decide its family (Turyn row vs §7). 30 min.
5. Lean-backed statements still printed as "not in Lean"/"proved on paper": rem:fold (HasDS.hasSDS_fold exists); §2.4's
   last sentence on the (9,8,−1) Ma–Schmidt form; rem:sc2 if one_active + two_pow_dvd_of_negacyclic are the remark. 30 min.
6. C86, the self-conjugate exemption in Tan's channel step: one sentence in prop:ruleT; move not_hasSDS_sc_exempt in
   App. A from thm:exempt to prop:ruleT. 15 min.
7. I21, what doubling does not reach (negative results and open targets N963, N9540/N9542, N9799/N9829, N16017, N16018,
   N16152): short paragraph in §8.3 with computed labels. 30 min.
8. The Singer-projection series behind O35/O36, (3t²+3t+1, 3t²+1, 3t(t−1)), a member whenever q = 3t+1 is a prime power:
   one sentence in §8.6 makes an infinite family visible, credited to Gordon's update. 15 min.
9. C7's integer count test for N27692 (Z38 counted under prop:marked, which prints only the LP form): one sentence. 15 min.
10. C63's reach-table row cites prop:divided: point it to the tower sentence, Lean MaTowerCert.not_hasSDS. 5 min.
11. Negative-results bundle (one clause each): plain-contraction counting adds nothing (I22: 0 of 3,428); Z_{p^a} × Z_p
    tomography 0 of 609 and mod-p² pruning nothing (I23); 8 | d needed at p = 2 in field descent (C35); reach of the mod-q
    split (q outside the multiplier group; q = 5, 7, 11 without exact relations; C47); descended-vector search (I10);
    sharpness p^j = 2c by the (v, v, v−4) sets (C5, C21). 45 min.
12. I19: the v = 343 twins N31881, N31995 (twins of our Z7³ sets O65, O66) are two of rem:c7c49's seven cases; say so in
    rem:c7c49 or §11 problem 1. 10 min.
13. E6's sets beyond the table ((601,225,9), (1289,484,20), (4201,2625,65), (87641,32865,1369), Lehmer's (26041,3256,407))
    and the octic-class method behind N35840: one labelled sentence in §8.6 or an explicit decision to leave out.
    20 min (+ optional credit check).
14. C11/I7: 49 open parameter sets reachable from a PDS with λ − μ = 2: one sentence after ex:pds or a §11 item. 10 min.
15. §10 "what the check caught" (halfrows.py's leaf-count citation rejected by Lean; the halved rows were the ones with a
    set) and A10a's size statistics: at step C9. 30 min.

### Category 2, ranked by value (cases gained / effort)

1. Klein3Rows Parts 12–14 (C90): 11 open cases, files built, need ~16 GB free; split per bucket as Z4Z2JoinSplit did.
   ~1 day + kernel.
2. C55 long list: 13 open cases with ready certificates (29–352 min kernel each) + QuotSplitRows.Part30 (7 cases, ~10 GB).
   ~1–2 days of kernel, no new theory.
3. Line tomography on the remaining Z_p² cases (I23, C111): 10 open cases killed in exploration (N3042, N3066, N6692,
   N6718, N35618, N35688, N35716, N35724, N35796, N35800). Lean theorems exist; certified line lists (lattices) missing.
   ~2 days; would also remove rem:localglobal's "no proof" clause.
4. Johnson's 232 sets in Lean (decision D3, \johnsonCertified = 0): planned overnight; changes the flow and needs a new
   baseline tag.
5. C112 in Lean (7 cases on Z7 × Z49): 3–6 days, decided "later".
6. C63's E-pattern theorem for N341 (48,42,6), N1824, N6058, N6059, N16721, N20958 (all open; N341 among the smallest open
   cases): new theorem + refuter + 10⁵–10⁷ kernel nodes, 1–2 days.
7. C34's parked N8416, N8422 (open): cheaper leaf check, 1–2 days.
8. C57's N38249 (375,26,1): rule B on PG(2,5)'s lines, ~250 Lean lines, ~1 day.
9. C58's 12 image-search rows: leaner kernel layout, ~1 day + kernel.
10. C50's N3079 (121,81,12): MF's norm test in Lean, ~1 day. C54's N10825: RL2 in Lean, ~1 day. C78's rule G2 (≤ 6 rows,
    reviewed R81): ½–1 day.
11. C41 with the enlarged multiplier group U0 (self-conjugate primes exempt, as C25): up to 34 exploration kills; ~1 day
    (check how many are still open first).
12. Constructive searches: doubling targets (N9540/N9542: T with TT* = 25 inside the (99,49,24) set's zeros; N16017,
    N16018, N16152; N9799/N9829; N963), C18's N24175 (300,55,6) in Z5 × Z60, I7's 49 PDS targets. Days each.
13. Theory leads with small counts: C68 rule U (F₂-rank), C71 B rows, C72/C76/C88 non-cyclic V, C84 all-directions form,
    C79 composite w, C74 centred Klein level / Z4 test, D14x one-minus-sign rows. Days each.
14. C62's 249 open long-list rows (prime powers, several primes, non-cyclic): needs extensions first; weeks.
15. Planned paper steps: C9 (§10), C10 (App. A/B/C), C11 (intro, abstract), AI statement, date; A10b; D2.

### Undecided list (category 3)

- Records stale: C105, C106, C107, C110 status → verified (in the root, axioms standard, reviewed); C104–C107 claim files
  "not yet in the root"; C108/C111 stale "review pending" lines; objects index "pending" for O13, O34–O37, O39; all 25
  ideas "alive"; journal stops 2026-11-25; README (16,101; Z1–Z33); understanding (5,566 open; 70 vs 441); state.md
  "Needs the user" holds resolved items; solutions.md Z47 66 vs 61 tagged, Z39 23 vs 22.
- Credit points: FLSS theorem number (prop:maedge); C106 (R96); prop:exp27 vs AJMP 1994 (unread); C23 vs Leung–Schmidt
  Result 2.5; confirm R117 settles thm:transfer (b), (c)(i) (then strike frame's Hagita–Schmidt and Polhill points);
  unverified bib entries (mcfarland-ma90, arasu-ma-jspi01, ebert85, polhill08, jedwab-li, lms10, gordon-ds-db,
  gordon-cw-db).
- Paper decisions: C45's family; rem:sc2 as a Lean statement; E6's beyond-table sets in or out; E20's t3/DDG side results
  (and the Gordon 2021 download outside approval); whether E21 needs its own Review; ex:complement's lead example;
  cor:mod8's closer in App. A.
- Records P2 relies on that are not Experiments: the DS(4606,1536,512) search and the twins' MILP.
- User: Gordon communication (stored sets, unsent corrections, co-authorship); 4ndrxxs Lean (bump vs re-proof); the 1,290
  untracked Lean files (before the archive); Johnson's 232 sets (scheduling, new baseline tag); C112 / Johnson Theorem A /
  NL family in Lean ("later").

## Corrections (2026-12-01, from `lean-outside-inventory.md` §6)

- N16721 and N41357 are not among the 52 open cases with a Lean file outside the root (\openLeanOutside): they are at the
  rule stage and have no Lean file (state.md table row "Klein3Rows 12–14 …" and its echoes in Category 2).
- Untracked Lean files: 1,599, not 1,290 (state.md table, Undecided list).
- C52: the unbuilt CycRows parts do not belong to the \openLeanOutside count; all 35 CycRows files serve settled cases.

# Credit check of everything "ours": summary (2026-11-25)

20 batches (`batches.tsv`), general-purpose agents (Opus high for n01–n10, Sonnet high for s1–s7, Sonnet medium for z1–z3); per-batch
reports in `<batch>/report.md`, progress in `state.md`. 14 agents could not write their report (the harness refused subagent report
files); the orchestrator saved their final messages verbatim in substance, marked at the top of each file. Not covered here (done in
R95): C25, C48, C50, C57, C68, C69, C73, C86, C92, C97, K3.

Verdicts: K = KNOWN, S = SDS FORM OF KNOWN, P = PARTLY KNOWN, N = NOT FOUND, W = recorded credit wrong or imprecise (alongside the main
verdict). "Opened" sources are listed in the batch reports; a NOT FOUND holds only for the sources and queries listed there.

**Tally (83 claims and rules):** K 2, S 34, P 36, N 11; W on 23. Solutions (Z20, Z21, Z23, Z34, Z49, Z50+B40): see the table and
section 4; W on Z34.

## 1. Item → verdict → suggested credit line

| Item | Verdict | Suggested credit line (condensed; full lines in the batch reports) | Batch |
| ---- | ------- | ------------------------------------------------------------------ | ----- |
| C5 | K, W | Lander 1983 Thm 4.17, 4.33 (integral group matrices, so the SDS contraction is an instance); λ = 0: Arasu–Seberry 1998 Thm 3, Arasu–Hollon 2013 Thm 4.2; He–Wu Thm 3.2 is the character form. Ours: the row rule, Lean. "AGZ Thm 2.1" is Thm 2.2. | s1 |
| C6 | S | Mann-test intersection numbers (Turyn 1965; BJL §VI.6), for CW with AGZ's sum/square-sum equations; the SDS form (box [−c, c], second moment n + λc, Gordon Lemma 5.2) and the sieve: ours. | n01 |
| C7 | P, W | The count facts \|A_x\| ≤ K_x ≤ h, K_x ≡ A_x, Σ K_x = k are He–Wu Lemma 4.1 (recorded "ours" is wrong for them); the combination with C6, the LP certificates, N27692's integer test: ours. | n01 |
| C8 | P, W | λ = 0: Geramita–Geramita–Wallis; Wallis–Whiteman 1975 §2; Arasu–Seberry 1998 Thm 1; Eades's proof (Seberry 2017 Prop 2.3) carries to λ even. d = 1 overlaps He–Wu Cor 4.5 (only v = p^m, p ≡ 3 mod 4, m even) and Thm 4.4. | s1 |
| C10 | S | McFarland's multiplier theorem (Tan 2018 Result 3.2; Gordon 2023 Thm 5.1, already for SDS) on the contraction, as AGZ Thm 4.1 for λ = 0; the exhaustion as a certificate: ours. | s1 |
| C11 | K | The computation in the proof of He–Wu Thm 5.3 (compare He–Chen–Ge Lemma 3.1); recorded credit accurate; stating it as a lemma and the further families: ours. | s1 |
| C12 | N (open) | m = 3 hyperoval; m = 4 Calderbank–Kantor; m = 5 Dissett's [154,5] code (Brouwer); m ≥ 7 open; He–Wu 5.3 is Latin-square type, not this. | s1 |
| C13 | P | Mann-test congruence (Turyn; BJL §VI.6) and intersection-number equations (Gordon Lemma 5.2; He–Wu Lemma 4.1); the search-free test and its Lean: ours. | n01 |
| C14 | P | Bhatia–Davis variance bound (2000) applied to the divided coset sums; with C13 it decides C6 without search: ours. | n01 |
| C17 | P | r = 1: Turyn 1965 Thm 2 (DS), He–Wu Thm 4.2 (SDS); 2^r \| s' + mT for r ≥ 2: ours. | s1 |
| C18 | N | New: R − H for an affine RDS is an SDS iff q = (n+1)²; signed twin of R + H (Singer); Bose 1942. | n01 |
| C19 | P | Extends Turyn 1965 Lemma 8 (Gaussian inversion, Menon sets, index 4) to SDS on any exponent-4 quotient; reachability rule: ours. | n02 |
| C20 | P | Divisibility: Turyn 1965 Lemma 3, Lander 1983 Lemmas 4.35–4.36 (Arasu–Hollon Thm 3.12); half-step, trace equation, row rule: ours. | s1 |
| C21 | S | Turyn 1965 Thm 6 + Lemma 5 (signed clause); Ma 1985; Arasu 1998 Thm 4 (CW); λ ≠ 0, c > 1, Lean, rows: ours. Drop "Pott §1.5" unless opened. | s2 |
| C22 | N | New for SDS; proof is Turyn Lemma 3 at the ramified prime with inversion; the DS case already follows from Turyn p. 334. | n02 |
| C23 | P, W | The congruence mod a composite self-conjugate q is Turyn 1965 Lemma 3 and Thm 6 (Leung–Schmidt Result 2.5), not ours; the combination with C14's box: ours. | n02 |
| C26 | P | Parity: Ma at p = 2; c = 1, λ = 0 halving: Arasu 1998 Thm 4(ii) (earlier, more general than Schmidt–Smith Lem 6.2, weight 36 only); λ ≠ 0 and mod-8 for c > 1: ours. | s2 |
| C27 | P | Multiplier with fixed translate (McFarland–Rice; Gordon Thm 5.1); F-bound Tan Results 2.11–2.12, Cor 4.1 (covers SDS); φ(m)n ≤ mFc² and its rows: ours. | s2 |
| C28 | S | Evenness: Ma at p = 2 (Arasu 1998 Thm 4 for c = 1, λ = 0); the divided demand list for general c, λ, Lean, rows: ours. | s2 |
| C29 | S, W | Turyn 1965 Thm 6 + Lemma 5 + Cor 1–3 (DS form Lander 1983); "Arasu–de Launey–Ma" not found: drop or check; SDS statement, Lean, 11 rows: ours. | s2 |
| C30 | P | New as a construction; members known: (125,28,3) He–Wu 5.6; (20,11,2), (78,53,28) Gordon 2023 Table 1; (80,72,36), (200,151,102) Gordon's table; RDSs: Pott 1995, Bose 1942. | n02 |
| C31 | P | Follows from Turyn Thm 6 on Z_65 (or CW(65,25) nonexistence, Arasu 1998 Thm 4(i)); open in AGZ Table 10 and Gordon's cwm.json (2026-11-12); the statement with Lean: ours; method not new. | s2 |
| C33 | S, W | Ma's step (Ma 1985; Turyn Lemma 5) + G/P step (Feng–Leung–Schmidt–Smith 2013 Thm 5.1); p \| λc for SDS: ours; "Pott Thm 4.1.3" unverified. | s2 |
| C34 | S, W | p \| W is Ma's lemma (Tan Result 2.7; Arasu–Hollon 2013 Thm 4.2); contraction equations AGZ Lemma 2.5, Gordon Lemma 5.2, He–Wu Lemma 4.1; the divided vector, search, Lean: ours. AGZ has no division (recorded credit wrong). | s3 |
| C36 | S, W | Layered Ma lemma (Ma–Schmidt 1995 Lemma 2.3, after Arasu–Davis–Jedwab–Ma; Tan Result 2.7); ADJMM "Lemma 3.1" unconfirmed; the two-level divided vector: ours. | s3 |
| C37 | S | (a) Schmidt–Smith 2013 Lemma 6.2 (λ = 0, cyclic 2^a3^b), same proof; λ > 0 on Z₂ × K and the parameters of Z, T: ours. (b) N464: not found, ours. | s3 |
| C38 | P, W | Residue class: Turyn/Lander (AGZ Thm 2.2 and the remark after Lemma 2.5, not "Thm 2.1"); on the Ma-divided vector: ours. | s3 |
| C39 | P, W | Count test: AGZ Lemma 2.5, §3; Gordon Lemma 5.2; He–Wu Lemma 4.1; on the divided vector: ours. Fix AGZ numbering. | s3 |
| C40 | S | Iiams–Liebler–Smith collapse/inversion sieve (ILS 1996 §2; Iiams 1999 §2; Liebler 1993; Osifodunrin 2012 §2); the exhaustive line certificate: ours. s4 opened ILS 1996 and Iiams 1999 in the project library and confirms the attribution. | s3, s4 |
| C41 | S | As C40 on a Z_p² quotient; multiplier step McFarland (Gordon Thm 5.1; Tan Thm 3.4); search, Lean, rows: ours. | s3 |
| C42 | S, W | Iiams 1999 §2, Thm 4.8 (Z₂² collapse); Turyn 1965 Lemma 8, Thm 12; Tan 2026 Lemma 2.5 for the character image; mod-4 form, 67 rows: ours. Drop "Tan channels" (not Tan's term). | s4 |
| C43 | S | ILS 1996 §2; Iiams 1999 §2; the C3³ identity also Graham 2026 eq. (7) (preprint); signed version: ours. | s4 |
| C44 | P, W | Constancy mod p is Turyn 1965 Lemma 3 and its remark (not Lemma 8–9, Thm 10–12); Thm 12 is the line-tomography ancestor; p \| q+1, box, signed, rows: ours. | s4 |
| C45 | S, W | Turyn Lemma 3 on z and its Z₂ twist (Tan 2026 Lemma 2.5; ILS Z₂ collapse); the kills of (90,18,2), (90,72,8): not found, ours. Drop "Tan channel". | s4 |
| C46 | P | Ma (as C21); defect identity He–Wu (4.2)–(4.3), Gordon Lemma 5.2; Arasu–Ma 2001 Thm 3.1 (scope: λ = 0, n = p^(2r), c = 1); c > 1, LP certificates: ours. | s4 |
| C47 | P, W | Vanishing: Turyn 1965 Lemma 3 (exact source), Lander Thm 2.12 is the code form; duadic picture Rushanan 1991; the exact-relation branch search: ours. | s4 |
| C49 | N | New: no (256,246,182) SDS of 2-rank ≥ 4. | n02 |
| C51 | S, W | Arasu–Ma 1998 Lemma 1 (Leung–Schmidt 2005 Result 2.5), Kronecker step Turyn 1965 (4); "field descent" is imprecise; Lean, search, rows: ours. | s5 |
| C52 | S | Baumert 1971; Baumert–Gordon 2004 §3.1 (Rumsey's uses); kernel certificate: ours. | s5 |
| C54 | P, W | λ = 0: AGZ Thm 2.2, Prop 3.2; Tan 2018 Thms 4.6, 4.10; λ > 0 (constant b), lift certificate: ours. "AGZ Thm 2.1" is Thm 2.2 / the remark after Lemma 2.5. | s5 |
| C55 | P | Vanishing classical (no theorem number); contracted demands Baumert; branch tree, verified Fincke–Pohst, rows: ours. | s5 |
| C56 | P, W | Descent: Leung–Schmidt 2005 Thm B (Ma 1996, Arasu–Ma 1998, Jia 2002 for p-power n); D ≥ 0 case is Lander's conjecture at prime order (LMS 2004, 2009); R65's "looks new" is wrong; signed form at n = p: ours. | n03 |
| C58 | S, W | Turyn 1965 + Kronecker; Tan 2018 Thm 4.6/4.10, AGZ Prop 3.2 (λ = 0); the root of unity is Tan Result 2.3, not 2.6; joint image model over non-cyclic Q, search, Lean: ours. | s5 |
| C59 | S, W | Wilbrink 1985 (λ = 1), extended by Arasu 1987 (λ odd); Wilbrink alone is planar; SDS form, Teichmüller proof: ours. | s5 |
| C60 | S | Planar zero set: Wallis–Whiteman, Christian–Shader 2004; nonexistence: Hall 1947 / Lander (multipliers 2, 3), Wilbrink 1985; the SDS transfer: ours ("O2 and ours" overstates). | n03 |
| C61 | P | For DS excluded by Turyn's exponent bound (Lander Thm 4.33); signed congruence mod 2^(a+2) + exact cover: ours. | n03 |
| C62 | P | Tan 2026 Thm 4.2 (λ = 0: mod-prime reduction, Frobenius split, exact enumeration); branch split + lattice enumeration for SDS: ours. | s6 |
| C63 | S | Ma (Tan Result 2.7); Arasu–Ma 2001 Prop 2.3, Thm 3.11 (repeated descent, CW); SDS value-list tower: ours. | s6 |
| C64 | P | Turyn/Ma method as Ma–Schmidt 1995 Thm 3.2; signed classification and k-list: ours. | n03 |
| C65 | S | Second Multiplier Theorem positivity (Hall, Menon, McFarland; LMS Result 1.2) on G − D gives v − 2s + λ < n₁; the Walsh–Parseval squeeze: not found, ours. | s6 |
| C66 | S | Orbit counting on the fixed substructure (cf. Lander 1983; Jennings 2007 Thm 9 for the D\|Fix congruence); Arasu 1989, Gordon 2020 use inequalities; search R2: ours. | n03, n05 |
| C67 | S | AGZ 2021 §2 (Table 1, Thm 2.2); λ > 0 rigid image, rule 2, Lean: ours. | s6 |
| C70 | P | He–Wu Lemma 4.1 (moments, box); Ma on P/L (McFarland 1989, Iiams 1995, Schmidt 2026 Lemma 2.4); coset table on Z₃², count test: ours. | n04 |
| C71 | N | Ours; nearest: Wilbrink, Arasu, Pott GF(p)G identities (p ∤ v); Lander ch. 4, Arasu–Xiang 1995 unread (Lander's book is in `scratch/library/text/books/`). | n04 |
| C72 | S, W | Leung–Schmidt 2005 Thm A (general; Thm B is the odd-p special case); the A3 count (cf. Arasu–Ma 2001 Thm 3.1): ours. | s6 |
| C74 | S | (H) Schmidt–Smith 2013 Lemma 6.2, Tan 2018 Thm 4.22–4.23; (K) channels Tan 2018 Thm 4.10, 4.20; contraction form, join, Lean: ours. | s6 |
| C75 | P | Line congruence (McFarland 1989, Iiams 1995, Schmidt 2026 Lemma 2.4); DS ownership likely Mann–McFarland 1973 / McFarland 1989 (unconfirmed, "cf."); signed shape, pigeonhole, Rule B: ours. | n04 |
| C76 | P | Leung–Schmidt Thm B, Lemma 3.5, Thm 4.2 (weaker n ≤ wp²/(p−1)); inertia form, sign step, n ≤ 4w: ours. | s7 |
| C78 | P | AGZ §2 Alg. 1 (λ = 0), Gordon 2023 §5 (SDS), He–Wu Lemma 4.1; weight row, chain, image enumeration: ours. | s7 |
| C79 | S | Tan 2018 Thm 3.4, Cor 3.5–3.6, Thm 4.10; Tan 2026 Thm 5.2, Lemma 5.3; line-channel SDS form, dead-triple table: ours. | s7 |
| C80 | N | Ours; ingredients C54, Tan 2018, ILS inversion. | n04 |
| C81 | P | λ = 0: Tan 2018 Thm 4.6/4.10, AGZ 2021 §2–4; DS: Jennings 2007 Thm 9, Arasu 1989, Gordon 2020; general X1 and the joint search: ours. | n05 |
| C83 | S | Tan 2018 Thm 3.4 for the multiplier step; box, Ma congruence, weight equation, search on a quotient: ours. | s7 |
| C84 | N | Ours; ingredients Tan Thm 3.4 (Arasu–Ma 2001 Prop 2.1), McFarland. | n05 |
| C85 | N | Ours; ingredients Turyn, Ma's lemma, Ma–Schmidt 1995, ILS line identity. | n05 |
| C87 | S, W | Partial multiplier theorem (McFarland 1970; LMS 2014 Thm 1.4; Gordon–Schmidt 2016 Thm 3.1, Result 2.6); recorded "not found" is wrong; μ in place of λ: as C50. | n05 |
| C88 | S, W | Arasu–Ma 2001 is λ = 0 CW, not "D ≥ 0" (fix C88.md); also Leung–Ma 2014, Leung–Schmidt Thm B; λ ≠ 0 count, twist exclusion, X0 search: ours. | s7 |
| C89 | N | New; method of Ma–Schmidt 1995 (proof of Thm 4.1) and Arasu–Davis–Jedwab–Ma. | n06 |
| C90 | N | New; extends Tan 2026 Thm 4.3 (C4 kernel) to all 8 characters of Z₂³. | n06 |
| C91 | P | Q1: Gordon Lemma 5.2 (8), BJL VI.5.4; orbit-pair count Arasu 1989, Gordon 2020 Thm 3; the refinements: ours. | n06 |
| C93 | P | Step (i) Turyn 1965 Lemma 6, Thm 8; slice profiles and the budget: ours. | n06 |
| C94 | S | McFarland 1990 sub-difference sets (via Miller 2025 §3), Turyn's congruence; signed and integer forms: ours. | n07 |
| C95 | S, W | Wilbrink 1985 / Arasu 1987 (not Wilbrink alone, "D ≥ 0"); quotient, SDS form, ω counts: ours; variations Arasu 1988, Jungnickel 1989, Pott 1990/92 unread. | s7 |
| C96 | N | New; to check first: how Arasu 1986 / Lander's table exclude Z₃⁴ for (81,16,3). | n07 |
| C98 | P | Schmidt–Smith 2013 Lemma 6.2 (cf. Arasu 1998 Thm 4); per-Walsh-component join and certificate: ours. | n07 |
| IndexQ | S | Arasu–Ma 2001 (JSPI 95) Thm 2, via Miller 2025 Thm 1 (DS); signed forced zeros, 2n ≤ 4·#free, refinement, q = 2 split: ours. Confirm Thm 2's hypothesis (abstract only). | n07 |
| OneZero | S | DGS 1971 normal form; Ma 1984 and SRG multiplicities; converse: Hollon–Rangaswamy–Setlur 2019 Thm 4, He–Chen–Ge Lemma 3.1; SDS statement, Lean: ours. | n08 |
| OddFibre | P | He–Wu Lemma 4.1, Thm 4.2; Schmidt–Smith 2013 Lemma 6.2, ALMNR 2006 Type II (λ = 0); Tan 2026 Thm 3.1 (code over F₃); split without self-conjugacy, shared centre, SDS form: ours. | n08 |
| SpikeRule | P | S1: AGZ remark (λ = 0), C54; S2: McFarland / Tan Thm 3.4; S3–S5: ours. | n08 |
| SplitInvolution | P | Ma (Tan Result 2.7), Tan 2018 Thm 3.4, Tan 2026 §5; P2–P4: ours. | n08 |
| DefectBudget | P | Gordon Lemma 5.2 / He–Wu Lemma 4.1 on H and H/P; Arasu–Ma 2001 Thm 3.1; the budget: ours. Keep "coset defect" distinct from He–Wu's "small defect". | n09 |
| Exclusivity | S | Unramified q: Wilbrink 1985, Arasu 1987, Pott 1992, Klemm 1986; the ramified form (C69): not found, ours. | n09 |
| MonomialChannels | P | Tan 2018 Lemma 3.3 (credit correct), Turyn 1965, Leung–Schmidt–Zhang 2023 Cor 2.6, Tan channels; the structure theorem and fibre identity: ours. | n09 |
| Z20 | see §4 | N1164, N3486, N11650, N11991 in Gordon's dataset since 2026-11-12 (after our email of 2026-11-09); N58470: not found, ours. Method: Gordon 2023 §5. | n09 |
| Z21 | N | Bose 1942 (affine RDS), projection standard (Pott 1995); the R − H family and the (300,55,6) set: ours. Add: (20,11,2), (51,19,3), (104,29,4) are Gordon 2023 Table 1 sporadic sets, found by computer without the construction (C18 explains them). | n10 |
| Z23 | P | RDSs: Pott 1995, Bose 1942; single members known as sets: (125,28,3) He–Wu Thm 5.6; (20,11,2), (78,53,28) Gordon 2023 Table 1; (80,72,36), (200,151,102) Gordon's online table (name these, as R38 asked); the four families and all 19 sets: ours. | n10 |
| Z34 | P, W | The transfer to C₇³ is Hagita–Schmidt's folding (DCC 24 (2001), Thm 4.6 with 4.5(c); Hagita 1999), stated for DS, RDS and weighing matrices; O500, O501 meet its subfield condition (field descent F(49,98) = 7 makes it automatic). The two sets are new (from O500, O501). | n10 |
| Z49 | S / N | Recorded credit stands. Cyclotomy sets O61–O67: not found (frameworks Whiteman 1962, Ding–Helleseth 1998, Paley, BvLS). O103: He–Chen–Ge Thm 4.1 transported (transport ours). Doubling sets: ALMNR 2006 Thm 2.3 / Arasu–Kotsireas–Koukouvinos–Seberry 2010 Thm 4 (λ = 0); λ ≠ 0, twisted form, sets: ours. | n10 |
| Z50+B40 | see §4 | Per object; see section 4. | z1–z3 |

## 2. Items whose credit changes

**Recorded source wrong (the source does not say it, or the item is not ours):**
- C7: the count facts are He–Wu Lemma 4.1 (R12 noticed; the line was never updated).
- C23: the composite-modulus congruence is Turyn 1965 (Lemma 3, Thm 6), not ours.
- C34: AGZ has no division by p; credit Ma (Tan Result 2.7, Arasu–Hollon Thm 4.2).
- C44: the constancy is Turyn Lemma 3 and its remark, not Lemma 8–9, Thm 10–12.
- C56: R65's "inertia descent looks new" is wrong: Leung–Schmidt 2005 Thm B.
- C87: recorded "not found in print"; it is the partial multiplier theorem (Gordon–Schmidt 2016 Thm 3.1; LMS 2014; McFarland).
- C88: Arasu–Ma 2001 is λ = 0 CW, not "D ≥ 0".
- Z34: the transfer E4 (m = 7) is Hagita–Schmidt 2001's folding (Thm 4.6), not ours; the sets stay new.

**Numbers or scope imprecise:** C5, C38, C39, C54 ("AGZ Thm 2.1 / Lemma 1" exists in no arXiv version: Thm 2.2, Lemma 2.5 and the
remark after it); C58 (Tan Result 2.3, not 2.6); C8 (He–Wu Cor 4.5 is narrower than "d = 1"); C42, C45 ("Tan channel" is not Tan's
term); C47 (Turyn Lemma 3 is the exact source; Lander 2.12 the code form); C51 (Arasu–Ma Lemma 1, not "field descent"); C59, C95
(Wilbrink is planar; add Arasu 1987); C72 (Leung–Schmidt Thm A, not only Thm B); C46 (state Arasu–Ma Thm 3.1's scope).

**Unverified credits to check or drop:** C21 "Pott 1995 §1.5", C33 "Pott Thm 4.1.3" (book not reached); C29 "Arasu–de Launey–Ma"
(no such paper found); C36 "ADJMM 1996 Lemma 3.1" (chapter not reached; Ma–Schmidt 1995 Lemma 2.3 states it).

**KNOWN, or the SDS form of a known result (cite the original; "ours" shrinks to the SDS form, the Lean and the rows):**
C5, C11 (K); C6, C10, C21, C28, C29, C33, C34, C36, C37(a), C40, C41, C42, C43, C45 (method), C51, C52, C58, C59, C60, C63, C65 (first
half), C66, C67, C72, C74, C79, C83, C87, C88, C94, C95, IndexQ, OneZero, Exclusivity (unramified) (S). The originals are in table 1.

**PARTLY KNOWN (add the named sources; the listed part stays ours):** C7, C8, C13, C14, C17, C19, C20, C23, C26, C27, C30, C31, C38,
C39, C44, C46, C47, C54, C55, C56, C61, C62, C64, C70, C75, C76, C78, C81, C91, C93, C98, OddFibre, SpikeRule, SplitInvolution,
DefectBudget, MonomialChannels.

**New sources the earlier reviews did not have:** Lander 1983 Thm 4.17 (C5); Arasu 1998 Thm 4 (C21, C26, C28, C31); Arasu–Hollon 2013
(C5, C34, C20); Baumert–Gordon 2004 (C52); Leung–Schmidt 2005 Thm A (C72); Tan 2026 (C62, C79, C90, OddFibre); McFarland 1990 (C94);
Arasu–Ma 2001 JSPI Thm 2 (IndexQ); Hollon–Rangaswamy–Setlur 2019 (OneZero, N15234); Schmidt 2026 Lemma 2.4 (C70, C75); Jennings 2007
Thm 9 (C66, C81); Bhatia–Davis 2000 (C14); Graham 2026 preprint (C43); Hagita–Schmidt 2001 folding (Z34, and possibly other E4
transfers in Z50 that fold to lower exponent under its subfield condition).

## 3. NOT FOUND: what the paper may call new

Items: C12 (m ≥ 7: an open question, not a result), C18, C22, C49, C71, C80, C84, C85, C89, C90, C96 (check Arasu 1986 / Lander's
table first).

Parts of other items, not found: C37(b) N464; C45's kills of (90,18,2), (90,72,8); C65's Walsh–Parseval squeeze; the ramified
Exclusivity (C69); C31's statement (method known); Solutions: Z21 (the R − H family and the set), Z23 (the four families, 19 sets),
Z34's two sets, Z49's cyclotomy sets O61–O67, Z20's N58470; and the "ours" parts named in table 1 (divided vectors C34/C36/C38/C39, the LP and
lattice certificates C7/C46/C55/C62, the λ > 0 rigid image C54/C58/C67, the line and channel rules C40–C45, C70, C75, C79, C83, C85,
C89, C90, the joins C98, SplitInvolution P2–P4, SpikeRule S3–S5, OddFibre A4).

Caveat: NOT FOUND rests on the opened sources and queries in each report. Sources that would most change it if read (paywalled or not
reached): Lander 1983 ch. 4 (C71; the book is in the project library), Arasu–Xiang 1995 (C71), Mann–McFarland 1973 and McFarland 1989
(C75), Iiams 1995 JCTA 72 (C70, C75), Arasu 1986 (C96), Pott LNM 1601 (C21, C33), ADJMM 1996 (C36), Arasu–Ma 1998 (C51), Arasu 1987
full text (C59, C95), McFarland 1990 (C94), Arasu–Ma 2001 JSPI (IndexQ), ALMNR 2006 (OddFibre).

## 4. Sets by verdict (Z20, Z21, Z23, Z34, Z49, Z50 + B40)

Z21, Z23, Z34, Z49: no set found in print; every row n10 checked is still Open upstream (Z23 by spot checks). Construction credit as
in table 1 (Z34's transfer: Hagita–Schmidt 2001; Z49's doubling: ALMNR 2006; O103: He–Chen–Ge Thm 4.1).

Gordon's table moved: upstream commit 0363d5b (2026-11-12, "Final update to SDS dataset") against our snapshot e3bf810. The
orchestrator joined it with `instances.csv`: about 100 of our tagged Solution rows changed upstream, none with a named source (see
`state.md`). The Solutions' wording "Open (sds.json e3bf810)" is stale for these rows.

**KNOWN SET**
- In Gordon's table of 2026-11-12, after our email of 2026-11-09 (our dates earlier): Z20 N1164, N11991 ("Gordon 2026
  character/multiplier search"), N3486, N11650 ("ADS construction from Singer projection"; the sets are G − Y for the Singer set of
  PG(2, q), q = 19, 25, contracted onto the index-3 quotient; this construction is in no paper found). Also Z3–Z6 and all of Z12 now
  `Yes` ("Noncyclic exhaust").
- In Gordon's table of 2026-11-12, before our finds (2026-11-15/17), so not new: O149 (120,51,2) C120; O498 (331,301,270) and O519
  (469,433,396) ("ADS construction from Singer projection"; also the FMX §4.3 family); O511 (399,158,37) and O512 (399,313,192)
  ("ChatGPT Oct 2026: Singer-subgroup construction, q = 11"; O512 is also FMX Table 1). Each checked equal to ours up to an affine map.
- As Feng–Momihara–Xiang 2015 Gauss periods (Lemma 2.5, Table 1; FMX never read them as SDS; Open in Gordon): O272 (201,169,132),
  O282 (217,169,102), O449, O454, O506, O517, O524. Credit: "from three-valued Gauss periods (Feng–Momihara–Xiang 2015); the SDS
  reading is ours". Matched by parameters and Lemma 2.5, not set by set.

**KNOWN METHOD, printed construction carries over (new instances)**
- He–Chen–Ge Thm 4.1: O293, O294 (243,82,1) transported to C3×C9×C9 and C9×C27 (as O103); O504 (363,122,1) with G₁ = Z_q (checked
  for q = 3…13; whether O504 is this very set: not tested); S6 blocks (c·q², q²+c−2, c−2) with c = 3, q = 7 (O208) and c = 4 (O140,
  O141, O202–O205) generalise it; for c ≠ 3 (z3's G4) no source.
- Block/line constructions (building-set type): O297–O300 (243,102,21).

**Correction, already fixed upstream:** O236 (182,38,2) N7891: e3bf810 stored 12 invalid sets; upstream now stores 2 valid ones
(orchestrator's check). Not a settled Open row.

**NOT FOUND (the sets are ours; methods known in kind)**
- z1: the other O108–O246 (join, ant, constructions, structure, transfer-a, F3), including (64,22,6) on order-64 groups other than
  C2^6 (O120–O125; open: whether regular Latin-square-type (64,21,8,6) PDS exist there, which would make them database lags).
- z2: O247–O385 except O272, O282, O293, O294, O297–O300 (orders 192–256).
- z3: 129 objects (2-groups of order 256 off C2^8, orders 270–484 block sets, 320/384, round O3's (343,·), family S O505/O513 (Singer +
  Ipatov + Legendre on Z_q × Z_N; credit to Ipatov 1979 and Arasu–Dillon–Leung–Ma open), O447, O448).
- Z20 N58470 (455,71,7): still Open upstream.
- Methods: Dillon's trick (index-2 E4), prescribed-automorphism orbit search (E1; Gordon §5), character-value joins (Tan, AGZ), lattice
  lists (ant), building sets. No source found for the cyclic-quotient transfer E4 for general m (its wrap-term criterion), the
  generalised E4 (O1), family S, and S6 for c ≠ 3; but E4 transfers that fold Z_{p^m} × T to lower exponent under a subfield
  condition are Hagita–Schmidt 2001 (n10, Z34): z1–z3 did not check this, so some "no source" transfers may be covered.
- Least safe: the 2-group rows (Davis–Jedwab 1997, ADJMM 1996, Arasu–Dillon 1999 and PDS in non-elementary 2-groups not opened).

## 5. For the user

1. Priority wording for the rows Gordon's table added on 2026-11-12 without a source: Z20's four (our email 2026-11-09), Z3–Z6, Z12,
   and our nonexistence rows now `No` there (about 85 rows in Z1, Z2, Z8, Z10, Z11, Z15, Z17, Z18, Z24, Z26, Z27, Z28, Z30, Z33).
2. Drop O149, O498, O511, O512, O519 from Z50 as new (in Gordon's table before our finds); credit FMX for the nine Gauss-period sets.
3. N15234 and the PDS → SDS construction (λ − μ = −1): credit Hollon–Rangaswamy–Setlur 2019 Thm 4 before He–Chen–Ge.
4. C31 (no CW(195,100)): still Open in Gordon's cwm.json of 2026-11-12; his announced paper may settle it.
5. Z34: credit the transfer to Hagita–Schmidt 2001 (Thm 4.6); check which Z50 E4 transfers it also covers.
6. Library access would settle the unverified credits in sections 2 and 3.

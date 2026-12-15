# P2 final-review fixes (2026-12-13)

Decisions: `review-decisions.md`, F1 to F28. Reports: `final-review/lane1` to `lane5`. One line per item: ID, change,
commit. Skipped items with the reason at the end.

## Decisions

- F1 (lane 5 W1): 10.5, two-primes type: 556 not settled, 306 of them decided in no source, the most of any type
  (macro `\opentype{TwoPrimes}{union}`). Commit: see git log "P2 F1".
- F2 (lane 5 W2, W3): Appendix A opening "Sections 3-8" (`sec:family7`); Proposition 8.5's cases point to 10.5
  (`sec:open`).
- F3 (lane 5 O1): Table 9 loses its Total row. (F1 to F3: commit df0b074f.)
- F4 (lane 3 O1, lane 4 m5): abstract "It also settles CW(195,100), listed as open by Arasu, Gordon and Zhang"; 1.3
  ends with "An application", which says it also follows from Arasu's reduction theorem and CW(65,25); Theorem 4.12
  (now 4.11, see F21) and its Lean name stay, its tag "(a circulant weighing matrix)" goes (lane 3 U8).
- F5 (lane 3 O2, lane 4 M5 b): labels E (418) and E' (114): B.3's definition, Table 11 split in two rows, 10.4 gives
  both, Table 8 prints E' (census.py), 11.5, 11.6 and Section 2 name both. New macros in opencases.py
  (`review_only` is the one rule; census.py uses it).
- F6 (lane 3 O3): Table 1's New block: character values on prime-power quotients, slice congruences, the F-bound from
  multipliers, line sums and signed Arasu-Ma, signed combinations of relative difference sets.
- F7 (lane 3 O4): title "... classical methods, new criteria and constructions, formally verified in Lean" (and the
  PDF metadata).
- F8 (lane 2 O1): B.1 "It extends the method of Gordon [§5] and Algorithm 1 of AGZ [§5]"; B.2 "meeting in the middle,
  on the orbit array of Gordon's searches [§5]".
- F9 (lane 2 O2): after Theorem 4.16: part (a) is Arasu's reduction theorem [Thm. 4]; the splitting is in the proofs of
  Schmidt-Smith Lemma 6.2 and Tan Thm. 4.22.
- F10 (lane 4 M2): "No self-conjugacy is assumed" gone from 1.3, Table 1, 4.3 and the opening of Section 4; the new
  wording says where Corollary 4.2 does not apply, what Turyn's lemma gives for even e, and what is new.
- F11 (lane 4 M3): after Corollary 4.2 "For H = G and j = 1 the congruence is Gokanakonda's [Thm. 3.1]"; Table 1's
  Turyn row "(for H = G, j = 1, in [33])"; C.4 "A source decides a case if it states the answer or proves a theorem
  whose hypotheses the case satisfies."
- F12 (lane 4 M4): He and Wu's Theorem 3.2 named after Corollary 4.2, after Corollary 7.2 and in 10.1.
- F13 (lane 4 M1): end of 1.3 "the results above exclude \newResultsExclusive{} cases ... (Table 13)"; 1.4 "Johnson's
  dataset decides \johnsonOverlap{} of the \ourRows{} cases settled here, \johnsonOverlapLean{} of them with Lean
  proofs; our public records of \johnsonOverlapOursFirst{} of these cases are earlier". Macros: sieve.py
  (`newResultsExclusive` = 189, from data/reach.tsv at the baseline, Table 13's data, which overview.py prints; the
  sum of "Excluded by no other" over the tests of thm:sylow, thm:cube, thm:unram, asserted one test each and none for
  thm:cw195, thm:rdsminus), census.py (`johnsonOverlapLean` = 16,519, `johnsonOverlapOursFirst` = 13,821; asserts
  against `johnsonOverlap` = 18,997 and `oursFirst`). Since 1.3 now singles out four results and an application,
  the sentence says "the results above", not "the five results".
- F14 (lane 4 M5 a, c, d): 1.4 "... or, for a criterion with a finite hypothesis, as the soundness of its check
  (Section 2)"; Bose's sets "(Bose; classical, not formalized; Section 9.2)"; 10.6 RDS 469 "(formalized for the
  cyclic group only; Appendix D)".
- F15 (lane 4 M7, lane 3 U1, U2): Use of AI adds the decided sentence; 1.4 ends "The paper was produced with AI tools
  under the author's direction (Use of AI)."
- F16 (lane 3 U3): Section 1 opens with 1.1 (the object, its history), then the counts and the terms; abstract "we
  decide \ourRows{} by our own Lean-checked answers ...; For \oursFirst{} of these cases and \oursSetsFirst{} of the
  sets no earlier public answer is known to us".
- F17 (lane 3 U5, lane 4 m9): 1.1 names He and Wu first, then the unrefereed sources, most produced with AI tools, as
  decided.
- F18 (lane 3 U7): channel -> twisted contraction (text, tags, Table 10, Table 13 rows), line tomography -> the line-sum
  test (and "line sums modulo 4", "line sums at n = p^2"), owns -> lies over (8.4 and A.11 to A.13; "pigeonhole on
  the points of V"), fold -> the image under [u] -> -1 (Lemma 2.6 tag "the image under a character of order 2", 10.6,
  Table 9, Problem 2), McFarland's descent -> McFarland's sub-difference set theorem (Table 1, Table 13; Corollary 4.7
  "sub-difference sets"), support parity one name (Table 1). Labels and Lean names unchanged.
- F19 (lane 3 U7): Table 4 names: joins of twisted contractions, solutions of alpha alpha-bar = n for the character
  values, simulated annealing on |chi(D)|^2, alternating projections or an integer program on the character values,
  search guided by Theorem 6.7, transfer of fibres to another complement; each defined in one line in B.2.
- F20 (lane 3 U8): 6.3 "(field descent along a chain)", 8.8 "(Tan's theorem on a cyclic quotient)", 6.7 "(no f with
  f f^(-1) = p + mu Z_pr)", 7.12 "(a multiplier theorem with a size condition)".
- F21 (lane 3 U9, lane 5 M3): Remarks 5.4 and 7.13 are Propositions, A.9 a Corollary; Theorem 7.12 a Corollary; the
  rule in Section 2 "A Result is a theorem of another source, published or not, quoted with its source" (Johnson's
  Theorem 7.11 stays a Theorem, as we state it in a form of our own); Results 2.2 (s^2), 2.3 (translates and -D) and
  4.4 (Kronecker) are sentences with their labels; every reference updated (to (2.2), "Kronecker's theorem", "a
  translate of +-D"). Appendix D: appendix.py gives such a sentence a row headed by its section; rerun.
- F22 (lane 3 U10): 1.3 and abstract state the hypotheses through v and the 3-rank; Section 4.3 adds the sentence on
  quotients of order p^t and Z_3^r.
- F23 (lane 3 M2): seven of the eight rewordings (one observation; "We begin with the conventions"; "distinct
  parameters ... found by computer searches and by the constructions"; "It excludes a case without a search"; the
  first two moments; condition (b); "We call the ... cases open in version 2.0"). The eighth is skipped, see below.
- F24 (lane 3 M3): E20, E21, E23, E36, R135, R136 and the two Lean names out of 10.6 and Problem 2, replaced by
  "(computed, not formalized; Section 11.6)"; 11.6 maps them to folders; the RDS names get an Appendix D row.
- F25 (lane 3 M8): journals and series in AMS abbreviations (59 journal fields).
- F26 (lane 2 U1): C.4 names Gokanakonda (ChatGPT) and Masselot (OpenAI Codex as an assistant); bib notes say so.
- F27 (lane 2 M6): Johnson's entry: "version 1.2 is the version counted in this paper"; nothing newer checked.
- F28 (lane 4 m7): the F-bound bullet adds the decided sentence. Also: the bibliography names Gordon's "Version 2.0
  (GitHub release v2.0, doi 10.5281/zenodo.24170597)"; 10.1 drops "we call" (lane 3 U4).

## Mechanical points of the lanes

Lane 1 (6 of 6): U1 (the argument for 3 <= w <= p-2 after Theorem 6.7, as given), U2 (the point h_0 of the image),
U3 (p = 2 in Theorem 8.2's proof, as given; also lane 4 m3), M1 (m_11), M2 ("n != 0 is used only in the Lean form;
see Appendix D"; dropping it would change the statement), M3 (Theorem 7.11's proof: "which loses v_q(v) powers of q").

Lane 2 (16 of 19 applied, 1 in part): O1 (F8), O2 (F9), U1 (F26), U2 (gordon20 note), U3 (Sources for the sets: the
FMX sentence and the two sets of Table 14), U4 (support parity: "the parity step is [ProofXiv A, Lemma 2.2(3)]"),
U5 in part (the group label as the source gives it), U6 ("the case t = 5 of the parameters in [LMS, Thm 1.3(ii)]"),
M1 (eleven unused entries deleted, and `bjl` from overview.py's unprinted tuples), M2 (title), M3 (volume, number,
pages, DOI), M4 (arXiv versions in five notes), M5 (version DOIs for Gokanakonda and Masselot), M6 (F27), M7 (moot:
Result 2.3 became a sentence without a source, F21), M8 ("The first clause of part (a)"), M9 ([FE1, CY1] in the
proof of the infinite family of Section 9.2), M11 (no floor, as in the source).

Lane 3 (unclear and minor): U1, U2 (F15), U3 (F16), U4 (F28), U5 (F17), U6 (the seven "first public" clauses become
"It is also in ..." or "see also [56]"), U7 (F18, F19), U8 (F20, and 4.12 without tag), U9 (F21), U10 (F22), U11
("assign" and "Assigned" in 10.2, Figure 4, Table 12), U12 in part (Gordon and Schmidt's function renamed
\mathcal{M}; the form D = sum U X_U + K Y in Example 4.20), U13 in part (|N| is m in Section 9.2 as in the
Introduction, with 2^j for the hyperoval paragraph; the prime of Theorem 6.7 is r, its inner value rho; the count of
Lemma 8.1 is l), M1 ("For every case ... the answer is a theorem"), M2 (F23), M3 (F24), M5 (also lane 4 m6), M6
(M(n,u) in words), M8 (F25), M9 (additive notation clause in 2.1).

Lane 4 (unclear and minor): M1 (F13), M3 (F11), M4 (F12), M5 a, c, d (F14), b (F5), M7 (F15), m1 (w depends on p
alone: the reason, as proposed, in terms of the units of Z[omega]), m2 (4.22(b) congruence), m3 (= lane 1 U3), m4
(= lane 3 U13), m5 (F4), m6, m7 (F28), m8 (11.6: the build cost by the macros of 11.3), m9 (F17), m10 (Table 13's
example for Theorem 6.4 is Example 6.5, via overview.py).

Lane 5 (unclear and minor; W4 left for the final tag): W1 to W3 (F1, F2), O1 (F3), U1 (the 455 stored sets, twice),
U2 (Figure 4 legend "remaining"), U3 (Theorem 6.4's row names the translate hypothesis), U4 a ("Reached by its tests",
"reached by no other"), b ("decides"), c ("Lean checks every set"), U5 (Theorem A.1's row names gcd(v,d-1) = 1), U6
(Table 13's note: "with a set in our copy of the table (Johnson's \johnsonCertified{} sets not among them)"), M1
("Table 14"), M2 (Found column, and the Fourier-side tower by the new macro `exTowerFound` = 15, existence.py), M3
(F21), M4 (Table 12 caption), M5 ("not settled here"), M6 (Table 13: a note b on the Turyn row, "Including the 2
cases of Example A.36, which Table 12 assigns to Section 8", computed in overview.py).

## Layout after the fixes

Build 126 pages (125 before), errors 0, undefined 0, no overfull line; floatcheck 0 of 20 misplaced. Every page
rendered at 70 dpi and looked at. Fixed: Table 1 split the list of 1.2 (now the list starts below it, \needspace 9
lines); Table 10's first column ragged right (hyphenated "contrac-tions"); Table 13's row for Corollary 7.12 renamed
"Multiplier theorem with a size condition" (F20, lane 3 U8); a stray full stop before "(computed, not formalized; ...)"
in 10.6; Appendix D's new RDS row allowed to break. Left as before: Tables 5 and 6 at the top of p. 68 inside the
sentence "... (Sec-tion 11)" (the same in the reviewed PDF); the cut tables 4 and 10 and Section 12's heading are the
end-of-work items of L-g.

## Skipped

- Lane 5 W4, lane 3 W1 (the tag macros and BASELINE): left for the final tag, as instructed.
- F23's eighth rewording (lane 3 M2, "the remaining cases"): conflicts with F1's decided wording ("556 are not settled
  here") and with F16 ("settled here" stays the term in the body); the user should say whether 10.5 should still
  define "the remaining cases".
- Lane 3 M4 ("a set" for a signed difference set in Sections 10 to 12): the fix (spell out or define SDS) rewrites
  Sections 10 to 12 and the generated tables throughout; not a sentence-level change.
- Lane 3 M7 ("Johnson's dataset not counted" in 10.3): the proposed sentence needs a new count (sets in Johnson's
  dataset with these parameters on other groups).
- Lane 3 U12 in part: the one-line definition of Gordon and Schmidt's function and of McFarland's M' and the M_t of
  Theorem 7.11 would need the sources' definitions, which were not opened; only the rename was made.
- Lane 3 U13 in part: q for |R| in Section 9.2 (the proposal is conditional: rename Q or use k_R); not changed.
- Lane 3 U9, last point (Bhatia-Davis at Lemma 4.3): called harmless, no change proposed.
- Lane 2 U5 in part: the source of "two graphs are known" for the divisible design graphs; the reviewer found it in
  neither source, and no other source was opened.
- Lane 2 M10 (Davis-Jedwab p. 24, "for h > 1"): needs the journal page, not opened.
- Lane 4 M6 (split the paper for a journal): not for Monday, as the report says.
- Lane 4 m1, optional part (attainment for r = 7, 13, 23): the reviewer's own computation, not ours.

## R160 fixes (2026-12-13)

Per `reviews/R160.md` and the R160 entry of `drafts/review-decisions.md`. Build `python -I scratch/paper-build.py
r160fix`: exit 0, 126 pages, errors 0, undefined 0; `floatcheck.py`: 0 of 20 floats misplaced. Changed pages 1, 4, 5,
17, 29, 46, 60, 68, 71, 76, 100, 113, 116 rendered and looked at.

- W1: `constructions.tex` "N^2 = nN" -> "mN"; no other n for |N| left in 9.2.
- W2: CLAUSE "thm:unram" removed from `appendix.py`; `appendix.py` rerun; the row is `Thm. 6.4 & IsSDS.totient_mul_le`.
- U1: Proposition 5.4 self-contained (D, n = 2 mod 4, contraction a to H with a translate fixed by 2), followed by
  "The proof of Theorem 5.3 applies."; Proposition 7.13's first sentence moved into the text before it.
- U2: Sylow bullet: "Here the quotient is a p-group, where Corollary 4.2, which needs p prime to the order of the
  quotient, does not apply."
- U3: no change (Result 7.1 stays without the floor).
- M1: abstract "We also settle CW(195,100) ...".
- M2: Table 1 New row: "the bound ceil(e/2) for odd e, the exact power of 2, the rank of the Sylow 3-subgroup".
- M3: 10.4 E' sentence with its verb and "reviewed by an AI agent"; "these 532 cases with label E or E'".
- M4: 10.6 "And 208 is not a square. The argument is formalized for the cyclic group only (Appendix D)."
- M5: B.2 "a Fourier-side tower, which builds the character values level by level along a chain of quotients".
- M6: rigidity wording, C.4 "preprint ... as each states", NATO series in AMS form, Problem 2 "(not formalized; ...)";
  the blank lower third of p. 3 accepted as is.
- O1: NOT applied; stopped as instructed, because the decided rule gives 96, not 102. Of the 189 (Sylow 66, cube
  123), the 87 decided by He and Wu (all `census` != ours; 7 Sylow, 80 cube) fall to their Thm. 3.2, leaving 102
  settled here (59 Sylow, 43 cube). But 6 of those 59 Sylow cases fall to the classical part of Theorem 4.21
  (p = 2, 2^min(t,w) | s, Turyn's lemma; `reviews/R160/sylow_new.py`): N30711 (336,260,4), N30821 (336,324,68),
  N37210 (368,332,76), N37280 (368,364,108), N69793 (496,364,108), N69848 (496,396,140), all in Z_2 x Z_(v/2), n =
  256, w = t = 4, s = 40, 152, 168, 200, 232, 264, none divisible by 16. R160's 102 subtracts only He and Wu; with
  the classical criteria counted among the others the count is 96. The sentence and `\newResultsExclusive` (189) are
  unchanged until the user decides.
- O1 (after the author confirmed 96): `sieve.py` computes `\newResultsExclusive` = 96: the reach-scan kills of the
  Sylow, cube and unramified tests that no other test of Table 13 has (189, asserted equal to `reach.tsv`'s unique
  column), restricted to the cases settled here (102), less those He and Wu's Theorem 3.2 excludes (0 of the 102; 87
  of the 189) and those the classical part of Theorem 4.21 excludes (Turyn's lemma: the six p = 2 cases above);
  asserted equal to 96 (`NEW_RESULTS_EXCLUSIVE`). 1.3: "the results above exclude \newResultsExclusive{} of the cases
  settled here that no other criterion excludes, classical or He and Wu's." The pointer "(Table 13)" is dropped, as
  Table 13's column counts 189; Table 13 stays referenced elsewhere. Build: exit 0, 126 pages, errors 0, undefined 0;
  floatcheck 0 of 20 misplaced; p. 6 rendered and looked at.

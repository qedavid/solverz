# Report s03: Section 3, Counting conditions

Written: `sections/new/counting.tex` (2026-12-02). Check tool, last run:
`built: build/fix-counting/section.pdf, 3 pages, 1005 words, 0 overfull lines` (no rule of the guide fires).
Alone it fills 2.2 pages (the third page holds the last proof and the closing sentence). Frozen: 1,018 words plus
about 110 for the moved result and its justification. Budget: about 900; see part 5, point 1 for what would have to go.

Structure: opening (3 sentences) and the notation sentence; 3.1 Support parity; 3.2 Complement bounds; 3.3 Signed
difference sets with one zero; one closing sentence on the appendix.

## 1. Items of `items-s03.md` (in the file's order)

| # | Item | Mark |
|---|---|---|
| 1 | review-decisions:8, St7 | applied for its §3 part: Result 9.1 is Proposition 3.6 in the new 3.3. The rest (Thm 9.4, Remarks 9.2, 9.3) is not §3. |
| 2 | review-decisions:26, TASTE batch | St13 applied (short section, three subsections). En16 applied ((3.1), (3.2)). Cv26, Vo7 applied. Cv11: the footnote with dates is gone. En14: not applicable (no enumeration in a statement). St15, Hd7, Mt5, Mt8, Mt15, Ap6, Cv4, Cv5, Cv18, Cv20: not §3. |
| 3 | structure-review:31, St3 | not applicable: §3 uses no multiplier statement (the word occurs once, in the sentence on Arasu–Bayes–Nabavi; it is defined in 2.4). |
| 4 | structure-review:35, St7 | as item 1. |
| 5 | structure-review:41, St13 | applied: §3 kept, takes Result 9.1. |
| 6 | structure-review:50, Hd2 | applied: the unnumbered subsection is deleted; one closing sentence points to Appendix `app:technical`. The opening has no pointer. |
| 7 | structure-review:108, En6 | applied: `res:onezero` is a Proposition with the attribution in its name and a proof; "whose Lean proof is ours" is gone (it stood in `census.tex`, see part 4). |
| 8 | structure-review:109, En7 | applied: Theorem 3.1's heading is "support parity"; the credit stands once, after the proof. |
| 9 | structure-review:115, En13 | applied: both examples keep the computation only; the provenance is in part 3. |
| 10 | structure-review:138, Cv8 | applied: no ProofXiv note, no Masselot census, no repository footnote in §3; collected in part 3. |
| 11 | structure-review:139, Cv9 | applied: no citation stands as a noun ("due to He and Wu [Cor. 4.5]"). |
| 12 | structure-review:149, Cv14 | applied: both count sentences are gone (part 3). |
| 13 | structure-review:168, Cv23 | applied for §3: the paired opening/closing pointers are gone; identity (2.3) is cited, not restated. The other repetitions are not §3. |
| 14 | structure-review:177, Cv27 | applied: "reach" is gone; "minus points" is defined at first use. The other terms are not §3. |
| 15 | structure-review:184, Cv29 | applied: the sentence "cases of order at most 36" is gone. "Order" stays for weighing matrices ("of odd order", as §2 defines it), groups, elements and a projective plane. |
| 16 | structure-review:191, Cv36 | not applicable (Introduction). |
| 17 | structure-review:197, Cv37 | applied: §3 stays short (2.2 pages alone, with the moved result). |
| 18 | structure-review:204, Vo2 | applied: no dates, no priority, no footnote. |
| 19 | structure-review:205, Vo3 | applied: no count, no "is ours"; credit sentences only where a precursor exists. |
| 20 | structure-review:206, Vo4 | applied: "we found no earlier statement" (twice) and "we found no statement in print before" are gone (part 3); "the nearest counting argument we know" is now "a related counting argument". |
| 21 | structure-review:240, new structure of §3 | applied: 3.1, 3.2, 3.3. |
| 22 | structure-review:246, Constructions | not applicable (matched by number only). |
| 23 | evidence-log:118, ex:parity "only this bound" false | applied: the sentence is removed. |
| 24 | evidence-log:126, ex:complement only-criterion claim | applied by removal (En13); the fact is in part 3. |
| 25 | evidence-log:140, ex:parity verdict | applied: the false sentence and "the database had settled it by a search" are removed. The replacement case (43,37,2) is not printed (En13); part 3. |
| 26 | evidence-log:141, ex:complement exact | the claim is removed from the text (En13), kept in part 3. |
| 27 | evidence-log:203, list of five edits | point 5 (ex:parity) applied by removal; points 1–4 are §9, §10. |
| 28 | support-audit:52, Lean index rows | not §3 text; index rows needed: part 4. |
| 29 | support-audit:80 | table header, nothing to do. |
| 30 | support-audit:82, "both ours; independently; no earlier statement" | applied: removed; part 3. |
| 31 | support-audit:83, thm:parity | statement and proof kept; no issue. |
| 32 | support-audit:84, rem:parity | applied: Corollary 3.2 (the equality case), no dagger; the Christian–Shader clause is written; index row: part 4. |
| 33 | support-audit:85, classical bound; Eades/Seberry | applied: Wallis–Whiteman and Arasu–Seberry kept; the Eades/Seberry sentence is removed (no source). |
| 34 | support-audit:86, ProofXiv B Thm 1, ProofXiv A Prop. 5.1, He–Wu Cor. 4.5 | applied: the two ProofXiv credits are removed (part 3); He–Wu Cor. 4.5 kept (read on disk, part 5 point 12). |
| 35 | support-audit:87, footnote | applied: removed; part 3. |
| 36 | support-audit:88, v even forces λ even | kept, as mathematics, after the credit. |
| 37 | support-audit:89, ex:parity | kept ((47,41,20)); index row exists. |
| 38 | support-audit:90, (11,9,4) claim | applied: removed. |
| 39 | support-audit:91, thm:complement | statement and proof kept; no issue. |
| 40 | support-audit:92, no earlier statement; ABN | applied: the novelty sentence is removed (part 3); one sentence on Arasu–Bayes–Nabavi kept. |
| 41 | support-audit:93, ex:complement | (a) the "smallest case that only …" claim is removed. (b) "lead with (54,52,16)": not applied, the work order leads with (9,8,1) and allows (54,52,16) as a second instance. |
| 42 | support-audit:94, ProofXiv A Thm 3.1; Masselot | applied: removed; part 3. |
| 43 | support-audit:95, (54,52,16) | kept as the second instance, in one sentence, without provenance. |
| 44 | support-audit:97, "only this criterion" claims | applied for §3: none is left. |
| 45 | support-audit:322, §9.3 corrections | not §3; the sentence before the moved result must change (part 4). |
| 46 | support-audit:323, res:onezero | statement kept; `ajmp` used (no `ajmp94` is left in `refs.bib`); the sources are not on disk: "published form not checked" (part 5 point 12). |
| 47 | support-audit:324, the argument | kept as the proof of Proposition 3.6 (part 5 point 2). |
| 48 | support-audit:327, tab:corrections | not §3; its row cites `res:onezero` as "Result" (part 4). |
| 49 | support-audit:388, index rows | not §3 text; part 4. |
| 50 | support-audit:455, list | its point 2 applied for ex:parity and ex:complement (claims removed); the rest is not §3. |
| 51 | support-audit:503, list L | applied for rem:parity: a Corollary without dagger. The rest is not §3. |
| 52 | support-audit:567, rem:parity unlabelled | applied: Corollary 3.2; index row: part 4. |
| 53 | support-audit:574, statements without index row | part 4 (rows for ex:parity, ex:complement, res:onezero exist in `appendix.tex`; rem:parity has none). |
| 54 | b1-log:12 | not applicable (the index row of res:onezero exists). |

## 2. Statements

| Label | Old | New | What became of it |
|---|---|---|---|
| `thm:parity` | Theorem 3.1 | Theorem 3.1 (support parity) | Hypotheses and conclusions unchanged. Heading: the name only. Proof: same steps; u(g) is introduced as the coefficient of [g] in ZZ^(-1); the congruence is displayed. |
| `rem:parity` | Remark 3.2 | Corollary 3.2 (the equality case) | Same content: odd multiplicity for every g ≠ 0; if d(d − 1) = v − 1, then Z is a planar difference set, written ZZ^(-1) = (d − 1) + G (frozen: "1_Z has autocorrelation (d − 1)[g = 0] + 1"). Hypotheses restated. Two-line proof (frozen: "the proof gives more … u(g) = 1"). No dagger. |
| `ex:parity` | Example 3.3 | Example 3.3 | (47,41,20) in Z47 with d = 6, 30 < 46. Two sentences removed (part 3). |
| `thm:complement` | Theorem 3.4 | Theorem 3.4 (complement bounds) | Hypotheses and both inequalities unchanged; μ′ = v − 2s + λ is now defined inside the statement; the inequalities are numbered (3.1), (3.2); "(e − 1)·2⌊μ′/8⌋" is written "2(e − 1)⌊μ′/8⌋", "(r ∈ Z)" is "for every integer r". Proof: same steps, in two paragraphs; c₋(g) is defined in the proof (the appendix's Theorem `thm:twotorsion` refers to "the notation of the proof"). |
| `ex:complement` | Example 3.5 | Example 3.5 | (9,8,1) in Z3² and, in one sentence, (54,52,16) in Z3 × Z18 and Z3² × Z6, each with its computation. Provenance removed (part 3). |
| `res:onezero` | Result 9.1 (`census.tex`) | Proposition 3.6 (after Delsarte, Goethals and Seidel and Arasu, Jungnickel, Ma and Pott) | Statement unchanged, with s for Σ D(x). The two sentences of justification are its proof (part 5 point 2). No dagger. |

New numbered equations: (3.1) `eq:comp1`, (3.2) `eq:comp2`. No statement is dropped, none carries a dagger.

## 3. Removed from the text, not to be lost

Credits to non-archival sources (for the related-work paragraph of the Introduction and the sources table):

- ProofXiv note B (`proofxiv-b`), Thm. 1: support parity for general λ (hypothesis: v and λ of opposite parities),
  with the equality case and a Lean proof, obtained independently. Frozen: "For general λ we found no statement in
  print before [proofxiv-b, Thm. 1], which obtained it independently, with the equality case and a Lean proof."
  Its example is (47,41,20) in Z47, the case of Example 3.3.
- The footnote: "This criterion was posted in the project's public repository on 6 November 2026, and the cases it
  settles on 7 November 2026." (record: R119).
- ProofXiv note A (`proofxiv-a`), Prop. 5.1: the case d = 2 of support parity. Thm. 3.1: another proof that
  (9,8,1) has no set in Z3², through the subgroups of order 3, with a Lean check.
- Masselot's census (`masselot`): (9,8,1) in Z3² was settled first, by exhaustive search, in the census of the open
  cases with v ≤ 36.
- (54,52,16): first public record Johnson (support-audit:95; it was not credited in the frozen text either).

Novelty (for the Introduction and the criteria table):

- "Both are ours: the first is the signed form of a classical condition on weighing matrices, obtained independently
  in [proofxiv-b, Thm. 1], and we found no earlier statement of the second." Also, after Theorem 3.4: "We found no
  earlier statement of them."
- The frozen heading of Theorem 3.1: "signed form of the condition of Wallis and Whiteman for λ = 0, cf. [§2]" (now
  the sentence after the proof).

Counts (for the family table and the criteria table):

- Theorem 3.1 settles `\lrows{ParityRows}` cases (377 in `build/numbers.tex`).
- Theorem 3.4 settles `\lrows{ComplementRows}` cases (57); "one further parameter set needs a longer count of the
  same kind" (Theorem `thm:twotorsion`, (256,246,182)).
- "They settle cases with few zeros or with large s; Table `tab:reach`, in Appendix `app:reach`, gives the cases
  each settles and its reach."

Claims about single cases (for §9 or the criteria table, with their status in `evidence-log.md`):

- (11,9,4) in Z11, d = 2: "the smallest case of the table that only this bound excludes; the database had settled
  it by a search". False (evidence-log:140); the replacement there is (43,37,2) in Z43.
- (9,8,1) in Z3²: "the smallest case that only Theorem 3.4 excludes among the criteria of Table `tab:reach`; Lean
  settles it by a direct check". Exact (evidence-log:141).
- (54,52,16): "the smallest case whose Lean certificate is the bound".

Other removed sentences:

- "the parity argument is Eades' proof as given by Seberry" (no source; support-audit U5).
- "The second criterion is the first use of the route through G ∓ D of Section `sec:carryover`" (for the
  Introduction's method paragraph, if wanted).
- "Remark 3.2 is the starting point of a special criterion …" (now the closing sentence).
- From `census.tex`, with the moved result: "whose Lean proof is ours" and the Lean name in the justification.

Lean facts for the index:

- Theorem 3.1: `IsSDS.exists_zeros_of_parity`; `not_hasSDS_of_supportParity`.
- Corollary 3.2: `IsSDS.odd_card_zeros_pairs`, `IsSDS.existsUnique_zeros_of_planar`, `IsSDS.zeros_autocorr` (no
  index row yet).
- Theorem 3.4: `General.complement_bounds`, `IsSDS.compBounds`; `CompRow.not_hasSDS`. Its module doc-string says
  that s ≥ 0 is not needed (the text: "The theorem does not assume s ≥ 0").
- Example 3.3: `ParityRows.parityRows_not_hasSDS`. Example 3.5: `Answer.N3.not_hasSDS`; (54,52,16):
  `ComplementRows.N46x.not_hasSDS` (N469, N470; no index row).
- Proposition 3.6: `IsSDS.sum_eq_zero_or`, `OneZero.not_hasSDS_of_oneZeroRow`.

## 4. Edits needed in files I could not touch

- `refs.bib`: new entry `christian-shader` (cited in 3.1). Data verified in `credit-checks-log.md`: Christian,
  Justin D. and Shader, Bryan L., "Nonexistence results for Hadamard-like matrices", Electron. J. Combin. 11(1)
  (2004), #N1, DOI 10.37236/1842. `ajmp94`: no entry of this key is left (only a comment in `census.py`, line 108).
- `main.tex`: `\input{sections/new/counting}` in place of `sections/counting`.
- `sections/census.tex`: cut Result `res:onezero` (lines 149–152) and the first sentence after it (lines 154–156,
  to "(\lean{IsSDS.sum\_eq\_zero\_or})."), or the label is defined twice. The sentence before it ("… and
  \correctionsRule{} by the following result, whose Lean proof is ours.") becomes "… by
  Proposition~\ref{res:onezero}". Table `tab:corrections`, line 178: "Result~\ref{res:onezero}" becomes
  "Proposition". Line 40 ("Sections 3–8 say, after each result, how many cases it settles") is no longer true of §3.
- `sections/technical.tex`: "Remark~\ref{rem:parity}" (lines 19 and 37) becomes "Corollary~\ref{rem:parity}".
- `sections/appendix.tex` / `appendix.py`: a row for Corollary `rem:parity` (the three names of part 3);
  "Result~\ref{res:onezero}" becomes "Proposition"; a row for (54,52,16) if examples keep rows.
- `drafts/fix-map.tsv`: kinds change, `rem:parity` remark to corollary, `res:onezero` result to proposition.
- New labels: `sec:onezero`, `eq:comp1`, `eq:comp2`. Kept: `sec:family3`, `sec:parity`, `sec:complement`,
  `thm:parity`, `rem:parity`, `ex:parity`, `thm:complement`, `ex:complement`, `res:onezero`.
- References the section needs from elsewhere: `eq:complement`, `eq:sdschar` (Section 2); `app:technical`,
  `thm:planar`, `thm:pdsconverse`, `cor:fullweight`, `prop:exp27`, `thm:twotorsion` (appendix). No longer used:
  `sec:carryover`, `tab:reach`, `app:reach`, `\lrows`, `proofxiv-a`, `proofxiv-b`, `masselot`.

## 5. Points of judgment and doubts

1. **Length.** 1,005 words against about 900. Optional parts and their size: the second instance (54,52,16) of
   Example 3.5 (32 words); the list inside the closing sentence (18); "who credit Geramita, Geramita and Wallis"
   (6). Without them: about 950. Reaching 900 would also need the proof of Proposition 3.6 cut back to the frozen
   three-sentence sketch (about 45 words; point 2).
2. **Proof of Proposition 3.6.** The work order asks for the argument "in two or three sentences as the frozen text
   does". It has the four elements of the frozen text (one zero; symmetric up to a translate [dgs71]; the minus
   points form a partial difference set [ajmp]; integral multiplicities), and I wrote the last step out: with
   D(0) = 0 and D^(-1) = D every χ(D) is real, so ±√n, and Fourier inversion at 0 gives
   s + (m₊ − m₋)√n = v D(0) = 0. This is the step "integrality of the eigenvalue multiplicities" in terms of D (the
   Lean proof is this trace argument). The step from "symmetric up to a translate" to "we may assume D(0) = 0 and
   D^(-1) = D" is mine: if a symmetric translate has its zero at z, then 2z = 0, and translating by z keeps the
   symmetry. Not in the text, for the user to decide:
   - The symmetry has a short proof of this section's kind: for D(0) = 0 and g ≠ 0 the coefficient μ′ of [g] in (2.3)
     is ≡ 2(1_N(g) + 1_N(−g)) (mod 4), N the minus points, and μ′ ≡ 1 − n (mod 4). Lean proves it this way, and
     R69 found that AJMP is never needed. With it the proof would rest on no unread source.
   - Theorem `thm:pdsconverse` of the appendix proves exactly this symmetry and the partial difference set, under
     λ ≡ v − 2 (mod 4), which is n ≡ 1 (mod 4). Placed in 3.3 before the Proposition, it would replace both
     citations in the proof. I did not use it: a proof may not refer forward.
3. **Christian–Shader.** The local text is damaged at the formula (two lines printed over each other, the root sign
   lost). I read it as "If n > 1 is odd, then necessarily w is a perfect square and n ≥ w + √w + 1 with equality only
   if there exists a projective plane of order √w", which is the reading of `credit-checks-log.md` and R66 (both
   opened the PDF). They state it as known (citing Craigen's handbook chapter), so it is cited with "see"; the first
   source is not identified. Their statement is for all weighing matrices of odd order and speaks of a projective
   plane, not of a planar difference set; the text says so. I added "v > 1" (their n > 1; for v = 1 the two forms of
   the bound differ).
4. **Geramita, Geramita and Wallis.** Kept as "who credit …" (the frozen text); the work order's parenthesis names
   only Wallis–Whiteman and Arasu–Seberry.
5. **Opening.** It says what each criterion gives and makes no novelty statement (the work order sends novelty to
   the Introduction; the guide's "what is new in it" is not followed here).
6. **Example 3.5.** "we may take s = 4" (frozen: "for s = 4"); for s = −4 the bound (3.1) holds (30 ≤ 32), so the
   example needs Result 2.2. Both computations use E = 0 and so hold in every abelian group of order 9 and of order
   54; the frozen text names only the groups printed, and I kept that.
7. **Small additions in proofs,** implicit in the frozen text: "that is, c₋(g) ≤ ⌊μ′/4⌋"; "since f_y − r is an
   integer"; the chain e Σ c₋(g) = Σ f_y² ≥ (2r + 1)e k₋ − v r(r + 1) as one display; in the parity remark, the
   congruence λ ≡ v − 2d + u(g) is used for even v as in the frozen text.
8. **"Minus points"** is set as a defined term in the notation sentence (the frozen text used it undefined; the
   appendix uses it too).
9. **Theorem 3.4, "does not assume s ≥ 0".** This is the frozen "the bounds hold for both signs of s", said against
   Section 2's "we may take s ≥ 0".
10. **The closing sentence** stands at the end of 3.3 but concerns the whole section (no unnumbered heading is
    allowed). Its pointer is `app:technical`, as ordered; the five statements are the appendix's subsection
    `app:tech-counting`.
11. **Corollary 3.2** calls Z a planar difference set also in the degenerate case v = 1; the displayed equation
    holds there.
12. **Published forms not checked** (source not on disk; locators from the frozen text and the review records):
    Wallis–Whiteman §2; Arasu–Seberry Thm. 1(iii); Arasu–Bayes–Nabavi Thm. 3.4; Delsarte–Goethals–Seidel Thm. 2.1
    and §2, remark (ii); Arasu–Jungnickel–Ma–Pott. Read on disk: He–Wu Cor. 4.5 (`scratch/refuter/c37/lit/he-wu.txt`:
    no (p^m, p^m − 1, λ) signed difference set for p ≡ 3 (mod 4), m ≥ 2 even, λ even), which fits "part of the case
    d = 1".
13. **Mathematics.** I re-derived every step of the three proofs and the four computations of the examples and
    found no error in the frozen statements or proofs.

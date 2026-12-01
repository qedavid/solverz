# Report s05: Section 5, Primes dividing n exactly once

Output: `sections/new/primeonce.tex` (2026-12-02). Frozen text: `sections/primeonce.tex` (2,257 words by the check
tool's count). Old numbers below are those of `build/main-pre-fix.pdf`.

## 1. Items of `items-s05.md`

| Item | Mark | What was done |
|---|---|---|
| `review-decisions.md:29` En15 | applied, one part open | Theorem 5.6 (slice congruences); the prose says "slice congruences" or the number; "slice lemma" is gone from the section (it stays in `figures/slice.tex`, part 4). The credit line ("what is ours; rule P public earlier") is not in the section: the work order and the guide move credits to non-archival sources to the Introduction (part 3). Open: the Introduction's related-work paragraph must carry it. Box bound, constructions: not this section. |
| `structure-review.md:30` St2 | not applicable | The Introduction (C11). For it: the criterion with `3 <= w <= p-2` is Corollary `cor:ruleP`, not Theorem `thm:slice` (also `support-audit.md:48`). |
| `structure-review.md:31` St3 | applied | Theorem `thm:wilbrink` states its hypothesis as `2 ∈ M(n, exp G)` (eq. `eq:mset`) and uses Corollary `thm:mcfarland`; Theorem `thm:ruleR` uses `M(n/p, exp G)`, Definition `def:multiplier`, `eq:w` and Result `res:mcfarland`. No term is used before its definition. |
| `structure-review.md:36` St8 | not applicable | Section 10 (old 9). |
| `structure-review.md:70` Mt7 | applied | Remark 5.9 (`rem:sliceh`) is not printed; its text is in part 3. |
| `structure-review.md:108` En6 | applied | Old Result 5.2 is "Theorem 5.3 (Wilbrink, Arasu; for difference sets)" with its proof. |
| `structure-review.md:110` En8 | applied | No "rule P / W / R"; names "large primes", "slice weights", "a multiplier theorem for p ∥ n". |
| `structure-review.md:115` En13 | applied | Examples 5.8 and 5.11 keep the computation only (provenance in part 3). |
| `structure-review.md:117` En15 | applied | As above. |
| `structure-review.md:148` Cv13 | applied | No "computed" / "not checked in Lean" tags; the one sentence on the search points to `app:searches`. |
| `structure-review.md:177` Cv27 | applied | "Slice" is Definition 5.5, "weight" is defined in Corollary 5.9; "budget for the deviation", "leaf" are gone. The second sense of "slice" (search trees) is in Section 11 and the appendix. |
| `structure-review.md:197` Cv37 | open | 2,184 words by the tool (4.6 pages; frozen 2,257) against a budget of about 1,700; see part 5, point 1. |
| `structure-review.md:242` | applied | 5.1 Vanishing modulo p and Wilbrink's theorem; 5.2 The slice congruences and their consequences. |
| `source-check.md:227` | applied | `\cite[Prop.~6.3.6]{pott}` at Theorem 5.3 and after Theorem 5.6. |
| `source-check.md:231` P0 | applied | Result 5.1 cites `\cite[\S6.3, p.~160]{pott}`; the sentence "The proof follows that of [Pott, Prop. 6.3.6] ..." stands after the proof of Theorem 5.3. |
| `completeness-decisions.md:24` WP1.21 | partly applied | ex:ruleR's stale sentence and rule P's count sentence are gone. The refuter pass on the written-out Wilbrink proof is still to do (not a writer's job); the proof is kept step by step, in group-ring notation. |
| `evidence-log.md:119`, `:145` | applied | The sentence on (35,15,1) is gone (false). |
| `evidence-log.md:120`, `:146` | applied | "No other criterion ... excludes it" and the mention of rule T are gone. |
| `evidence-log.md:203` | not applicable | Sections 10, 11 and the tables; the examples of this section no longer carry an "only this criterion" sentence, so they need no label. |
| `evidence-log.md:252` | not applicable | Night plan; its result for ex:ruleP is in part 3. |
| `support-audit.md:48` | not applicable (Introduction) | See St2. |
| `support-audit.md:52`, `:388`, `:574` | not applicable (Lean index) | For the index: the rows for ex:ruleP (`G3Rows.n1110_not_hasSDS`) and ex:ruleR (`G3RRows.n884_not_hasSDS`) are in `appendix.tex` now. Rows that change: part 4. |
| `support-audit.md:156`, `:158` | applied | Result 5.1 says "difference set"; Corollary 5.2 is the signed form with its one-line proof; Theorem 5.3 has its proof. |
| `support-audit.md:159` U10 | applied | The opening says "with p ∥ n in groups of order pw with 3 <= w <= p-2" (p ∤ w follows from w < p); Corollary 5.7 states p ∤ w, w >= 3, w + 2 <= p and p ∥ n. |
| `support-audit.md:160` | applied (moved) | The 4ndrxxs sentence left the section; part 3. |
| `support-audit.md:161` | applied | See P0. Lander §4.2 stays as "cf." (the source check's fix line keeps it); Lander's text is not on disk (part 5, point 6). |
| `support-audit.md:162`, `:529` | open | Wilbrink 1985 and Arasu 1987 are not on disk ("secondary only"). They are named in the theorem's heading as the attribution; what is said about them is what Pott says (Prop. 6.3.6 and the remark after it; p. 125). Published form not checked. |
| `support-audit.md:163` | applied | Count removed (part 3). |
| `support-audit.md:164` | applied | The quotient form is Remark 5.4 without "ours" and without "excluded no case that was still open" (part 3). |
| `support-audit.md:165` | applied | The two-line argument stands at the start of 5.2, without the citation of 4ndrxxs. |
| `support-audit.md:166`, `:167`, `:169`, `:171` | applied | Statements and proofs kept (part 2). |
| `support-audit.md:168` | applied | The sentence on (35,15,1) is gone; the index row exists. |
| `support-audit.md:170` | applied | The count is gone (part 3); the search is one sentence after Theorem 5.10. |
| `support-audit.md:172`, `:531` | applied | Arasu–Xiang is no longer cited here (no record opened it); the comparison is with Miller's Theorem 7 only, read in `scratch/r-mcfarland/lit/miller.txt`. "Strictly stronger" is gone (part 5, point 7). |
| `support-audit.md:173` | applied | Both count sentences removed (part 3). |
| `support-audit.md:174` | applied | See evidence log. |
| `support-audit.md:177`, `:178` | applied | Printed precursors cited once after Theorem 5.6; the 4ndrxxs paragraph is in part 3. |
| `support-audit.md:455` | applied for ex:ruleP, ex:ruleR; else not applicable | The two "only it" sentences are gone. |
| `support-audit.md:518` | not applicable | Ebert, Section 9. |
| `support-audit.md:611` | see WP1.21 | |
| `b1-log.md:68` | applied | The pointer for the search is `Appendix~\ref{app:searches}`. |
| `night1-results.md:166` | not applicable to the text | Recorded in part 3. |

## 2. Statements

| Frozen | Old no. | Now | New no. | Change |
|---|---|---|---|---|
| `thm:modq` (Result) | 5.1 | Result `res:modq` (new label), as published, + Corollary `thm:modq` (label kept) | 5.1, 5.2 | Result: Pott's sentence on p. 160 (difference set, nontrivial character into a field of characteristic p, one of the two values is 0). Corollary: the frozen statement; the prime is called p (was q), `\sum_x ψ(x) = 0` is written `ψ(G) = 0`. One-line proof. |
| `thm:wilbrink` (Result with proof) | 5.2 | Theorem (Wilbrink, Arasu; for difference sets), label kept | 5.3 | "2 a multiplier in the sense of Corollary 2.10" is `2 ∈ M(n, exp G)` (the Lean hypothesis: for every prime p ∣ n some f with 2x = p^f x on G). "2k+1 = v or 2k = v+1" is "k = (v-1)/2 or k = (v+1)/2". Proof kept; its last step is displayed as `D + D^(-1) ≡ G - 1 (mod 2)`. |
| quotient form of Wilbrink (unnumbered paragraph) | after 5.2 | Remark `rem:wilbrinkquot` (new label) | 5.4 | See part 5, point 4. |
| slices (run-in definition), `fig:slice` | 5.2 | Definition `def:slice` (new label); the figure is not included | 5.5 | See part 5, point 3. |
| `thm:slice` | 5.3 | Theorem (slice congruences), label kept | 5.6 | Hypothesis `aa^(-1) = n + μG`; conclusion in the group ring, `|V| a_i a_j^(-1) ≡ z_i z_j V (mod p)` (`eq:slice`), and on values as before; the twisted form is "(5.2) with `a_i^(p^f)` in place of `a_i`, f >= 0" (`a_i^(p^f)(y) = a_i(σ^(-1) y)` for σ: y -> p^f y). |
| `cor:ruleP` | 5.4 | Corollary (large primes), label kept | 5.7 | Same hypotheses (p prime, |G| = pw, p ∤ w, w >= 3, w + 2 <= p, p ∥ n). |
| `ex:ruleP` | 5.5 | Example, label kept | 5.8 | (77,45,1) only. |
| `cor:ruleW` | 5.6 | Corollary (slice weights), label kept | 5.9 | Same content; "the weights admissible for a given |z| lie in one class modulo 2p" is "the two congruences determine κ_j modulo 2p from |z_j|". |
| `thm:ruleR` | 5.7 | Theorem (a multiplier theorem for p ∥ n), label kept | 5.10 | Parts (a), (b). Hypotheses restated with Section 2.4's notions; see part 5, point 2. |
| `ex:ruleR` | 5.8 | Example, label kept | 5.11 | Computation kept. |
| `rem:sliceh` | 5.9 | out | - | Part 3. |
| `sec:primeonce-classical`, `sec:slice` | 5.1, 5.2 | labels kept | 5.1, 5.2 | New titles. |

New equation labels: `eq:lift`, `eq:slice`, `eq:sliceab`, `eq:slicezero`, `eq:twovalues`, `eq:ramhyp`.
No statement carries a dagger: all numbered statements of the section are formalized in the printed form
(`IsSDS.charSum_mul_charSum_neg`, `IsSDS.wilbrink_two`, `General.slice_lemma`, `General.slice_lemma_twist`,
`Slice.not_hasSDS_of_large_prime`, `General.slice_weights`, `General.slice_weight_class`, `General.ruleR_multiplier`,
`General.ruleR_slices_fixed`; I read these Lean statements). Result 5.1 is a quoted Result. Remark 5.4:
`IsSDS.w2q`, `IsSDS.w2q_counts` (part 5, point 4).

## 3. Removed from the text, not to be lost

### Credits to non-archival sources (for the Introduction's related work and the sources table)

- Opening (l. 14-16): "Parts of this, found independently, were posted first by 4ndrxxs~\cite{4ndrxxs}; see the end of
  Section~\ref{sec:slice}."
- Start of old 5.2 (l. 62-64), on "p^2 | v would give p | s^2 = n + vλ, so p^2 | s^2 and p^2 | n": "(also~\cite{4ndrxxs})".
- Closing paragraph (l. 189-199), in full: "For difference sets the decomposition of characters at a prime dividing n
  once is in Leung, Ma and Schmidt [leung-ma-schmidt14] and Leung and Schmidt [leung-schmidt, Thm. 4.1], and its
  exclusivity in the unramified case goes back to Wilbrink [wilbrink], Arasu [arasu-wilbrink] and Pott [pott]; we found
  neither the slice lemma nor its consequences in print, also after reading Lander's chapter 4 [lander]. Independently
  of us, 4ndrxxs [4ndrxxs] posted on 28 November 2026, before any of this section was public, Lean proofs, which we have
  not compiled, of three of its parts for signed difference sets on Z_p x V with n = pr, p ∤ r: the case i = j of
  Theorem thm:slice, as p | r Σ_y a_j(y+g) a_j(y) + λ z_j^2, which is equivalent to it since r ≡ -λ|V| (mod p) and
  p ∤ λ; the first statement of Theorem thm:ruleR, with t ≡ q^{f_q} (mod v); and the bound p < |V| for |V| > 1, which
  contains Corollary cor:ruleP and also excludes |V| = 2 and |V| = p - 1, together with p < 2r. With these and case
  analyses they show that for p | v, p ∥ n and n/p <= 30 only the parameters (p, p-1, -1) of Paley's sets, p odd, admit
  a signed difference set."
  Kept in the section from this paragraph: the first half-sentence (Leung-Ma-Schmidt, Leung-Schmidt Thm. 4.1) with
  "see also [Pott, Prop. 6.3.6]".
- The decision on the wording (WP4.5, `completeness-decisions.md:46`): "The slice lemma is ours; its diagonal case was
  posted first, found independently, by 4ndrxxs." En15 adds: the credit line says what is ours (the statement) and
  that rule P was public earlier. Note for the Introduction: by the frozen paragraph, 4ndrxxs's bound p < |V|
  contains Corollary `cor:ruleP`, so the corollary itself (not only the diagonal case) was public first there; the
  first statement of Theorem `thm:ruleR` also.
- Gokanakonda's preprint: the frozen Section 5 does not mention it (no occurrence in `sections/primeonce.tex`); nothing
  was removed. No other source on who had Corollary `cor:ruleP` or its cases first is named in the frozen section.
- Bib key `4ndrxxs` is no longer cited from this section.

### Novelty and "ours" sentences

- Opening: "Ours is the slice lemma (Theorem thm:slice) for a prime p ∥ n that divides v exactly once, where
  McFarland's multiplier theorem does not apply (Corollary thm:mcfarland needs gcd(v,n) = 1), with its three
  consequences: rule P, ...; rule W, ...; and rule R, ...".
- After the proof of Wilbrink's theorem: "this quotient form is ours, and in the table it excluded no case that was
  still open" (computed claim, R90).
- After Theorem thm:ruleR: "on its hypotheses it is strictly stronger than Miller's theorem [miller, Thm. 7] and Arasu
  and Xiang's [arasu-xiang], which need a part n_1 of n that is large against λ (Theorem thm:ramified). It applies
  whenever p ∥ n and p ∥ v, so in infinitely many cases."
- Closing paragraph: "we found neither the slice lemma nor its consequences in print, also after reading Lander's
  chapter 4".
- Before Theorem thm:wilbrink's proof: "The theorem is Wilbrink's for planar difference sets, extended by Arasu; the
  published proofs are for difference sets."

### Counts (for the family table and the criteria table)

- Wilbrink's theorem: "The result settles \zrows{Z82} cases" (14 in `build/numbers.tex`).
- Corollary cor:ruleW with the search: "settles \lrows{G3WRows} cases" (55).
- Theorem thm:ruleR: "Restricting the search of Corollary cor:ruleW to slices fixed by y -> ty settles
  \lrows{G3RRows} cases" (36), "and rule P settles \lrows{G3Rows} cases" (41).
- Opening: "Table tab:reach, in Appendix app:reach, gives the cases each criterion settles and its reach."

### Example provenance (false as printed; evidence log items 8, 9)

- ex:ruleP: "Among the cases the database had settled by a search, the smallest that only rule P excludes is
  (35,15,1) in Z_35 (n = 14, p = 7, w = 5)." False: Rule Q with signs (C91S) and rule T also exclude it.
- The night's result on a replacement (`night1-results.md:166`, E27 `night_q2.tsv`): candidates by v that only
  Corollary cor:ruleP excludes in the matrix: N160 (35,26,5), N264 and N265 (44,35,2), N840 (68,21,4) are excluded by
  the second test (Q2) too; N789 (65,49,23): Q2 excludes it (C73 mode, p = 13; 501 s, 4.4 GB); N785 (65,36,10) in
  Z_65, N839 (68,21,4) in Z_2 x Z_34, N851 (68,55,38) in Z_2 x Z_34: Q2 went over the 6.5 GB cap (454 / 330 / 653 s),
  undecided. So the smallest case that only this corollary excludes would be N785 (65,36,10) in Z_65, if "Q2 not
  decided" counts; no such sentence is printed.
- ex:ruleR: "So rules R and W together settle the case; rule T (Proposition prop:ruleT) also settles it, by a search.
  No other criterion of Table tab:reach excludes it." False: C91S excludes it. The evidence log's replacement: "rules
  R, W, T and Rule Q with signs settle it".

### Lean facts (for the index)

- `IsSDS.wilbrink_two` ("the argument is the one Lean checks"); `IsSDS.w2q`, `IsSDS.w2q_counts` (quotient form, now
  Remark 5.4; rows `not_hasSDS_of_w2qRow`); `General.slice_lemma`, `General.slice_lemma_twist`;
  `General.slice_weights`, `General.slice_weight_class`; `General.ruleR_multiplier`, `General.ruleR_slices_fixed`
  (the comments "% Lean: ..." of the frozen file).
- "The lemma over Z[ζ_h] is not in Lean."

### Remark 5.9 (`rem:sliceh`, "proved on paper"), not printed (Mt7, En2); a possible follow-up

Frozen text: "The slice lemma also holds over Z[ζ_h]. Let a: Z_p x V -> Z[ζ_h] satisfy
Σ_x a(x+g) conj(a(x)) = n[g=0] + μ with p ∥ n and p ∤ h|V|. Then for every prime 𝔭 of Z[ζ_{h|V|}] above p and all i, j,
g, |V| Σ_y a_i(y+g) conj(a_j(y)) ≡ z_i conj(z_j) (mod 𝔭). The proof is the one above with
B_j = Σ_y conj(a_j(y)) ψ(y)^{-1} read modulo 𝔭: the relation Σ_j A_{j+i} B_j = 0 and the Frobenius step hold in every
commutative ring of characteristic p, and both Σ_j A_j and Σ_j B_j vanish only if n ∈ 𝔭^2, which is excluded because p
is unramified in Q(ζ_{h|V|}). One consequence is known: for a group-invariant Butson Hadamard matrix BH(G,h) the slice
sums form a perfect sequence on Z_p, so no such matrix exists when some prime p ∥ |G| is unramified in Q(ζ_h); this
result is public, though not yet reviewed. [Footnote: https://github.com/acprk/butson-hadamard-prime-once (October
2026).] The lemma over Z[ζ_h] is not in Lean."
What is known about it (support audit l. 175-176, 493; I did not read R106 itself): the statement over Z[ζ_h] has a
proof sketch only and survived Review R106 ("S_h SURVIVES"); the Butson consequence is "true but not ours" (R106) and
is cited by a URL footnote only; no Lean declaration exists; it is on the audit's list L of statements to formalize
(estimate 2-3 days).

### Other text removed

- The pointer to the mod-q split (old l. 26-30 and the unnumbered subsection "The reach of the criteria at a prime
  dividing n once", l. 200-205): "As a test it needs a choice of the alternatives and a search; this is the mod-q
  split, Proposition prop:modqsplit in Appendix app:technical"; "It writes the two alternatives of Result thm:modq, for
  the coset sums on a quotient, as congruences modulo q and closes every choice of alternatives by relations that
  hold exactly over Z or by a lattice enumeration." Kept: one closing sentence pointing to `app:technical` (without
  the label `prop:modqsplit`, whose fate is the appendix writer's).
- The search behind Corollary cor:ruleW (l. 134-136): "With a translate of the contraction to Z_p fixed by a
  multiplier (Result thm:kronecker) and a budget for the deviation of each slice (Section sec:method), a search over
  the slice sums whose every leaf fails Corollary cor:ruleW". Kept: one sentence after Theorem 5.10 with the pointer
  to `app:searches`. For the searches appendix: the multiplier-fixed translate of the contraction to Z_p
  (Result `thm:kronecker`) and the bound on κ_j - |z_j|.
- Sentences of orientation without a successor: "it is the one section organized by a hypothesis and not by a
  method" (opening); "Both are published for difference sets and are character arguments, so they hold for signed
  difference sets (Section sec:carryover)" (opening; the pointer to `sec:carryover` is gone from this section);
  "Here 2 ∥ n." (after Wilbrink's statement); "The idea is to cut D into slices along Z_p and compare them in
  characteristic p, where p^2 ∤ n makes the products of their Fourier transforms vanish." (start of old 5.2).
- "(Teichmüller)" in two proofs: replaced by the paragraph "Lifting characters" (`eq:lift`).
- "No positivity enters." after Wilbrink's proof (kept after Theorem 5.10 as "The proof uses no nonnegativity").
- Figure `fig:slice` (part 5, point 3).

## 4. Edits needed in files I could not touch

- `main.tex`: `\input{sections/primeonce}` -> the new file (or move `sections/new/primeonce.tex` over
  `sections/primeonce.tex`); the comment of that line ("the slice lemma, rules P, W, R").
- `refs.bib`: no new entry. Keys cited: `pott`, `lander`, `wilbrink`, `arasu-wilbrink`, `leung-ma-schmidt14`,
  `leung-schmidt`, `gordon`, `miller`. No longer cited from Section 5: `4ndrxxs`, `arasu-xiang`.
- New labels: `res:modq`, `rem:wilbrinkquot`, `def:slice`, and the equation labels of part 2. `drafts/fix-map.tsv`:
  rows for `res:modq` (new Result 5.1), `rem:wilbrinkquot`, `def:slice`; `rem:sliceh` -> dropped (it has no row now).
  Removed label: `fig:slice` (if the figure stays out), `rem:sliceh`.
- References from other files to labels of this section whose kind or text changes:
  (line numbers of the working tree on 2026-12-02, other writers are editing these files)
  `introduction.tex` l. 47 (`thm:slice` for the w <= p-2 criterion -> `cor:ruleP`); `census.tex` l. 56 ("the slice
  lemma with its rules" -> "the slice congruences and their consequences"), l. 239 (`sec:slice`: stays), l. 406
  ("Result~\ref{thm:wilbrink}" -> "Theorem"), l. 417 ("Result~\ref{thm:modq}" -> "Corollary"); `descent.tex` l. 114
  ("here by rule P" -> "by Corollary~\ref{cor:ruleP}"), l. 381 ("Theorem~\ref{thm:ruleR} needs no size condition":
  stays true); `data.tex` l. 36 ("Result~\ref{thm:modq}" -> "Corollary"), l. 41 (row "Slices"); `technical.tex`
  l. 426, 437 ("Result~\ref{thm:modq}" -> "Corollary"); `appendix.tex` (index rows: "Result" -> "Thm." for
  `thm:wilbrink`, "Result" -> "Cor." for `thm:modq`; a row for Remark `rem:wilbrinkquot` with `IsSDS.w2q`,
  `IsSDS.w2q_counts`, to which `not_hasSDS_of_w2qRow` belongs rather than to `thm:wilbrink`).
- `figures/slice.tex`, if the figure is wanted back (one line `\input{figures/slice}` after Definition 5.5): its
  caption says "The slice lemma" and "autocorrelation $n[g=0]+\mu$" (Iverson bracket), and its file comment "the slice
  lemma"; panel (b) uses `c_{ij}(g)`, which the text no longer defines. It reads without colour (hatching and dots).
- Section 7 (`thm:exempt`): Remark 5.4 no longer names Result `thm:exempt`; a pointer back ("so Remark
  `rem:wilbrinkquot` applies under the hypothesis of Result `thm:exempt`") can stand there.
- Theorem `thm:ramified` (Section 7) is referenced forward once, in the paragraph after Theorem 5.10 (not in a proof).

## 5. Points of judgment and doubts

Check tool, last run: `built: build/fix-primeonce/section.pdf, 5 pages, 2184 words, 0 overfull lines` (no finding of
the mechanical rules; the fifth page holds 38 lines of text). Pages read as PNG: displays fit, no overfull line.

1. **Length: 2,184 words against about 1,700 (frozen 2,257).** About 520 words of the frozen text left (Remark 5.9, the
   credit paragraph, the reach subsection, counts, provenance); about 440 came in: Result 5.1 beside Corollary 5.2,
   Definition 5.5, every named statement restating its hypotheses, the paragraph "Lifting characters", displayed key
   equations, part (b) of Theorem 5.10 proved in steps. The statements and proofs alone are about 1,500 words (frozen:
   about 1,150, with all formulas in the line). What would have to go to reach 1,700, in the order I would cut:
   Remark 5.4 (80 words; to Appendix A or out); the paragraph on the search after Theorem 5.10 (55; to the searches
   appendix); the comparison with Miller (45); the formula on values inside Theorem 5.6 (22; the proof ends with it);
   Example 5.8 (29); the sentence on Leung-Ma-Schmidt and Leung-Schmidt (29); the closing pointer (26); and
   "Lifting characters" folded back into the two proofs as "(Teichmüller)" (about 40 net). That gives about 1,850;
   below that only un-displaying equations or shortening proof steps would help, which the order excludes.
2. **Theorem 5.10's hypotheses are restated, logically equivalent to the frozen ones.** Frozen: t prime to p|V|,
   t ≡ 1 (mod p), ty = p^f y on V, and for every prime q ≠ p dividing n: q prime to p|V| and tx = q^{f_q} x on
   Z_p x V. Printed: gcd(n, |V|) = 1; t prime to |G|; t ≡ 1 (mod p); t ≡ p^f (mod exp V) for some f >= 0;
   t ∈ M(n/p, exp G). Equivalence: "ty = p^f y for all y in V" is t ≡ p^f (mod exp V); the primes q ≠ p dividing n are
   the primes dividing n/p (as p ∥ n); "q prime to p|V| for all of them" is gcd(n, |V|) = 1 (as p ∤ |V|);
   "tx = q^f x on G" is t ≡ q^f (mod exp G). The frozen "n ≠ 0" is dropped because p ∥ n implies it (p^2 divides 0);
   the proof says "n = 0, which is excluded". The conclusion "a(x) = a(tx - g) for some g" is "t is a multiplier of
   a" (Definition 2.8: a^(t) = [g]a); "one translate of a along V has every slice fixed by y -> ty, for all such t at
   once" is part (b). Lean has t a natural number; the printed "integer t" adds nothing (a^(t) depends on t modulo
   exp G). If a literal copy of the frozen hypotheses is preferred, only the display (5.6) and "gcd(n,|V|) = 1" change.
3. **The figure is not included.** A specialist needs no picture for "the restriction of a to the coset {i} x V";
   the model papers have none of this kind; Cv21 dropped Figure 1 for the same reason; and its caption cannot be used
   as it is (part 4). It reads in grey. Putting it back is one line.
4. **Remark 5.4 (the quotient form of Wilbrink's theorem) is kept, with its hypothesis in another form.** Frozen:
   "on a quotient H of odd order prime to n on which 2 is a multiplier in the sense of Result thm:exempt". Result
   `thm:exempt` is now in Section 7, so the remark says "if some translate of a is fixed by 2, as Corollary 2.11 gives
   for 2 ∈ M(n, exp H)". This is the hypothesis of the Lean core lemma (`WilbrinkQuot.two_dvd_add_neg_sub_one`: a
   fixed by doubling); `IsSDS.w2q` and `IsSDS.w2q_counts` have the hypothesis of `thm:exempt` (2 a power of p on H, or
   p self-conjugate with even valuation), which implies it by that Result. So the remark is as general as the core
   and names only the Section 2 case. The remark adds "n ≡ 2 (mod 4)" (the frozen sentence left it to the context)
   and writes "ω ≤ n+λc ≡ ω (mod 4)" as two relations. Lean's further count (for odd c: |H| - ω ≤ v - k) was not in
   the frozen text and is not printed. A remark has no dagger.
5. **Result 5.1 is a sentence of Pott's running text, not a numbered statement.** Read in
   `scratch/lit-p2/pott-1995.pdf`, §6.3, pp. 159-160: "all characters are from the abelian group G into a field of
   characteristic p that contains 'enough' roots of unity. The prime p divides the order n of the difference set under
   consideration. The standard equation DD^(-1) = n + λG in Z[G] shows that at least one of the character values χ(D)
   or χ(D^(-1)) is 0 for non-principal characters χ (using χ(G) = 0)." The Result prints this with ψ for χ and
   "nontrivial" for "non-principal"; "contains enough roots of unity" is left out (the statement holds for every
   field of characteristic p). Corollary 5.2 keeps the frozen hypothesis ψ(G) = 0, which also covers ψ = 1 when
   p | v.
6. **Published forms not checked** (sources not on disk): Wilbrink 1985 and Arasu 1987 (named in the heading of
   Theorem 5.3 as the attribution; the two sentences about them rest on Pott: Prop. 6.3.6 with "Under this assumption
   [n ≡ 2 mod 4], the theorem above is already in Arasu [2]", pp. 164-165, and p. 125 on Wilbrink and planar
   difference sets); Lander §4.2 (kept as "cf." because the source check's fix line keeps it; the file on disk is
   front matter only); Leung-Ma-Schmidt 2014 and Leung-Schmidt 2005, Thm. 4.1 (the frozen wording "the decomposition
   of the characters at a prime dividing n exactly once" is kept; I could not check what Theorem 4.1 states);
   Gordon's Theorem 5.1 is cited as in Section 2 (read there). Miller's Theorem 7 was read
   (`scratch/r-mcfarland/lit/miller.txt`, l. 510-522): t ≡ p^{j_p} (mod v/p^{ν_p(v)}) or p self-conjugate for the
   primes of a divisor n_1 of n, and n_1/gcd(n_1,v) > λ or a gcd condition with the function M~.
7. **The comparison with Miller is reworded.** Frozen: "on its hypotheses it is strictly stronger than Miller's theorem
   and Arasu and Xiang's, which need a part n_1 of n that is large against λ". Printed: Miller's theorem "also allows
   primes dividing gcd(v,n), for a divisor n_1 of n with n_1/gcd(n_1,v) > λ or under a coprimality condition of
   McFarland's type; Theorem 5.10 needs neither, but it needs t ≡ 1 (mod p)". Reasons: Miller's theorem has the
   second alternative; it has no condition on t modulo p; "strictly stronger" is a priority-style claim; Arasu-Xiang
   was not opened. "It applies whenever p ∥ n and p ∥ v, so in infinitely many cases" is gone (part 3).
8. **Proofs: what changed in form.** (i) The lift of a character from characteristic p ("Teichmüller" in the frozen
   proofs) is set up once, with F = Z[ζ_e]/𝔭 chosen (the frozen proofs take any field of characteristic p with the
   roots of unity; the choice loses nothing). (ii) In the proof of Theorem 5.6 the relation Σ_j A_{j+i} B_j = 0 is
   obtained by applying the ring homomorphism [(i,y)] -> ψ(y)[i] to aa^(-1) = n + μG (the frozen text expands the
   double sum; same computation), and the general exponent f is carried through the last step, so the first claim is
   f = 0. (iii) Wilbrink: the Fourier inversion step is displayed as D + D^(-1) ≡ G - 1 (mod 2) (Pott's form); the
   translate is called D again. (iv) Corollary 5.7: the last step is displayed as D_j D_j^(-1) = p + (κ_j - p)V.
   (v) Theorem 5.10: "W W^(-1) = n^2" is stated as the reason for (W/n)(W/n)^(-1) = 1 (checked: it follows from
   aa^(-1) = n + μG and the coefficient sum squared = n + μ|G|); part (b) spells out the frozen sentence "the V-part
   of g is 0 for every t, and the Z_p-part too". Each converted formula was re-derived; I found no error in the frozen
   statements or proofs.
9. **Corollary 5.7 keeps "p ∤ w"** although w + 2 <= p implies it; the frozen statement and Lean have it.
10. **The search sentence** (after Theorem 5.10) describes the test as the frozen text and the appendix row "Slices:
    slice-weight search over t-fixed contractions" do; I did not read the search code. If it says too much, it can be
    cut to the pointer.
11. **Theorem 5.3's hypothesis** "2 ∈ M(n, exp G)" is what Lean has (for every prime p | n some f with 2x = p^f x on G);
    the frozen "2 a multiplier in the sense of Corollary 2.10" meant this.
12. **The refuter pass on the written-out proof of Wilbrink's theorem (WP1.21) is still open**; not a writer's task.

## Added by the main session at integration (2026-12-02)

- Cut from the section (search method, belongs to the searches appendix): "As tests, Corollary~\ref{cor:ruleW} and Theorem~\ref{thm:ruleR} are applied in a search over the candidates $(z_j)$ for the contraction of $D$ to $\mathbb{Z}_p$ (Appendix~\ref{app:searches}): a candidate is discarded if it admits no weights $\kappa_j$ with sum $k$ as in Corollary~\ref{cor:ruleW}, where under Theorem~\ref{thm:ruleR}(b) the slices are fixed by $y\mapsto ty$."
- The figure `figures/slice` stays out (the writer's judgment 2); the user is told.
- The mathematics was read line by line against the frozen statements: Theorem 5.3, Remark 5.4, Theorem 5.6,
  Corollaries 5.7 and 5.9, Theorem 5.10 with the restated hypotheses (equivalent to the frozen ones), both examples.


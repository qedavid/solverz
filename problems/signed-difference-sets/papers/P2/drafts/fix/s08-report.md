# Report s08: Section 8, Combining several quotients

Output: `sections/new/lines.tex` (2026-12-02). Frozen text: `sections/lines.tex` (2,329 words) and Remark `rem:c7c49`
in `sections/census.tex` (l. 456-474). Old numbers below are those of `build/main-pre-fix.pdf`.
Check tool, last run: `built: build/fix-lines/section.pdf, 9 pages, 3757 words, 0 overfull lines`; no finding of the
mechanical rules, no duplicate label. All undefined references in the log are labels of other files that exist
(`thm:ma`, `lem:square`, `lem:contraction`, `thm:block`, `thm:rigid`, `res:selfconjvalue`, `res:mcfarland`,
`thm:contracted`, `sec:setsfound`, `app:searches`, `app:technical`, `prop:join2`, `prop:oddfibre`) and citations.
Pages looked at (70 dpi): no overfull line, displays fit, the figure sits on page 2.

## 1. Items of `items-s08.md`

| Item | Mark | What was done |
|---|---|---|
| `review-decisions.md:8` St7 | applied (the part of this section) | `rem:c7c49` is Proposition† 8.6 with a full proof in 8.1 (part 2, part 5 point 1). Theorem 9.4, Result 9.1, Remark 9.2: other sections. |
| `review-decisions.md:11` Mt10 | applied | The proof of Theorem 8.5 uses Theorem `thm:block` of Section 4.2 in its new form (`pa - S = η p^a (P - p)[h_0]`, here `j = 1`, `K = V`, `a = 1`); no reference to the appendix. |
| `review-decisions.md:12` En2 | applied | No "proved on paper", no "not in Lean", no Lean name. Daggers: Theorem 8.5 (`theoremd`), Proposition 8.6 (`propositiond`). |
| `review-decisions.md:13` En3 | applied, two published forms not checked | 7.1/7.2 -> Result `res:ils` + Corollary `thm:ils`; 7.6/7.7 -> Result `res:tan` + Corollary `thm:tan`. Tan's statements were read in `reviews/R56/tan2018.txt`; Iiams-Liebler-Smith and Iiams are not on disk (part 5 point 3). |
| `review-decisions.md:20` St5 | not applicable | Sections 6 and 7. This section is number 8 after the split. |
| `structure-review.md:29` St1 | not applicable | Whole paper. |
| `structure-review.md:33` St5 | not applicable | Sections 6, 7. |
| `structure-review.md:35` St7 | applied | As above. |
| `structure-review.md:50` Hd2 | applied | The unnumbered subsection "The reach of the line and channel criteria" is gone; one closing sentence points to Appendix `app:technical` (its content: part 3). |
| `structure-review.md:51` Hd3 | applied | "Joins" is `\paragraph{Joining channels.}` (one paragraph with (8.8)) in 8.2. |
| `structure-review.md:54` Hd6 | applied | Titles: "Combining several quotients"; 8.1 "Line sums on Z_p^2"; 8.2 "Twisted contractions and Tan's multiplier theorem". |
| `structure-review.md:66` Mt3 | not applicable | Old 9.3. For it: the sentence on `johnson-sds` of `rem:c7c49` is in part 3. |
| `structure-review.md:73` Mt10 | applied | See above. |
| `structure-review.md:88` Ap3 | not applicable | Tables appendix. |
| `structure-review.md:104` En2 | applied | See above. |
| `structure-review.md:105` En3 | applied | See above. The headings no longer say "proved in". |
| `structure-review.md:106` En4 | applied | Theorem 8.3: "s = pq an integer with s^2 = k + λ(v-1)" is replaced by "1 + λc = q^2 for an integer q >= 0" (equivalent, part 2). Theorem 8.10: the primitive root t is no longer a hypothesis (it always exists; part 5 point 5). |
| `structure-review.md:109` En7 | applied | Theorem 8.10's heading is "(the channel of order p on a cyclic group)"; the credit to Arasu and Ma stands once, after the proof. |
| `structure-review.md:112` En10 | applied (9.3) | Remark 9.3 is a Proposition with its proof; its priority and status sentences are in part 3. |
| `structure-review.md:113` En11 | applied | The sentences "Lean has the counts of forms only as the hypothesis" (7.2), "Lean proves the fibre relations with the maps ψ_L and the inversion identity of the case as hypotheses" (after 7.5) and "Lean states the existence of X_0 and A" (7.9) are gone; what is formalized is in part 2. |
| `structure-review.md:168` Cv23 | applied for this section | The opening and closing no longer repeat the two stock sentences; nothing of the list is said twice here. |
| `structure-review.md:177` Cv27 | applied | Defined at first use: line, line tomography, owns (in the proof of 8.5), channel (Definition 8.7), join. "Complete test", "dies", "the box", "kernel" (Lean's) do not occur; "kernel" is only the kernel of a homomorphism. |
| `structure-review.md:187` Cv32 | applied | Definition 8.7: "We call the twisted contractions of D its channels"; no "Tan's channels". "Line tomography", "owns", "join" are introduced with "we call" / "we say". The Introduction's "Tan's channels" (l. 34) is another file (part 4). |
| `structure-review.md:197` Cv37 | open | 3,757 words (9 pages alone, with the figure) against about 2,300 plus the new proof (the proposition with its lead-in and closing paragraph is 780 words); part 5 point 8 lists the cuts. |
| `structure-review.md:205` Vo3 | applied | No "is ours", no "it settles N cases"; one example (8.4); the credit sentences differ in place and form. |
| `structure-review.md:210` Vo8 | applied | No non-archival source is cited (`johnson-sds` removed, part 3). |
| `structure-review.md:238` | not applicable | Introduction. |
| `structure-review.md:244` | not applicable | Section 7. |
| `structure-review.md:246` | not applicable | Section 9. |
| `completeness-decisions.md:3` WP1.1 | applied (comment) | The source comment of Corollary `thm:ils` is `% C40, C41, C43` (no C42), as in the frozen file. Proposition `prop:klein` is the appendix's. |
| `completeness-decisions.md:11` WP1.9 | applied in part | After the proof of 8.6: "In Z_7^3 there are signed difference sets with n = 196, with parameters (343,199,3) and (343,247,51) (Section `sec:setsfound`), so no condition on the quotient Z_7^2 alone gives the proposition." The two sets are N31880 and N31994 in `data/cases.tsv` (`exists`) and in Table `tab:credits`. "Not counted" is not said (counts leave the text); the pointer from the open-problems section is part 4. |
| `completeness-decisions.md:24` WP1.21 | applied (its part here) | "thm:lineblocks forward reference": gone (Theorem `thm:block` is in 4.2). The other parts are other sections. |
| `support-audit.md:52` | not applicable (Lean index) | For the index: the rows of this section and their changes are in part 4. |
| `support-audit.md:235` | not applicable | Table header. |
| `support-audit.md:237` | applied | The opening no longer says where the two results were published; the Result headings and one sentence after each say it ("published for the contraction of a difference set", "Tan proves this for group invariant weighing matrices"). |
| `support-audit.md:238` | applied | Result 8.1 + Corollary 8.2 (part 2). |
| `support-audit.md:240` | applied | Count removed (part 3). |
| `support-audit.md:241` | applied | Theorem 8.3, statement and proof kept (part 2). |
| `support-audit.md:242` | applied | "p | s always" is now the sentence before the theorem (s^2 = p^2(1 + λc)); Turyn's Lemma 3 cited once; "the bound and the signed form are ours" and the count removed (part 3). |
| `support-audit.md:243` | applied | Example 8.4. The unprinted check is now a checkable sentence: the vector (17,...,17,10) "satisfies all conditions of Result `lem:contraction` on Z_7" (I checked: sum 112, square sum 1834 = 49 + 85·21, autocorrelation 1785 off 0, entries at most 21, Σ|a| = 112 <= 134 with even difference). The index row for `ex:tomosq` is part 4. |
| `support-audit.md:244` | applied | Theorem 8.5 carries the dagger; part 2 says what is formalized. |
| `support-audit.md:245` | applied | "This is the method of Turyn and Ma in the form of Ma and Schmidt [ma-schmidt, Thm. 3.2], for signed coefficients"; "the classification and the list are ours" and the count removed (part 3). See part 5 point 7 on the bib key. |
| `support-audit.md:246` | applied | McFarland 1989 is no longer cited (nobody has read it); the sentence cites `ils` only (part 3, part 5 point 7). |
| `support-audit.md:247` | applied | Result 8.8 + Corollary 8.9. |
| `support-audit.md:249` | applied | Count removed (part 3). |
| `support-audit.md:250` | applied | Theorem 8.10, statement kept, proof written out (part 2, part 5 point 4). |
| `support-audit.md:251` | applied | Remark 7.9 is the credit sentence after the proof of 8.10; "Lean states existence only" removed (part 2). |
| `support-audit.md:252` | applied | The sentence on the X_0 search stays without its count (part 3). |
| `support-audit.md:253` | applied | (8.8) `eq:join` with its paragraph; "all ours as complete tests" removed (part 3). WP1.1 and WP1.4 are the appendix's. |
| `support-audit.md:254` | applied | The reach paragraph is one closing sentence. |
| `support-audit.md:303` | applied for WP1.9 | See WP1.9. The other items are other sections. |
| `support-audit.md:343` | applied | Proposition† 8.6; "proved on paper", "not counted", the search date and the Johnson sentence are in part 3. |
| `support-audit.md:360` | applied for this section | Both statements that are formalized in a weaker or other form than printed, or not at all, carry the dagger (8.5, 8.6). |
| `support-audit.md:388` | not applicable (Lean index) | Part 4. |
| `support-audit.md:491` | not applicable to the text | The Lean plan for C112 (1,200-2,000 lines) stays in the claim file; the open-problems item (`problems.tex` l. 40) must now say "Proposition" (part 4). |
| `support-audit.md:571` | applied | See `:244`. |
| `support-audit.md:574` | not applicable (Lean index) | Part 4. |
| `support-audit.md:599` | applied in part | See WP1.9. |
| `b1-log.md:36` | applied | No `% C42` on `thm:ils`. |
| `b1-log.md:50` | not applicable | Sieve labels. For it: the labels `thm:ils`, `thm:tomosq`, `thm:lineblocks`, `thm:tan`, `thm:signedam` are kept. |
| `b1-log.md:68` | applied | Both pointers "the search" go to `Appendix~\ref{app:searches}`. `prop:klein` and `ex:twist` are not named in the closing sentence (it names kinds, and the range `prop:join2`-`prop:oddfibre`). |

## 2. Statements

| Frozen | Old no. | Now | New no. | Change, and what is formalized |
|---|---|---|---|---|
| `rem:ils` (remark "proved in") | 7.2 | Result `res:ils` (new label) "the inversion formula; see [ils, §2], [iiams, §2]" | 8.1 | The remark's formula, stated for an element a of Z[Z_p^r] with coefficient sum s and the subgroups U of index p (the kernels of the remark's forms f; the remark's y_f(f(q)) is the sum of a over q + ker f). No dagger: formalized in the form of the Corollary. Published form not checked. |
| `thm:ils` (Result) | 7.1 | Corollary (the form we use), label kept | 8.2 | The frozen statement (π: G -> Q, f_1..f_N, α, Q_0), the point called g (was q), y_i and Z written as sums. A two-line proof (count the i with f_i(π(x) - g) = 0). Lean: `TomographyFlat.sum_contract_flat` (it has α <= N as a hypothesis, needed only for its natural-number subtraction); the case r = 2 on a quotient is (8.1) `eq:linesum`, Lean `Tomography.sum_contract_linesQ` (`sum_contract_lines` for G = Z_p^2). |
| line tomography (running text), `fig:lines` | 7.1 | running text with (8.1) `eq:linesum` (new label); the figure is kept | - | W is called a (W is (2.6) of Section 2); Y_j is Y_L. |
| `thm:tomosq` | 7.3 | Theorem (line sums at n = p^2), label kept | 8.3 | Hypothesis "s = pq an integer with s^2 = k + λ(v-1)" -> "1 + λc = q^2 for an integer q >= 0" (given n = p^2, s^2 = p^2(1 + λc); a negative q never satisfies cp < q + p - 1, so the two forms are equivalent). Proof kept step by step. Lean: `Tomography.not_hasSDS_sq` (hypotheses s, q integers with s·s = k + λ(cp^2 - 1), s = pq). |
| `ex:tomosq` | 7.4 | Example, label kept | 8.4 | "s = 112 = 7·16" -> "1 + λc = 16^2, so q = 16"; "meets every condition on Z_7" -> "satisfy all conditions of Result `lem:contraction` on Z_7". |
| `thm:lineblocks` | 7.5 | Theorem† (line blocks), `theoremd`, label kept | 8.5 | Statement kept (Iverson bracket -> δ_{y,y_0}; "the sum of D over Z_q^2 × {y} is qΔ_y" is now a conclusion in words). Proof rewritten on Theorem `thm:block` (new form) with the character values of each fibre and the inversion formula displayed. **Formalized**: `LineBlocks.IsSDS.fibreTypes` proves the relations for any G with a surjection ρ: G -> V, |G| = q^2|V|, q odd, q^i x = -x on V, **taking as hypotheses** the q + 1 maps ψ_j: G -> Z_q × V over ρ (surjective), the identity `bracket cls y = q^2·[y = 0]` on ker ρ (the inversion identity of the lines), and `CycloFacts q 1`; its conclusion has, in addition to the printed relations, the conditions `FreeOk`/`OwnOk` (the conditions of the paragraph after the proof). `FibreBlock.IsSDS.rigid_fibres` proves Δ_y = b + ε δ_{y,y_0} without such hypotheses. The printed theorem (G = Z_q^2 × V, no maps given) is therefore not what is formalized; the rows use `LineBlocks.not_hasSDS_data`, where the maps are data checked by `decide`. |
| sentences after 7.5 | - | one paragraph after the proof | - | The type conditions in words; credit to Ma-Schmidt; the congruence of parallel line sums with `ils` only. |
| `rem:c7c49` (remark, census) | 9.3 | Proposition† (`propositiond`), label kept, with a full proof | 8.6 | Statement: "There is no signed difference set with n = 196 in Z_7 × Z_49." Not formalized. Proof: part 5 point 1. |
| channel (running text) | 7.2 | Definition `def:channel` (new label) and (8.6) `eq:channel` (new label) | 8.7 | From `rem:tan`: ψ: G -> H, a homomorphism ρ: G -> Z_d nontrivial on ker ψ (the frozen ε; u' is d), X in Z[ζ_d][H], XX^(-1) = n. |
| `rem:tan` (remark "proved in") | 7.7 | Result `res:tan` (new label), Tan [Lemma 3.3, Thm. 3.4] as published | 8.8 | (a) Lemma 3.3, (b) Theorem 3.4 with Definition 3.1 unfolded. Tan's G, u, v = lcm(u, exp G) are H, d, m. No dagger (formalized in the form of the Corollary). |
| `thm:tan` (Result) | 7.6 | Corollary (the form we use), label kept | 8.9 | The frozen statement ("T a unit modulo u" -> "an integer prime to u"; "period u/p" written C(x + u/p) = C(x)). A proof from the Result (new). Lean: `IsSDS.exists_channel_twist` (no hypothesis p ∤ w, as printed) and `IsSDS.exists_channel_shift` (u = pr). |
| `thm:signedam` | 7.8 | Theorem (the channel of order p on a cyclic group), label kept | 8.10 | Hypotheses and conclusions kept, except: the primitive root t is chosen in the proof (part 5 point 5); "|X_0| <= 2" stands under "In particular". Lean: `ArasuMa.exists_x0_of_a1Base` (existence of X_0, A with the three relations, t part of the certificate), `ArasuMa.two_mul_sub_le` (the bound for p >= 10). The shape D = PA + X_0 of a translate is shown in the proof, not stated (it is not formalized). |
| `rem:arasuma` | 7.9 | running text (credit sentence after the proof of 8.10) | - | The label `rem:arasuma` is gone; no other file refers to it (grep over `sections/`, `figures/`, `main.tex`). |
| `eq:join` | (7.1) | (8.8), label kept | - | X_τ written as an element of Z[V]; τ = χ_0 for the trivial character. |
| `sec:family7`, `sec:lines`, `sec:channels` | 7, 7.1, 7.2 | labels kept | 8, 8.1, 8.2 | New titles. |
| "The reach of ..." (unnumbered) | - | one closing sentence | - | Part 3. |

New labels: `res:ils`, `res:tan`, `def:channel`, `eq:linesum`, `eq:channel`, `eq:amtwist`, `eq:c7c49value`,
`eq:c7c49inv`, `eq:c7c49T`, `eq:c7c49count`. Dropped labels: `rem:ils`, `rem:tan` (map: dropped), `rem:arasuma`.
Daggers: Theorem 8.5, Proposition 8.6.

## 3. Removed from the text, not to be lost

### Counts (for the family table and the criteria table)

- Line tomography as a search: "it settles \zrows{Z44}+\zrows{Z90} cases" (264 + 12).
- Theorem `thm:tomosq`: "It settles \lrows{TomographySquareRows} cases" (15).
- Theorem `thm:lineblocks`: "It settles \lrows{LineBlockRows} cases" (75).
- Tan's theorem with listed channels: "settles \zrows{Z91}+\zrows{Z98} cases" (21 + 2).
- The X_0 search of Theorem `thm:signedam`: "a search over such X_0 finds none in \zrows{Z94} cases" (6).
- `rem:c7c49`: "This covers the \sevenFortyNineCases{} open cases with n = 196 on this group" (7: N31881, N31890,
  N31908, N31956, N31995, N32046, N32097) and "The \sevenFortyNineCases{} cases stay open here until Lean has the
  proof" (the rule that a daggered result settles no case; Section 10 or the Introduction's convention has to say it).
- Opening: "Table tab:reach, in Appendix app:reach, gives the cases each criterion settles and its reach."

### Credits to non-archival sources and priority (for the Introduction and the sources table)

- `rem:c7c49`: "\cite{johnson-sds} claims all \sevenFortyNineJohnsonClaim{} as excluded, with no public evidence."
- `rem:c7c49`: "We found the argument in no source (searched 30 November 2026); its ingredients are classical, Turyn's
  ideal argument with Kronecker's theorem and Schmidt's field descent [schmidt-lnm], and the counting on the lines and
  the statement for signed difference sets are ours." Kept: "Its first two steps are Turyn's ideal argument with
  Kronecker's theorem, as in Schmidt's field descent [schmidt-lnm]."
- Bib key `johnson-sds` is no longer cited from this text.

### Novelty and "ours" sentences

- Opening: "Both results are published, the identity for difference sets and the channel theorem for weighing
  matrices; the identity is linear in D and the channel theorem is a character argument, so both hold for signed
  difference sets (Section sec:carryover). Ours are the use of the identity as a search over all lines, which we call
  line tomography, its closed form at n = p^2 (Theorem thm:tomosq), the line blocks (Theorem thm:lineblocks), the
  signed form of Arasu and Ma's theorem on the channel of order p (Theorem thm:signedam), and the joins of several
  channels as complete tests."
- After `thm:tomosq`: "the bound and the signed form are ours."
- After `thm:lineblocks`: "the classification and the list are ours."
- `rem:arasuma`: "Theorem thm:signedam holds for every λ; its sign step uses the two extra conditions, and the count
  and the bound on λ are ours." Kept: "For λ ≠ 0 our determination of the sign and of the shift uses the two
  conditions."
- Joins: "we use it in five forms, ..., all ours as complete tests."

### Lean facts (for the index, Appendix A)

- `rem:ils`: "Lean has the counts of forms only as the hypothesis of Result thm:ils, and the case r = 2,
  G = Z_p^2 also on its own."
- After `thm:lineblocks`: "Lean proves the fibre relations with the maps ψ_L and the inversion identity of the case as
  hypotheses, and the form of Δ by Theorem thm:rigid." (In full: part 2.)
- `rem:arasuma`: "Lean states the existence of X_0 and A, not the shape of the translate that the proof gives."
- `rem:c7c49`: "proved on paper"; claim C112, review R116; the Lean route is in the claim file.

### Other text

- McFarland 1989 as a source of the congruence of parallel line sums ("For difference sets the congruence of
  parallel line sums is McFarland's [mcfarland89] and Iiams, Liebler and Smith's [ils]"): the citation of
  `mcfarland89` is removed because no record shows that it was read (`support-audit.md:246`).
- `rem:tan`'s second half: "A function on Z_u has period u/p exactly when it vanishes under the characters whose
  order is divisible by p^{b+1}; so Result thm:tan says that x -> a(Tx) has the values εχ(x_0)χ(a) under those
  characters χ, which for p ∤ w are the characters of the channels with u' = p^{b+1}, H = Z_w and ψ, ε the
  projections." Replaced by the proof of Corollary 8.9. (Its first clause is exact only for p ∤ w: for p | w a
  function of period u/p vanishes under the characters that are nontrivial on the subgroup of order p, whose orders
  are divisible by the full power of p in u.)
- The reach paragraph, in full: "Table tab:reach lists the criteria of this section and, below them, the special
  criteria of this family, which are in Appendix app:technical. On the lines of Z_p^2 × V: a count of the fibres of
  Z_3^2 × V by their sums (Theorem thm:z3z3), a pigeonhole on the fibres that own the lines (ownership, Proposition
  prop:ownership), and the signs of the lines (rule D, Proposition prop:ruleD). On the channels of a quotient
  Z_p × Z_r: the centre dichotomy (Theorem thm:dichotomy), by which a translate of the contraction is fixed by a
  multiplier of its channels or its contraction to Z_r is constant modulo p, and rule T (Proposition prop:ruleT), a
  test that needs no list of channels. The five joins are those for a kernel of order 2 (Proposition prop:join2), for
  a kernel Z_2^2 (Proposition prop:join4) and for kernels of order 8 (Proposition prop:join8), the halved join
  (Proposition prop:halvedjoin) and the odd-fibre split (Proposition prop:oddfibre). Two further criteria concern the
  channels over a 2-group (Proposition prop:twoadic) and the groups Z_2 × V (the spike rule, Proposition
  prop:spike)." The closing sentence names the kinds and one label range only.
- Before `thm:signedam`: "a channel test on Z_p × Z_r that needs no list is Proposition prop:ruleT" (now in the
  closing sentence, without the label).
- C115 (the extension of Theorem 8.10 to a non-cyclic group, review R127, five cases, not formalized): the item list
  has no decided wording, so nothing is printed. For a later decision, a possible sentence after the credit: "The
  argument extends to the groups Z_p × H with p ∤ |H| and gcd(n, |H|) = 1."

## 4. Edits needed in files I may not touch

- `sections/census.tex`: delete Remark `rem:c7c49` (l. 456-474, from `\begin{remark}[$\mathbb{Z}_7\times...` to its
  `\end{remark}`); the label now lives in `sections/new/lines.tex`. The sentence before it (l. 448-449) refers to
  "Result~\ref{thm:ils}": now "Corollary~\ref{thm:ils}" or "\eqref{eq:linesum}"; l. 412 likewise. The macros
  `\sevenFortyNine...` are no longer used by this section.
- `sections/problems.tex` l. 40: "Remark~\ref{rem:c7c49} in Lean" -> "Proposition~\ref{rem:c7c49} in Lean"; WP1.9
  asks for a pointer from the twins problem to the proposition (the Z_7 × Z_49 counterparts of the Z_7^3 sets with
  (343,199,3) and (343,247,51) do not exist).
- Kind words: "Result~\ref{thm:ils}" -> "Corollary~\ref{thm:ils}" (`census.tex` 412, 448; `technical.tex` 719, 747,
  754; `data.tex` 38; `appendix.tex` 80); "Result~\ref{thm:tan}" -> "Corollary~\ref{thm:tan}" (`technical.tex` 771,
  798, 809, 892, 912, 919; `data.tex` 39; `appendix.tex` 84). `technical.tex` 919 and the join paragraph of the
  frozen section name "Corollary~\ref{thm:mcfarland}" for the contraction to V; the new text has
  `thm:contracted` (part 5 point 6).
- `sections/introduction.tex` l. 34: "Tan's channels" -> "Tan's multiplier theorem for twisted contractions"
  (Cv32). The Introduction (C11) needs the related-work and "what is new" material of part 3.
- `figures/lines.tex`, caption: "the $p+1$ line contractions $Y_j$" -> "$Y_L$", "$\sum_jY_j = s+p\,W$" ->
  "$\sum_LY_L = s+p\,a$" (`eq:linesum`); "line tomography" is defined in 8.1, so it can stay.
- Lean index (`sections/appendix.tex` l. 80-85): the row of `thm:ils` is a Corollary (and Result `res:ils` in its
  form); `thm:tan` is a Corollary (Result `res:tan` in its form); `thm:lineblocks` carries the dagger with the note of
  part 2; `rem:c7c49` has no row (dagger); rows could be added for `eq:linesum`
  (`Tomography.sum_contract_linesQ`). `ex:tomosq`: `TomographySquareRows.N5091.not_hasSDS` (row exists, l. 82).
- `sections/constructions.tex` l. 308 uses "channel join ... the join~\eqref{eq:join}": consistent with the new
  definition ("We call this test a join of the channels").
- Bibliography: no new entry. `pott` is cited with `[Result~1.2.7]` (new place), `tan` with `[Lemma~3.3, Thm.~3.4]`.
  `mcfarland89` and `johnson-sds` are no longer cited from this section; `iiams` stays in the heading of Result 8.1.
- `drafts/fix-map.tsv`: `rem:arasuma` -> running text; new labels as in part 2.
- Scratch: `scratch/s08w/c7c49_check.py` (my check of the proposition's formulas), `scratch/s08w/pott.txt`
  (`pdftotext` of `scratch/lit-p2/pott-1995.pdf`, to find Result 1.2.7).

## 5. Points of judgment and doubts

1. **The proof of Proposition 8.6, step by step.** Written from `claims/C112.md`, `reviews/R116.md` and
   `scratch/twins/notes.md` (l. 134-157); every step re-derived, the formulas of Step 2 and the uniqueness in Step 5
   checked numerically (`scratch/s08w/c7c49_check.py`, 1 s). I found no gap.
   - Step 1 (χ(D) = 7εuζ^j, u in {2, β^2, β̄^2}, for χ of order 49): complete. Uses the factorizations of 7 and 2 in
     Z[ζ_49] (cited: Pott, Result 1.2.7, read in the PDF: (a) (p) = (1 - ζ)^φ for a prime power, (b) g = φ(w)/f
     distinct primes), β = -(ω + ω^2 + ω^4) with β + β̄ = 1, ββ̄ = 2, and Kronecker (Result `res:selfconjvalue`). The
     frozen sketch writes β = (1 + √-7)/2; mine is the same number for one of the two choices of ω, written without the
     square root. Only the characters of order 49 need the form; those of order 7 are used through |χ(D)|^2 = 196.
   - Step 2 (Fourier inversion, (8.3), the three patterns T_a and (8.4)): complete; the trace formula and the patterns
     (12,-2^6), (-9,5,5,-2,5,-2,-2), (-9,-2,-2,5,-2,5,5) agree with R116 (its mirror image comes from the other choice
     of β) and with the script.
   - Step 3 (Σ_x σ(x,c)^2 = 7(w - 24m), so at most two classes on a coset): complete. The frozen sketch calls the
     number of classes q; it is m here.
   - Step 4 (not two): complete, by R116's computer-free argument (σ ≡ 2(ε + ε') mod 7 with the count of Step 3), not
     by the enumeration of the notes.
   - Step 5 (exactly one, σ constant along x, contradiction at the characters of order 7 that are nontrivial on
     Z_7 × 0): complete; the value of σ is read off the patterns (-5ε for u = 2, 2ε otherwise).
   The proof needs a referee's eye like any new proof: R116 says SURVIVES, not "proved", and there is no Lean.
2. **Result 8.8 (Tan), read in `reviews/R56/tan2018.txt` l. 64-90 (notation) and 288-372.** Lemma 3.3: "Let X in Z[ζ_u][G] where G is an
   abelian group and u is a positive integer. If XX^(-1) = 1, then X = ±ζ_u^e g for some g in G and e in Z."
   Theorem 3.4: "... Let v = lcm(u, exp(G)). Suppose that XX^(-1) = n, where n is a positive integer with
   gcd(n, |G|) = 1. Suppose t is an integer that fixes all prime ideals of n in Z[ζ_v]. Then t is a multiplier of X",
   with Definition 3.1 (t prime to u|G|, X^(t) = ±ζ_u^e g X) and the definition of X^(t) on p. 2. Printed with H, d, m
   for G, u, v, the definition unfolded and "fixes every prime ideal of Z[ζ_m] above n". The link to Section 2's
   "decomposition group" is one sentence with Pott's Result 1.2.7(c) (read: t ≡ p^s mod w' implies that ζ -> ζ^t
   fixes the prime ideals).
3. **Published forms not checked.** (a) Iiams-Liebler-Smith [ils, §2] and Iiams [iiams, §2] are not on disk: Result
   8.1 is the frozen remark's formula in other notation, cited with "see"; that it is "published for the contraction
   of a difference set" is the frozen text's statement. (b) Arasu-Ma 2001 [arasu-ma01, Lemma 3.2, Thm. 3.1] is not on
   disk (`scratch/r-credits3/pdf/am.pdf` is Ang-Ma 2005): the credit sentence keeps the frozen wording with "see";
   R86 records what a reviewer read there (Lemma 3.2 for n = p^(2r), t primitive modulo p^s, a twist ±δ). (c)
   Ma-Schmidt [ma-schmidt, Thm. 3.2], Turyn [turyn, Lemma 3] and Schmidt [schmidt-lnm]: cited as in the frozen text,
   not opened by me.
4. **Proofs that are longer than the frozen ones.** (a) Corollary 8.9 has a proof from Result 8.8 (the frozen text
   had only the remark's correspondence). It reduces to p ∤ w by moving the p-part of w into p^(b+1); the formalized
   statement has no such hypothesis and proves the same conclusion directly. (b) The proof of Theorem 8.10 states
   the step that the frozen proof only asserted ("would give n = p(A^2 + B^2) with integers A, B"): the Gauss sum γ
   with γ^2 = -p and σ_t(γ) = -γ, θ(X)/γ in Q(i), integral because p is squarefree in Z[i]. I re-derived the whole
   chain (translate, sign, (p-1)g = 0, the use of the hypothesis on Z_w, the shape, the count, the bound). It goes
   through the proof of Corollary 8.9 (the relation X^(t) = εζ^j[g]X), not through its statement. (c) The proof of
   Theorem 8.5 displays the two formulas that the frozen proof described in words.
5. **Theorem 8.10 without t.** The frozen statement has "t ≡ 1 (mod w) a primitive root modulo p" among the
   hypotheses, but t does not occur in the conclusion and exists by the Chinese remainder theorem (p ∤ w). The
   printed statement drops it and the proof chooses it (En4). If the statement must match the certificate, add
   "and let t ≡ 1 (mod w) be a primitive root modulo p" back; nothing else changes.
6. **A reference corrected.** In the join paragraph the frozen text fixes a translate of the contraction to V by
   "Corollary thm:mcfarland", which needs gcd(v, n) = 1 for the whole group; under the paragraph's hypothesis
   gcd(|V|, n) = 1 the statement that applies is Corollary `thm:contracted`, and I refer to it. Also: for the
   channels X_τ, which lie in Z[V], Result `res:mcfarland` with μ = 0 gives the same multipliers as Result 8.8; the
   text keeps the frozen attribution to Tan's theorem.
7. **Sources.** `ma-schmidt` in `refs.bib` is the DCC 1995 paper on relative difference sets, while the support
   audit's record for the sentence ("R96 n04 opened Ma-Schmidt JCTA 70 §1-3") names the JCTA paper
   (`ma-schmidt-jcta`); which paper has "Thm. 3.2" should be checked before submission. `mcfarland89` was dropped
   (not read); if it is read, the frozen sentence can return.
8. **Length.** 3,757 words by the tool against about 2,300 plus the new proof (the proposition's block is about
   780). What could go, in the order I would take it: (a) the figure and its sentence (the four lines of Z_3^2;
   0 words of mine but a third of a page); (b) Result 8.8(a) (Tan's Lemma 3.3, not used in this section; 25 words);
   (c) the proof of Corollary 8.9 cut to "the same proof gives" with the map κ only (150 words); (d) the Gauss-sum
   step of Theorem 8.10 back to the frozen assertion (70 words); (e) the paragraph after Theorem 8.5 on the type
   conditions (60 words); (f) the join paragraph moved to the appendix in front of its five propositions (160 words).
9. **Coined words kept.** "Line", "line tomography" (the appendix and the figure caption use it), "owns" (defined
   in the proof of 8.5 for the appendix's Proposition `prop:ownership`), "channel" (Definition 8.7), "join" (the
   appendix's five propositions carry the word). "Line blocks" is the name of Theorem 8.5 only.
10. **The example.** "which meets every condition on Z_7" is now "satisfy all conditions of Result
    `lem:contraction`" (checked by hand, part 1); the claim that no other criterion of the paper excludes the vector
    is no longer made.
11. **Notation.** The point of Z_p^2 in (8.1) is g (the frozen q clashes with the q of Theorem 8.3); the contraction
    to Z_p^2 is a (the frozen W is (2.6)); in the proposition the number of nonzero coefficients on a coset is w and
    the number of classes m; in Definition 8.7 the twisting homomorphism is ρ and the order d (the frozen ε and u'
    clash with the signs and with Corollary 8.9's u).

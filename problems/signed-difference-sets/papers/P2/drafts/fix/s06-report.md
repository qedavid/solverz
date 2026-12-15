# Report s06: Section 6, Field descent

Output: `sections/new/fielddescent.tex` (2026-12-02). Frozen text: `sections/descent.tex`, lines 1–126 (1,389 words by
the check tool's count, of which the subsection 6.1 has 1,151; the opening is shared with Section 7). Numbers such as
"Corollary 6.3" are those of the new section (Result 6.1, Lemma 6.2, Corollary 6.3, Theorem 6.4, Example 6.5, Result 6.6,
Theorem 6.7, Example 6.8); the column "Old no." has those of `build/main-pre-fix.pdf`.

Check tool, last run: `built: build/fix-fielddescent/section.pdf, 4 pages, 1894 words, 0 overfull lines` (no finding
of the mechanical rules, no duplicate label). Pages read as PNG: displays fit, no overfull line.

## 1. Items of `items-s06.md`

| Item | Mark | What was done |
|---|---|---|
| `review-decisions.md:7` St3 | applied; rest Section 7 | The proof of Theorem `thm:unram` uses Corollary `thm:contracted` and M(n, u) of Section 2.4. "§6.2 opens with what fails": Section 7. |
| `review-decisions.md:20` St5 | applied; rest Section 7 | This file is Section 6 "Field descent" (Schmidt's bound, unramified descent, the lemma on Z_p, the inertia theorem). Orbit counting is 7.5 by the work order of s07. |
| `structure-review.md:31` St3 | applied | As above; no term is used before its definition. |
| `structure-review.md:32` St4 | not applicable | Old §2.4 / Introduction. The section no longer refers to `sec:carryover`. |
| `structure-review.md:33` St5 | applied; rest Section 7 | |
| `structure-review.md:52` Hd4 | Section 7 | The headings named are in old 6.2. Mine: "The field descent bound", "Quotients of prime order and the case n = p". |
| `structure-review.md:71` Mt8 | Section 7 | |
| `structure-review.md:89` Ap4 | applied | No Lean name in the text; they are in part 3. |
| `structure-review.md:106` En4 | applied; 6.20 is Section 7 | No conclusion stated as a hypothesis in this section. |
| `structure-review.md:110` En8 | applied | No "rule X" (the frozen example's pointer to rule P is gone with its sentence). |
| `structure-review.md:115` En13 | applied | Example `ex:inertia`: computation only; provenance in part 3. |
| `structure-review.md:129` Cv4 | not applicable | Front matter. |
| `structure-review.md:168` Cv23 | applied | The failure of Hall's theorems is not mentioned here. |
| `structure-review.md:176` Cv26 | applied | The mechanism of the descent is said once, in the opening; Kronecker's theorem is cited as Result `res:selfconjvalue` (Section 4). |
| `structure-review.md:183` Cv28 | Section 7 | |
| `structure-review.md:188` Cv33 | applied | No file, row or experiment name. |
| `structure-review.md:190` Cv35 | Section 7 | |
| `structure-review.md:197` Cv37 | applied; length open | 1,894 words against about 1,500: part 5, point 1. |
| `structure-review.md:225`, `:243`, `:257` | applied | Section 6 is old §6.1. |
| `source-check.md:198` G1, `:203` G2 | Section 7 | Orbit counting (descent.tex 410–432). |
| `evidence-log.md:125`, `:147` | applied | The sentence "every case that Theorem `thm:inertia` settles is excluded by another criterion" left the Example (part 3). |
| `evidence-log.md:203` | not applicable | Sections 10, 11 and tables; no "only it" sentence remains here. |
| `support-audit.md:52`, `:388`, `:574` | not applicable (Lean index) | For the index: part 4 (a row for the new Example `ex:unram` and for Lemma `lem:descentbound`). |
| `support-audit.md:70` | applied | `rem:leungschmidt` is running text with "see"; nothing says it is formalized. |
| `support-audit.md:182` | partly applied; rest Section 7 | WP1.13 "field descent at p = 2 needs 8 ∣ d": it is condition (a) of Corollary 6.3, and its proof uses (a) for η^{p_i} = 1. The negative fact of `claims/C35.md` (relaxing to 4 ∣ d would exclude four more cases, but the step needs 8 ∣ d) is not printed: open, a clause if wanted. Mod-q split: Section 5 / appendix. McFarland's M-function sentence, Hall wording, Johnson's Theorem A: Section 7. |
| `support-audit.md:185` | not applicable | A table header. |
| `support-audit.md:187` | applied for field descent | The opening names the two new results without "ours"; the multiplier part is Section 7. |
| `support-audit.md:188` | applied | Result `res:fbound` (as published, from Tan) + Corollary `thm:fbound`. |
| `support-audit.md:189` | applied | |
| `support-audit.md:190` | applied | "At least as strong" is stated with its argument (part 5, point 5); the case (200,139,18) is Example `ex:unram`; the count is gone. |
| `support-audit.md:191`, `:527` | applied, published form not checked | Result `thm:kronecker` keeps the frozen content, heading "see Arasu and Ma [Lemma 1]; [Leung–Schmidt, Result 2.5]". Neither source is on disk. |
| `support-audit.md:192` | applied | Proof complete. |
| `support-audit.md:193` | applied | Credit sentence kept, "ours" and the count removed. |
| `support-audit.md:194` | applied | |
| `support-audit.md:195` | applied | |
| `support-audit.md:198`, `:204`–`:230` | Section 7 | Old 6.2, 6.3. |
| `support-audit.md:231` | applied (one sentence); rest Section 7 | The closing sentence points to `app:technical` and, for Baumert's method (WP1.2), to `app:searches`. The reach subsection is Section 7's. |
| `support-audit.md:360` | not applicable (App. A opening) | `rem:leungschmidt` is no longer a numbered remark. |
| `support-audit.md:414` | not applicable (appendix) | The text refers to `rem:leungschmidtAB`; if the appendix writer changes that label or its kind word ("Remark"), the pointer follows. |
| `support-audit.md:455` | applied for `ex:inertia` | Its "also excluded by another" sentence is gone. |
| `b1-log.md:36` | not applicable | The comments `% C32, C35`, `% C27`, `% C51`, `% C56` are kept on their statements. |
| `b1-log.md:68` | applied for l. 70; rest Section 7 | The search pointer of Result `thm:kronecker` is `Appendix~\ref{app:searches}`; the Baumert sentence is in the closing sentence. |

"Theorem A" with the four conditional cases (work order): it is Johnson's Theorem A, a multiplier theorem with a size
condition (review R120; `night1-results.md`, E35). Its place is Section 7 (next to Lemma `lem:pointmass`, where the
frozen text has the sentence on Johnson). Not written here.

## 2. Statements

| Frozen | Old no. | Now | New no. | Change |
|---|---|---|---|---|
| `thm:fbound` (Result) | 6.1 | Result `res:fbound` (new), as published, + Corollary `thm:fbound` (label kept), "the form we use" | 6.1, 6.3 | Result: Tan's Result 2.12 with u for v. Corollary: the frozen statement; conditions (a), (b), (c); "rad u ∣ d_{i+1}" is "every prime divisor of u divides d_{i+1}"; "a unit t … with t ≡ q^f modulo the q-free part of u" is "an integer t prime to u … in the decomposition group of q modulo u" (Section 2.1's term); "u > 1" added (part 5, point 3). A proof is new (part 5, point 2). |
| the Parseval step of the proof of `thm:unram` | in 6.2 | Lemma `lem:descentbound` (new) | 6.2 | Part 5, point 4. |
| `thm:unram` | 6.2 | Theorem (unramified descent), label kept | 6.4 | "congruent modulo u to a power of each prime divisor of n" is "lies in M(n, u)". The proof is Corollary `thm:contracted` + Lemma 6.2. |
| sentence on (200,139,18) | after 6.2 | Example `ex:unram` (new) | 6.5 | Part 5, point 6. |
| `thm:kronecker` (Result) | 6.3 | Result, label kept, heading with "see" | 6.6 | Frozen content; "t ≠ 1" is "t ≢ 1 (mod p)"; "fixed by x ↦ tx" is "fixed by t" (Definition `def:multiplier`). |
| `thm:inertia` | 6.4 | Theorem (the inertia theorem), label kept | 6.7 | "No f: Z_pe → Z has autocorrelation p[g=0] + μ" is "no element f of Z[Z_pe] satisfies ff^(-1) = p + μ Z_pe for an integer μ"; second sentence: "a group with a quotient Z_pe has no signed difference set with n = p". |
| `ex:inertia` | 6.5 | Example, label kept | 6.8 | Computation only. |
| `rem:leungschmidt` | 6.6 | running text (the paragraph after Example 6.8); label gone | - | Referenced only from `sections/descent.tex` l. 108 (frozen), nowhere else. |
| `sec:family6`, `sec:fielddescent` | 6, 6.1 | kept (section; subsection 6.1) | | New subsection label `sec:primequotient` (6.2). |

New labels: `res:fbound`, `lem:descentbound`, `ex:unram`, `sec:primequotient`, `eq:fbound`, `eq:inertiatwist`,
`eq:inertiasplit`, `eq:inertiadiv`. No statement carries a dagger. Lean statements read: `IsSDS.totient_mul_le_of_chain`
with `DescentStep`/`DescentChain` (`FieldDescentChain.lean`), `FieldDescent.totient_mul_le_of_chi`
(`FieldDescent.lean`, the lemma), `IsSDS.totient_mul_le` (`UnramifiedDescent.lean`),
`IsSDS.exists_translate_fixed_of_prime` (`KroneckerDescent.lean`), `General.no_autocorr_inertia`,
`General.IsSDS.no_contraction_inertia` (`General/Inertia.lean`).

Published statements quoted:

- Result 6.1: Tan, Result 2.12 (F-bound), read in `reviews/R56/tan2018.txt`, l. 269–282, with Definition 2.10
  (l. 231–251) and Result 2.11 (l. 260–265, "proved in [34, Thm. 2.2.8]"). Printed with u for v and \phi for φ; "for
  integers u, n > 1" is from Definition 2.10; the definition of F(u,n) is cited, not reprinted. The text file has lost
  its Greek letters and symbols (ζ, φ, ν, ∏, ∈, the bar); I read them from the context (the same statement with
  "0 ≤ a_i ≤ C" and 4φ is in `scratch/refuter/c37/lit/schmidt-smith.txt`, l. 159–181, Results 2.5, 2.6).
- Published forms NOT checked (sources not on disk): Schmidt's lecture notes, Thms 2.2.8, 2.3.2 (cited through Tan;
  numbers as in the frozen text and review R100); Arasu–Ma 1998, Lemma 1, and Leung–Schmidt 2005, Result 2.5
  (Result 6.6 keeps the frozen wording; what the published lemma says is recorded in `drafts/credit-checks-log.md`,
  point 3); Leung–Schmidt 2005, Theorems A and B (frozen wording kept, "see"); "Lander's conjecture at prime order,
  which Leung and Schmidt's decomposition reaches" (frozen wording kept).

## 3. Removed from the text, not to be lost

### Credits to non-archival sources

None: the frozen lines 1–126 cite no repository, dataset or note.

### "Ours" sentences

- Opening: "The published results are stated as Results. Ours are unramified descent (Theorem thm:unram), the inertia
  theorem (Theorem thm:inertia), …" (the rest of the list is Section 7's).
- After Theorem `thm:inertia`: "the statement for every integer function, hence for signed difference sets and all
  their contractions, is ours." The section now says "proved here for every element of Z[Z_pe]".

### Counts (for the family table and the criteria table)

- `thm:fbound`: "The result settles \zrows{Z36} cases" (83 in `build/numbers.tex`).
- `thm:unram`: "It settles \zrows{Z30} cases."
- `thm:kronecker`, with the search: "the result settles \zrows{Z75} cases" (9).
- `thm:inertia`: "It settles \zrows{Z77} cases" (44).
- Opening: "Table tab:reach, in Appendix app:reach, gives the cases each criterion settles and its reach."

### Example provenance

- `ex:inertia`: "Every case of the table that Theorem thm:inertia settles is excluded by another criterion of Table
  tab:reach as well, here by Corollary cor:ruleP; what the theorem adds is the statement for all integer functions."
  Evidence log l. 125, 147: 58 of 58 cases have another criterion; none of the 103 cases new since the scan.
  (For (55,13,2): p = 11, w = 5, so Corollary `cor:ruleP` applies.)

### Lean facts (for the index)

- Result/Corollary `thm:fbound`: `IsSDS.totient_mul_le_of_chain`; `IsSDS.totient_mul_le_of_descent` (one step).
  The Lean step does not ask p_i to be prime (it asks p_i odd, or p_i = 2 with 8 ∣ d_i); the printed statement keeps
  the frozen "primes p_i".
- Lemma `lem:descentbound`: `FieldDescent.totient_mul_le_of_chi`.
- Theorem `thm:unram`: `IsSDS.totient_mul_le`. Example `ex:unram`: `unramifiedRows1_not_hasSDS` (case N9792,
  `UnramifiedRows.lean`: u = 100, F = 10).
- Result `thm:kronecker`: `IsSDS.exists_translate_fixed_of_prime`; rows `not_hasSDS_of_rcosetRow`.
- Theorem `thm:inertia`: `General.no_autocorr_inertia`, `General.IsSDS.no_contraction_inertia`,
  `InertiaDescent.false_of_inertia`; rows `not_hasSDS_of_inertiaRow`. Example `ex:inertia`:
  `InertiaRows.n473_not_hasSDS`.
- From `rem:leungschmidt`: "neither theorem of Leung and Schmidt is in Lean, which proves Theorem thm:inertia by
  Kronecker descent."

### Other text removed

- The frozen opening's sentences on multipliers and orbit counting (l. 7–19): Section 7's.
- "Field descent is a character argument and holds for signed difference sets (Section sec:carryover)": kept without
  the pointer ("The argument uses only character values, so it applies to signed difference sets").
- The opener of old 6.1 (l. 23–29), an overview of the four statements with "In the first the character values become
  those of the restriction to a subgroup of order F, and Parseval bounds n; in the last no integer function on Z_pe
  survives at n = p": replaced by the section's opening.
- "(Kronecker descent, as in Result thm:kronecker)" inside the proof of the inertia theorem: the step is now carried
  out there with Result `res:selfconjvalue`.
- From the unnumbered "reach" subsection, the field-descent sentence with the labels `thm:confinement`, `prop:levels`,
  `thm:intchannel`: kept as one clause of the closing sentence, without the labels (their fate is the appendix
  writer's).
- `rem:leungschmidt`'s words "(Theorem A)" and "(Theorem B)" after the two halves of the description: the sentence now
  cites "[Thms. A, B]" once.

## 4. Edits needed in files I could not touch

- `main.tex`: `\input{sections/descent}` becomes the two new files; Section 6 is `sections/new/fielddescent.tex`.
- `refs.bib`: no new entry. Keys cited here: `schmidt-lnm`, `tan`, `arasu-ma98`, `leung-schmidt`.
- `drafts/fix-map.tsv`: rows for `res:fbound` (Result 6.1), `lem:descentbound` (Lemma 6.2), `ex:unram`
  (Example 6.5); `thm:fbound` result → corollary; `rem:leungschmidt` → running text.
- Kind words in other files: "Result~\ref{thm:fbound}" → "Corollary" (`appendix.tex` l. 63, `data.tex` l. 37 in the
  list "Results~\ref{thm:fbound}, \ref{thm:kronecker}"); `thm:kronecker` stays a Result (`appendix.tex` l. 65,
  `data.tex` l. 53, `technical.tex` l. 488); `thm:unram`, `thm:inertia` stay Theorems.
- Scripts: `appendix.py` (a row for `ex:unram` with `unramifiedRows1_not_hasSDS`; for `lem:descentbound` with
  `FieldDescent.totient_mul_le_of_chi`; `thm:fbound` printed as "Cor."); `overview.py` l. 33, 181, 539, 581 name
  `thm:fbound` as "Schmidt's bound" among the Results (now the Corollary; the Result is `res:fbound`); `sieve.py`
  unaffected.
- `census.tex` l. 57, 87, 114, 132 and `problems.tex` l. 33 call `sec:family6` "Field descent and multipliers" or
  mean both old parts: they need `sec:family6` and `sec:multipliers`.
- `technical.tex` l. 422–446 (`rem:leungschmidtAB`): its last sentence repeats what Section 6 says about Theorem
  `thm:inertia`; my text refers to it as "Remark".
- Section 7: the frozen l. 381 "When p ∥ n, Theorem thm:ruleR needs no size condition" and the "reach" subsection are
  its; nothing of mine depends on them.

## 5. Points of judgment and doubts

1. **Length: 1,894 words against about 1,500** (the frozen lines 21–126 have 1,151; with its share of the opening
   about 1,260). What came in: Result 6.1 beside Corollary 6.3 (about 90), a proof of Corollary 6.3 (150), the
   inertia proof with its steps written out (579 against 360), displayed equations. What could be cut, in the order I
   would take it: the first paragraph of the proof of Corollary 6.3, leaving "As for Result 6.1, see [Schmidt,
   Thm. 2.2.8]" and the second paragraph (−100); Example 6.5 back to one sentence (−25); the sentence on the search
   after Result 6.6 (−22); the description of Leung–Schmidt's theorems, leaving the citation and the pointer to the
   appendix remark (−60); the clause on Baumert's method (−20). That gives about 1,670. Below that only the inertia
   proof could give, and the order asks for it complete.
2. **Corollary 6.3 has a proof that the frozen text did not have.** The frozen Result had none. As a Corollary "in
   the form we use" it is not a logical consequence of Result 6.1 (its F comes from a chain of steps, not from
   F(u,n)), so "the same proof gives" needs to be visible. The proof is the one of `FieldDescentChain.lean` (module
   doc-string, steps S2–S6); I re-derived its key step by hand: σ has order p_i on Q(ζ_{d_i}) because p_i^2 ∣ d_i; the
   product of the conjugates of η is 1, which gives η^{p_i} = 1 for odd p_i, and η = ±1 for p_i = 2 when 8 ∣ d_i; then
   η = ζ/σ(ζ). The sentence "The argument is that of [Schmidt, Thm. 2.2.8], one step for each i" rests on review R100
   ("Thm 2.2.8 (its proof, one step)"), not on my reading: Schmidt's notes are not on disk.
3. **"u > 1" added to Corollary 6.3.** The frozen statement does not have it; `IsSDS.totient_mul_le_of_chain` has
   `1 < m`. For u = 1 the bound is trivial (n ≤ v^2). So the printed statement is now the formalized one. If the
   frozen wording must stand literally, delete ", $u>1$,".
4. **New Lemma 6.2** (`lem:descentbound`): the averaging and Parseval step, which the frozen text had inside the
   proof of Theorem `thm:unram` and which the F-bound needs as well. It is a Lean theorem in exactly this form
   (`FieldDescent.totient_mul_le_of_chi`: m > 1, F d = m, autocorrelation n δ + μ, |f| ≤ c, χ_a(f) invariant under
   a ↦ a(1 + F j), j < d, for the units a). With it the proof of Corollary 6.3 needs no forward reference and the
   proof of Theorem `thm:unram` is three lines. It shifts the numbers of the section by one. To undo: move its proof back
   into the proof of Theorem `thm:unram` and end the proof of Corollary 6.3 with "as in the proof of Theorem 6.4" (a forward
   reference).
5. **"At least as strong as Schmidt's bound" is now a precise sentence**: "For gcd(u,n) = 1 the theorem applies with
   every F that Corollary 6.3 admits, because (c) puts every t ≡ 1 (mod d_i) in M(n,u), by induction on i." I checked
   the induction: the t ≡ 1 (mod d_{i+1}) are, modulo d_i, the powers of 1 + d_{i+1}; by (c) each prime q ∣ n has a
   power of q (mod u) in the class of 1 + d_{i+1}, and the induction hypothesis handles the factor ≡ 1 (mod d_i). The
   comparison is with the Corollary (the frozen Result), not with F(u,n) of Result 6.1; whether the chains always
   reach F(u,n) is not proved (`claims/C35.md`: equal in every tested case). The frozen "removes Schmidt's
   root-of-unity factor" is "no root of unity has to be removed".
6. **New Example 6.5** (`ex:unram`) from the frozen sentence on (200,139,18) in Z_2 × Z_100, with its computation:
   n = 121, c = 2, 11^j ≡ 1 + 10j (mod 100), φ(100)·121 = 4840 > 100·10·4; F(100,121) = 20 gives n ≤ 200. I
   recomputed F(100,121) = 20 from Tan's Definition 2.10 (b(2) = 3, b(5) = 1; also review R29) and the powers of 11.
   It names its case in the form the script reads. To undo: one sentence after the comparison paragraph.
7. **Result 6.6 is not a verbatim quotation.** Neither source is on disk, so the frozen content stands with "see" in
   the heading, as the order says. By `credit-checks-log.md` (point 3) the published lemma is for a cyclic direct
   factor of any order and has a sign and correction terms; Result 6.6 is its case G = Z_p with t of odd order. A
   sentence saying so could follow the Result once someone has the source at hand; I did not write it. The condition
   on the primes is printed as in the frozen text ("every prime q ∣ n with q ≠ p satisfies t ≡ q^f (mod p)"), which is
   "t lies in the decomposition group of q modulo p" in Section 2.1's sense.
8. **The inertia proof is longer than the frozen one because four steps were implicit there.** (i) How the translate
   is chosen: [g]f changes the exponent y by (t−1)g, which runs through the multiples of e, so p ∣ y can be assumed.
   (ii) Why εζ^{zy} is a (p−1)-th root of unity: iterate (6.2) with ty = y and t^{p−1} ≡ 1 (mod u). (iii) Why U
   vanishes at the fixed points: the sum over an orbit {z t^m} is a geometric sum. (iv) In the second case the
   descent on Z_p gives R(γj) = ±R(j) for a translate b′ of the contraction b, while the divisibility
   e ∣ b(γj) − b(j) holds for b itself; the last step uses only the multiset of values of b′, which b shares
   (b is not constant off 0 because each value occurs at most (p−1)/2 times). The frozen "then the values of c_P at
   j and γj differ by 1 or 2 for some j" left this to the reader. I found no error in the frozen proof. Notation:
   c_E, c_P are the contractions a ∈ Z[Z_e], b ∈ Z[Z_p]; Σf is s; the decomposition (6.3) was checked numerically for
   p = 5, e = 3 on a random f, and the identities Σ R = 0, Σ R^2 = p^2(p−1) by hand.
9. **The credit paragraph after Example 6.8** keeps the frozen claims that I could not check: that for difference
   sets nonexistence at n = p is Lander's conjecture at prime order and that Leung–Schmidt's theorems reach it; the
   description of Theorems A and B. On disk, `scratch/lander-r/lit/lms2010-lander23.txt` (bib key `lms10`) states
   Lander's conjecture (Conjecture 1.1) and, as Result 1.2, that it holds when n is a power of a prime p > 3
   (Leung–Ma–Schmidt 2004, Thm. 1.3). If a checked citation is preferred: "… is a case of Lander's conjecture, proved
   for n a power of a prime p > 3; see [lms10, Result 1.2]". Not written, since it changes the credit.
10. **The sentence on the search after Result 6.6** ("As a test, Result 6.6 is applied with a search over the coset
    sums that t fixes (Appendix app:searches)") is the frozen sentence without its count and with the new target
    (`b1-log.md:68`). In Section 5 the main session cut the analogous sentence at integration; the same can be done
    here.
11. **The closing sentence** has two pointers: to `app:technical` (the two further criteria, described without
    labels) and to `app:searches` for Baumert's method (decision WP1.2). The order allows one closing sentence; it is
    one sentence.
12. **Headings.** 6.2 is "Quotients of prime order and the case n = p". The order's suggestion "Descent to the
    decomposition field" would put Theorem `thm:unram` (a bound of the same form as Corollary 6.3) apart from it; I kept the
    two bounds together in 6.1.
13. **The opening** defines ζ_u and σ_t for the whole section and names the two new results, without "ours".
14. Lemma 6.2 has no name in its heading; "Corollary 6.3 (the form we use)" follows the order.

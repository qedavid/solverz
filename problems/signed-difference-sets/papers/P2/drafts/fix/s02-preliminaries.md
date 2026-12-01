# Work order and record: §2 Preliminaries (first version 2026-12-01, main session; iterated with the user)

Budget 4 pp.; the first version is pp. 4–8 of `build/main.pdf` (4 pages, about 1,750 words; before: 1,958 words
plus Figure 1 and Table 1, 3.5 denser pages).

## Structure

2.1 Group rings and characters · 2.2 Basic identities and contractions · 2.3 Difference sets, weighing matrices and
partial difference sets · 2.4 Multipliers.

## Applied (decision → what was done)

- St3: Definition of a multiplier, McFarland's theorem and its form on quotients moved from §6.2 into 2.4; cut from
  `descent.tex` (the cut text: `drafts/fix/moved-from-descent.tex`), a pointer left there.
- St4, St1: "How classical arguments transfer", Table 1 and "What fails, and what is open" left §2 for the
  Introduction (C11): `drafts/fix/intro-material.tex`, not built. `sec:carryover` points to §1 until C11. Kept in §2:
  identity (2.3) on G ∓ D with its form on quotients.
- En2: the opening paragraph on conventions went (to §1 at C11). Remark 2.4 (the fold) → Lemma 2.5 (folding) with
  its proof, formalized (`HasDS.hasSDS_fold`; WP1.14), no first-source claim (handoff); the relative-difference-set
  form cited (Pott Lemma 3.3.1, ALMNR Thm 2.1; source-check P5). Remark 2.6 → Result† 2.7 (Hollon–Rangaswamy–Setlur;
  not formalized). New environments `theoremd`, `propositiond`, `lemmad`, `corollaryd`, `resultd` in `main.tex`.
- En3 (pair 6.7/6.8): Result 2.9 = McFarland's theorem as Gordon (Thm 5.1) and Tan (Result 3.2) print it, both read
  from the local texts; Corollary 2.10 = the form we use (one translate fixed by all the multipliers), with a short
  proof; Corollary 2.11 = the form on quotients (old Result 6.9), with its proof.
- Cv30: `aa^(-1) = n + μH` in statements, the Kronecker delta for the formula on values, no Iverson bracket.
- Cv28: "multiplier up to sign" defined once, in Definition 2.8.
- Cv21: Figure 1 dropped. En16: equations numbered per section. Cv12, Cv14: no Lean names, no "settles N cases"
  in the text (the counts are in Table `tab:reach`, the names in the index). Cv23: the definition of a signed
  difference set is Definition 2.1 (the Introduction's copy goes at C11). Cv26: the two steps of a multiplier proof
  told once, at the end of 2.4. Hd1, Hd4, Hd5: numbered subsections with noun headings, no run-in heads.
- St14: the notation is fixed in 2.1's first paragraph; the coined terms of this section (fold, coset sums,
  multiplier up to sign) are defined at first use.

## Points of judgment (for the user)

1. Identity (2.3) on G ∓ D is a numbered equation with its one-line derivation, not a numbered Lemma (the reviewer's
   proposal): Lean has no separate statement for it, so a Lemma would carry a dagger for a one-line computation.
2. The paragraph on the two steps of a multiplier proof stays in 2.4 (not only in the Introduction), because §5
   (rule R) and §7 argue with W = D^(t)D^(-1) − λG.
3. Citations removed because no record shows them read (Cv7): Beth–Jungnickel–Lenz Lemma VI.5.4 at the contraction
   lemma; McFarland–Rice at the common translate. McFarland's thesis is cited without a theorem number (Thm 9.1 against
   "Thm 6, p. 68" in Gordon–Schmidt and Leung–Ma–Schmidt is unresolved, R122).
4. The Result (McFarland) says n ≥ 1; the two Corollaries keep the formalized hypothesis n ≠ 0.

## Scripts changed

`appendix.py` (index rows for Lemma 2.5 and Result 2.9), `overview.py` (a statement's kind is read from its
environment, since labels are kept when kinds change), nine sections' references to the moved statements.

## Still to do in §2

- After the model papers arrive: compare with the writing guide.
- At assembly: `sec:multipliers` becomes §7; Table 5's rows for these statements go with the table (St11).

## Second version (2026-12-02), after the user's feedback on the first

The user: the start (2.1) reads like the field's papers, the middle and end are still dense blocks of text. Changed in
2.2-2.4 (2.1 untouched; 1,660 words, still pp. 4-8):

- Key equations displayed: the coset sums, the quotient form of the G -+ D identity (2.4), the weighing-matrix
  condition, rho(D) and rho(G) in the fold's proof, the translate identity in the proof of Corollary 2.10, W (2.6).
- The multiplier condition stated once: the set M(n, e) of (2.5); the Result and both corollaries say
  't in M(n, exp G) prime to v'.
- One object per paragraph in 2.3, with the run-in heads Difference sets, Weighing matrices, Partial difference sets
  (`\paragraph`, the paper's one run-in level).
- The closing paragraph on multiplier proofs cut from about 130 words to about 70: the element W, the criterion
  W = n[g], and one sentence each on McFarland's theorem and on the First and Second Multiplier Theorems.
- Proofs broken at their key step by a displayed line.

For the writing guide (if the user accepts this version): display what the argument turns on; say a recurring
condition once and name it; one object per paragraph; no explanation of what the reader knows; the budget is counted in
words, not pages.


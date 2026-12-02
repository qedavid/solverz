# Writing guide for P2's fix pass

How the rewritten sections are written. The model is the finished Section 2 (`sections/preliminaries.tex`, accepted
by the user as the working standard on 2026-12-02); behind it stand the papers of the field (Leung–Schmidt, Tan,
Gordon, Arasu–Gordon–Zhang). This is practice to imitate, not a list of rules to satisfy; where a point does not fit a
passage, write what a specialist in difference sets would expect to read. The decisions behind each point are in
`drafts/review-decisions.md` (IDs in brackets).

## The reader

A researcher in difference sets and weighing matrices who knows group rings, characters and the classical theorems,
and does not know Lean. They read the paper as mathematics. The formalization has one section of its own.

## Shape of a section

- A short opening (two to four sentences): what the section proves and what is new in it. No list of pointers, no
  counts, no "is ours".
- Numbered subsections with noun-phrase titles that tell a specialist what is there ("Vanishing modulo p and
  Wilbrink's theorem", not "The classical results"). One run-in level below that, made with `\paragraph{…}`. No
  unnumbered subsections, no "The reach of …" endings [Hd1–Hd6].
- One object or one step per paragraph, with a visible start.
- The budget is counted in words, not pages. White space is wanted; more text is not.

## Statements

- **Result** = a known theorem, quoted as published (specialized if needed, saying so), with the source in its
  heading. A Result has no proof by us. Where the published theorem is about difference sets or weighing matrices
  and its proof uses only the group-ring equation, say in one sentence that the proof carries over [En3, En6].
- **Corollary / Lemma / Proposition / Theorem** = what this paper states and proves. The form of a known theorem
  that we use is a Corollary of its Result, with a short proof or "the same proof gives". Our own results carry a
  short descriptive name ("Theorem 5.3 (slice congruences)"), never a project label ("rule P") [En7, En8, En15].
- A statement says what a mathematician would use: hypotheses, then conclusions. No conclusions dressed as
  hypotheses, no "let s be an integer with s² = …" when s is determined [En4]. A named statement is readable alone:
  restate its standing hypotheses [En12].
- **The dagger.** A statement that is not formalized in Lean uses the environment with a trailing `d`
  (`resultd`, `propositiond`, `lemmad`, `theoremd`, `corollaryd`) and so prints a dagger. Nothing else in the text
  says what is or is not in Lean: no "proved on paper", no "not in Lean", no Lean names (`\lean{…}`), no "Lean
  proves" [En2, Cv12, Ap4]. If the printed statement is more general than the formalized one, it gets the dagger and
  the report says so.
- **The mathematical content of a statement does not change** unless the work order says so. Rewording, notation and
  splitting into Result + Corollary are allowed; a changed hypothesis or conclusion is not. Every label of the frozen
  section is kept, or its fate is in the map (`drafts/fix-map.tsv`).
- Definitions of the paper's own notions are numbered Definitions at first use; few coined terms, each defined once
  [En9, St14, Cv31]. Enumerations in statements: (a), (b), (c) [En14].
- An Example illustrates the theorem with its computation. No provenance in it [En13].

## Notation

- The group-ring equation: `aa^{(-1)} = n + μH` in statements; "autocorrelation" as a word in prose; a formula on
  single values with the Kronecker delta, `\sum_h a(h)a(h+g) = n\,\delta_{g,0}+\mu`. No Iverson brackets `[g=0]`;
  square brackets only for group elements `[g]` [Cv30]. In the group ring an integer m is m[0], so `n([g=0]-[g=u])`
  becomes `n(1-[u])`.
- Notation fixed in Section 2: G, v, k, λ, n = k − λ, s, χ₀, D^{(t)}, translates, contraction and coset sums,
  fibres of size c, μ' = v ∓ 2s + λ, the set M(n, e) of (2.5), "multiplier up to sign", W of (2.6).
- "Order" means n or the order of a group or element, never v [Cv29].

## Nothing twice, nothing the reader has elsewhere (the user, 2026-12-02; the paper may be long, about 80 pages, but carries no dead weight)

- **No proof of a known theorem.** State it, cite it, and say in one or two sentences that the published proof
  applies and what the signed case changes (for instance that it uses the coefficients only through
  D(x)² ≡ D(x) mod 2). Full proofs are for the paper's own results and for steps where the signed case differs.
- **A hypothesis is written once.** Where several statements share a setting, name it ("the setting (M)") and let
  each statement begin "In the setting (M) with b ≥ 1, …"; see Section 4.2.
- **One statement per fact.** A Result as published followed by "the form we use" only where the two differ in
  substance; where they say the same, or where the published form could not be read, print our form once with the
  source in its heading ("see …").
- **No description of how a criterion is run as a search** in the theory sections; the searches appendix has it.
- **No retelling of a cited paper** where the citation and half a sentence are enough.
- **One example per theorem.**

## Proofs

- Paced like the field's: complete, in readable steps, the equation the argument turns on displayed. A proof may be
  shortened where it repeats a standard argument (say which); it may not lose a step that is ours.
- Display what the argument turns on; leave routine expressions in the line. Say a recurring condition once and name
  it. No explanation of what the reader knows (characters, Fourier inversion, how a multiplier proof goes: Section 2
  has them once) [Cv26].

## What leaves the running text

- **Counts.** No "it settles N cases" after a result; the numbers are in the family table and the criteria table.
  A number stays only where it is the point of the sentence [Cv14].
- **Credit and priority.** The precursor is cited once, at the statement ("For difference sets this is …", "for
  λ = 0 this is …"). No "is ours", no "we found no earlier statement", no "posted first", no dates of searches
  [Cv25, Vo2, Vo4]. Unrefereed and non-archival sources (repositories, datasets, the ProofXiv notes) are not cited in
  the theory sections; what was said about them is collected for the related-work paragraph of the Introduction and
  the sources table [Cv8, Cv9, Vo8]. Nothing is deleted silently: see "The report".
- **Project vocabulary.** No file names, row numbers, experiment numbers, claim IDs, "the sieve", "reach", "dies",
  "the box" (say "the interval [−c, c]"), "survives / fails / the repair" as headings [Cv31, Cv33, Cv34].
  "A theorem fails" is said of its analogue: "the analogue of the First Multiplier Theorem does not hold for signed
  difference sets" [Cv35].
- **Computed claims.** A claim that rests on a computation says so in the field's way, once: "An exhaustive
  computer search shows …" with a pointer to the searches appendix. The stock tags "computed", "not checked in Lean"
  are not repeated [Cv13].
- **Pointers.** A proof never needs a forward reference. Pointers to the appendix of further criteria: one closing
  sentence per section at most [Cv22, Hd2].

## Voice

"We", present tense, connected exposition. Sentences carry one point and are joined by what relates them (because,
so, hence, while), not by colons and semicolons in chains. No template (lead-in, statement, proof, credit, count,
example) repeated for every result: some results need an example, few need a count [Vo3, Vo7].

## Sources

A source is cited only if it has been read by us; the records are `drafts/source-check.md` and
`drafts/support-audit.md` ("read (R…)" marks). If a published statement is needed and the source is not at hand
(`scratch/lit-p2/`, the local texts named in the work order), quote it through a source that is at hand and say
"see", or mark the place in the report. Never reconstruct a published statement from memory [Cv7].

## The report

Each writer ends with `drafts/fix/<section>-report.md`: (1) every item of the section's item list, marked applied,
not applicable (why) or open (what is needed); (2) every statement of the frozen section with what became of it;
(3) what was removed from the text and must not be lost: credits and remarks on non-archival sources for the
Introduction, counts, Lean facts for the index, text for another section; (4) new bibliography entries, new labels
and edits needed in files the writer may not touch; (5) points of judgment and doubts, for the user.

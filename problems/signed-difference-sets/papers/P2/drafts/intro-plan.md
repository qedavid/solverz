# The Introduction, abstract, title and end matter: the plan (with the user, 2026-12-04 night)

1. **Lead:** the table result first: of the 22,459 cases of Gordon's table open after He and Wu, 19,121 settled here
   (482 sets found, 18,639 impossible), each with a Lean proof (macros at the current baseline). Then how: the
   classical methods carried over, where they fail, the new criteria and constructions.
2. **Title:** kept: "Signed difference sets in abelian groups: classical methods, new nonexistence criteria and
   constructions, formally verified in Lean".
3. **Related work, the quiet form:** one sentence without dates, "Independently, Johnson [...], 4ndrxxs [...], the
   ProofXiv authors [...] and He and Wu [...] have worked on the open cases of this table; Section 10 credits the first
   public record of each case." Dates only in the bibliography (each entry with its date and version) and in the
   availability statement. Johnson's preprints of 2026-12-04 as the comparison (`johnson-preprints-compare.md`) finds.
4. **Use of AI (end matter):** plain and specific: "The searches, proofs and Lean formalization were produced with AI
   assistance (Anthropic's Claude) under the author's direction; every result counted here is checked by Lean, and
   separate AI reviews tried to refute each before it was recorded. The author takes responsibility for the content."
5. **Acknowledgements:** only Gordon: for maintaining the table and its data, and for confirming (email, 19 November
   2026) that he knew of no earlier proof for CW(195,100). Johnson and 4ndrxxs are credited where their work is used.
6. **Availability:** the Zenodo DOI of our v1.0 (filled in once published) and the GitHub repository; the version
   described is the baseline tag.
7. **Contents (3 to 4 pages):** the before/after figure (`fig:open`); a short table of what carries over from the
   classical theory, what fails, what is new; the main new theorems, three to five, one line each with their section
   (chosen after the Johnson comparison; the user sees them with the changed pages). Not the results-by-family table
   (it is Table `tab:overlap` in Section 10). Also, from handoff item 7: one sentence pointing to the conventions of
   Section 11.1; the material in `drafts/fix/intro-material.tex`.

## Written (2026-12-05 night, baf0b8f6; `build/P2-intro.pdf` on the user's desktop)
Open for the user: (1) Theorem 1.1 is still a count (the structure review En1 objected; the index refers to
`thm:main`); (2) the related-work sentence lists He and Wu under "Independently" though the paper starts from their
work, and omits Gordon v2.0, Masselot, Gokanakonda; (3) the dropped small table "difference set against signed
difference set" and the shortened transfer list could come back; (4) Table 1's "fails" row relies on Section 7.2 for
Johnson's smaller counterexample; (5) m for |N| in the construction item vs n in Section 9, "affine" not used;
(6) Section 11.6 still says the DOI comes at release (align with Availability once the DOI exists); (7) headings 1.1
to 1.5. Main new theorems chosen: Thm 4.12 (no CW(195,100)), Thm 4.24 (cube rule), Cor 5.7 with Thm 5.6, Thm 6.4,
Thm 9.6 (all verdict a in the Johnson comparison).

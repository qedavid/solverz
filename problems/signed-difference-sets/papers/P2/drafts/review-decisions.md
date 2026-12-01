# Structure review: the user's decisions (2026-12-01)

Findings: drafts/structure-review.md. Applied in one fix pass before polishing (the user: 'we fix the paper before we continue').

- St1 (scope/length): pending the comparables survey (drafts/comparables.md); the user leans to one paper (theory carried over, applied to Gordon's table), ~50 pp main text, ~80 with appendices.
- St2, En1 (introduction): not a decision now; the introduction and abstract are planned together at C11 (theorems not counts, 3-5 pp, related work, organization) and written by a Fable agent.
- St3: new §2.4 'Multipliers' (definition, McFarland's theorem and its quotient form, today's Results 6.7, 6.9); §6.2 opens with what fails.
- St7: Theorem 9.4 (no CW(195,100) = the SDS (195,100,0) on Z195) with its proof to §4 after Result 4.13, §9.5 cites it; §9.5 frames difference sets and weighing matrices as special cases (not 'beyond'); Result 9.1 to §3 or the further-criteria appendix; Remark 9.2 shortened to three sentences; Remark 9.3 (C112, Z7 x Z49) becomes a Proposition† with a full proof in §7 (Lean on the list).
- St9, Cv3: at C11, unnumbered end matter before the references: Acknowledgements; Use of AI tools (what AI did; Lean + refuter process; what the human authors checked; the user's input on the wording); Code and data availability (from §10.7, archive DOI at release); the date.
- St11, Vo1: the holding block goes: Table 5 dropped (the family table in the introduction replaces it), Figure 6 to §9 or the introduction, the heading deleted; the other scaffolding (TODOs, organization paragraph, the fold sentence, 14 wrong pointers) in the fix pass.
- Mt10: Theorem B.12 (block structure at n = p^{2a}) with Remark B.10's identity moves into §4 (general, short proof), before Theorem 7.5 uses it.
- En2: the † convention: one §1 sentence 'All numbered Theorems, Propositions, Lemmas, Corollaries and Results are formalized in Lean, except those marked †'; 'Remark (proved on paper)' and 'This is not in Lean' go: Remark 2.4 -> Lemma (with source), Remark 9.3 -> Proposition† (St7), Remark 5.9 out, Remark 4.20 deleted, B.2/B.4/B.10 likewise, stale ones fixed (the fold has Lean). Paper-only results still do not count as settled (frame.md's rule kept, presented as the field reads it).

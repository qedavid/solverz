# Carried into the appendix of further criteria (wave 3), from wave 1's integration

`sections/technical.tex` was only cut where statements moved to Section 4.2 (`rem:defect`, `thm:block`); the rest
of its text still speaks the old language and is rewritten with the appendix. From the reports
(`drafts/fix/s03-report.md`, `s04-report.md`, `s05-report.md`, part 4), to apply there:

- Old B.10, B.12: two short pointer paragraphs stand in their place; "the block structure is ours", "Arguments on
  the block structure" (maps psi_i to Z_{r_i p} x V: now quotients H = Z_{p^j} x K with r_i = p^{j-1}, K = V,
  Y_i = a, Z_i = eta_i (P - p)[h_i]), `prop:marked`'s use of the old existential form of the interval bound,
  line 883's "the proof of Result thm:turyn, which uses only the autocorrelation" (now the paragraph for j = 1 after
  Corollary `thm:turyn`), `thm:rigid`'s notation bH + eps q [h_0] in about nine places.
- Kind words were updated mechanically (Corollary `thm:turyn`, `thm:ma`, `thm:selfconjvalue`, `thm:descent`, `thm:modq`;
  Lemma `prop:box`, `rem:defect`; Proposition `cor:macomb`; Theorem `thm:wilbrink`; Corollary `rem:parity`).
- New index rows needed or changed: `thm:halving` (+ `IsSDS.exists_halving_params`, `exists_halves_params`),
  `prop:box` (+ `boxOk_of_congr`; the test form is `not_hasSDS_of_box`), `ex:sylow` (the example is now (112,84,20):
  drop `sylowRows2_not_hasSDS` if it belonged to the removed (275,126,1)), `rem:wilbrinkquot`.
- The E-pattern criterion (C113) enters here; a pointer to it fits in Section 4.2 after the paragraph that follows
  Lemma `rem:defect`.
- Section 3's writer: Theorem `thm:pdsconverse` proves the symmetry that Proposition `res:onezero` cites from
  Delsarte-Goethals-Seidel; moving it into 3.3 would make that proposition self-contained (the user's call).

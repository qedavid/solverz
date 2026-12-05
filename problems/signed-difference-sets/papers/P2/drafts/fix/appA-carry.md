# Carried into the appendix of further criteria (wave 3), from wave 1's integration

**Status 2026-12-04 (round 3 of the clean pass): history.** Every open item here was merged into `drafts/audit/README.md` (2026-12-03) and is done, decided (`drafts/review-decisions.md`) or a step of `drafts/plan.md`; e.g. Johnson's Theorem A is a theorem in Section 7 with its Lean, the doubling reach and RDS(469) paragraphs are written, the validation sentence of C.1 is audit row 1.15.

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

## From wave 2's integration (Section 8)

- `technical.tex` l. 919: the join uses Corollary `thm:mcfarland` for the contraction to V where only gcd(|V|, n) = 1
  is assumed; it should be Corollary `thm:contracted` (the Section 8 writer's point 4).
- Index: `thm:lineblocks` is a Theorem with a dagger now (formalized: `LineBlocks.IsSDS.fibreTypes` with the maps and
  the inversion identity as hypotheses; `FibreBlock.IsSDS.rigid_fibres`); no row for `rem:c7c49`; optional row for
  `eq:linesum` (`Tomography.sum_contract_linesQ`).
- For Section 10 and the Introduction: a result with a dagger settles no case of the table (the sentence "the 7 cases
  stay open here until Lean has the proof" left Section 8); Johnson's claim on these cases (the sentence with
  `\sevenFortyNineJohnsonClaim`) left the text and is in `drafts/fix/s08-report.md`.
- `problems.tex` l. 40 ("Remark rem:c7c49 in Lean") is a task, not a problem (St12).

## From wave 2's integration (Sections 6 and 7)

- OPEN, the user's call: the remark on Johnson's "Theorem A" (decided earlier as a full remark in the old Section 6;
  it is a multiplier theorem with a size condition, so its place is Section 7, after Remark `rem:ramified`). It is
  not in the text because its source is non-archival (Cv8). A ready Remark in the new notation is in
  `drafts/fix/s07-report.md`, part 5, point 10. `problems.tex` l. 31 points to Section 7 for it.
- `sections/constructions.tex` l. 366-370 defines "numerical multiplier" a second time: with Section 9 (wave 3) it
  becomes "multiplier up to sign" (Definition `def:multiplier`).
- `sections/data.tex` l. 30-32: the row name "Rule Q"; `sections/technical.tex` l. 422-446 (`rem:leungschmidtAB`) is
  referred to from Section 6 as a Remark.
- Index: new rows `ex:unram` (`unramifiedRows1_not_hasSDS`), `lem:descentbound` (`FieldDescent.totient_mul_le_of_chi`),
  `ex:forced` (`IndexQSignRows.n63314_not_hasSDS`); Proposition `ex:smt` prints a translate ([190]D_0) of the set of
  the Lean row.
- `census.tex` and `problems.tex` use `sec:family6` for "Field descent and multipliers": with Section 10 and 12 they
  refer to Sections 6 and 7 (`sec:family6`, `sec:multipliers`).
- Citations dropped by the Section 7 writer because no record shows them read: Arasu-Xiang, McFarland-Ma 1990, BJL
  Lemma VI.5.4, Lander Thm 5.3, McFarland's thesis at the partial multiplier theorem (list in `s07-report.md`, part 3).

## From the integration of Sections 9 to 12 (2026-12-02): for the assembly and the Introduction

- Tables that left Sections 9 and 10 (`tab:state`, `tab:searches`, `tab:crosstables`, `build/existence-credits`) are
  held at the end of `sections/data.tex` until Appendices B and C replace that file; `app:tables` is undefined until
  then; `sec:open-search` stands in Section 10.5 as an anchor and moves to Appendix B.3.
- Bibliography: `li-momihara` (arXiv:2507.18045) and `huczynska-kalayci` (arXiv:2605.19596) have no entry yet
  (titles from the arXiv records); `lehmer53`, `goryainov-shalaginov`, `panasenko-shalaginov`, `christian-shader`
  were added.
- Scripts: `existence.py` (the methods table: caption without "stored set", "version 2.0" for the date, no Lean
  remarks in the group rows; `credits.tsv` part letters (a), (b) of `thm:rdscomb`, (d) of `thm:transfer`);
  `figures.py`/`sieve.py` (the sieve figure's section numbers and "not settled here"); `census.py` (`tab:smallest`
  a narrower last column; the sub-class for 4ndrxxs' 21 cases, review R130); `method.py` (macros `uildFullHours`,
  `uildMachine` for the final night).
- Index: `rem:nl` is Corollary† 9.4 (`Answer.N735`, `Answer.N17201`, `O33`); `thm:doubling`(c) is `hasSDS_prod_iff`
  with `exists_halves_params`; `Tests.n63320_not_hasSDS`.
- For the user: Gokanakonda's hyperoval families are special cases of Theorem `thm:rdscomb`(a) and he had a member of
  Corollary† `rem:nl` first (credit collected for the Introduction; not at the statement); the signed-Lehmer
  classification is three sentences of text in 9.4 (alternatives: a Proposition† or out); "what doubling does not
  reach" (WP1.13) and RDS(469, n, 208, λ) are not written (no macros, no decided wording); Johnson's Theorem A (old
  open problem 4) left Section 12 and waits for the decision (Section 7 or the Introduction); the sentence on the
  258 open cases with one coefficient −1 needs a macro; the key-check sentence in 11.4 now says "every case in a
  non-cyclic group" (the writer's reading of `keycheck.json`).
- Introduction: the conventions are in 11.1 (`sec:conventions`); the Introduction points there in one sentence; the
  He–Wu count carries its note at first mention; "remain open" becomes "not settled here".


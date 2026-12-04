# B1 log: the appendices (step C10) with the WP1 appendix items (2026-12-01)

Scope: `sections/appendix.tex` (generated), `sections/technical.tex` (with `sections/moved-to-appB.tex` merged in and
deleted), `sections/data.tex`, `sections/reach.tex`, `appendix.py`, `sieve.py`, `overview.py`, `data/reach.tsv`,
`data/curate_reach.py`. No commit. Build: `latexmk -outdir=build/b1`.

## Log

- Read roadmap.md (B1), completeness-decisions.md (WP1), frame.md, support-audit.md (App. A-D), c9-log.md, claims C7,
  C42, C45, C52, C63, C86, C93, C103 and their Lean statements.
- Before any change: copies of `data/sieve.tsv` and `build/sieve.tex` in `build/b1/` (`sieve.before.*`).
- `appendix.py` rerun as it was: one new row (res:onezero; the committed appendix.tex was stale).
- App. B: `sections/technical.tex` rebuilt from itself and `sections/moved-to-appB.tex` by `build/b1/assemble.py`
  (line ranges, no retyping), in the order of Sections 3-7: B.1 Counting conditions, B.2 Characters and
  self-conjugacy, B.3 A prime dividing n once, B.4 Field descent and multipliers, B.5 Lines and channels.
  `build/b1/check_merge.py`: no label lost except rem:sc2 (renamed); every old non-comment line is in the new file
  except the old opening, the old headings, rem:sc2 and its paragraph, the Ma-tower sentence (all rewritten).
  `moved-to-appB.tex` deleted; its `\input` is gone.
- New in App. B: prop:klein (C42) and ex:twist (C45) under "Twisted contractions modulo 4" before the five joins;
  rem:matower (C63); prop:sc2 (C93, was rem:sc2); the integer-count sentence in prop:marked's paragraph (C7); the
  exemption sentence in prop:ruleT's paragraph (C86); Masselot's first set for (27,14,5) on Z3 x Z9 in ex:n464.
- C42's n = 169 sentence recomputed (`build/b1`, inline): for all 15 parameter sets of KleinTomographyRows the twisted
  triples are the permutations of ±(13,0,0), ±(12,4,-3) (residues ±e_j mod 4), and every z with the two moments is odd
  at one point and = 2 mod 4 at the other two; the test of part 2 holds for all 15.
- rem:sc2 against Lean: `TwoPowerRing.two_pow_dvd_of_negacyclic` (an antiperiodic d with negacyclic autocorrelation
  4^e [i = 0] has 2^e | d) and `TwoPowerSlices.one_active` (2^e | x_j and sum x_j^2 = 4^e: exactly one x_j nonzero, = ±2^e)
  are the two steps; `TwoPowerSlices.level_of_ac` (TwoPowerSlicesRow.lean, in the root) joins them: f on Z_{2^(m+1)}
  with autocorrelation 4^e [i = 0] + mu has f(t) - f(t + 2^m) = ±2^e at exactly one t < 2^m, 0 elsewhere. That is the
  remark, stated for an integer function instead of the contraction of an SDS. Verdict: Lean states it. Now
  Proposition prop:sc2, stated for f (what Lean proves); the SDS sentence follows it, by Result lem:contraction.
- Other App. B fixes: prop:spike's "McFarland's theorem [Tan, Thm 3.4]" -> Result thm:mcfarland (the audit's citation
  slip); "Three further criteria" -> "Two" (prop:marked now stands before); the opening rewritten (what qualifies;
  Section sec:method-case for how Lean evaluates a test, Appendix app:searches for the searches).
- App. B pointers `Section~\ref{sec:method}` -> `Appendix~\ref{app:searches}`: prop:blockquot's paragraph, prop:sc2's,
  prop:levels', thm:dichotomy's, the joins' opening (5); the opening's pointer -> sec:method-case.
- Main-text comment changes needed by appendix.py (no printed change): `% C45` off thm:turyn (characters.tex), `% C86` off
  thm:exempt (descent.tex), `% C42` off thm:ils (lines.tex). Printed main-text change: characters.tex's two
  `Remark~\ref{rem:sc2}` -> `Proposition~\ref{prop:sc2}` (the label moved).
- `appendix.py`: sections list (introduction added, moved-to-appB removed, census before technical); CLOSER rows for
  the nine examples (the Lean theorem of the case), prop:marked (with the integer form), rem:matower, prop:sc2,
  prop:klein; NOTE for thm:main (a pointer to instances.csv / cases.tsv); EXTRA for the two searches of App. C (C52,
  C103); RENAME for C86, C52, C103 (namespaces); a remark gets a row only if CLOSER lists it. 115 statements + 2 rows.
- `sieve.py`: new criterion `klein` (label prop:klein) for Z44's KleinTomographyRows; `twist` -> ex:twist;
  `sc2` -> prop:sc2; `matower` -> rem:matower; `baumert`, `lift` -> app:searches. `overview.py`: the reach table's
  rows "Slice profiles" -> prop:sc2 and "The Ma tower" -> rem:matower (WP1.7); its section lists without
  moved-to-appB, with data. `data/reach.tsv`, `data/curate_reach.py`: rem:sc2 -> prop:sc2.
- App. C: `sections/data.tex` edited by `build/b1/data_edit.py`: paragraphs Baumert's method (C52), Contraction, then
  lift (C103), Searches on the open cases (labels E, N), The building-set search for (243,177,96) (E24); tab:tests
  rows updated (prop:sc2, prop:klein, pointers "below"). Labels app:data, app:searches, app:triples unchanged.
- `sieve.py` rerun: `build/sieve.tex` byte-identical to before (all totals, the flow, the waterfall); per case, family
  and basis unchanged; changes only in `criterion`/`lean_criterion` (ils -> klein: 52 credited, 67 by Lean proof) and
  `label` (thm:ils -> prop:klein 52; thm:tomosq -> ex:twist 2; rem:sc2 -> prop:sc2 13; C63 -> rem:matower 2;
  C52 -> app:searches 2; C103 -> app:searches 4). `data/cases.tsv`: `sieve_criterion` ils -> klein in 52 rows.
  `build/census.tex`, `build/numbers.tex` unchanged.
- Build: `latexmk -outdir=build/b1` exit 0; no undefined reference or citation, none multiply defined; 85 pages
  (App. A pp. 57-59, B 60-74, C 75-80, D 81-84). App. D (`sections/reach.tex`) untouched; its references resolve.
  One-off scripts of this step are in the git-ignored `build/b1/` (assemble.py, check_merge.py, data_edit.py,
  patch_scripts.py, patch_appendix.py, fix1.py).

## Label changes

- rem:sc2 -> prop:sc2 (Remark -> Proposition). New: prop:klein, ex:twist, rem:matower, app:tech-counting,
  app:tech-characters, app:tech-primeonce, app:tech-descent, app:tech-lines. Unchanged: app:lean, app:technical,
  app:data, app:searches, app:triples, app:reach, and every statement label of App. B.

## Main-text pointers for B2

`Section~\ref{sec:method}` for "the search", to `Appendix~\ref{app:searches}`: characters.tex l. 138 (rigid images),
l. 345 (divided contraction); primeonce.tex l. 135 (rule W); descent.tex l. 70, 154, 166, 204, 361, 403, 433;
lines.tex l. 48, 146. introduction.tex l. 64 (Organization: "Section sec:method describes the searches" -> the
searches are in Appendix C; sec:tables is the alias to remove at C11). Stay on sec:method (they mean the
formalization): introduction.tex l. 37, 59; preliminaries.tex l. 6; census.tex l. 36; constructions.tex l. 5.
Further pointers the new appendix statements invite: characters.tex's reach paragraph ("Ma's lemma repeated up the
tower" -> Remark rem:matower); lines.tex l. 47 (the Z44 count includes the KleinTomographyRows cases of prop:klein)
and its reach paragraph (prop:klein, ex:twist not named); §6's sentence pointing to Baumert's method (WP1.2);
§8/§9 search mentions to "Contraction, then lift" (WP1.3); descent.tex near thm:exempt can point to prop:ruleT's
exemption sentence.

## Unresolved

- prop:klein part 2 is stated with R the exact set of residues; Lean's `kleinKill` takes any list R that contains
  them (and bounds Bd, Bz). Equivalent, but for the refuter.
- prop:sc2's printed proof follows Lean's two steps; Lean's statement is for f : N -> Z of period 2^(m+1).
- First public record (data/cases.tsv): Johnson's dataset for the 11 Z76 cases, the 4 ExemptRows cases and the 2 Z64
  cases; not said at these statements (the brief names Masselot for the lift cases only; §9 has the totals).
- prop:marked's paragraph now credits He-Wu Lemma 4.1 for the bounds on m_h (C7's corrected credit line); 306.4 and
  304 are taken from claims/C7.md and MarkedCountsInt.lean's doc, not recomputed.
- E24: the text says what was searched (sums 54, 54, 45; N = Z9^2, Z3^2 x Z9). That these are the only sums and
  subgroups (E24's fact F7, on paper, not reviewed) is not claimed.
- The reach table has no row of its own for prop:klein / ex:twist (App. D stays): their cases stay in the rows
  "Line tomography" and "Tomography at n = p^2".
- frame.md's list L not edited (rem:sc2 is off it now).
- The support audit's unnamed fixed-subgroup criterion (C66, no Lean name printed) is unchanged.

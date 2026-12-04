# Work order s04: Section 4, Self-conjugacy and character values

Write `sections/new/characters.tex` (section number 4, `\label{sec:family4}`; title "Self-conjugacy and character
values"). Frozen text: `sections/characters.tex` (all of it); from `sections/technical.tex` Theorem `thm:block`
(old B.12) with the identity of Remark `rem:defect` (old B.10); from `sections/census.tex` Theorem `thm:cw195`
(old 9.4) with its proof. Budget: about 4,000 words (now 5,132 plus about 600 moved in). This is the largest theory
section; if the budget cannot be met without cutting a proof of ours, say in the report which statements could move
to the appendix of further criteria, and do not move them yourself.

## Structure

4.1 Turyn's congruence · 4.2 Ma's lemma · 4.3 Characters of p-group quotients

The run-in heads of the frozen text become `\paragraph{…}` with descriptive names (Hd6, Cv31): not "The box bound"
but the interval bound; not "Ma at its edge" but Ma's lemma at the bound p^b ≤ 2c; "Rigid images", "Halving",
"The divided contraction", "Sylow divisibility", "The cube rule" may stay as names of results if each is defined or
self-explaining. Opening: three or four sentences; the list "Ours are …" and the pointer to the criteria table go.
The standing convention "a is the contraction of D to a quotient H of order N with fibres of size c" may stay as one
sentence, but every named statement restates what it needs (En12: 4.2, 4.10, 4.13, 4.17, 4.18 now lean on "in this
setting" or "under the hypotheses of Result 4.8").

## Statements

| Label | Becomes | Notes |
|---|---|---|
| `thm:turyn` | Result (Turyn; as published) + Corollary, label on the Corollary | The frozen Result is our form with "an elementary proof" (En6). Result: Turyn's self-conjugacy lemma as published, read from Pott (`scratch/lit-p2/pott-1995.pdf`, Lemma 1.2.15, p. 24) or Tan; Corollary (the form we use): the congruence of the coset sums, with its short proof. New label for the Result: `res:turyn`. |
| `prop:box` | Lemma (interval bound), label kept | A two-line inequality (En15). Self-contained (En12); the awkward "for s′ = s or s′ = −s and some residue 0 ≤ t₀ < q" stated as a mathematician would (En4), same content. |
| `thm:selfconjvalue`, `rem:selfconjvalue` | Result (as published) + Corollary (the form we use) | En3. Published form: Tan (`reviews/R56/tan2018.txt`); check whether it is Tan's Result 2.3 or 2.6 (open point of the support audit) and cite the right one. The Corollary keeps `thm:selfconjvalue`; the Result is `res:selfconjvalue`; the remark's label goes. |
| `thm:descent`, `rem:descent` | Result (McFarland; see Miller §3) + Corollary | En3. McFarland's 1990 paper is not on disk: quote the published form from Miller (`scratch/r-mcfarland/lit/miller-2511.10231.pdf`, §3) with "see". Labels as above (`res:descent`). |
| `thm:rigid` | Theorem (rigidity) | Heading: the name only. Claim only the signed form (handoff: Lander §4.4 could not be obtained); after the statement, once: for λ = 0 cf. the remark after Arasu–Gordon–Zhang Lemma 2.5 and Tan Thms 4.6, 4.10. Its text refers to multipliers: they are now in Section 2.4 (`thm:mcfarland`, the set M(n, e) of `eq:mset`). |
| `thm:ma`, `rem:ma-general` | Result (Ma's lemma as published) + Corollary | En3: the frozen "Result 4.8 (Ma's lemma)" is a consequence of Ma's lemma. Published form from Tan (Result 2.7) or Pott (Lemma 1.5.1 if it is there); Ma's thesis is cited through them. Labels: `res:ma`, Corollary `thm:ma`. |
| `prop:maedge` | Proposition (Ma's lemma at the bound p^b ≤ 2c or a better descriptive name) | Self-contained. Credit for the method: Turyn (source-check, new credit). |
| `ex:ma-noncyclic`, `rem:ma-noncyclic` | Example + one sentence | En10: the Example keeps the set with parameters (9, 8, −1) on Z₃² and what it shows (the conclusion of Ma's lemma with one subgroup of order p does not extend to a non-cyclic Sylow subgroup; the set has the form of Ma–Schmidt's lemma, a sum over the four subgroups of order 3; this decomposition is formalized, the frozen "proved on paper" is stale). The open question (whether Ma–Schmidt's lemma for a non-cyclic Sylow subgroup holds for signed difference sets) is one sentence here; its full text goes to the report for Section 12. See also the last paragraph of `drafts/fix/intro-material.tex`. |
| `cor:macomb` | Corollary or Proposition with the attribution in its name (Turyn) | En6: the frozen Result is followed by our argument ("Indeed, …"). Turyn's paper is not on disk: keep the frozen statement, cite Turyn Thm 6, Lemma 5 with "see". |
| `thm:cw195` (moved in) | Theorem (no CW(195,100)), after `cor:macomb`, with its proof | St7. The step from CW(65,25) is not "halving": it is the division of the contraction to Z₆₅ by 2 (the descent corollary `thm:descent` with m = 2); fix the word (support audit U8). State it as a theorem about circulant weighing matrices and signed difference sets with parameters (195, 100, 0). |
| `thm:halving`, `rem:halving` | Theorem (halving) | En4, En7: heading the name only; the statement gives the conclusion (which divisibilities hold and which quotient carries a signed difference set with which parameters), not "let k′, λ′ be integers with 4k′ = k + λ …". The remark (those integers always exist; formalized) is absorbed and goes. Work the restatement out from the frozen statement and the remark with care, and put the exact difference to the formalized statement in the report (for the Lean index). Credit after the statement, once (Arasu 1998 Thm 4, Schmidt–Smith for λ = 0, as the frozen heading says). |
| `ex:halving`, `cor:mod8` | Example; Corollary (the condition modulo 8) | Self-contained (En12). |
| `prop:divided` | Proposition (the divided contraction) | Self-contained; enumeration (a), (b), (c) (En14). |
| `thm:block`, `rem:defect` (moved in) | In 4.2: Lemma (the identity of the old Remark B.10) and Theorem (block structure at n = p^{2a}) with a short proof | Mt10: the lines section's proof rests on it, so it stands here. The identity and its bound are Arasu–Davis–Jedwab's for Hadamard difference sets (source-check "NEW CREDIT P2"; Pott pp. 62–63 on disk): credit them. If the identity is not formalized (the frozen remark says "proved on paper"), it is a `lemmad`. The propositions that follow B.12 in the appendix (`prop:blockB`, `prop:blockM`, `prop:blockZ`, `prop:blockquot`) stay there. |
| `thm:smallexp`, `rem:smallexp` | Theorem; the remark is deleted (En2) | Put what the remark claimed into the report (it is not printed any more). |
| `thm:sylow`, `ex:sylow` | Theorem (Sylow divisibility); Example | Enumeration style. The Example: one computation; the frozen claim "for an odd prime the smallest such case is (275,126,1)" is false as stated (evidence log item 7) and goes (En13). |
| `thm:cube`, `ex:cube` | Theorem (cube rule); Example | "Sharp: the Paley sets of GF(27) and GF(243) attain it": add the two checked values (support audit U6: w = 1, r = 3 and w = 2, r = 5). |

The unnumbered subsection "The reach of the character criteria" goes (Hd2); one closing sentence may point to the
further criteria of this family in Appendix~\ref{app:technical}.

## For the report (must not be lost)

- Credits to non-archival sources removed here (for the Introduction and the sources table), each with its
  statement: Gokanakonda's preprint (Thm 3.1: the case H = G, j = 1 of Turyn's congruence stated first), and any
  other you meet (ProofXiv notes, Masselot, repositories).
- All counts and "is ours" statements removed, by statement (for the Introduction and the criteria table).
- The cut to make in `sections/technical.tex` and `sections/census.tex` once your section is in (the moved
  statements and the sentences that introduce them), and every place there that refers to them.
- The text of the open question on Ma–Schmidt's lemma, for Section 12.
- Not in this section now: the E-pattern criterion (claim C113), which will stand in the appendix of further
  criteria; note where a pointer to it would fit in 4.2.

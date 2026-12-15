# Credit fixes after R118 (ProofXiv A, B) and R119 (Johnson), 2026-11-30

Not committed. `sections/descent.tex` not touched by this pass. Scripts and push snapshots: `scratch/credit-fix/`.

## Public record used

- Push heads of origin/main from `gh api repos/qedavid/solverz/events`: ... 9dcc5b33 (2026-11-09T14:28Z), 56d27302
  (2026-11-16T12:35Z), b6867622 (2026-11-19T02:16Z, last).
- C8 (support parity, odd count of zero pairs): `claims/C8.md` public in d7df481c (2026-11-06T17:10Z). The 377 Z11 rows
  marked `none` first in b6ebdc97 (2026-11-07T12:24Z). Equality case (planar zero set) on paper in the public P2 draft
  (7ed6a6f2, 2026-11-09); its Lean (`zeros_unique`, c76f1dd2, 2026-11-20) was never pushed, so B (19 Nov) has the first
  public Lean of it.
- A's 62 rows against 9dcc5b33 (last push before A's 16 Nov): all public before A except N319, N320 (no Solution) and
  10 Solution rows: Z96 N322, N329, N330, N332, N667; Z101 N670, N671, N674, N676, N677 (not in 56d27302 or b6867622
  either). Z14, Z23, N463 (Z49), N89 (Z11) public from b6ebdc97 (7 Nov).
- RDS signed combinations (`ideas/I15.md`, the (64,18,2)/(64,46,30) families) public from b6ebdc97 (7 Nov), before A's
  question for a uniform construction.
- Octic cyclotomic (25,12,1) and the q = 1 mod 8 cyclotomy search: public P2 draft of 2026-11-09 (7ed6a6f2), before A's
  Prop 4.2 / Rem 4.3. So R118's "A goes beyond us" there is wrong.
- Order-64 PDS search (NL_8(2) = (64,18,2,6) and L_8(3) = (64,21,8,6) in all abelian groups of order 64): `reviews/R9.md`
  F13, public by 9dcc5b33, before A's Prop 4.5.
- B's 557 rows: all public in our repo by 7-9 Nov except Z97's 3 (N32168, N32169, N32171), first public in B.
- URLs: Johnson's census names ProofXiv 3cd746a4 = 16 Nov = A and d2f7c98f = 19 Nov = B (R119 section 1).

## Edits, old -> new

### sections/counting.tex
1. Intro: "condition on weighing matrices, and we found no earlier statement of the second." -> "condition on weighing
   matrices, obtained independently in~\cite[Thm.~1]{proofxiv-b}, and we found no earlier statement of the second."
2. `rem:parity`: "\begin{remark}[proved on paper]" + "The proof gives more than Lean states:" -> "\begin{remark}" (Lean
   names in a comment: IsSDS.odd_card_zeros_pairs, IsSDS.existsUnique_zeros_of_planar, IsSDS.zeros_autocorr, all in the
   root) + "The proof gives more:" (R118 item 4).
3. "...as given by Seberry; we found it stated for $\lambda\neq0$ nowhere. Its case $d=1$ is~\cite[Cor.~4.5]{he-wu}." ->
   "...as given by Seberry. For general $\lambda$ we found no statement in print before~\cite[Thm.~1]{proofxiv-b}, which
   obtained it independently, with the equality case and a Lean proof.\footnote{This criterion was posted in the
   project's public repository on 6~November~2026, and the cases it settles on 7~November~2026.} Its case $d=2$ is
   also~\cite[Prop.~5.1]{proofxiv-a}, its case $d=1$ in part~\cite[Cor.~4.5]{he-wu}. The hypothesis of~\cite{proofxiv-b},
   that $v$ and $\lambda$ have opposite parities, is the same as ours: [v even forces lambda even]." ("nowhere" is false
   with B counted; footnote dates split because the rows were pushed a day after the claim.)
4. `ex:parity`: added "This is also the example of~\cite{proofxiv-b}." (R118 item 5)
5. `ex:complement`: added "\cite[Thm.~3.1]{proofxiv-a} gives another proof, through the subgroups of order~$3$, with a
   Lean check." (R118 item 8, without its "Gordon's update lists this case" clause: our N3 was public on 5 Nov, before
   Gordon's 12 Nov update, so the clause only served a priority order that does not hold.)

### sections/moved-to-appB.tex (thm:planar)
6. After "Theorem~\ref{thm:planar} settles \lrows{PlanarZerosRows} cases." added: all have v = 343, d = 19; excluded first,
   by another route, in~\cite[Cor.~2]{proofxiv-b} (zero set would be an abelian planar difference set of order 18 on 343
   points; none exists); thm:planar is the general criterion. (R118 item 7)

### sections/tables.tex (corrections)
7. After "...the repository has since corrected it." added "The corrections for $(27,14,5)$ and $(27,17,8)$ in
   $\mathbb{Z}_3^3$ are also in~\cite[Prop.~4.6]{proofxiv-a}." (R118 item 13; "also", ours were sent/public 9 Nov)

### drafts/constructions.tex
8. PDS sentence: "(not checked in Lean)" -> "(not checked in Lean; \cite[Prop.~4.5]{proofxiv-a} reports the same from an
   independent search, together with the $(64,18,2,6)$ case)". (R118 item 10, reworded: our search was public first)
9. "For all other sets we found neither ... in print; the searches are listed in the repository." -> new sentences: sets
   for 10 of our cases (orders 48, 64) posted first in A (Table 2), 400 more in Johnson's dataset; Thm rdscomb(1) gives A's
   (64,18,2) sets on six groups and (64,46,30) on four by construction, "a uniform construction of the kind asked for
   there"; then the old sentence with "apart from these two postings, which have further sets of ours found
   independently". Counts hard-coded with a source comment, to move into existence.py. (R118 item 11, corrected: A first
   for 10, not 26; R118 cited Thm rdsminus too, but only rdscomb(1) gives these)
10. (25,12,1) example: added "Up to an affine map it is a signed union of four cyclotomic classes of order~$8$ in
    $\mathrm{GF}(25)$, three with sign $+1$ and one with sign $-1$; such a set was found independently
    in~\cite[Prop.~4.2]{proofxiv-a}." (R118 item 12, reworded: ours public 9 Nov)

### data/existence/credits.tsv (the drafts' tab:credits, replacing tab:sets)
11. hcg-m1: + " (also~\cite[Prop.~4.6(3)]{proofxiv-a})"; pds-pcp: + " (also~\cite[Prop.~4.6]{proofxiv-a}, which lists
    them as corrections)"; pds-hyperoval, pds-rook: + " (also~\cite[Prop.~4.6]{proofxiv-a}, which lists it as a
    correction)". (R118 item 9; ours public 5-7 Nov, so "also" only)

### refs.bib
12. Added proofxiv-a (Claude (Anthropic); run and submitted by Aleksandr Bersenev; v1 16 Nov 2026; URL 3cd746a4...),
    proofxiv-b (GPT-6 (OpenAI), operated by bay-astra2; 19 Nov 2026; URL d2f7c98f...), johnson-sds (concept DOI
    10.5281/zenodo.24543367, v1.1 2026-11-29; v1.0 10.5281/zenodo.24543368, 2026-11-25, its own title), masselot
    (10.5281/zenodo.21901580, "Certified small signed difference sets: CNF and DRAT proof archive", v1.0 2026-08-12),
    gokanakonda (10.5281/zenodo.22741543, "Hyperoval constructions and coefficient obstructions for signed difference
    sets", v1.0.0 2026-09-13). Titles and dates of the last three from the Zenodo API.

### solutions.md
13. Appended "First public record: ..." to the Origin cell of 63 Solutions (rows they settle the same way, not in
    b6867622; script `scratch/credit-fix/notes.py`): Johnson for 2,275 rows over Z34, Z46, Z47, Z50-Z99, Z101-Z110; A for
    Z96 (5) and Z101 (5); B for Z97 (3). Nothing for Z1-Z33, Z35-Z45, Z48, Z49, Z100. Z34 (2 sets, N31751, N31757) gets
    a Johnson note: R119 lists it as the exception to "Z1-Z45 first". Johnson's v1.0/v1.1 split per row is unknown
    (R119), so the notes name both dates.

### corrections.md
14. Line 12: "still Open in 0363d5b" -> "in 0363d5b N14604 and N31832 are still Open, N63319 is renamed [5,5,19] and Yes
    (prime power pair q = 19, r = 25, with a set; R119)".

## Not applied

- R118 item 2 (`thm:parity` header "for general $\lambda$ \cite[Thm.~1]{proofxiv-b}"): would attribute the theorem to
  B; ours was public first. B is cited in the text instead.
- R118 item 4's "The equality case is also in [B]" inside `rem:parity`: said once, in the paragraph after it.
- R118 item 6 (tables.tex: "557 ... excluded first in [B], 62 ... in [A]"): premise wrong (our repo was first for all
  but Z97's 3 rows and the 10 A rows); per-row priority is in solutions.md. A census sentence belongs to §9 with counts
  from numbers.py.
- sections/constructions.tex (tab:sets etc.): left alone per the brief; the drafts carry the edits.
- Follow-up, not done: the drafts' "For \exTriplesNew{} triples no set on any group was known before ours" may need
  the same A/Johnson check per triple.

## Build

`latexmk` in papers/P2 (17:24): exit 0, no LaTeX warnings, no undefined references or citations, 48 over/underfull
boxes as before; bibtex warnings only the old "missing pages". Another session was editing P2 at the same time
(results.tex, technical.tex, moved-to-appB.tex holding block, descent.tex, ...); those changes are not from this pass.

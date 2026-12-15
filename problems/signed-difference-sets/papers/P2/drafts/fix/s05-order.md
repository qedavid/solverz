# Work order s05: Section 5, Primes dividing n exactly once

Write `sections/new/primeonce.tex` (section number 5, `\label{sec:family5}`; title "Primes dividing
\texorpdfstring{$n$}{n} exactly once"). Frozen text: `sections/primeonce.tex` (all of it). Budget: about 1,700
words (now 2,257).

## Structure

5.1 Vanishing modulo p and Wilbrink's theorem · 5.2 The slice congruences and their consequences

Opening: three or four sentences: why a prime p ∥ n is outside Section 4, the two classical tools, and the new
result of the section with its three consequences, by content and number, not by letter. The sentence on what was
"posted first" and the pointer to the criteria table go.

## Statements

| Label | Becomes | Notes |
|---|---|---|
| `thm:modq` | Result (as published) | Check the citation against Pott (`scratch/lit-p2/pott-1995.pdf`): the item list has the source check's correction for this statement (which proposition and page); if the frozen statement is our form of it, make it Result + Corollary as in Section 2.4. |
| `thm:wilbrink` | Theorem with the attribution in its name ("Wilbrink, Arasu; for difference sets") | En6: the frozen Result carries a "Proof for signed difference sets", so it is a theorem of this paper with attribution. Keep the proof. Its hypothesis "2 a multiplier in the sense of Result 6.7" now refers to Section 2.4 (Corollary `thm:mcfarland`, the set M(n, e) of `eq:mset`); state the hypothesis so that the theorem is readable alone. |
| `thm:slice` | Theorem (slice congruences), label kept | The user's decision En15: a Theorem with this descriptive name; the prose says "the slice congruences" or the number; the words "slice lemma" leave the paper. "Slice" (the restriction a_i of a to the coset of V indexed by i ∈ Z_p, with sum z_i) becomes a numbered Definition before the theorem (En9), with the figure `\input{figures/slice}` if it still helps (check that it reads without colour). The statement and the proof use the group-ring notation of Section 2 where it is natural and the formula on values with the Kronecker delta where the proof computes with values. |
| `cor:ruleP` | Corollary (large primes) | No "rule P" (En8). State all its hypotheses (the frozen opening drops "p ∤ w" and "p exactly divides n"; support audit U10). |
| `ex:ruleP` | Example | One computation. The claim "the smallest that only rule P excludes…" is false and goes (evidence log item 8; En13). |
| `cor:ruleW` | Corollary (slice weights) | No "rule W". |
| `thm:ruleR` | Theorem (a multiplier theorem for p ∥ n) | No "rule R". Uses the notions of Section 2.4. |
| `ex:ruleR` | Example | (69, 64, 25): keep the computation; "no other criterion of the table excludes it" is false and goes (evidence log item 9). |
| `rem:sliceh` | Out (Mt7, En2) | The remark on Z[ζ_h]-valued functions and Butson Hadamard matrices is not printed. Put its statement and what is known about it into the report (a possible follow-up; the support audit records that it was proved on paper and reviewed, R106). |

The unnumbered subsection "The reach of the criteria at a prime dividing n once" goes (Hd2); one closing sentence
may point to further criteria of this kind in Appendix~\ref{app:technical}.

## For the report (must not be lost)

- Credits to non-archival sources removed here, each with its statement: 4ndrxxs's repository (the diagonal case
  i = j of the slice congruences posted first, found independently; decision WP4.5), Gokanakonda's preprint and any
  other source on who had Corollary `cor:ruleP` or its cases first. These go to the related-work paragraph of the
  Introduction and the sources table. Record exactly what the frozen text says about each.
- All counts and "is ours" statements removed, by statement.
- The night's result on the examples of Corollary `cor:ruleP` (item list, `night1-results.md`: which candidate
  cases the second test excludes and which stayed undecided), in case the Introduction or the tables need it.

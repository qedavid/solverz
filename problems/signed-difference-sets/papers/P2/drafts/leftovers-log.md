# Leftovers log (open-items rows Tables, Figures, Stale pointers), 2026-11-29

One agent; no commits. Small Edit replacements only (the §3 intros agent edits results.tex meanwhile).

## 1. Figure references

- preliminaries.tex, after the paragraph following lem:contraction: + "Figure~\ref{fig:contraction} shows the lemma on a signed
  difference set in $\mathbb{Z}_6$."
- results.tex, line tomography: "\emph{line tomography}." → "\emph{line tomography} (Figure~\ref{fig:lines})."
- fig:open: §3 states no totals (only the end-of-§3 `\input`); the introduction does. introduction.tex: "\stillOpen{} cases remain
  open (Section~\ref{sec:open})." → "…(Section~\ref{sec:open}); Figure~\ref{fig:open} shows the open cases by order, before and
  after." The figure floats at the end of §3 (p. 25) while cited on p. 1–2; moving it to §1 or §7 is still open.

## 2. Inertia: reach.tsv 45 vs \zrows{Z77} 44

- Same baseline: instances.csv at p2-baseline-3 and the working copy agree (45 InertiaRows rows, 44 with solution Z77).
- The one case: N491, SDS(55,46,35) in Z_55, Open@e3bf810, status none, lean `InertiaRows.n491_not_hasSDS`, solution empty.
  Gordon's update 0363d5b decided it first (Cyclic exhaust), so it is not a Solution (scratch/solutions-draft/unplaced.tsv,
  the user 2026-11-25; reviews/R97 B10 45 → 44; paper review completeness.md); numbers.py counts it in \leanOther.
- Why the counts differ: reach.tsv's `settled` is reach-scan/own.py's own rows, every `none` row whose Lean name is in the
  rule's row module (InertiaRows), Solution or not: 45. \zrows{Z77} counts our rows (source Open, Lean, solution Z77): 44.
- Checked for all 37 reach-scan criteria at the baseline: own rows = own rows among Solutions everywhere except Inertia (N491).
- Nothing changed: the data is right, the printed overview uses 44, the 45 is printed nowhere (inertia is not in the "Other
  criteria" block, which prints reach.tsv's settled), and "each script reproduces every case its criterion settles in Lean"
  still holds (45 ⊇ 44).

## 3. cor:mod8's citation

- `HalfCert.not_hasSDS` (MaDescentFull.lean): c = 1 halving, no SDS on the halved row ⇒ none on the row: thm:halving's, not this.
- `not_hasSDS_of_maDescent` (MaDescent.lean): Z_{2r} × K, c = |G|/(2r|K|), 2^i x = −x on K, 4 ∣ k − λ, CycloFacts 2 r,
  s² = k + λ(v − 1); kills when 8 ∤ ±2s − (k + λ(2c − 1)). Matches the printed corollary as cor:macomb's scope row does:
  CycloFacts 2 2^(j−1) is (C), discharged by General.cycloFacts_pow; the test over s′ = ±s is equivalent because s is even
  whenever an SDS exists (s² = n + λv, v even, 4 ∣ n). Verdict kept "as stated".
- appendix.py: CLOSER + `"cor:mod8": ["not_hasSDS_of_maDescent", "DescentCert.not_hasSDS"]`, cor:mod8 added to REPLACED (as
  thm:edge, cor:edgeblocks), so C26's HalfCert.not_hasSDS is dropped here; it stays in thm:halving's row. `python appendix.py`:
  81 statements. appendix.tex row: "DescentCert.not_hasSDS, HalfCert.not_hasSDS" → "not_hasSDS_of_maDescent,
  DescentCert.not_hasSDS".
- data/scope.tsv cor:mod8 difference text updated to the new citation (verdict unchanged, so the scope macros are unchanged).

## Build

`latexmk -outdir=build/leftovers`: first run "too many passes" (results.tex changed under it by the other agent); rerun exit 0.
No undefined references, no LaTeX warnings; box messages identical in count to build/intros and build/figures (3 overfull
alignments, 34 underfull, all pre-existing). PDF text: "Figure 1/2/3" resolve.

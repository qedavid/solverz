# P2 audit, section by section (plan step 7; planned with the user 2026-12-04)

## What each auditor checks (all four)
1. **Specialist's read.** As Gordon, Schmidt or Tan would read it: what is wrong, odd, unconventional, overclaimed or
   unclear for the field (terminology, notation, how results are stated, credited and proved); what a referee would
   object to. This covers what the user's own read cannot.
2. **Statements vs Lean.** Every numbered statement against its Lean theorem in Appendix D: same hypotheses, same
   conclusion, same generality; a dagger or "not formalized" wherever Lean has less.
3. **Proofs and examples.** Every proof step re-derived; every example and printed set recomputed (own scripts).
4. **Numbers and credits.** Every number traced to its macro and data file; every attribution and theorem number
   checked against the source where we have it (`scratch/lit-p2/`); missing citations a specialist would expect.

## What it hands back
One Review per part (`reviews/R137` onward, scripts in `reviews/R<n>/`), format as `reviews/R134.md`. Findings ranked:
**wrong** (a false statement, proof gap, wrong number or credit), **overclaimed** (says more than Lean or the source
has), **unclear or unidiomatic** (a specialist would stumble or object), **minor**. Each: page and line, the problem,
why a specialist would mind, a proposed fix. The auditor edits nothing; the user and the researcher go through the
findings and the researcher applies the agreed fixes, part by part.

## Parts and models
Split by size (8 to 12 pages). Fable on the mathematical core, in order of importance, two at once; Opus at xhigh
effort on the lighter parts. If Fable's usage runs out, the remaining Fable parts fall back to Opus xhigh.

| Part | Pages (build of 2026-12-03) | Content | Model | Wave |
|---|---|---|---|---|
| F1 | 10-21 | Sec 4 Self-conjugacy and character values | Fable | 1 |
| F2 | 31-40 | Sec 7 Multipliers | Fable | 1 |
| F3 | 41-48 | Sec 8 Combining several quotients | Fable | 1 |
| F4 | 22-30 | Sec 5 Primes dividing n once, Sec 6 Field descent | Fable | 1 |
| F5 | 49-56 | Sec 9 Constructions | Fable | 1 |
| F6 | 68-77 | App A, first half | Fable | 1 |
| F7 | 78-87 | App A, second half | Fable | 1 |
| O1 | 4-9 | Sec 2 Preliminaries, Sec 3 Counting conditions | Opus xhigh | 1 |
| F8 | 3 | Sec 1 Introduction (once written) | Fable | 2 |
| O2 | 57-62, 67 | Sec 10 Application to Gordon's table, Sec 12 Open problems | Opus xhigh | 2 |
| O3 | 63-66, 103- | Sec 11 The Lean formalization, App D the index | Opus xhigh | 2 |
| O4 | 88-102 | App B Computer searches, App C Tables | Opus xhigh | 2 |

Wave 1: the stable parts, now. Wave 2: after the new baseline (numbers in Sections 10, 11, App C change) and the
Introduction. The trim comes after the audit's fixes; it cuts text but changes no statement, so findings stay valid.

## The brief (the same for every part; fill in the part)
Inputs: `papers/P2/build/main.pdf` (page numbers) and `papers/P2/sections/*.tex` (line numbers); the index
(Appendix D, `appendix.py`'s output) and `lean/SignedDifferenceSets/`; the data (`numbers.py`, the generators,
`data/`, `instances.csv`, `objects/`); the sources in `scratch/lit-p2/` (read only, never run anything from them);
the writing guide and decisions in `papers/P2/drafts/` (`review-decisions.md`, `audit/README.md`). Rules: read-only
except its Review and scripts; no commits, agents, downloads; keep 4 GB RAM free, below-normal priority; Lean only
through `scratch/lean-slot.sh`; write findings as it goes; report before its context runs out. Plain English, no
em dashes.

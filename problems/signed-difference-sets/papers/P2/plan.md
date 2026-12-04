# P2 revision plan (2026-11-28)

From the 25 decisions in [revision.md](revision.md) (numbers in brackets). Order: A fixes the data and the new results,
C rewrites on fixed data, D checks. At most 3 agents at a time; efforts are rough, agent time unless marked "me".

## A. Data and new results (parallel)

| Step | What | Depends on | Effort |
|---|---|---|---|
| A1 | Unbuilt Lean row files: agent running (inventory, build). Then: root imports, a claim for IndexQ (and any other criterion without one) and its refuter review, instances.csv updated, new rows proposed to the user as Solutions [17] | agent report | me 1–2 h + review 1–2 h |
| A2 | Cross-table, stage 2: run the 35 validated rules on the open cases of the inventoried tables, never firing on a known object; stage 3: Lean bridge lemmas and one theorem per hit [22] | inventory report; downloads need the user | 3–6 h + Lean per hit |
| A3 | Transfer theorem: agent running; if proved, review and integrate, its predicted cases settled [14d] | agent report | me 1 h + review |
| A4 | N2996 out of Z50 and our count, credited to Gordon [2] | — | me 15 min |
| A5 | Mark the 106 cases Gordon's 2026-11-12 update decided (diff e3bf810 → 0363d5b, local clone in crosstables/data) [1] | — | me 1 h |
| A6 | Flow-table numbers in numbers.py (He–Wu → ours → corrections → Gordon first → Gordon alone → open) [4] | A1, A4 | me 30 min |
| A7 | Unique-reach column from the committed scan [9] | — | me 30 min |
| A8 | Existence side: method per set (recovered from the search logs), table of the new triples, structure of all known sets (signed or not, multiplier groups, families, multiplier-conjecture test) [14a–c] | — | 3–5 h |
| A9 | Open cases: typology with counts (incl. gcd(v,n) = 1), our search results with the two labels (search kind checked per record), one worked small case [16, 5d] | A1 | 3–5 h |
| A10 | Verification: formalized-as-stated vs certificate-only per quoted theorem; one worked certificate; statistics from build logs; Lean-side cross-check of the generated case statements against the database keys [20] | — | 4–6 h |
| A11 | Examples: per main new theorem the smallest case only it settles [10] | A7 | 1–2 h |
| A12 | Negative results: the no-loss Ma counterexample (a Lean-checked set); whether the quotient-pair weakness is checkable [18] | — | 1–2 h |
| A13 | New baseline tag once A1–A3 settle the data; numbers.py points to it | A1–A3 | me 15 min |

## B. Gordon (the user decides whether anything is sent)

Questions collected in scratch/p2-notes.md. P2 writes his forthcoming paper's credit provisionally ("to appear"),
filled in when he answers [1]; the stored-sets question stays out of P2 until then [3].

## C. Rewrite (me, section by section, each built and committed)

| Step | What | Decisions |
|---|---|---|
| C1 | Findings: draft from understanding.md, reviews, reach and A8/A9; the user goes through it first | 6 |
| C2 | Section 3: tiering (general theorems + proofs + example in the body, case-specific material to an appendix), every used rule stated, descriptive names, doubling, negative-result remark, preliminaries remark, quoted results moved to their use | 5abc, 7, 12, 13, 18, 25ab |
| C3 | Section 5 (credits per construction, existence tables), section 6 split (counts; corrections; CW(195,100) and other hits as "beyond SDS"), open cases, discussion with problems list | 14, 15, 16, 19, 22, 23 |
| C4 | Introduction (what is new and why, share classical vs new, contributions table, flow table, organization), method section (verification, tool errors), figures | 4, 6, 8, 20, 21, 24, 25c |
| C5 | Appendix regenerated with the formalized-as-stated column; EJC style | 11b, 20 |

## D. Check and approval

D1 the refuter's full pass (statements vs Lean, numbers vs numbers.py, citations vs library texts) → fixes →
D2 the user's approval → status `approved`, PDF committed and tagged. Archiving, arXiv and submission are the user's calls.

## Rough total

A: 2–4 days wall time (agents in parallel, the user's downloads for A2); C: 2–3 days; D: about 1 day.

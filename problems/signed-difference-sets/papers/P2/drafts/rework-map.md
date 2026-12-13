# P2 rework: occurrence map (2026-12-13, before R1 to R9)

Where each topic of the user's read (review-decisions.md, "The user's read, 2026-12-13") occurs, at commit 94f536d2.
Paths relative to `papers/P2`. Home = where R2/R3 put it; the others become a pointer or go.

## Conventions (dagger, Result, "(not formalized)", E/N, finite-check soundness, computed)

| Place | What | Fate (R2) |
| --- | --- | --- |
| sections/preliminaries.tex:3-24 (`sec:conventions`) | full rules: dagger, Result, unrefereed Theorem, "(not formalized)", finite check as soundness, computed claims, labels E and N | **home** |
| sections/introduction.tex:163-172 (1.4) | criterion once in Lean; dagger criteria settle no case; Baumert cyclic only; how the library decides a case; certificates; programs untrusted; conventions restated | keep sentence 1 + pointer; rest goes (to 2 / 11.1) |
| sections/introduction.tex:174-178 (1.4) | others' earlier formal certificates | keep |
| sections/method.tex:24-34 (11.1) | lake build --wfail, no sorry/native_decide/axiom, axiom scan, what the reader trusts, programs untrusted | **home** of the trust statement |
| sections/method.tex:36 (11.1) | "Section 2 states what is formalized and what is computed" | pointer (keep) |
| sections/method.tex:115-129 (11.5) | daggered statements listed, E cases, Baumert | R6: unchanged |
| sections/appendix.tex:3-14 (appendix.py:431-) (D intro) | where the library is; how to read rows; "as a test" (finite check) with pointer; Result row form; dagger row; General.; Example; first/last rows; case files | keep only how to read the table |
| sections/census.tex:244-248 (10.6) | "computed, not checked in Lean entry by entry: ... two programs ..." | pointer to Section 2 for "computed" |
| sections/census.tex:281-282, 291 (10.6) | "(computed, not formalized; ...)" | R5: content unchanged |
| sections/tables.tex:34-35, 45 (C.1) | counts "computed, not formally verified" / "(Section 2)" | already a pointer; keep |
| sections/searches.tex:119-127 (B.3) | definition of exhaustive; labels E and N, "neither label settles a case" | R7: B unchanged (detailed definition stays) |
| sections/ai.tex:9 (end matter) | "Statements marked with a dagger and the computed claims are not formalized" | author's own words, kept in step with the release README: unchanged |
| main.tex:48 | comment only | unchanged |
| many "(not formalized)" at statements (characters, constructions, counting, fielddescent, primeonce, technical) | the marks themselves | unchanged |

## State of the table (numbers and tiers)

| Place | What | Fate (R3, R8) |
| --- | --- | --- |
| sections/census.tex:72-97 (10.4, Table 5 `tab:tiers`) | tiers with all counts | **home** |
| sections/introduction.tex:3-11 (intro head) | headline 22,325 / 19,012 / 457 / 18,555; settle/verify definitions; first-record counts | keep headline + definitions; first-record counts go (C.4/Table 16) |
| sections/introduction.tex:32-37 (1.1) | Figure 1 sentence; elsewhere/corrections/Johnson counts; not settled here; unionOpen | one sentence pointing to 10.4 |
| sections/census.tex:43-45 (10.2 closing) | 19,012 settled, rest elsewhere/not settled | goes |
| figures/open.tex caption | v1.2 flow with all counts | R1: only what the bars show |
| figures/sieve.tex caption | 22,325 down to stillOpen; verified | figure, keep |
| sections/abstract.tex | headline | keep |
| sections/census.tex:132-140 (10.4) | unionOpen triples, smallest; searches on not-settled cases | 10.4 content; keep |
| sections/tables.tex:31 (C.1) | ourRows in overlaps | keep |

## History (v1.2, He and Wu, 22,459, v2.0, corrections)

| Place | What | Fate (R3) |
| --- | --- | --- |
| sections/census.tex:16-26 (10.1) | v1.2 rows, He and Wu, openSnapshot, v2.0 date, corrections of 9 November, 105 decided, 60 first in our repo, reference | **home** |
| sections/introduction.tex:25-30 (1.1) | v1.2, He and Wu, openSnapshot, v2.0 decides, gordonSettledVtwo, gordonDecidedOursFirst | goes (all in 10.1) |
| figures/open.tex:31-36 (Fig. 1 caption) | v1.2, He and Wu, v2.0 | goes (R1) |

## First records (first-public credits)

| Place | What | Fate (R3) |
| --- | --- | --- |
| sections/tables.tex:70-115 (C.4 + Table 16 `tab:state`) | per-source First column; definition of first public record | **home** (+ a sets column) |
| sections/introduction.tex:8-11 | oursFirst, oursSetsFirst, othersFirst, exFirstOthers | goes, pointer |
| sections/introduction.tex:43-51 (1.1) | per-source First counts and SetsFirst counts | counts go; source list stays with pointer to Table 16; "where a statement is also in one of them ... we say so" kept |
| sections/abstract.tex:3-4 | oursFirst, oursSetsFirst | abstract, keep |
| sections/census.tex:23-24 (10.1) | gordonDecidedOursFirst (history) | history, keep |
| sections/census.tex:50-52 (10.3) | SetsFirst per source | credit paragraph repeating Table 16: goes (into the sets column) |
| sections/census.tex:99-101 (10.4) | First per source | goes |
| sections/census.tex:142-144 (10.4) | "Table 16 lists the sources one by one ... they agree" | goes (agreement stays in C.4) |
| statement-level "first public in his dataset" (counting.tex:104, multipliers.tex:99,457, technical.tex:889,914) | credits at statements | keep (statement credits) |

## Definitions of settled / verified / not settled here

| Place | What | Fate (R3) |
| --- | --- | --- |
| sections/introduction.tex:5-8 | settle, verify (first use) | **home**; add "not settled here" here |
| sections/introduction.tex:34-35 | "not settled here: we neither settle nor verify" | moves into the home |
| sections/census.tex:28-31 (10.1) | settle, verify, not settled here | goes, pointer |
| sections/census.tex:74-76 (10.4) | "as in Section 10.1" | pointer to the Introduction |
| sections/method.tex:20-22 (11.1) | settled / verified, pointer to Section 1 | already a pointer; keep |
| sections/tables.tex:79-80 (C.4) | columns "split as in Table 5" | keep (table legend) |

## Definition of "case"

| Place | What | Fate (R3) |
| --- | --- | --- |
| sections/introduction.tex:24-25 (1.1) | "we call a parameter set with one group a case" | **home** (first use) |
| sections/census.tex:11-14 (10.1) | "A case is a parameter set together with one group, given by its invariant factors; all counts here are counts of cases. From here on, a set means a signed difference set." | "case" goes, pointer; "invariant factors", "a set" kept |
| sections/method.tex:17 (11.1) | "A case of the table (Section 10.1)" | pointer, retarget to the Introduction |

## Other sources lists

| Place | What | Fate (R3) |
| --- | --- | --- |
| sections/introduction.tex:39-42 | list of other sources | keep, pointer to Table 16 |
| sections/tables.tex:72-78 (C.4) | second list, with scope (Masselot ≤ 36; 4ndrxxs p|v, p‖n, n/p ≤ 30), AI note, Johnson's method | list goes; the facts it alone carries stay in C.4 |

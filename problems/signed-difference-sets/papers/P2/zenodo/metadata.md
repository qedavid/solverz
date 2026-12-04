# Zenodo record of P2's data release

The form's fields as agreed with the user (2026-12-04); counts from the build at `p2-baseline-6`. The record is a saved
draft until the files are uploaded and the user publishes it.

| Field | Value |
|---|---|
| DOI | 10.5281/zenodo.24839500 (reserved) |
| Resource type | Dataset |
| Title | Signed difference sets in abelian groups: Lean 4 proofs of nonexistence for 18,656 cases, and verified sets for 737 |
| Publication date | the day of publishing |
| Creator | Schneider, David Raphael; ORCID 0009-0009-4935-8285; Independent researcher |
| Licenses | Creative Commons Attribution 4.0 International; Apache License 2.0 |
| Copyright | Copyright (C) 2026 David Raphael Schneider. Portions derived from data by Daniel M. Gordon and by the mathmine contributors (Addison J. Johnson's dataset), CC BY 4.0; see NOTICE.md. |
| Contributors | none |
| Keywords | signed difference sets; difference sets; combinatorial design theory; finite abelian groups; nonexistence; Lean 4; Mathlib; formal verification; computer-assisted proof |
| Subject | FOS: Mathematics |
| Language | English |
| Version | 1.0 |
| Publisher | Zenodo |
| Software | repository URL: the snapshot tag (after the push); language Lean; status Active |
| Visibility | Public, no embargo, no community |
| Files | README.md, cases.csv, signed-difference-sets-lean-v1.0.zip (`release.py build`) |

## Description

For each case of Daniel M. Gordon's La Jolla Signed Difference Set Repository (github.com/dmgordo/signed-difference-sets)
that our Lean library settles: the answer, with its Lean 4 proof.

A signed difference set with parameters (v, k, λ) in a finite abelian group G of order v is a map D : G → {−1, 0, +1}
with exactly k nonzero values such that Σ_x D(x) D(x + g) = λ for every g ≠ 0. A case is a group G with parameters
(v, k, λ); the repository lists 70,543 cases.

This dataset settles 19,390 of them in Lean 4. For 18,656 no signed difference set exists. For 734 one exists, shown by
an explicit set; 231 of these sets are Johnson's (Zenodo 10.5281/zenodo.24643024), checked here in Lean. Three further
sets, for parameters outside the repository, are included and marked.

13,781 of the 19,390 answers were first published by this project (in github.com/qedavid/solverz since November 2026, or
here). The others were first published by Gokanakonda (2,967), Johnson (2,499), Masselot (44), 4ndrxxs (36), the earlier
literature (28), Gordon's 2026 update (22) and two ProofXiv notes (13); the column first_public of cases.csv credits
each case.

Files: cases.csv has one row per case: Gordon's key, the answer, the Lean theorem, the set file, the method that settles
it and its first public record. The zip holds the Lean library, the sets and the licences.

How to check: run lake exe cache get, then lake build --wfail SignedDifferenceSets. No proof uses sorry, an axiom of its
own or native_decide, and #print axioms shows only propext, Classical.choice and Quot.sound. A full build takes about 108
hours of module time on an 8-core desktop, and single modules need up to 12.3 GB of RAM; README.md gives the build order
for machines with less than 32 GB.

Use of AI: this work was done with AI tools (Anthropic's Claude models). They searched the literature, found and proved
the nonexistence criteria, ran the searches and wrote the Lean proofs; the author directed the work and decided which
results to keep. Every answer here is checked by Lean 4, and before a result was accepted, a separate AI agent tried to
break it.

The methods are presented in a paper in preparation: D. R. Schneider, "Signed difference sets in abelian groups:
classical methods, new nonexistence criteria and constructions, formally verified in Lean". It proves the criteria behind
the column method, credits the published ones to their sources, and maps each of its results to its Lean theorem. The
method names in cases.csv are the paper's. Once the paper is public, a later version of this dataset links it and gives
each criterion's theorem number in the paper.

## Related works

| Relation | Identifier | Resource type |
|---|---|---|
| Is derived from | https://github.com/dmgordo/signed-difference-sets | Dataset |
| Is derived from | 10.5281/zenodo.24643024 | Dataset |
| Is derived from | the snapshot tag's URL (after the push) | Software |
| References | https://github.com/dmgordo/signed-difference-sets/tree/0363d5b8 | Dataset |
| References | arXiv:2608.22936 | Publication / Preprint |
| References | 10.5281/zenodo.24543368 | Dataset |
| References | 10.5281/zenodo.21901580 | Dataset |
| References | 10.5281/zenodo.22741543 | Publication / Preprint |
| References | https://github.com/4ndrxxs/signed-difference-set-cofactors | Software |
| References | https://proofxiv.org/papers/3cd746a4-57e0-473a-942c-477399181a53 | Publication / Preprint |
| References | https://proofxiv.org/papers/d2f7c98f-11cd-4839-ba80-4ddb8d9e84f9 | Publication / Preprint |
| References | 10.1007/s10801-016-0664-z | Publication / Journal article |
| Requires | https://github.com/leanprover-community/mathlib4/tree/v4.35.0 | Software |
| Is supplement to | P2, once it has a DOI or arXiv ID | Publication |

## References

One entry per line: the README's References, both lists, then Lean 4 and Mathlib.

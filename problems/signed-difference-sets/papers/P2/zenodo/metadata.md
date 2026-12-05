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

This dataset settles 19,390 of them in Lean 4: for 18,656 no signed difference set exists, for 734 one exists, shown by
an explicit set. Three further sets, for parameters outside the repository, are included and marked.

Files: cases.csv has one row per case: Gordon's key, the answer, the Lean theorem, the set file, the method that settles
it and the earliest public record of the answer that we know; where another source published an answer first, that
column credits it. The zip holds the Lean library, the sets and the licences.

How to check: run lake exe cache get, then lake build --wfail SignedDifferenceSets.

Use of AI: this work was done with AI tools (Anthropic's Claude models). They searched the literature, found and proved
the nonexistence criteria, ran the searches and wrote the Lean proofs; the author directed the work and decided which
results to keep. Every answer here is checked by Lean 4; before we accepted a result of our own, a separate AI agent
tried to break it.

The methods are presented in a paper in preparation: D. R. Schneider, "Signed difference sets in abelian groups:
classical methods, new nonexistence criteria and constructions, formally verified in Lean". The method names in
cases.csv follow its headings where it has one. A later version of this dataset is to link it and give each method's place in it.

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
| References | 10.1007/s10623-022-01171-8 | Publication / Journal article |
| References | 10.1007/s10623-024-01389-8 | Publication / Journal article |
| References | 10.4153/CJM-1971-091-X | Publication / Journal article |
| References | 10.1016/0097-3165(94)90007-8 | Publication / Journal article |
| Requires | https://github.com/leanprover-community/mathlib4/tree/v4.35.0 | Software |
| Is supplement to | P2, once it has a DOI or arXiv ID | Publication |

## References

One entry per line: the README's References, then Lean 4 and Mathlib.

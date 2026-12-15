# Zenodo record of P2's data release

The form's fields as agreed with the user (2026-12-04; version 1.1: 2026-12-15); counts from the build at `P2-v1`. A
version is a saved draft until the files are uploaded and the user publishes it.

| Field | Value |
|---|---|
| DOI | 10.5281/zenodo.24943140 (reserved; version 1.0: 10.5281/zenodo.24845874) |
| Resource type | Dataset |
| Title | Signed difference sets in abelian groups: Lean 4 proofs of nonexistence for 18,642 cases, and verified sets for 485 |
| Publication date | the day of publishing |
| Creator | Schneider, David Raphael; ORCID 0009-0009-4935-8285; Independent researcher |
| Licenses | Creative Commons Attribution 4.0 International; Apache License 2.0 |
| Copyright | Copyright (C) 2026 David Raphael Schneider. Portions derived from data by Daniel M. Gordon (CC BY 4.0); see NOTICE.md. |
| Contributors | none |
| Keywords | signed difference sets; difference sets; combinatorial design theory; finite abelian groups; nonexistence; Lean 4; Mathlib; formal verification; computer-assisted proof |
| Subject | FOS: Mathematics |
| Language | English |
| Version | 1.1 |
| Publisher | Zenodo |
| Software | repository URL: the snapshot tag (after the push); language Lean; status Active |
| Visibility | Public, no embargo, no community |
| Files | README.md, CHANGELOG.md, cases.csv, signed-difference-sets-lean-v1.1.zip (`release.py build`) |

## Description

For each case of Daniel M. Gordon's La Jolla Signed Difference Set Repository (github.com/dmgordo/signed-difference-sets)
that this project settled: the answer, with its Lean 4 proof. Every proof and every set here is the project's own.

A signed difference set with parameters (v, k, λ) in a finite abelian group G of order v is a map D : G → {−1, 0, +1}
with exactly k nonzero values such that Σ_x D(x) D(x + g) = λ for every g ≠ 0. A case is a group G with parameters
(v, k, λ); the repository lists 70,543 cases.

This dataset settles 19,124 of them in Lean 4: for 18,642 no signed difference set exists, for 482 one exists, shown by
an explicit set. Three further sets, for parameters outside the repository, are included and marked.

Files: cases.csv has one row per case: Gordon's key, the answer, the Lean theorem, the set file, the method that settles
it and the earliest public record of the answer that we know; where another source published an answer first, that
column credits it. The zip holds the Lean library, the sets and the licences.

How to check: run lake exe cache get, then lake build --wfail SignedDifferenceSets.

Changes between versions: see CHANGELOG.md.

Use of AI: This work was carried out under my direction with AI tools (Anthropic's Claude Opus and Claude Fable models).
They searched the literature, found and proved the new nonexistence criteria and constructions, ran the computer
searches, and wrote the Lean proofs, the programs and this text. Every case settled here is a Lean 4 theorem, checked by
Lean with only its standard axioms. In addition, separate AI agents tried to refute every result and checked its credits
before I approved it. I am responsible for the content of this record.

A paper describing the methods is in preparation; a later version of this record will link to it. It proves the
methods credited to "Schneider, in preparation" in the README's Methods section; cite it for them once it is public, and
this dataset until then. The method names in cases.csv follow the paper's.

## Related works

| Relation | Identifier | Resource type |
|---|---|---|
| Is derived from | https://github.com/dmgordo/signed-difference-sets | Dataset |
| Is derived from | the snapshot tag's URL (after the push) | Software |
| References | https://github.com/dmgordo/signed-difference-sets/tree/0363d5b8 | Dataset |
| References | arXiv:2608.22936 | Publication / Preprint |
| References | 10.5281/zenodo.24842630 | Dataset |
| References | 10.5281/zenodo.24643024 | Dataset |
| References | 10.5281/zenodo.24543368 | Dataset |
| References | 10.5281/zenodo.21901580 | Dataset |
| References | 10.5281/zenodo.22741543 | Publication / Preprint |
| References | https://github.com/4ndrxxs/signed-difference-set-cofactors | Software |
| References | https://proofxiv.org/papers/3cd746a4-57e0-473a-942c-477399181a53 | Publication / Preprint |
| References | https://proofxiv.org/papers/d2f7c98f-11cd-4839-ba80-4ddb8d9e84f9 | Publication / Preprint |
| References | 10.1007/s10801-016-0664-z | Publication / Journal article |
| References | 10.1007/s10623-022-01171-8 | Publication / Journal article |
| References | 10.1016/0097-3165(94)90007-8 | Publication / Journal article |
| References | 10.4153/CJM-1971-091-X | Publication / Journal article |
| Requires | https://github.com/leanprover-community/mathlib4/tree/v4.35.0 | Software |
| Is supplement to | P2, once it has a DOI or arXiv ID | Publication |

## References

One entry per line: the README's References, then Lean 4 and Mathlib.

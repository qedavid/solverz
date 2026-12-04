# Signed difference sets in abelian groups: Lean 4 proofs of nonexistence for ${n_none} cases, and verified sets for ${n_sets}

Version ${version}, ${date}. David Raphael Schneider (ORCID 0009-0009-4935-8285), independent researcher.

Cite as: Schneider, D. R. (${year}). *Signed difference sets in abelian groups: Lean 4 proofs of nonexistence for
${n_none} cases, and verified sets for ${n_sets}* (Version ${version}). Zenodo. https://doi.org/${doi}

## What this is

A signed difference set with parameters (v, k, λ) in a finite abelian group G of order v is a map
D : G → {−1, 0, +1} with exactly k nonzero values such that Σ_x D(x) D(x + g) = λ for every g ≠ 0. A case is a group G
with parameters (v, k, λ). Daniel M. Gordon's La Jolla Signed Difference Set Repository
(github.com/dmgordo/signed-difference-sets, `sds.json` at commit `e3bf810`, version 1.2) lists ${repo_cases} cases.

For each case our Lean library settles, this dataset gives the answer and its Lean 4 theorem: `¬ HasSDS G k λ` when no
signed difference set exists, `HasSDS G k λ` when one exists, checked on an explicit set. It does not repeat the
repository's other cases or their status; for those, see the repository.

## Counts

| | Cases |
|---|---|
| settled in Lean 4 | ${n_total} |
| no signed difference set | ${n_none} |
| a signed difference set exists | ${n_exists} |
| of these, sets from Johnson's dataset, checked here | ${n_johnson} |
| sets for parameters beyond the repository | ${n_beyond} |

## Who published each answer first

${first_public_table}

The column `first_public` of `cases.csv` names the source for each case. Where it is not this project, that source
published the answer first and should be credited for it; this dataset adds the Lean proof. This project's earlier
records are pushes to github.com/qedavid/solverz.

## Files

- `README.md`: this text.
- `cases.csv`: one row per case (columns below).
- `${zip_name}`: the Lean library (`SignedDifferenceSets.lean`, `SignedDifferenceSets/`, ${n_modules} modules, with
  `lakefile.toml`, `lean-toolchain` and `lake-manifest.json`), the sets (`sets/`), this README, `cases.csv`, the
  licences and `NOTICE.md`.

### Columns of cases.csv

| Column | Content |
|---|---|
| `gordon_key` | the case's key in the repository's `sds.json`, e.g. `SDS(27,10,1,[3,9])`: v, k, λ and the group's invariant factors; empty for the sets beyond the repository |
| `v`, `k`, `lambda`, `n` | the parameters; n = k − λ |
| `group` | the group, e.g. `Z3 x Z9` for ℤ₃ × ℤ₉ |
| `answer` | `none` (no signed difference set) or `exists` |
| `lean_theorem` | the theorem of this library that proves the answer |
| `set_file` | for `exists`, the set in `sets/`; empty for Johnson's sets, which are in his dataset (Zenodo 10.5281/zenodo.24643024) and in the Lean file of `lean_theorem` |
| `method_family`, `method` | how the case is settled (Methods below); empty where the paper's census credits no method, for cases settled first elsewhere |
| `first_public`, `first_public_date` | the earliest public record of the answer that we know, and its date |
| `note` | `not in the La Jolla repository` for the sets beyond it |

A file in `sets/` is named by the case's key. Its first line gives the group's cyclic factors and (v, k, λ), e.g.
`C3xC9 (27,10,1)`; each further line gives one nonzero element: its coordinates and its sign.

## Methods

The paper below proves each method and credits the published ones; its census credits each case to the first method,
in the paper's order, that settles it. The names are the paper's. Credit: an author and year means a published result,
which the paper proves for signed difference sets where needed; `new` means the paper proves it first, and what follows
names the closest published work the paper cites; `search` marks a computer search, whose certificate Lean checks. The
methods without cases here are not listed.

${method_key}

## How to check

```
lake exe cache get
lake build --wfail SignedDifferenceSets
```

`lake exe cache get` downloads Mathlib's compiled files (about 455 MB, 6.5 GB unpacked). The build compiles every module
the library root imports, with warnings as errors. No proof uses `sorry`, an `axiom` of its own or `native_decide`, and
`#print axioms` of each theorem shows only `propext`, `Classical.choice` and `Quot.sound`. A fresh build takes about 108
hours of single-process module time on an 8-core desktop (the longest module about 3.1 hours), and Lake runs several
modules at once. Single modules need up to 12.3 GB of RAM; Lake cannot limit how many run at once, so with less than
32 GB build the heaviest first, one at a time:

```
lake build SignedDifferenceSets.HalfRows.Part10      # 12.3 GB
lake build SignedDifferenceSets.EvenRows.N664        #  8.9 GB
lake build SignedDifferenceSets.UnramifiedRows       #  8.6 GB
lake build SignedDifferenceSets.OrbitRows.Part59     #  8.5 GB
lake build SignedDifferenceSets.LiftRows.Part04      #  8.0 GB
lake build --wfail SignedDifferenceSets
```

## The paper

The methods are presented in a paper in preparation: D. R. Schneider, "Signed difference sets in abelian groups:
classical methods, new nonexistence criteria and constructions, formally verified in Lean". It proves the criteria
behind the column `method`, credits the published ones to their sources, and maps each of its results to its Lean
theorem. Once the paper is public, a later version of this dataset links it and gives each criterion's theorem number
in the paper.

## Use of AI

This work was done with AI tools (Anthropic's Claude models). They searched the literature, found and proved the
nonexistence criteria, ran the searches and wrote the Lean proofs; the author directed the work and decided which
results to keep. Every answer here is checked by Lean 4, and before a result was accepted, a separate AI agent tried to
break it.

## Source

Built by `papers/P2/zenodo/release.py` of the problem `signed-difference-sets` from tag `${snapshot_tag}` of
github.com/qedavid/solverz (commit `${snapshot_commit}`): the files of the project's commit `${base_commit}` (tag
`${base_tag}`) with the release files.

## References

Sources of the answers (column `first_public`):

- Gordon, D. M. La Jolla Signed Difference Set Repository, `sds.json` at commit `e3bf810` (version 1.2, 2026-04-24) and
  `0363d5b` (2026-11-12). https://github.com/dmgordo/signed-difference-sets
- He, Z., Wu, J. Nonexistence results and constructions for signed difference sets. Preprint, arXiv:2608.22936 (2026).
- Johnson, A. J. Signed difference sets in abelian groups of order up to 499: existence and nonexistence for the open
  cases of Gordon's table. Zenodo dataset, v1.1 (2026-11-29), doi:10.5281/zenodo.24643024; v1.0 (2026-11-25),
  doi:10.5281/zenodo.24543368.
- Masselot, N. Certified small signed difference sets: CNF and DRAT proof archive. Zenodo dataset, v1.0 (2026-08-12),
  doi:10.5281/zenodo.21901580.
- Gokanakonda, K. B. Hyperoval constructions and coefficient obstructions for signed difference sets. Zenodo preprint,
  v1.0.0 (2026-09-13), doi:10.5281/zenodo.22741543.
- 4ndrxxs. Signed difference sets with norm cofactor at most 30. GitHub repository, commit `c2dc261` (2026-11-28).
  https://github.com/4ndrxxs/signed-difference-set-cofactors
- ProofXiv. Settling small open cases of signed difference sets. Version 1 (2026-11-16).
  https://proofxiv.org/papers/3cd746a4-57e0-473a-942c-477399181a53
- ProofXiv. Zero positions in signed difference sets form a difference cover under a parity condition (2026-11-19).
  https://proofxiv.org/papers/d2f7c98f-11cd-4839-ba80-4ddb8d9e84f9
- Feng, T., Momihara, K., Xiang, Q. Three-valued Gauss periods, circulant weighing matrices and association schemes.
  J. Algebraic Combin. 43 (2016) 851–875. doi:10.1007/s10801-016-0664-z
- Gordon, D. M. Signed difference sets. Des. Codes Cryptogr. 91 (2023) 2107–2115. doi:10.1007/s10623-022-01171-8
- He, Z., Chen, T., Ge, G. New constructions of signed difference sets. Des. Codes Cryptogr. 92 (2024) 2323–2340.
  doi:10.1007/s10623-024-01389-8
- Delsarte, P., Goethals, J. M., Seidel, J. J. Orthogonal matrices with zero diagonal. II. Canad. J. Math. 23 (1971)
  816–832. doi:10.4153/CJM-1971-091-X
- Arasu, K. T., Jungnickel, D., Ma, S. L., Pott, A. Strongly regular Cayley graphs with λ − μ = −1. J. Combin. Theory
  Ser. A 67 (1994) 116–125. doi:10.1016/0097-3165(94)90007-8

Sources of the methods (column `method`, credits above):

- Arasu, K. T. On Wilbrink's theorem. J. Combin. Theory Ser. A 44 (1987) 156–158. doi:10.1016/0097-3165(87)90068-9
- Arasu, K. T. Singer groups of biplanes of order 25. Arch. Math. 53 (1989) 622–624. doi:10.1007/BF01199823
- Arasu, K. T., Davis, J. A., Jedwab, J. A nonexistence result for abelian Menon difference sets using perfect binary
  arrays. Combinatorica 15 (1995) 311–317. doi:10.1007/BF01299738
- Arasu, K. T., Gordon, D. M., Zhang, Y. New nonexistence results on circulant weighing matrices. Cryptogr. Commun. 13
  (2021) 775–789. doi:10.1007/s12095-021-00492-0
- Arasu, K. T., Ma, S. L. Abelian difference sets without self-conjugacy. Des. Codes Cryptogr. 15 (1998) 223–230.
  doi:10.1023/A:1008323907194
- Arasu, K. T., Ma, S. L. Some new results on circulant weighing matrices. J. Algebraic Combin. 14 (2001) 91–101.
  doi:10.1023/A:1011903510338
- Baumert, L. D. Cyclic Difference Sets. Lecture Notes in Math. 182, Springer (1971). doi:10.1007/BFb0061260
- Gordon, D. M. On difference sets with small λ. J. Algebraic Combin. 55 (2022) 109–115. doi:10.1007/s10801-020-00992-x
- Gordon, D. M., Schmidt, B. A survey of the multiplier conjecture. Des. Codes Cryptogr. 78 (2016) 221–236.
  doi:10.1007/s10623-015-0153-8
- Iiams, J. E. Lander's tables are complete! In: Difference Sets, Sequences and their Correlation Properties, NATO Sci.
  Ser. C 542, Kluwer (1999) 239–257. doi:10.1007/978-94-011-4459-9_10
- Iiams, J. E., Liebler, R. A., Smith, K. W. Difference sets in nilpotent groups with large Frattini quotient: geometric
  methods and (375,34,3). In: Groups, Difference Sets, and the Monster, de Gruyter (1996) 157–168.
  doi:10.1515/9783110893106.157
- Lander, E. S. Symmetric Designs: An Algebraic Approach. London Math. Soc. Lecture Note Ser. 74, Cambridge University
  Press (1983). doi:10.1017/CBO9780511662164
- Leung, K. H., Ma, S. L., Schmidt, B. A multiplier theorem. J. Combin. Theory Ser. A 124 (2014) 228–243.
  doi:10.1016/j.jcta.2014.02.001
- Leung, K. H., Schmidt, B. The field descent method. Des. Codes Cryptogr. 36 (2005) 171–188.
  doi:10.1007/s10623-004-1703-7
- Ma, S. L. Polynomial addition sets. PhD thesis, University of Hong Kong (1985). doi:10.5353/th_b3123054
- Ma, S. L., Schmidt, B. (1995a) The structure of abelian groups containing McFarland difference sets. J. Combin. Theory
  Ser. A 70 (1995) 313–322. doi:10.1016/0097-3165(95)90096-9
- Ma, S. L., Schmidt, B. (1995b) On (p^a, p, p^a, p^(a−1))-relative difference sets. Des. Codes Cryptogr. 6 (1995) 57–71.
  doi:10.1007/BF01390771
- McFarland, R. L. On multipliers of abelian difference sets. PhD thesis, Ohio State University (1970).
- McFarland, R. L. Sub-difference sets of Hadamard difference sets. J. Combin. Theory Ser. A 54 (1990) 112–122.
  doi:10.1016/0097-3165(90)90009-L
- Schmidt, B. Characters and Cyclotomic Fields in Finite Geometry. Lecture Notes in Math. 1797, Springer (2002).
  doi:10.1007/b84213
- Tan, M. M. Group invariant weighing matrices. Des. Codes Cryptogr. 86 (2018) 2677–2702. doi:10.1007/s10623-018-0466-5
- Tan, M. M. Character and multiplier obstructions for circulant weighing matrices. Preprint, arXiv:2608.18468 (2026).
- Turyn, R. J. Character sums and difference sets. Pacific J. Math. 15 (1965) 319–346. doi:10.2140/pjm.1965.15.319
- Wallis, J. S., Whiteman, A. L. Some results on weighing matrices. Bull. Austral. Math. Soc. 12 (1975) 433–447.
  doi:10.1017/S0004972700024096
- Wilbrink, H. A. A note on planar difference sets. J. Combin. Theory Ser. A 38 (1985) 94–95.
  doi:10.1016/0097-3165(85)90028-7

The Lean library builds on Lean 4 (de Moura, L., Ullrich, S. The Lean 4 theorem prover and programming language.
CADE 28, LNCS 12699 (2021) 625–635) and Mathlib (The mathlib Community. The Lean mathematical library. CPP 2020,
367–381).

## Licences

- The Lean library and its configuration: Apache-2.0 (`LICENSE`).
- `cases.csv`, the sets and this text: CC BY 4.0 (`LICENSE-CC-BY-4.0.txt`).
- Derived from Gordon's repository and Johnson's dataset, both CC BY 4.0: `NOTICE.md`.

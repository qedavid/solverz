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

Of the repository's ${repo_cases} cases, this dataset settles ${n_total} in Lean 4: for ${n_none} no signed difference set
exists, for ${n_exists} one exists. It also gives ${n_beyond} sets for parameters beyond the repository.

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

Each case is credited to the first method, in the order of the paper below, that settles it. The names follow the
paper's headings where it has one. Methods that settle no case here are not listed. The column Credit names the
source of each method:

- an author and year: the published source; the paper proves the method for signed difference sets where needed;
- Schneider, in preparation: the paper below, where our literature searches found no earlier source;
- after a semicolon: other sources the paper names for the same result or a part of it, or for what the method extends
  or uses; "independently" where another source published the method first.

${method_key}

## How to check

```
lake exe cache get
lake build --wfail SignedDifferenceSets
```

The first command downloads Mathlib's compiled files; the second compiles every module the library root imports, with
warnings as errors. No module contains `sorry`, an `axiom` of its own or `native_decide`; `#print axioms` on a case
theorem shows `propext`, `Classical.choice` and `Quot.sound`.

We built it on an AMD Ryzen 7 3700X (8 cores) with 32 GB of RAM, where building the modules took more than 108 hours
in total.

## The paper

The methods are presented in a paper in preparation: D. R. Schneider, "Signed difference sets in abelian groups:
classical methods, new nonexistence criteria and constructions, formally verified in Lean". A later version of this
dataset is to link it and give each method's place in it.

## Use of AI

This work was done with AI tools (Anthropic's Claude models). They searched the literature, found and proved the
nonexistence criteria, ran the searches and wrote the Lean proofs; the author directed the work and decided which
results to keep. Every answer here is checked by Lean 4; before we accepted a result of our own, a separate AI agent
tried to break it.

## Source

Built by `papers/P2/zenodo/release.py` of the problem `signed-difference-sets` from tag `${snapshot_tag}` of
github.com/qedavid/solverz (commit `${snapshot_commit}`): the files of the project's commit `${base_commit}` (tag
`${base_tag}`) with the release files. Comments in the Lean files refer to files of that repository, such as
`objects/` and `solver/`; some refer to working files that the repository does not keep.

## Earlier public records

The column `first_public` names, for each case, the earliest public record of its answer that we know: a source that
states the answer, with or without a proof. For this project it is the first push whose state of the
repository states the answer: in its table of cases, or in a Lean theorem without further hypotheses, whatever its
name. These sources published answers first; this dataset adds the Lean
proof:

${first_public_table}

${ours_sentence}

## References

The credits cite these by author and year, the column `first_public` by author and DOI or address.

- 4ndrxxs (2026). Signed difference sets with norm cofactor at most 30. GitHub repository, commit `c2dc261`
  (2026-11-28). https://github.com/4ndrxxs/signed-difference-set-cofactors
- Arasu, K. T. (1987). On Wilbrink's theorem. J. Combin. Theory Ser. A 44, 156–158. doi:10.1016/0097-3165(87)90068-9
- Arasu, K. T. (1989). Singer groups of biplanes of order 25. Arch. Math. 53, 622–624. doi:10.1007/BF01199823
- Arasu, K. T. (1998). A reduction theorem for circulant weighing matrices. Australas. J. Combin. 18, 111–114.
- Arasu, K. T., Davis, J. A., Jedwab, J. (1995). A nonexistence result for abelian Menon difference sets using perfect
  binary arrays. Combinatorica 15, 311–317. doi:10.1007/BF01299738
- Arasu, K. T., Gordon, D. M., Zhang, Y. (2021). New nonexistence results on circulant weighing matrices. Cryptogr.
  Commun. 13, 775–789. doi:10.1007/s12095-021-00492-0
- Arasu, K. T., Jungnickel, D., Ma, S. L., Pott, A. (1994). Strongly regular Cayley graphs with λ − μ = −1. J. Combin.
  Theory Ser. A 67, 116–125. doi:10.1016/0097-3165(94)90007-8
- Arasu, K. T., Ma, S. L. (2001a). Some new results on circulant weighing matrices. J. Algebraic Combin. 14, 91–101.
  doi:10.1023/A:1011903510338
- Arasu, K. T., Ma, S. L. (2001b). A nonexistence result on difference sets, partial difference sets and divisible
  difference sets. J. Statist. Plann. Inference 95, 67–73. doi:10.1016/S0378-3758(00)00278-0
- Arasu, K. T., Seberry, J. (1998). On circulant weighing matrices. Australas. J. Combin. 17, 21–37.
- Baumert, L. D. (1971). Cyclic Difference Sets. Lecture Notes in Math. 182, Springer. doi:10.1007/BFb0061260
- Bhatia, R., Davis, C. (2000). A better bound on the variance. Amer. Math. Monthly 107, 353–357. doi:10.2307/2589180
- Delsarte, P., Goethals, J. M., Seidel, J. J. (1971). Orthogonal matrices with zero diagonal. II. Canad. J. Math. 23,
  816–832. doi:10.4153/CJM-1971-091-X
- Feng, T., Momihara, K., Xiang, Q. (2016). Three-valued Gauss periods, circulant weighing matrices and association
  schemes. J. Algebraic Combin. 43, 851–875. doi:10.1007/s10801-016-0664-z
- Gokanakonda, K. B. (2026). Hyperoval constructions and coefficient obstructions for signed difference sets. Zenodo
  preprint, v1.0.0 (2026-09-13). doi:10.5281/zenodo.22741543
- Gordon, D. M. (2022). On difference sets with small λ. J. Algebraic Combin. 55, 109–115.
  doi:10.1007/s10801-020-00992-x
- Gordon, D. M. (2023). Signed difference sets. Des. Codes Cryptogr. 91, 2107–2115. doi:10.1007/s10623-022-01171-8
- Gordon, D. M. (2026). La Jolla Signed Difference Set Repository, `sds.json` at commit `e3bf810` (version 1.2,
  2026-04-24) and `0363d5b` (2026-11-12). https://github.com/dmgordo/signed-difference-sets
- Gordon, D. M., Schmidt, B. (2016). A survey of the multiplier conjecture. Des. Codes Cryptogr. 78, 221–236.
  doi:10.1007/s10623-015-0153-8
- He, Z., Chen, T., Ge, G. (2024). New constructions of signed difference sets. Des. Codes Cryptogr. 92, 2323–2340.
  doi:10.1007/s10623-024-01389-8
- He, Z., Wu, J. (2026). Nonexistence results and constructions for signed difference sets. Preprint,
  arXiv:2608.22936.
- Iiams, J. E. (1999). Lander's tables are complete! In: Difference Sets, Sequences and their Correlation Properties,
  NATO Sci. Ser. C 542, Kluwer, 239–257. doi:10.1007/978-94-011-4459-9_10
- Iiams, J. E., Liebler, R. A., Smith, K. W. (1996). Difference sets in nilpotent groups with large Frattini quotient:
  geometric methods and (375,34,3). In: Groups, Difference Sets, and the Monster, de Gruyter, 157–168.
  doi:10.1515/9783110893106.157
- Johnson, A. J. (2026). Signed difference sets in abelian groups of order up to 499: existence and nonexistence for
  the open cases of Gordon's table. Zenodo dataset, v1.1 (2026-11-29), doi:10.5281/zenodo.24643024; v1.0
  (2026-11-25), titled "Signed difference sets: decisions for Open rows of Gordon's table v2.0",
  doi:10.5281/zenodo.24543368.
- Lander, E. S. (1983). Symmetric Designs: An Algebraic Approach. London Math. Soc. Lecture Note Ser. 74, Cambridge
  University Press. doi:10.1017/CBO9780511662164
- Leung, K. H., Ma, S. L., Schmidt, B. (2014). A multiplier theorem. J. Combin. Theory Ser. A 124, 228–243.
  doi:10.1016/j.jcta.2014.02.001
- Ma, S. L. (1985). Polynomial addition sets. PhD thesis, University of Hong Kong. doi:10.5353/th_b3123054
- Ma, S. L., Schmidt, B. (1995a). The structure of abelian groups containing McFarland difference sets. J. Combin.
  Theory Ser. A 70, 313–322. doi:10.1016/0097-3165(95)90096-9
- Ma, S. L., Schmidt, B. (1995b). On (p^a, p, p^a, p^(a−1))-relative difference sets. Des. Codes Cryptogr. 6, 57–71.
  doi:10.1007/BF01390771
- Masselot, N. (2026). Certified small signed difference sets: CNF and DRAT proof archive. Zenodo dataset, v1.0
  (2026-08-12). doi:10.5281/zenodo.21901580
- McFarland, R. L. (1970). On multipliers of abelian difference sets. PhD thesis, Ohio State University.
- McFarland, R. L. (1990). Sub-difference sets of Hadamard difference sets. J. Combin. Theory Ser. A 54, 112–122.
  doi:10.1016/0097-3165(90)90009-L
- Miller, N. (2025). Forbidden multipliers in abelian difference sets. Preprint, arXiv:2511.10231.
- ProofXiv (2026a). Settling small open cases of signed difference sets. Version 1 (2026-11-16).
  https://proofxiv.org/papers/3cd746a4-57e0-473a-942c-477399181a53
- ProofXiv (2026b). Zero positions in signed difference sets form a difference cover under a parity condition
  (2026-11-19). https://proofxiv.org/papers/d2f7c98f-11cd-4839-ba80-4ddb8d9e84f9
- Schmidt, B. (2002). Characters and Cyclotomic Fields in Finite Geometry. Lecture Notes in Math. 1797, Springer.
  doi:10.1007/b84213
- Schneider, D. R. (in preparation). Signed difference sets in abelian groups: classical methods, new nonexistence
  criteria and constructions, formally verified in Lean.
- Tan, M. M. (2018). Group invariant weighing matrices. Des. Codes Cryptogr. 86, 2677–2702.
  doi:10.1007/s10623-018-0466-5
- Turyn, R. J. (1965). Character sums and difference sets. Pacific J. Math. 15, 319–346.
  doi:10.2140/pjm.1965.15.319
- Wallis, J. S., Whiteman, A. L. (1975). Some results on weighing matrices. Bull. Austral. Math. Soc. 12, 433–447.
  doi:10.1017/S0004972700024096
- Wilbrink, H. A. (1985). A note on planar difference sets. J. Combin. Theory Ser. A 38, 94–95.
  doi:10.1016/0097-3165(85)90028-7

The Lean library builds on Lean 4 (de Moura, L., Ullrich, S. The Lean 4 theorem prover and programming language.
CADE 28, LNCS 12699 (2021) 625–635) and Mathlib (The mathlib Community. The Lean mathematical library. CPP 2020,
367–381).

## Licences

- The Lean library and its configuration: Apache-2.0 (`LICENSE`).
- `cases.csv`, the sets and this text: CC BY 4.0 (`LICENSE-CC-BY-4.0.txt`).
- Derived from Gordon's repository and Johnson's dataset, both CC BY 4.0: `NOTICE.md`.

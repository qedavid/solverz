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

## Licences

- The Lean library and its configuration: Apache-2.0 (`LICENSE`).
- `cases.csv`, the sets and this text: CC BY 4.0 (`LICENSE-CC-BY-4.0.txt`).
- Derived from Gordon's repository and Johnson's dataset, both CC BY 4.0: `NOTICE.md`.

# solverz

AI agents attack open problems in mathematics. A result counts only when
it is a Lean 4 proof the computer has checked, so it can be trusted
without trusting the AI or the search code behind it.

## Papers

| Problem | Paper | Summary |
|---|---|---|
| [Signed difference sets](problems/signed-difference-sets/README.md) | [Signed difference sets in abelian groups: classical methods, new nonexistence criteria and constructions, formally verified in Lean](problems/signed-difference-sets/papers/P2/) (draft, in final revision) | The classical nonexistence methods for difference sets carried over to signed difference sets in abelian groups, with where they fail (Hall's multiplier theorems in their classical form) and new criteria and constructions. Applied to Gordon's table, they settle 19,121 of its 22,459 open cases (482 sets found, 18,639 cases impossible), each with a Lean proof; earlier public answers by others exist for part of them and are credited. The same methods show that no circulant weighing matrix CW(195,100) exists. |

## Problems

| Problem | The question | Status |
|---|---|---|
| [Signed difference sets](problems/signed-difference-sets/README.md) | Which ±1 patterns with perfectly flat autocorrelation exist? Settling open entries of Gordon's table. | 19,121 of 22,459 open cases settled (482 sets found, 18,639 impossible); 95% of Gordon's table settled |
| [Circulant weighing matrices](problems/circulant-weighing-matrices/README.md) | Which circulant matrices with entries 0, ±1 have orthogonal rows of equal weight? Settling open entries of Gordon's database. | set up; 2,622 open entries; CW(195,100) shown impossible in the signed-difference-sets work |
| [Lander's conjecture, the open case p = 2](problems/lander-lms/README.md) | Is there an abelian difference set of order 4^t whose Sylow 2-subgroup is ℤ₂, the case Leung, Ma and Schmidt left open? | open; computed and reviewed, not yet in Lean: none with λ = 2 for t ≤ 149, none in their family (ii) for t ≤ 84 |
| [Catch-Up](problems/catch-up/README.md) | Is the number game Catch-Up on 1..N always a draw when the total is even? | open; partial results |
| [R(K₃, K₄−e, K₄−e)](problems/ramsey-k3-k4e-k4e/README.md) | Is this three-colour Ramsey number 21 or 22? | open; search engine being built |

All candidate problems, rated: [problems/problems.md](problems/problems.md).

## Why a result can be trusted

- Lean 4 checks every proof: no `sorry`, no `native_decide`, and
  `#print axioms` shows only `propext`, `Classical.choice`, `Quot.sound`.
- A separate agent tries to break each result before it counts.
- Work by others is credited; their results are not listed as ours.

Check it yourself (Lean 4 and Mathlib v4.35.0), from the repo root:

```
lake exe cache get                         # prebuilt Mathlib, once
lake build --wfail SignedDifferenceSets    # one problem's library
```

A fresh build takes hours and much RAM; each problem's README says what it needs.

## How it works

A problem is chosen from the rated list and stated in Lean. An attack
loop then searches, conjectures and proves; agents bring fresh ideas or
try to refute results. Details: [CLAUDE.md](CLAUDE.md),
[principles.md](principles.md).

## Run it

1. Install [elan](https://github.com/leanprover/elan) and [Rust](https://rustup.rs).
2. `lake exe cache get` (prebuilt Mathlib).
3. `lake build` and `cargo build --release`.

## User skills

In Claude Code, from the repo folder:
- `/choose`: pick a new problem and set it up.
- `/solve <problem>`: work on a problem (its folder name), until you stop it (Esc).
- `/maintain`: work on the repo itself (workflow, skills, templates); never
  inside `/solve`.

## License

- Code and Lean proofs: [Apache-2.0](LICENSE).
- Data and text (problem tables, objects, documentation, papers): [CC BY 4.0](LICENSE-CC-BY-4.0.txt).
- Imported files keep their own license and notice, next to them (e.g.
  `problems/catch-up/lean/CatchUp/BoCowgill/`); data from others is credited in the problem's
  `NOTICE.md` (e.g. [Gordon's SDS data](problems/signed-difference-sets/NOTICE.md)).

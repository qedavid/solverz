# Papers

Our own papers on this problem; each in its folder `P<n>/`: `main.tex` (long ones split into `sections/`), `refs.bib`, `numbers.py` (every number from the data at the paper's baseline tag), `latexmkrc` (builds into the git-ignored `build/`). An approved version is committed as `P<n>-v<k>.pdf`, never overwritten, and tagged `<problem>/P<n>-v<k>`; a change after approval returns the paper to `draft` and becomes the next version.

| ID | Title | Kind | Presents | Baseline | Status | Versions | Shared |
|---|---|---|---|---|---|---|---|
| [P1](P1/) | Settling open cases of the signed difference set table, with Lean-checked proofs: a summary | note | Z1–Z33, `corrections.md` | `signed-difference-sets/run1` | approved | [v1](P1/P1-v1.pdf) (2026-11-09) | v1 → D. M. Gordon (email), 2026-11-09 |
| [P2](P2/) | Signed difference sets in abelian groups: classical methods, new nonexistence criteria and constructions, formally verified in Lean | paper | all our SDS work: Solutions Z1–Z115 and those approved with the new baseline, `corrections.md` | `signed-difference-sets/p2-baseline-3`; a new baseline is in preparation (`P2/drafts/plan.md`, phase A) | draft, in the clean pass before the section audit (restarted 2026-11-26, first sketch 7ed6a6f; reframed 2026-11-29 per [`P2/frame.md`](P2/frame.md), old frame at tag `signed-difference-sets/p2-old-frame`) | — | — |

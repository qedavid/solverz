# Sources of the census tables

What census.py reads, per source: where it came from, its version and date, its licence, and how the per-case table
was derived. Raw downloads are not committed (scratch/ of the problem or of the main folder). Licences were read from
the downloaded files and the Zenodo record metadata on 2026-11-30. We commit only per-case facts (key, verdict,
evidence class, date), with attribution.

| Source | Where | Version, public date | Licence | Per-case table |
|---|---|---|---|---|
| Gordon v1.2 | github.com/dmgordo/signed-difference-sets, `sds.json` | commit e3bf810, 2026-04-24 | CC BY 4.0 (repo `LICENSE`, `CITATION.cff`) | our `instances.csv` (`source` column), imported earlier |
| Gordon v2.0 | same repository (Johnson's licence file also names Zenodo 10.5281/zenodo.24170597, not opened) | commit 0363d5b8, 2026-11-12, "Final update to SDS dataset" | CC BY 4.0 | `gordon-v2.tsv` (`derive.py`): every key in invariant factors (v2.0 writes C5 x C95 as [5,5,19]), status, method (comment up to its first comma), whether a set is stored |
| Johnson v1.2 | Zenodo 10.5281/zenodo.24842630 (v1.1 10.5281/zenodo.24643024; concept 10.5281/zenodo.24543367; v1.0 10.5281/zenodo.24543368) | v1.2 2026-12-04 (`MANIFEST.sha256` passes); v1.1 2026-11-29; v1.0 2026-11-25 | data CC BY 4.0, checkers MIT, Lean MIT (bundle `LICENSE.txt`; record metadata `cc-by-4.0`) | `johnson-v1.2.tsv` (`derive.py`; `johnson-v1.1.tsv` is the earlier derivation): key, verdict, evidence class (set: all 701 pass R119's checker; tier `lean`: Lean; else `exclusion-checks.csv`: closed form / bounded programme / search from the key / certificate = replay, sketched criterion = sketch, needs the repository = claim), tier, earliest date in its record names, `first_version`: v1.0 if v1.0's `classification.csv` decides the case (always with the same verdict), else v1.1 if v1.1 decides it, else v1.2. v1.2 against v1.1: 89 cases open to no set (45 claim, 44 replay), 151 sketches now replay, no new set, no verdict changed. The bundle's `AI-USE.md` (as in v1.1) states that AI systems generated its verdicts, searches, proofs, programs and text, and that no human has reviewed the mathematics |
| Johnson v1.0 | Zenodo 10.5281/zenodo.24543368 (record JSON, `NOTE.pdf`, `sds-2026-11.zip`, md5 as in the record; `MANIFEST.sha256` passes) | v1.0 2026-11-25 (published and created 2026-11-25T21:20Z) | data CC BY 4.0, code MIT (bundle `LICENSE.txt`) | no table of its own: `first_version` of `johnson-v1.2.tsv` (`derive.py`). 20,623 decided cases (675 sets, 19,948 none), all in v1.1 with the same verdict; v1.1 adds 671 (26 sets, 645 none). The former record-date proxy was wrong for 91 (84 dated <= 11-25 but v1.1 only, 7 dated later but in v1.0); fetched 2026-12-01 |
| ProofXiv A | proofxiv.org/papers/3cd746a4-57e0-473a-942c-477399181a53 | version 1, 2026-11-16 | not stated in the PDF | `reviews/R118/claude_cases.tsv` read directly (62 cases; a set or a tier naming Lean: Lean, else computed) |
| ProofXiv B | proofxiv.org/papers/d2f7c98f-11cd-4839-ba80-4ddb8d9e84f9 | 2026-11-19 | not stated in the PDF | `reviews/R118/gpt_rows.tsv` read directly (557 cases; the 13 at equality 343 and C99 rest on published results: paper; the rest Lean) |
| He and Wu | arXiv:2608.22936 | v1 2026-08-24 | arXiv | our `instances.csv` (`evidence` names He-Wu; 45,364 cases) |
| Masselot | Zenodo 10.5281/zenodo.21901580 (record 21901581); GitHub nlarch/certified-small-sds-census | v1.0, 2026-08-12 | CC BY 4.0 (record metadata); repository MIT | `reviews/R121/masselot-cases.tsv` read directly (68 cases; 16 sets checked by R121, 52 exclusions by DRAT and search: computed) |
| Gokanakonda | Zenodo 10.5281/zenodo.22741543 (record 22741544); GitHub gkamal666/signed-difference-sets-elementary-abelian | v1.0.0, 2026-09-13 | data and text CC BY 4.0, code MIT (repo `LICENSE.md`; record `cc-by-4.0`) | `reviews/R121/gokanakonda-cases.tsv` (40 cases) and `reviews/R121/tsv/gokanakonda-certificates.tsv` (3,065 certificates of the coefficient-congruence theorem, whose proof R121 checked: paper; the 2 sets checked: set-verified) |
| 4ndrxxs | GitHub 4ndrxxs/signed-difference-set-cofactors | commit c2dc261, pushed 2026-11-28 (archived) | no licence file | `reviews/R121/4ndrxxs-cases.tsv` read directly (3,774 cases its Lean theorems cover, computed by R121 from their statements; Lean v4.36, not built here) |
| Our public record | GitHub qedavid/solverz, every push (origin/main and origin/solve/signed-difference-sets reflogs) | | ours | `papers/P2/zenodo/our-records.tsv` (`zenodo/ours.py`, read at the baseline tag): per case, our first push whose state names the answer, in `instances.csv` or in a Lean theorem stating it (the release's rule, the user 2026-12-05); was `reviews/R121/firstpub.tsv` (pushes to 2026-11-19) |

Files here:
- `gordon-v2.tsv`, `johnson-v1.2.tsv`: derived by `derive.py` (rerun it when a source changes; it reads the raw
  downloads, by default the main folder's `scratch/crosstables/data/signed-difference-sets/` (Gordon) and the problem's
  `scratch/johnson-v12/raw/sds-2026-11-v1.2/`, `scratch/johnson/raw/data/sds-2026-11-v1.1/` and `scratch/johnson-v10/raw/sds-2026-11/` (Johnson v1.2, v1.1, v1.0)).
- `johnson_certified.tsv` (id, lean): Johnson's sets for cases open here, certified in Lean as his. numbers.py, sieve.py,
  figures.py and census.py move them from the open count to the cases decided elsewhere.
- `literature.tsv` (id, year, source): sets in print before every repository: Feng, Momihara and Xiang 2016 (Table 1
  and Section 4.3; `drafts/source-check.md` X1 to X4). census.py takes the year as the first public record.
- `compiled.tsv` (id, key, source, review, how): the cases whose formal proof in another source was compiled here, the
  census sub-class 'formal proof elsewhere, compiled here' (the user, 2026-12-02 and 2026-12-03): Johnson's 70 Lean
  theorems (R131 and its addendum: his package built in his environment, each bridged to our `HasSDS` in Lean) and
  4ndrxxs' 21 rows (R130: built in their environment; the last step to our `HasSDS` by reading, R130 F5). census.py
  counts them among the open cases whose best claim is Lean (`\openClaimLeanCompiled`), writes the source and review
  into `data/cases.tsv` (`compiled_here`), and checks each against its source's Lean claim.
- `open.tsv` (id, key): the cases open after the sieve's flow, written by sieve.py; the open-case scripts
  (data/open/, opencases.py) read it.
- `written.tsv` (id, key, source, cite, where): the cases not settled here with a written proof elsewhere that we have
  not checked, the census class 'written proof, not checked by us' (the user, 2026-12-05): the 15 order-135 cases with
  n = 36 of Johnson's preprint `johnson-135` (Thms. A to D). census.py upgrades the source's claim (evidence `claim`)
  to `written`; the class records the kind of public evidence, not its correctness.

Reference (the user, 2026-12-05): version 2.0 (`gordon-v2.tsv`, status Open) is the reference for every count;
numbers.py `split()` divides its open cases into ours, those published results decide (the corrections still open
there and the sets of `literature.tsv`), Johnson's certified sets, and the cases not settled here.

Public dates used for the first public record of a case (census.py `DATE`): the dates above; ours is the date of our
first push that states the answer (`zenodo/our-records.tsv`), else this paper; on the same day ProofXiv B comes before
ours, and ours before v2.0, ProofXiv A, Johnson and 4ndrxxs (as the release); corrections settled by published results
take the year of the result (Gordon 2023, He-Chen-Ge 2024, Delsarte-Goethals-Seidel 1971 with
Arasu-Jungnickel-Ma-Pott 1994); for our sets the sources `data/existence/first_public.tsv` names, and ours.

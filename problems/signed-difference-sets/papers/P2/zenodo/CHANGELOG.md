# Changes

## ${version} (${date_long})

- Three cases settled since version 1.0, each with a Lean 4 proof that no signed difference set exists:
  `SDS(325,324,99,[5,65])` (method "Signed difference sets with one zero", after Delsarte, Goethals and Seidel 1971),
  `SDS(368,338,14,[2,2,2,46])` and `SDS(368,338,14,[2,2,92])` (method "Joins, kernels of order 8"). The dataset now
  settles ${n_total} cases of the repository: for ${n_none} no signed difference set exists, for ${n_exists} one
  exists; with the ${n_beyond} sets beyond the repository, it gives ${n_sets} verified sets.
- Method and family names aligned with the forthcoming paper, for example "Line-sum test" for "Line tomography",
  "McFarland's sub-difference set theorem" for "Descent", "Twisted contraction of order p" for "The channel of order p
  on a cyclic group", and the family "Several quotients and twisted contractions" for "Combining several quotients".
  Every case keeps its method and every method its credit; 8,940 rows of version 1.0 differ only in these names.
- The earliest public records (column `first_public`) also count version 1.2 of Johnson's dataset (4 December 2026).
  It changes no record: no row of version 1.0 changes its answer, theorem, set or earliest public record.
- The README: the use of AI in the words of the forthcoming paper; Delsarte, Goethals and Seidel 1971 and Johnson's
  version 1.2 added to the references.
- The Lean library in the zip: ${n_modules} modules (version 1.0: 2,661).

## 1.0 (5 December 2026)

First release.

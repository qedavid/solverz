# Update for Gordon's table of signed difference sets

`sds-update-schneider.json` holds the entries of D. M. Gordon's `sds.json` (github.com/dmgordo/signed-difference-sets,
version 2.0, commit 0363d5b8) that this paper changes, in his format. It touches only cases version 2.0 lists as
`Open`, and adds no key.

| Entries | Status | Comment |
|---|---:|---|
| 457 cases settled here with a set | `Yes`, with the set | `Schneider 2026, <method as in Table 4> (Lean: <theorem>)` |
| 18,555 cases settled here without a set | `No` | `Schneider 2026, <criterion as in Table 13> (Lean: <theorem>)` |
| 21 cases published results decide (Table 6): 18 sets, 3 nonexistence | as decided, sets included | `<source>; verified in Lean: <theorem>` |

19,033 entries (475 `Yes`, 18,558 `No`), 3.6 MiB. Not included: the 231 cases verified with Johnson's sets, and
everything not settled here.

Format: keys as in his file, in his order. Cyclic groups: elements are integers mod v; otherwise coordinate lists in
the order of the factors of his key (no `G_rep`). Each set is `[[plus elements], [minus elements]]`, both sorted. No
exported key needed re-keying (his only key not in invariant factors, `[5,5,19]`, is not Open), but `export.py` maps
our coordinates to his key's factors by the Chinese remainder theorem, tested on `[5,95]` to `[5,5,19]` and `[95,5]`.

## Merge

It is a dict to update his dict with; existing keys keep their place:

```python
import json
table = json.load(open("sds.json", encoding="utf-8"))
table.update(json.load(open("sds-update-schneider.json", encoding="utf-8")))
```

## Files

- `export.py <sds.json>`: writes the JSON from committed data only: `data/cases.tsv` (column `census`: `ours`,
  `published`), the sets in `objects/` (linked by `objects/_objects.md`), the names of Tables 4 and 13 (`existence.py`,
  `overview.py`), `corrections.md` and `data/census/literature.tsv` (published sources), and his file (keys, order).
  Deterministic.
- `check.py <sds.json>`: independent of `export.py`, with its own key normalization and group arithmetic. Checks:
  every key is `Open` in his file and the order is his; the counts 457 / 18,555 / 21 and each status against
  `cases.tsv`; every set, read in his coordinates, has coefficients in {0, +1, -1}, |D| = k and D D^(-1) = n + lambda G,
  computed over all pairs in the group of his key; every Lean name is declared in a committed file of
  `lean/SignedDifferenceSets/`. It rejects a flipped sign, swapped coordinates, a wrong Lean name and a non-Open key.

Run with `python -I`, from any folder.

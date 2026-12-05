# E20 Cross-tables: our Lean-proved rules on other tables' open entries (Python scan)

**Tests.** The Lean-verified nonexistence rules of P2's reach scan, on five outside tables · **Uses.** C5, C7, C8, C9, C13, C14, C21, C23, C26, C27, C29, C32, C35, C46, C59, C64, C72, C76, C79, C83, C86, C89, C91, C96 (the rules that fired; all 41 ran) · **Scope.** t1–t5 below · **Decides.** A rule firing on an open entry (KILL) = that entry does not exist, *given* the bridge from the table's object to `HasSDS G k λ` and the rule's implementation; computed, not in Lean (no row theorem). A fire on an `exists` row stops that rule (STOP) and invalidates it for the target.
**Command.** From this folder: `python <t>/make_rows.py`, then `python scan.py <t> <workers> <cap s> [rules]`, then `python summarize.py <t> > <t>/summary.txt` (details below) · **Commit.** scan code: this folder; rule code: `papers/P2/data/reach-scan/` and `solver/*.py` at `425657c9` (unchanged to `01ec68c1`) · **Date.** 2026-11-28 – 2026-11-29 (recorded 2026-11-30)
**Inputs.** Gordon's `ds.json` and `cwm.json`; Arasu–Hollon Table 14; Tan Table 4; Gordon 2021 Table 4 (Data).
**Validated.** No fire on any of 7,682 existing rows; fires widely on known-`none` rows; R112's 995 extra existing rows, ~700 hits re-derived; E21 (Validation).
**Machine, Runtime.** Ryzen 7 3700X, 1–2 workers at below-normal priority, cap 10–120 s per row and rule · about 9 h of scan wall time over two days (Runtime).
**Checked.** R112 (SURVIVES); E21, an independent Rust re-implementation of 16 of the rules.

**Outcome.** Open entries hit: t1 14 of 68, t2 1,176 of 2,622, t3 0 of 14, t4 3,790 of 18,868 (v ≤ 100,000), t5 4,140 of 35,310 fold keys (each behind exactly one open DS entry; 3,340 not hit by t4). No rule fired on an existing row. Many hits are corrections that follow from published theorems (Credit).
**Data.** `t<n>/out/<rule>.tsv` (raw), `t<n>/summary.txt` (counts and hit list), `t5/new_vs_t4.tsv`, `row_counts.tsv`.

Recorded after the run: the scan was exploration in `scratch/crosstables2/stage2/` (log: `run-log.md`, verbatim). What it tests, the validation and the decision rule were fixed in `scan.py` before any hit was read: every target puts its `exists` rows first and a fire there stops the rule.

## Question

Gordon's La Jolla tables and the published tables of group-invariant weighing matrices list entries as open. Do our Lean-proved nonexistence criteria for signed difference sets (SDS) settle any of them? Each entry is turned into an SDS key `SDS(v,k,λ,[invariant factors])` such that "no SDS with this key" implies "the entry does not exist".

## Targets and bridges

| Target | Table | Key | Rows (exists / open / none) |
|---|---|---|---|
| t1 | Arasu–Hollon 2013, Table 14 (G-developed W(n, k), all abelian n < 100), minus Tan 2018 Table 4 | W(G, k) = `SDS(n, k, 0, G)` | 281 / 68 / 673 |
| t2 | Gordon's CW table (`cwm.json`) | CW(n, s) = `SDS(n, s², 0, [n])` | 1,108 / 2,622 / – |
| t3 | Gordon 2021 Table 4: the 6 open (v, k, 3) DS, every abelian group not decided in `ds.json`; plus the DDG remark (`t3/ddg.py`) | DS = SDS with no −1 | 2 / 14 / – |
| t4 | Gordon's DS table (`ds.json`), v ≤ 100,000; heavy rules on v ≤ 5,000 (`t4h/`) | DS(v,k,λ,G) = `SDS(v,k,λ,G)` | 5,563 / 18,868 / – (t4h: 604 / 1,041) |
| t5 | `ds.json` folded: G = Z₂ × H (an invariant factor ≡ 2 mod 4) | DS on G ⇒ `SDS(v/2, k − λ, 0, H)` | 728 / 35,310 / – (fold keys) |

- `exists` = listed Yes/All (t2 also: a `No` whose CW(d, s) exists for a proper divisor d, an improper CW: 316 rows); t1 marks Y/+/K. `none` (t1 only) = marks `.`/`N`, Tan Table 4, the 19 cyclic blanks Gordon's CW table now lists No.
- The fold (t5) is proved in R112 F2 (X(h) = [h ∈ D] − [u + h ∈ D]); `t5/verify_fold.py` checks it on every listed set with v ≤ 3,000 (5,553 sets, all fold to an SDS). Not in Lean.
- t2 scanned all 15,538 rows with the cheap rules, then was cut to `exists` + `open` (`t2/rows.tsv` = the first 3,730 rows of `make_rows.py`'s output); the `none` lines in `t2/out` are from the first pass.

## Method

`scan.py` imports `papers/P2/data/reach-scan/registry.py` unchanged (`FN`: 41 rules, the coverage mirror's 30 plus 11 new, each wrapping the generator functions of `solver/*.py` that write the project's Lean row theorems) and runs each rule on each row: `fn(v, k, λ, ms, key)` returns a certificate excerpt or nothing. Per row and rule a time cap (TIMEOUT) and a 2.5 GB memory cap (MEM); a raised exception is ERR; none of these counts as a kill. `#at <i>` marks every 100 rows make the scan resumable (`ramguard.py` paused it when free RAM fell below 6 GB).

Rules that fired on an open row, with their claim and Lean theorem (`claims/_claims.md`; P2's names via `papers/P2/appendix.py`):

| Rule | Claim | Lean (namespace `SignedDifferenceSets`) |
|---|---|---|
| C5 | self-conjugacy on a quotient (Turyn) | `not_hasSDS_of_selfConj` |
| C13, C14 | moments, box bound | `not_hasSDS_of_moments`, `not_hasSDS_of_box` |
| C23 | composite self-conjugate modulus | `not_hasSDS_of_compositeModulus` |
| C7 | marked counts per coset (LP) | `not_hasSDS_of_marked` |
| C8 | support parity | `not_hasSDS_of_supportParity` |
| C21 | Ma's lemma on Z_{p^j} × K | `maRule` |
| C29 | Ma with an extra self-conjugate modulus | `maCombRule` |
| C26half, C26halfOrb | halving (thm:halving), the halved row killed by C21/C26/C7, or by the orbit search | `hasSDS_half_of_parity`, `HalfCert.not_hasSDS` |
| C27, C32, C35 | field descent (none, one step, chain) | `IsSDS.totient_mul_le`, `IsSDS.totient_mul_le_of_descent`, `IsSDS.totient_mul_le_of_chain` |
| C46 | coset-type counts on a Ma quotient | `MaCosetCert.not_hasSDS` |
| C59 | Wilbrink at p = 2 | `IsSDS.wilbrink_two` |
| C64 | S8 line blocks | `LineBlocks.not_hasSDS_data` |
| C72, C72two | confinement on ZMod (p² w) | `not_hasSDS_of_confineRow` |
| C76 | integer channels | `not_hasSDS_of_channelRow` |
| C89 | Rule E | `RuleECert.not_hasSDS` |
| C91L0, C91S | Rule Q with C9's multipliers, plain / signed | `not_hasSDS_of_qRow`, `not_hasSDS_of_signRow` |
| C96 | cube rule | `IsSDS.cube_rule` |
| RuleT, RuleT79 | Rule T on Z_p × Z_r (C83), on Z_p × Z_pr (C79, C86) | `RuleTQuot.not_hasSDS_quot`, `not_hasSDS_sc`, `not_hasSDS_sc_exempt` |

The rules are proved for general k, λ; λ = 0 and s = k are plain instances (`run-log.md`, "Rule preconditions"). The Python implementations are not Lean: a hit says the implementation found a certificate, which no Lean row theorem has checked yet.

## Data

- **Gordon's tables** (D. M. Gordon, La Jolla repositories, CC BY 4.0):
  - `ds.json`: https://github.com/dmgordo/difference-sets, commit `e936aaba9374a96feb02fb2c1e8e5b68b135c421` (2026-11-12), SHA-256 `6520099169105c75cbeab5d5476ef0355d1e899890b80ff17ab9865db14e534a`, 97.6 MB. Not copied (too large for the repository). Fetch: `git clone https://github.com/dmgordo/difference-sets && git -C difference-sets checkout e936aab`; point `GORDON_DS_JSON` at its `ds.json` (default: the main folder's clone, `problems/signed-difference-sets/scratch/crosstables/data/difference-sets/`).
  - `cwm.json`: https://github.com/dmgordo/circulant-weighing-matrices, commit `a0b0e52c720bf9719941e4ab129728f067107cf8` (2026-11-12), SHA-256 `1592c5ece4943154b4ee501945e15b7456002c6603f2722db4947ef7c673b059`; copied unchanged to `data/cwm.json` (`data/NOTICE.md`).
- **Arasu–Hollon Table 14** (K. T. Arasu, J. R. Hollon, Australas. J. Combin. 55 (2013) 205–233, pp. 228–232): `t1/ah_table.tsv` is our transcription, made by `t1/ah_table.py` (PyMuPDF; reads the PDF's text spans, group names from sub/superscript spans, each mark assigned to the nearest weight column; `python -P -E t1/ah_table.py <pdf>`). PDF not committed (SHA-256 of the copy used `846136132097749b1084b668a21c6d30f90cfd2f5117ccc177326ea040aec0fc`). 182 groups, 1,022 cells k ≤ n, 98 blank, as the paper says; R112 F3 compared all 441 cells of p. 230 and the rows of 13 of the 14 hit cells with the rendered pages.
- **Tan Table 4** (M. M. Tan, Des. Codes Cryptogr. 86 (2018), arXiv 1610.01914 v4, p. 35): its 11 (G, k) are the constant `TAN4` in `t1/make_rows.py`.
- **Gordon 2021 Table 4** (arXiv 2007.07292): its 6 parameter sets are the constant `TABLE4` in `t3/make_rows.py`.
- Rows: `t1`, `t2`, `t3`, `t4h` `rows.tsv` are committed. `t4/rows.tsv` and `t5/rows.tsv`, `t5/fold_map.tsv` are regenerated by `make_rows.py` from `ds.json` (6 s each; git-ignored here). `t4/make_rows.py` writes all 134,270 exists + open rows; the scan ran on those with v ≤ 100,000 (24,431 rows, SHA-256 of the LF file `69e8c8ab…7d31f3`); `t4h/rows.tsv` = those with v ≤ 5,000. `t5/rows.tsv` `07e37c33…280829`, `t5/fold_map.tsv` `4bd15a5a…ebad58` (LF). `row_counts.tsv` (from `count_rows.py`) counts the rows each target ran on.
- Paths changed from the scratch copies: `scan.py`'s `PROB` (one level less), `dsstream.py`'s `DS_JSON` (now `GORDON_DS_JSON`), `t2/make_rows.py`'s source (`data/cwm.json`). Nothing else.

## Validation

- **No fire on existing entries.** 0 STOP over all rules and targets: t1 281, t2 1,108 (incl. the 316 improper CWs), t3 2, t4 5,563 (t4h 604), t5 728 existing rows; 7,682 in all. Not validated where a rule timed out on an `exists` row: t2 15 rows (RuleT), t4 32 (C7), t4h 25 (C91L0 on Paley-type v 4,111–5,000; C91S 1), t5 61 (C19 on 2-groups of order 131,072).
- **Fires on known-none entries.** t1: 643 of 673 `none` cells hit (`t1/summary.txt`); t2's first pass hit 8,479 of 11,808 `No` CWs with the cheap rules.
- **Extra existing rows (R112 F5).** 995 existing λ = 0 SDS on non-cyclic groups (`reviews/R112/mk_valid.py`), all 41 rules: no fire.
- **Hand and independent checks (R112 F7, F8).** About 700 hits re-derived with independent code, 0 errors: 225 self-conjugacy certificates (C5/C13/C14/C23 on t1, t2, t4, t5), 407 t2 Rule Q hits by orbit counting, 4 t1 Rule Q cells by exhaustive search under C9, 10 by hand (e.g. DS(416,166,66,[2,2,104]) by C13/C14: quotient Z₂×Z₂×Z₂₆, 5² ≡ −1 mod 26, every coset count 4, sum 416 ≠ 166).
- **Independent implementation.** E21 re-implements 16 rules in Rust from their Lean statements and reproduces 8,551 of the 9,120 hits (93.8 %); every miss is a rule E21 does not implement.

## Results

Open entries hit per rule (one entry can be hit by several rules; `t<n>/summary.txt` lists each hit with every rule's certificate):

| Rule | t1 | t2 | t4 (+ t4h) | t5 |
|---|---|---|---|---|
| C5 | 1 | – | 71 | 303 |
| C13 | – | – | 2,712 | – |
| C14 | 3 | – | 2,712 | 759 |
| C23 | 1 | 113 | 1,243 | 828 |
| C7 | 3 | 9 | 242 (rows < 7,600) | – |
| C8 | – | 8 | – | – |
| C21 | – | – | 555 | 2,415 |
| C29 | 1 | 17 | 74 | 325 |
| C26half / C26halfOrb | – | 31 / 200 | – | – |
| C27 / C32 / C35 | – | 43 / 10 / 61 | 1 / 1 / 1 | 24 / 82 / 244 |
| C46 | – | 4 | – | – |
| C59 | – | – | 34 | – |
| C64 | – | – | 48 | – |
| C72 / C72two | – | 25 / 12 | – | 68 / – |
| C76 | – | – | 6 | 11 |
| C89 | – | – | 27 | 6 |
| C91L0 / C91S | 4 / 12 | 41 / 574 | 19 / – | – |
| C96 | – | – | 143 | – |
| RuleT / RuleT79 | 1 / 1 | 427 / – | – | – |
| **entries hit** | **14 of 68** | **1,176 of 2,622** | **3,790 of 18,868** | **4,140 of 35,310** |

- t1: the 14 cells are listed in `t1/summary.txt` (AH-[2,2,17]-36 by C5 on G itself; AH-[3,5,5]-16 and AH-[2,3,16]-49 by C14; 11 by Rule Q).
- t3: no hit; the 11 rows with v ≥ 1.8·10¹¹ time out in most rules. DDG remark (`t3/ddg.py`): no abelian Cayley DDG (32,15,6,7,4,8) or (32,17,8,9,4,8) whose class subgroup contains a split involution (every SDS(16, 9, 0) is killed in t1).
- t5: `t5/compare_t4.py` → `t5/new_vs_t4.tsv`: of the 4,140 open DS entries behind the killed keys, 800 are also killed in t4, 3,307 have v > 100,000 (never scanned by t4), 33 have v ≤ 100,000 and were scanned by t4 without a kill (fold-only; smallest DS(2484,573,132,[2,1242]) by C35).
- Every certificate is in `t<n>/out/<rule>.tsv` (`id, status, KILL, excerpt`).

## Credit (R112)

Most hits are corrections to the tables that follow from published theorems, not new mathematics:
- Turyn's self-conjugacy theorem on a quotient (F9): the C5/C13/C14/C23 family, t4 3,249 of 3,790 entries (210 already by the plain DS form p^j > |U|), t5 1,404, t2 113, t1 3.
- The odd-order bound of Geramita–Geramita–Seberry Wallis (F4): t2's 8 C8 hits.
- The multiplier theorem (Arasu–Gordon–Zhang 2021 Thm 4.1 = C9) plus orbit sizes (F7): 407 of t2's 574 Rule Q hits.
- Halving (F6): t2's 200 C26half/C26halfOrb entries reduce to a CW(m, s/2) Gordon lists No.
R112 records these as counts, not per hit; its scripts are in `reviews/R112/`.

## Limits

- Unfinished: t4 C7 only rows 0–7,599 (cap 10 s, then 3 s from row 7,400; ended by hand, the `#stopped` line, which `summarize.py` prints as STOPPED); t4h only C91L0 complete, C91S to row 200, the other heavy rules not run; t5 C19 to row 33,000, C7 not run; t5h (heavy rules on the fold, |H| ≤ 5,000) never run; t4 rows with v > 100,000 reached only through the fold.
- Time-outs and caps lose hits, never create them: t2 RuleT 51 open TIMEOUT + 51 open ERR (node cap), C91S 1; t4 C7 287 open TIMEOUT; t5 C72 21, C76 30, C19 117.
- Unchecked by anything but validation: RuleT-only t2 hits (303; R112: UNCLEAR), and the C7, C46, C72two, C76, C89, C26half/C26halfOrb hits, rules E21 does not implement.
- Nothing is in Lean: each hit needs the bridge (DS/CW/fold → `HasSDS`) and a row theorem (R112 F12).

## Runtime

Wall times at 1–2 workers (`run-log.md`, `<t>/scan.log`): t1 46 s; t2 cheap rules ~1.5 min, C91S 31 min, RuleT 97 min; t3 ≤ 3 min per rule; t4 pass A 46 min plus C7 (stopped, ~1 h); t4h C91L0 69 min; t5 pass A ~4.5 h (rules up to 47 min each, with RAM-guard pauses). Re-run at recording (2026-11-30): `make_rows.py` for every target reproduces the rows byte for byte (t2: its first 3,730 rows; t4, t4h: the v filters); `ah_table.py` reproduces `t1/ah_table.tsv` from the PDF; `summarize.py` reproduces every `summary.txt`; `compare_t4.py` reproduces `new_vs_t4.tsv`; `verify_fold.py` folds all 5,553 sets (16 s).

## Review

[R112](../../reviews/R112.md) (2026-11-30): SURVIVES — no wrong hit, data error or wrong bridge; about 700 hits re-derived, 0 errors; credits F4, F7, F9 to apply; print only the families it lists, and say "not in Lean".

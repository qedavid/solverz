# Audit row 2.1: the five clauses on where methods stop (2026-12-04)

Row 2.1 of `drafts/audit/README.md`, decided 2026-12-01 (`completeness-decisions.md` WP1.13: "one clause each at its
statement; counts as macros"). Counts re-derived as experiments on the data of `p2-baseline-5` (its `instances.csv` is
byte-identical to bb022e87's, sha256 d7d9df63…de02f2); the three mathematical clauses checked by hand and by
`scratch/e39/checks.py`. Pages are those of `build/main.pdf` built at the end (114 pages, as before; the only
undefined reference is `fig:open`, as before). Against `build/P2-baseline5.pdf` the text changes on pages 14, 16 and 29
only; pages 2 (contents) and 17-71 move by reflow. The three pages: `build/P2-row21-changed-pages.pdf`.

| # | Clause | State | Evidence | Where | Page |
|---|---|---|---|---|---|
| 1 | Integer counts on the plain contraction exclude none of the cases not settled here | written, for v < 384 | E39 | §4.2, after `prop:divided` | 16 |
| 2 | Line tomography level by level on Z_(p^a) × Z_p excludes none | not written: refuted | E40 | (§7.1) | - |
| 3 | Field descent at p = 2 needs 8 ∣ d | written | check below | §6.1, after the proof of `thm:fbound` | 29 |
| 4 | The limits of the alternatives modulo p | not written | check below | (`prop:modqsplit`, App. A) | - |
| 5 | The bound p^b ≤ 2c of Ma's lemma is sharp | written | check below | §4.2, after `thm:ma` | 14 |

## The experiments

**E39 (clause 1).** `x_counts` (5fd8ea2e) on the 3,296 open cases of the baseline, in table order. It stalled on the
(384,344,280) family (the count search has no memory and does not end when c is large) and was stopped: 1,999 cases
ran, all 1,887 with v < 384, none excluded. The clause therefore says "with v < 384": `census.py` takes the bound as
the smallest order among the cases not settled here that E39 did not reach, and counts the cases below it
(`\plainCountsCases` = 1,764, `\plainCountsBound` = 384); it fails if E39 has a KILL. Validation: no KILL on the 651
cases with a set; of 969 cases settled by the count criteria, 899 killed, the other 70 settled on H = G, the quotient
x_counts does not run. I22's "0 of 3,428" (2026-11-10) was probably the same kind of partial run.

**E40 (clause 2).** `x_tomo_cyc` (7300d725) on the 1,473 pairs (open case, p) with a quotient Z_(p^a) × Z_p, a ≥ 2,
60 s each: 611 FOUND, 858 at a limit, and 4 KILL at l = 2 on Z_9 × Z_3, all cases not settled here: N8521
(189,148,81) in Z_3 × Z_63, N23592 (297,28,1) in Z_3 × Z_99, N33274 (351,29,2) and N33715 (351,326,299) in Z_3 × Z_117.
A separate Python check (`experiments/E40/check_kill.py`, its own lists) confirms all four and finds vectors on three
controls with a set. So "excludes none" is false; the clause is not written. The four kills are leads for the
researcher: computed, not in Lean (a direct quotient search on Z_9 × Z_3 for N8521 did not finish at 2·10⁹ nodes; a
Lean row would need the level-2 identity or the lists as certificates). Three of them (n = 27) fail already by
integrality modulo 3.

## Checks of the mathematical clauses

**(5) Sharpness (C5, C21).** G − 2[0] in G = Z_(2^j) has (G − 2)(G − 2)^(−1) = 4 + (v − 4)G, so it is a signed
difference set (v, v, v − 4) with n = 4. Setting (M) holds with p = 2, b = 1, H = G = Z_(2^j), K = 0, c = 1, and
p^b = 2 = 2c. Computed for j = 1..6: the autocorrelation and the congruence modulo p^b of Corollary `thm:ma`. The paper
already names ±(G − 2[0]) among the trivial sets (`constructions.tex`). The clause says only that the bound is attained.

**(3) 8 ∣ d at p = 2 (C35).** Corollary `thm:fbound` with 4 ∣ d_i in place of 8 ∣ d_i at a step p_i = 2: take
u = d_i = 4, d_(i+1) = 2, n = 2. (a) without the 8: 4 ∣ 4; (b): 2 ∣ 2; (c): the decomposition group of 2 modulo 4 is
everything (the 2-free part of 4 is 1), so t = 3 ≡ 1 + d_(i+1) (mod 4) qualifies. X = 1 + ζ_4 has XX̄ = 2, and σ_3
(complex conjugation) fixes its ideal, the prime above 2, but σ_3(X) = ζ_4³X; the four multiples ζ_4^r X are
1 + i, −1 + i, −1 − i, 1 − i, none in Q(ζ_2) = Q. So the step's conclusion fails while its other hypotheses hold. For
every d = 4m, m odd, t ≡ 1 + 2m acts on ζ_4 as conjugation, so the same element breaks the step there. Not written:
C35's "4 ∣ d would exclude 4 more" (a count for a statement that is not proved; of its four cases N12202 and N12223
are now settled by confinement, N56819 and N56896 are open), and a citation of Schmidt's Remark 2.2.6 (LNM 1797 is not
on disk; the paper cites only its Thm. 2.2.8).

**(4) The alternatives modulo p (C47).** Not written: the recorded limits no longer hold. C47 (2026-11-16) named the
cases out of reach of its certificate: N3474 (q outside the multiplier group), N49235, N15689, N17962 (q = 5, 7, 11, no
relations exact over Z). At p2-baseline-5, N3474 (Z82, Wilbrink at p = 2), N15689 (Z55) and N17962 (Z56) are settled by
other criteria, and N49235, (419,286,41) in Z_419, is labelled E: the lattice closing of the mod-q branch tree
(Lat5, E32) finds none exactly (`data/open/searches.tsv`). The exact relations were the certificate of C47; C55 and
C62 close the branches by a verified lattice enumeration instead, and Proposition `prop:modqsplit` is stated as the
general finite check, with no condition that a limit could name. A true limit that could replace it, for the
researcher and the user to decide: if p is self-conjugate modulo exp H, then ψ^(−1) lies in the class of ψ under
ψ ↦ ψ^p, so the two alternatives coincide and the proposition gives only ψ(a) = 0, the congruence modulo p after
Corollary `thm:turyn`.

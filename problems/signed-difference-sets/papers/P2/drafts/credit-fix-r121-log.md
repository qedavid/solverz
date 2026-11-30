# Credit fixes after R121 (Masselot, Gokanakonda, 4ndrxxs), 2026-11-30

Not committed. Style as `credit-fix-log.md`. Scripts: `scratch/credit-fix-r121/` (exploration) and
`drafts/first_public_r121.py` (writes data). Their material read only, none of their code run.

## Sources read

- R121 (whole), `reviews/R121/tsv/priority-by-solution.tsv`, `gokanakonda-certificates.tsv`, `*-agree.tsv`.
- Gokanakonda, `raw/gokanakonda/zenodo/paper.pdf` (same file as `repo/paper/*.pdf`, `cmp`), numbering from the PDF:
  Lemma 2.1 (ray characters), Thm 2.2 (one negative ray), Prop 2.3 (ray-constant signs), Thm 2.4 (complement minus
  the origin), Thm 3.1 (coefficient congruence), Remark 3.2; §4 the 40 cases.
- Masselot, `raw/masselot/repo/paper/two_small_order_classifications.tex` (2026-09-21 revision): Thm 1 ((32,20,4)
  exists iff G noncyclic), Thm 2 (no (36,29,4)), Lemma 1 (quotient projection = Gordon Lemma 5.2 = our
  `lem:contraction`). No general criterion; the census settles cases by exhaustion, SAT/DRAT and character tests.
- 4ndrxxs, `raw/4ndrxxs/repo` (README title "Signed difference sets with norm cofactor at most 30"; commits 488835f,
  d22b8cc, c2dc261 of 2026-11-28): statements of `norm_cofactor_through_thirty`, `valuation_one_coprime`,
  `abelian_cofactor_bound`/`cofactor_bound`, `abelian_linear_prime_bound`, `absolute_order_bound`, `row_corr_dvd`,
  `prime_fibre_multiplier`, `self_conjugate_differences`, `full_conjugate_exclusion`, `auxiliary_prime_exclusion`,
  `quotient_self_conjugate_exclusion`. Statements read, proofs not.

## Log

### Facts established for the comparison (beyond R121)

- Our own public record of the p ∥ n results: `claims/C69.md`, `C71.md`, `C73.md` (slice lemma, rule P; rule W; rule
  R) were added on 2026-11-22 and are not in our last push b6867622 (2026-11-19); `git grep` of b6867622 finds no slice
  lemma. So 4ndrxxs (2026-11-28) is the first public record of the parts of §5 it contains.
- `claims/C5.md` (public from 2026-11-07, `git show b6867622:`) already has Gokanakonda's Frobenius proof for j = 1,
  "only p | n used", on any quotient H; Lean `congr_of_autocorr` / `eq_zero_of_autocorr` (`SelfConjugacy.lean`) is it.
  Gokanakonda (2026-09-13) is first for the whole-group form.
- Our routes on Gokanakonda's 2,972 certificate rows (`scratch/credit-fix-r121/routes.py`, our row certificates in
  `SelfConjugacyRows`, `BoxRows` against R121's `gokanakonda-certificates.tsv`): whole group and his prime: Z8 1,119
  (j = 1: 818, j = 2: 272, j = 3: 26, j = 4: 3), Z9 612, Z10 152, so 1,883 rows by the same route; a proper quotient
  or another prime: Z8 1,072, Z9 15, Z10 1; Z2 (N32) by its own Lean answer. R121's "by other routes" holds for 1,089.
- Gokanakonda's Theorems 2.2 and 2.4 are our Theorem `thm:rdscomb`(1) for one R: R = {0} ∪ (rays of the hyperoval
  points other than h0), N = the line of h0. Check: his D_A = P − N_ray = R − N; his D_B = V − C − 2[0] = G − R − N.
  R is a semiregular RDS by his Lemma 2.1: χ_a(R) = q·r′ − q with r′ = #(hyperoval ∩ a⊥ \ {h0}); r′ = 1 when a ⊥ h0
  (χ trivial on N: value 0), r′ ∈ {0, 2} otherwise (value ±q). Our N658 came from another RDS (`solver/rdscomb.py`,
  "file"); N735 is his D_B at q = 4 up to the choice of hyperoval.
- Masselot's 16 sets: local search (12), SAT (3), quotient witness (1) (`discovery` fields of
  `artifacts/witnesses/*.json`).

### Edits, old -> new

1. `sections/characters.tex`, after `thm:turyn` ("Summing over h' ..."): new paragraph: the case j = 1 needs only p | n,
   its Frobenius proof, Lean `congr_of_autocorr`; "For H = G, the case j = 1 with only p | n was first stated by
   Gokanakonda [Thm 3.1], with this proof"; odd v_p(n): no SDS [He–Wu Thm 3.2]; even: the case H = G of thm:turyn.
2. `sections/constructions.tex`: (a) opening list: thm:rdscomb "; two infinite families of the second were published
   before ours, see Section sec:pdsrds"; (b) ex:pds, hyperoval: "(the case q = 4 of Gokanakonda's family [Thm 2.4], the
   same P − [0], published before ours)"; (c) after thm:rdscomb: "The families as stated are ours." -> the hyperoval R,
   "the two sets of part 1 are Gokanakonda's families [Thms 2.2, 2.4], published before ours; at q = 4 they settle the
   cases (64,18,2) and (64,46,30) in Z_2^6, for which we have sets of our own. Part 1 for every semiregular R, and part
   2, are ours."; (d) ex:n49: "A set for this case was first posted in Masselot's census [masselot]."; (e) priority
   paragraph: Masselot (\exFirstMasselot, local search / SAT / quotient search) and Gokanakonda (\exFirstGokanakonda)
   added before [A] and Johnson; "on Z_2^6 Gokanakonda's families had given them before"; "apart from these two
   postings" -> "apart from these postings"; (f) triples: lists \exTriplesFirstMasselotList in [masselot] and
   \exTriplesFirstGokanakondaList in [gokanakonda] added.
3. `sections/counting.tex` ex:complement (9,8,1): "The case was settled first, by exhaustive search, in Masselot's census
   of the open cases of order at most 36 [masselot]."
4. `sections/descent.tex` ex:johnsen (36,11,2) in Z_6^2: "(a set for this case was first posted in Masselot's census)".
5. `sections/primeonce.tex`: (a) opening: "Parts of this, found independently, were posted first by 4ndrxxs [4ndrxxs];
   see the end of Section sec:slice."; (b) start of sec:slice: p ∥ n and p | v imply p ∥ v (one line; "also [4ndrxxs]");
   (c) closing paragraph: 4ndrxxs posted on 2026-11-28, before any of §5 was public, Lean proofs (not compiled by us) of
   the case i = j of thm:slice (as p | r Σ a_j(y+g)a_j(y) + λ z_j², n = pr, equivalent since r ≡ −λ|V| mod p and
   p ∤ λ), the first statement of thm:ruleR with t ≡ q^{f_q} mod v, and p < |V| for |V| > 1 (contains cor:ruleP, also
   |V| = 2 and p − 1) with p < 2r; their s ≤ 30 classification in one sentence.
6. `refs.bib`: new `4ndrxxs` (title from the repository README; commit c2dc261, 2026-11-28, archived, Lean/Mathlib
   v4.36.0); `masselot` note: GitHub nlarch/certified-small-sds-census and the 2026-09-21 manuscript title.
7. `data/existence/credits.tsv` (`scratch/credit-fix-r121/credits_edit.py`, idempotent): pds-hyperoval N735: "; published
   first as the case q = 4 of Gokanakonda's family [Thm 2.4]" before the ProofXiv A clause, ours "the set, found
   independently", provenance + R121; new row rds-hyperoval N658 (Gokanakonda Thm 2.2 at q = 4; ours: thm:rdscomb(1)
   for every semiregular R and the set).
8. `data/existence/first_public.tsv` (`drafts/first_public_r121.py`, idempotent, deterministic): 14 sets -> masselot
   (N49, N61, N62, N68, N127-N132, N137, N139, N169, N170), 2 -> gokanakonda (N658, N735).
9. `existence.py`: sources FIRST_MASSELOT, FIRST_GOKANAKONDA; FIRST_ORDER (Masselot, Gokanakonda, ours, [A], Johnson)
   decides each triple; new macros \exFirstMasselot, \exFirstGokanakonda, \exTriplesFirstMasselot(List),
   \exTriplesFirstGokanakonda(List); \exTriplesFirstElsewhere sums all non-ours.
10. `solutions.md` (`scratch/credit-fix-r121/notes.py`, then `notes_period.py`, `pipe_fix.py`): R121 §6 notes on Z1-Z6,
    Z8-Z12, Z14, Z15, Z17, Z18, Z23, Z24, Z26, Z33, Z75, Z92 (21 rows). Rewritten, not only appended: Z1, Z2, Z3, Z5,
    Z6 "ours" -> "ours, found independently (...)"; Z4 "first stated and Lean-checked here" -> "Lean-checked here; our
    set found independently by exhaustive search"; Z26 "ours; the refuter found (27, 22, 9) nowhere in print" -> "ours,
    found independently (contraction, search and Lean)"; Z33 "these rows and the Lean search: ours" -> "the Lean search:
    ours, found independently". Z8, Z9, Z10 add the same-route counts above; Z92 adds 4ndrxxs' rule-R/rule-P/slice
    statements. Not done: R121's optional notes for Z57, Z61, Z76, Z77, Z93 (Johnson likely first there).

### Counts (existence.py, before -> after)

- Sets by first public record (481): ours 71 -> 55; Masselot 14 (new); Gokanakonda 2 (new); [A] 10; Johnson 400.
- Triples (162; 6 with a set on another group in the table; 156 without): no earlier public set 40 -> 33; posted
  before ours 116 -> 123: Masselot 5 ((25,12,1), (27,10,1), (32,20,4), (32,28,12), (36,11,2)), Gokanakonda 2
  ((64,18,2), (64,46,30)), [A] 1 ((48,32,16)), Johnson 115.
- Credited sets 52 -> 53 in 20 -> 21 rows.
11. `sections/constructions.tex` rem:nl: "for m = 3 such a set was published first by Gokanakonda [Thm 2.4], at q = 4."

### Where P2's census credits Gokanakonda's 2,972 rows (`data/sieve.tsv`, unchanged)

thm:turyn 2,709 (Z8 2,107, Z9 602), prop:box 134 (Z10), thm:parity 112 (Z8 68, Z9 25, Z10 19), thm:complement 17
(Z8 16, Z2 1). Masselot's 44 Solution rows: sec:family8 14 sets, thm:turyn 7, thm:ma 5, thm:complement 4, C103 4,
thm:lineblocks 2, thm:parity 2, thm:smallexp 2, C3 1, prop:ruleq 1, thm:defect 1, thm:mcfarland 1; 24 not in the sieve.

## Comparison (Task 1)

| P2 statement | theirs | relation | consequence |
|---|---|---|---|
| Result thm:turyn: SDS, p^{2j} \| n, quotient H ≠ 0, p ∤ \|H\|, p self-conjugate mod exp H ⇒ a(h) ≡ a(h′) mod p^j | Gokanakonda Thm 3.1: D ∈ Z[G], DD^(−1) = n + λG, p ∤ v, p \| n, p^j ≡ −1 mod exp G ⇒ all coefficients ≡ mod p; so 0 < k < v impossible | overlapping: his ⇒ ours for j = 1 at H = G (on any H if applied to the coset sums) with p \| n for p² \| n; ours (j = v_p(n)/2) ⇒ his for even v_p(n); odd v_p(n): no SDS (He–Wu Thm 3.2). Our Lean `congr_of_autocorr` (C5, public 2026-11-07) ⇒ his, same Frobenius proof | credit paragraph after thm:turyn; thm:turyn stays a Result |
| prop:box (ours), C5's 2c < p^j, C13 moments (Z8–Z10) | his corollary on the whole group, 3,065 certificates | his corollary = our tests at H = G (c = 1); ours on quotients too | prop:box stays ours; first public record of 2,972 rows his (solutions.md); §9 |
| thm:parity (C8), rem:parity | — | disjoint (his conclusion is "support empty or full", from p \| n) | none |
| thm:selfconjvalue, thm:rigid, thm:descent, Ma family, thm:smallexp, thm:sylow, thm:cube | — | none | none |
| thm:rdscomb(1) (ours): semiregular RDS R, R ∩ N = {0} ⇒ R − N (n³, n²+n−2, n−2), G − R − N (n³, n³−n²−n+2, n³−2n²−n+2) | Thms 2.2, 2.4: q = 2^m, GF(q)³, hyperoval: same parameters | ours ⇒ his (his = ours for the hyperoval R; R semiregular by his Lemma 2.1) | credit; "families as stated are ours" -> part 1 general and part 2 ours |
| Result thm:pds / ex:pds (hyperoval PDS), rem:nl m = 3 | Thm 2.4 (P − e, complement of the hyperoval cone) | his = the hyperoval instance (he credits the He–Wu step too) | credit in ex:pds, rem:nl, credits.tsv |
| — | Prop 2.3 (ray-constant signs: one exceptional ray) | no P2 counterpart | none |
| Result lem:contraction (Gordon Lemma 5.2) | Masselot Lemma 1 (quotient projection) | equal; both credit Gordon | none |
| — (cases only) | Masselot Thm 1 ((32,20,4) iff noncyclic), Thm 2 (no (36,29,4)), census of 68 | no criterion; cases overlap (Z1–Z6, Z12, Z26, Z33, parts of Z8, Z11, Z15, Z17, Z18, Z24) | ex:complement, ex:johnsen, ex:n49, §8 priority |
| cor:ruleP (ours): \|G\| = pw, p ∤ w, p ∥ n, w ≥ 3, w + 2 ≤ p ⇒ none | `abelian_cofactor_bound`: \|G\| = pm, m > 1, n = ps, p ∤ s ⇒ p < m | theirs ⇒ ours, strictly (adds w = 2, p − 1) | rule P not first; §5 credits |
| §5 hypothesis "p divides v exactly once" | `valuation_one_coprime`: p \| v, p ∥ n ⇒ p ∤ v/p | elementary, now one line in §5 with "also" | — |
| thm:slice (ours): integer a on Z_p × V, autocorrelation n[g=0]+μ, p ∥ n, all i, j, σ-twist | `row_corr_dvd`: SDS on Z_p × H, n = ps, p ∤ \|H\| ⇒ p \| s·corr(row_i, t) + λ·mass(row_i)² | overlapping: ours ⇒ theirs for p ∤ s (diagonal, equivalent as s ≡ −λ\|V\| mod p); theirs also without p ∤ s | credit |
| cor:ruleW (ours) | `row_corr_dvd` at t = 0 | the congruence wκ ≡ z² mod p equal; parity and the class mod 2p ours | credit (via thm:slice) |
| thm:ruleR (ours), first statement | `prime_fibre_multiplier`: SDS, t ≡ 1 mod p, t ≡ p^r mod \|H\|, q^a ≡ t mod v for q^j ∥ s, s prime to v ⇒ f(tx + g) = f(x) | ours ⇒ theirs (ours: integer a, t mod exp G) | credit |
| — | `abelian_linear_prime_bound` p < 2s; `absolute_order_bound` v ≤ n² + n + 1 (n nonsquare) | no P2 counterpart | mentioned (p < 2r) |
| — | `norm_cofactor_through_thirty` (p \| v, p ∥ n, n/p ≤ 30 ⇒ only Paley) | overlapping in cases (3,774 rows; 21 we list open) | one sentence in §5; rows stay open until our Lean has them |
| Result thm:turyn at H = G | 4ndrxxs `self_conjugate_differences` (q \| n, q ∤ v, q^e x = −x ⇒ q \| f x − f y), "classical" | = Gokanakonda Thm 3.1, later | none beyond Gokanakonda |

## Build

`latexmk -outdir=build/r121` in papers/P2 (20:58): exit 0; no LaTeX warnings, no undefined references or citations;
bibtex warnings only the old "missing pages"; 57 over/underfull boxes.

## What §1 and §9 must say (not edited here)

§1:
- The second of the three illustrative new criteria (rule P, `introduction.tex` l. 45) is not first: 4ndrxxs posted a
  strictly stronger bound (p < m for |G| = pm, m > 1, p ∥ n) with a Lean proof on 2026-11-28, before ours was public.
  Either pick another example or add "found independently; a stronger bound was posted first by [4ndrxxs]".
- The list of new results: slice lemma, rules P and R: "found independently; the diagonal case, rule R for SDS and a
  bound containing rule P were posted first by [4ndrxxs]"; signed combinations of an RDS: the hyperoval families are
  Gokanakonda's.
- Relation to prior work: Masselot (2026-08-12; all 68 open cases of order ≤ 36, 16 sets, before He–Wu v1), Gokanakonda
  (2026-09-13; the two hyperoval families, the coefficient congruence, certificates for 3,065 cases, 2,972 of them ours),
  4ndrxxs (2026-11-28; Lean, s ≤ 30, uncompiled), with ProofXiv A/B and Johnson.
- The headline stays "settled in Lean by us"; add "earlier public answers exist for part" (frame D11) with counts from
  numbers.py: Masselot 44 + Gokanakonda 2,972 (union 2,974 with the two sets; 3,011 R121 total with Masselot) plus
  Johnson, [A], [B].
§9:
- The state table's "first" column: Masselot 68 (44 in our Solutions, 22 He–Wu rows (Masselot is 12 days before He–Wu
  v1), 2 Gordon-paper rows); Gokanakonda 2,974 (2,972 by certificate, 2 sets).
- At the Turyn/box row of the census (`tables.tex` l. 24): Gokanakonda first for 2,972 rows credited to thm:turyn
  (2,709), prop:box (134), thm:parity (112), thm:complement (17); 1,883 by the same route (his prime, whole group).
- The 22 He–Wu rows: first public record Masselot (no Solution of ours involved).
- 4ndrxxs' 21 rows (Johnson's 18 plus N41355, N44082, N44088) as "claimed with a public Lean proof we have not
  compiled"; open in our count (Trust rule) until our library has them.
- `open.tex` l. 24 (NL hyperoval sentence): Gokanakonda for (64,46,30) in Z_2^6.

## Unresolved

- 4ndrxxs' Lean is not built (Lean/Mathlib v4.36.0; ours v4.35.0): the §5 credits say "which we have not compiled".
  Bump or our own re-proof: the user's decision (frame D11).
- thm:turyn's header cites He–Wu Thm 3.2 as the signed form of Turyn's congruence, but C5, R121 and Gokanakonda all
  describe He–Wu Thm 3.2 as the odd-valuation test; the new paragraph cites it for that. Check the header against He–Wu.
- Johnson v1.0 (Zenodo 10.5281/zenodo.24543368) not fetched: the 24 Z75/Z92 rows "4ndrxxs or Johnson" stay open.
  Whether Johnson's dataset (2026-11-25) states rule P or a slice-type criterion before 4ndrxxs: not checked.
- R121's optional "also in 4ndrxxs" notes for Z57, Z61, Z76, Z77, Z93: not added.
- `primeonce.tex` still opens "Ours is the slice lemma"; with the new sentence after it. The user may prefer
  "found independently" in that sentence itself.
- App. B (`technical.tex` l. 92, (27,14,5) on Z_3 × Z_9, Masselot first) and `drafts/constructions.tex`: not edited.

# Johnson credits in P2 (2026-12-04)

The credit changes from `drafts/johnson-preprints-compare.md`, approved by the user on 2026-12-04, applied in the
order of the work order. Statement numbers are those of the build before the change (`build/main.aux` of 22:17).

## 1. Bibliography (commit 5a761f92)

- `refs.bib`: added `johnson-p3` (10.5281/zenodo.24769058), `johnson-p2b` (24768978), `johnson-135` (24768831),
  `johnson-method` (24769116), all "Version of 4 December 2026", AI disclosure as the preprints state.
  `johnson-sds`: note now names v1.2 (10.5281/zenodo.24842630, 4 December 2026), v1.1 (24643024, 29 November 2026)
  and v1.0 (24543368, 25 November 2026); howpublished keeps the concept DOI 24543367. v1.2's title, version and date
  read from `.zenodo.json` in `scratch/lit-johnson-v12/sds-2026-11-v1.2.zip` (title unchanged from v1.1).

## 2. Contradiction 1 (commit 2dc1bf6a)

- `sections/multipliers.tex`, after the proof of Prop 7.4 (`ex:fmt`): deleted "We know no signed difference set with
  lambda != 0 and gcd(v,n) = 1 that has a prime p | n with p > lambda which is not a multiplier." In its place:
  "An example with lambda != 0 and gcd(v,n) = 1 is Johnson's [johnson-p3, Ex. 7.5(ii)]: for the difference set
  E = {0,1,4,6} in Z13, the element G - 2E is a signed difference set with parameters (13,13,1), and the prime 2 of
  n = 12, which exceeds lambda, is not a multiplier up to sign." Checked by a short computation: autocorrelation
  12 + G, s = 5, the multipliers of E are 1, 3, 9 (so 2 is none, and -D is excluded by s != 0).
- After the proof of Prop 7.6 (`ex:multconj`): "Johnson's set G - 2E in Z13 above is a smaller counterexample to the
  conjecture, with n = 12 and the prime 2; see [johnson-p3, Ex. 7.5(ii)]."

Separate fix (commit 6f885e76): in the paragraph after Cor 7.2, commit c1161bd4 had turned `\neq` and `\nmid` into a
newline plus "eq" / "mid" (the PDF printed "Heq0", "pmid|H|"); restored.

## Researcher's extra item: Prop 3.6 (commit 4ba71f93)

- `sections/counting.tex`, `res:onezero`: (a) now "If n = 1 mod 4, then s = 0 or n is a square, and if n = m^2 for an
  integer m, then m divides s and v" (Lean `General.IsSDS.dvd_of_oneZero` with `IsSDS.sum_eq_zero_or`; v >= 2 and
  n > 0 were already hypotheses); the proof of (a) adds the Fourier inversion at x that gives m | v D(x) - s, so m | s
  at the zero and m | v elsewhere. (b) loses "(not formalized)" (`General.IsSDS.skew_of_oneZero`). Index rows and the
  root: the researcher's.

## 3 to 5, Section 3 (commit 6562a838)

- After Thm 3.4 (`thm:complement`), new paragraph: the case mu' < 8, r = 1, E = G[2] of (3.2), which reads
  k_- <= v/e, "was found independently and is first public in Johnson's dataset [johnson-sds, function
  involution_packing]"; then "Johnson draws further conditions from G - D modulo 4": [johnson-p3, Prop. 6.2] (a lower
  bound for k_- when n is even and mu' = 2 mod 4) and [johnson-p3, Lemma 6.4, Prop. 6.5, Thm. 6.6] (six zeros, three
  involutions). Item 3 (special case of 3.4) and item 5.6.
- Not changed: Thm 3.1, Prop 3.6 (the compare file: no credit needed; 3.6(b) in J-data is optional and DGS is cited).

## 3 to 5, Section 4 (commit 317e1cc0)

- Thm 4.8 (`thm:rigid`), in the paragraph after the proof: "For signed difference sets the form of the contraction
  was found independently and is first public in Johnson's dataset [johnson-sds, function square_pulse]." (item 3)
- Prop 4.13 (`prop:divided`), credits paragraph: "Johnson [johnson-p3, Lemma 3.2, Thm. 3.3] carries (a) and (b) to
  every level i <= min(b,j), with a further inequality for s at each level [johnson-p3, Prop. 3.5]." (items 3, 5.4)
- After Cor 4.15 (`cor:mod8`): "Johnson [johnson-p3, Thm. 3.3] extends Proposition 4.14 and Corollary 4.15 to every
  level i <= min(b,j), the corollary also to odd p." (item 3, every-level form of 4.14, 4.15)
- Thm 4.16 (`thm:halving`), paragraph after the proof: "For (a) see also Johnson [johnson-p2b, Thm. 6.6], where it is
  one direction of an equivalence." (item 4)
- After the proof of Thm 4.19 (`thm:block`): "For c < p^r the theorem is the case n = p^{2r} of Johnson's
  [johnson-p3, Lemma 4.1]; that case was found independently and is first public in his dataset [johnson-sds,
  function exponent_zero_count]. In the setting (M) with c < p^b, the hypothesis of that lemma, he derives a lower
  bound for the number of zeros, bounds for the support and a system of moment conditions [johnson-p3, Thms.
  4.2--4.4]." (items 3, 5.5)
- Read in J-P3 (text extracted to `scratch/johnson-credits/`): the hypotheses H(p,a,U) of Sections 3, 4 (his a, e, h
  are P2's b, j, c), Lemma 3.2, Thm 3.3 (C) and (F), Prop 3.5, Lemma 4.1, Thms 4.2 to 4.4; J-P2b Thm 6.6.

## 3 to 5, Sections 5 and 6 (commits edabaa6a, b36148d7)

- Section 5.2 opening, after "by [4ndrxxs] there is none with n/p <= 30": "For n = p, Johnson [johnson-p3, Thm. 9.1]
  shows that v = p and that D is, up to sign and translation, the Legendre symbol modulo p." (item 5.1)
- After Thm 5.10 (`thm:ruleR`): "For signed difference sets and their contractions, part (a) was found independently
  and is the case t = 1 (mod p) of Johnson's [johnson-p3, Prop. 8.6] (see also [johnson-p3, Thm. 8.2(b)] and
  [johnson-sds, function coprime_part_multipliers]). His proposition allows several primes that divide v and divide n
  exactly once, asks only that t be a square modulo each of them, and has a converse." (item 3, verdict c). No "first
  public" here: 4ndrxxs (cited in the same paragraph) had a narrower form one day before his dataset.
- After Thm 6.7 (`thm:inertia`): "Johnson [johnson-p3, Thm. 9.1] shows more for signed difference sets: n = p and
  p | v force G = Z_p (Section 5.2)." (item 5.1)

## 3 to 5, Section 7 (commit 5b1022da)

- After Cor 7.2 (`thm:exempt`): "Johnson [johnson-p3, Thm. 8.2] extends it to a quotient H = H_r x H_u whose part
  H_r at the primes of n is not trivial, for t = 1 (mod exp H_r): t is a multiplier of a if every prime dividing |H_r|
  divides n exactly once, and if exactly one of them divides n more often, either t is a multiplier or a has a period
  modulo that prime; see also [johnson-p3, Props. 8.5, 8.6, Cor. 8.7]." (item 5.3)
- After Cor 7.3 (`thm:partial`): "Its analogue for D itself is Johnson's [johnson-p3, Thm. 7.4(c), Prop. 7.6(iii)],
  first public in his dataset [johnson-sds, function first_multiplier_theorem]; the corollary was found
  independently." (item 3)
- After Lemma 7.9 (`lem:pointmass`): "The lemma was found independently and is a weaker form of Johnson's
  [johnson-p3, Lemma 7.3, Thm. 7.4(a)], which has the lower bound of Theorem 7.13 below and is first public in his
  dataset [johnson-sds]." (item 3)
- After Thm 7.10 (`thm:defectmult`): "The theorem was found independently and is contained in Johnson's Theorem 7.13
  below, first public in his dataset [johnson-sds]." (item 3)
- After Rem 7.12 (`rem:ramified`): "For a signed difference set the divisibility in Theorem 7.11 is the case
  v_q(v) = 1 of Johnson's divisibility lemma [johnson-p3, Lemma 7.2(L)]. The last statement of Theorem 7.11 and
  Remark 7.12 were found independently and are contained in Johnson's Theorem 7.13, first public in his dataset."
  The statement for any a with aa^(-1) = n + mu G stays as printed (item 3; "keep 'for any a' as ours").
- Thm 7.13 (`thm:johnsonA`): heading now "[Johnson [johnson-sds]; [johnson-p3, Thm. 7.4(a)]]". New paragraph after
  the one on containment: his theorem for any B dividing W, clauses (b) (k = v > 1, lcm(4,B) > beta) and (c) (the
  monomial condition on Y with YY^(-1) = (n/B)^2), Lemma 7.2(I), (M) (further divisors at primes dividing v, exact
  test for a cyclic Sylow subgroup) and Prop. 7.6 (symmetries of W/B). (item 5.2)
- Read in J-P3: Lemma 7.2, Lemma 7.3, Thm 7.4, Prop 7.6, Section 8.1 setting, Thm 8.2, Prop 8.6.

## 5, Section 8 (commit 992a52cf)

- After Lemma 8.1 (`thm:ils`), end of the paragraph on Q = Z_p^r: "For G = Z_p^r with p odd, Johnson [johnson-p3,
  Prop. 10.2] adds relations modulo p between the moments sum_i i^j y(i) of the images y on the quotients Z_p, and
  on Z_7^3 he glues these images by a computer search [johnson-p3, Comp. 10.3]." (item 5.7)

## 5, Section 10 and Appendix C (commits 83aeac98, 4fa0eae3)

- `sections/census.tex`, Section 10.2 (cases elsewhere): "... by sets of Johnson's dataset [johnson-sds], which we
  verify formally (for several of them his preprint [johnson-p2b] gives the construction; see Appendix C)". These
  certified sets include (343,58,9) in Z7^3, the five (432,360,36) rows and (312,112,12) in Z312. (items 10 to 12)
- `sections/census.tex`, Section 10.4 (cases not settled here), after the evidence classes: "Among the last are the
  cases with v = 135 and n = 36 in Z3^3 x Z5 and Z3 x Z9 x Z5 that are not settled here; Johnson's preprint
  [johnson-135, Thms. A--D] gives a written proof for them, not checked by a person, as the preprint states."
  Checked in data/cases.tsv: the 15 rows (N4089 ... N4242) all have claims `johnson:none:claim`, i.e. they sit in
  \openClaimClaim; no count changed. (item 14)
- `sections/tables.tex`, Appendix C.3 (other public sources): "Johnson describes the evidence and provenance of his
  dataset in [johnson-method]." (item 15) and "Johnson's preprint [johnson-p2b] gives constructions for several sets
  of his dataset: (125,32,7) in Z5^3 and (343,58,9) in Z7^3 [Thm. 5.5], (63,39,3) in Z3 x Z21 and the (432,360,36)
  sets [Thm. 6.1], and (208,108,8) in Z208 and (312,112,12) in Z312 [Cor. 6.8]." Parameters checked against the
  statements (Thm 5.5 at p = 5, 7; Thm 6.1 at d = 2, 3; Cor 6.8 per his Table on p. 7). (items 10 to 12)
- Not changed: N67 (27,14,5) in Z3^3 stays credited to Gordon's Paley sets with zero (Table tab:corrections), the
  published original; J-P2b Thm 5.5 at p = 3 also gives it.

## 4, Section 9 (commit 0a1626b4)

- After Thm 9.2 (`thm:transfer`), end of the credits paragraph: "See also Johnson [johnson-p2b, Thm. 2.5, Cor. 2.6],
  who found the criterion and the transfer of (c) independently." (item 4)
- After Thm 9.8 (`thm:doubling`), end of the credits paragraph: "See also Johnson [johnson-p2b, Thm. 6.6], who states
  (a) as an equivalence." (item 4)
- Ex 9.4 (`ex:twins`): its existing credit to Johnson's dataset kept (the compare file: keep).

## 6, credits.tsv (commits 92b626b0, 59fa5c09)

- `hcg-blocks` construction: "... whose case c = 3, q = 3^m is He, Chen and Ge's [hcg, Thm. 4.1] and whose case c = 3
  for odd prime powers q is Johnson's [johnson-p2b, Thm. 3.6]; ..."; new here: "the sets; the family for c != 3 (no
  source found, not stated as a theorem here)" (was "the family beyond He, Chen and Ge's case").
- `hcg-paley` construction: appended "; it is the case r = 11 of Johnson's [johnson-p2b, Thm. 3.6]". New here kept
  ("we have not tested whether it is the set of this construction").
- `gencyc` new here: "the sets (no source found); for (75,26,1) Johnson's [johnson-p2b, Thm. 3.6] at r = 5 gives a set
  that he reports as not equivalent to ours [johnson-p2b, Rem. 3.7]" (his report, not checked by us).
- Tooling note: a Python edit of this file first turned `\neq` into a newline (the command text loses one level of
  backslash escaping before Python sees it); repaired before the commit, and all other changes were scanned for
  control characters (none). The same mechanism likely caused the c1161bd4 corruption fixed in 6f885e76.

## 3 and 5, Appendix A (commit 5ca86285)

- After Thm A.8 (`thm:defect`): "For c < p^b see also Johnson's system of moment conditions [johnson-p3, Thm. 4.4]."
  (item 5.5)
- After Thm A.29 (`thm:z3z3`): "The theorem was found independently. A related bound from the same count,
  6|s| + k <= 3v + 4 lambda for the groups whose Sylow 3-subgroup is Z3 x Z_{3^e} with e >= 1, is Johnson's
  [johnson-p3, Thm. 5.1], first public in his dataset [johnson-sds, function nine_point_plane]." (item 3)
- After Thm A.32 (`thm:dichotomy`): "The theorem was found independently; it is the case of the quotient Z_p x Z_r in
  Johnson's [johnson-p3, Thm. 8.2(b), (c)], first public in his dataset [johnson-sds, function
  coprime_part_multipliers]." (items 3, 5.3)
- After Prop A.33 (`prop:ruleT`): "A different finite system on such quotients is Johnson's [johnson-p3, Cor. 8.7]."
  (item 5.3)

## Build and changed pages

- Built 2026-12-05 02:11 with latexmk after the other session's latexmk had ended (checked with tasklist). The
  Introduction writer was editing `sections/introduction.tex`, `abstract.tex` and `ai.tex` (uncommitted) and building
  in `build/` at the same time, so this build is isolated: `build/jc/jc-main.tex` is `main.tex` with those three files
  taken from HEAD (`build/jc/*.tex`), output in `build/jc/` (`build/main.pdf` untouched). Result `build/jc/jc-main.pdf`,
  120 pages (117 before), no errors. The only undefined reference is `fig:open` in the HEAD Introduction, undefined
  before as well (not in the 22:17 aux); no new undefined references or citations. bibtex: the old warning on
  panasenko-shalaginov only.
- Changed pages (found by the text of each change, `scratch/johnson-credits/changed_pages.py` and a snippet search):
  10-11 (Thm 3.4 credit, Prop 3.6), 15 (Thm 4.8), 17-20 (Prop 4.13 to Thm 4.19), 26 (Section 5.2 opening), 29
  (Thm 5.10), 34 (after Thm 6.7), 35 (after Cor 7.2, the restored \neq / \nmid), 36 (Cor 7.3), 38 (after Props 7.4,
  7.6), 41-43 (Lemma 7.9 to Thm 7.13), 46 (Lemma 8.1), 55 (Thm 9.2), 59 (Thm 9.8), 63 (Section 10.2), 65 (order 135),
  77 (Thm A.8), 87 (Thm A.29), 89 (Thm A.32, Prop A.33), 105-106 (Table tab:credits), 108 (Appendix C.3), 118
  (bibliography). In `build/P2-johnson-credits-changed-pages.pdf` (28 pages; pdfpages with pdflatex,
  `build/johnson-credits-changed.tex`). New statement numbers are unchanged from before (no statement added or
  removed).

## For the user

1. Census (not changed, needs you): the 15 open rows of order 135 with n = 36 (N4089 ... N4242) are still counted as
   "a verdict claimed without public evidence" (\openClaimClaim); Johnson's J-P1 now gives written proofs. The text says
   so in Section 10.4; moving them to another evidence class changes counts.
2. Table tab:credits, column "New here": for `hcg-blocks` (7 sets) and `hcg-paley` (N35993) it says "the sets", while
   `first_public.tsv` gives Johnson's dataset as their first public record. Left as is (outside item 6); you may want
   "the sets were public first in Johnson's dataset" there, as the `pds-koval` row already says.
3. Thm 5.10 is credited "found independently, the case t = 1 mod p of Johnson's Prop. 8.6" without "first public in
   his dataset", because 4ndrxxs (cited in the same paragraph) had a narrower form on 2026-11-28, a day before J-data
   v1.1.
4. The dataset credits name his checker functions in the citation (`\cite[function \texttt{square_pulse}]{johnson-sds}`
   and four others) so a reader can find the claim; drop them if you prefer the plain `\cite{johnson-sds}`.
5. Tooling: the command text of the shell tool loses one level of backslash escaping, so a Python string typed with
   two backslashes before "neq" reaches Python with one, and Python writes a newline plus "eq". That is what broke c1161bd4 (fixed in 6f885e76) and briefly credits.tsv here (fixed
   before its commit). Raw strings or the Edit tool avoid it.

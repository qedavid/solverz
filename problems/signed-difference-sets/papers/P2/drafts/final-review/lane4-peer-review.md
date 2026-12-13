# Lane 4: referee report on paper P2

Paper: "Signed difference sets in abelian groups: classical methods, new nonexistence criteria and constructions,
formally verified in Lean", PDF `P2-review.pdf`, 125 pages. Sources read where a finding needs a file and line
(`papers/P2/sections/*.tex`); data read: `papers/P2/data/cases.tsv`.

Order of work, as the lane asks: the whole report below was written from the PDF, the sources, the data and
third-party papers before any earlier review in the repository was opened. Afterwards I read `reviews/R158.md`
and marked each point new or known. The marks are in the table of the section "Comparison with R158" at the end.
Points that touch a decision in `papers/P2/drafts/review-decisions.md` (read after writing) carry a note at the
finding.

Scripts of this lane: `lane4-peer-review/cube_rule_paley.py`, `lane4-peer-review/lane4_rds.py`,
`lane4-peer-review/lane4_checks.py` (run from a copy in the scratchpad, as the repository path is too long for
Windows programs).

---

## 1. Summary for the editor

The paper studies signed difference sets (Gordon 2023): elements D of Z[G], G abelian, with coefficients in
{0, +1, -1} and D D^(-1) = n + lambda G. It has three parts.

1. A systematic transfer of the classical nonexistence theory of abelian difference sets and group invariant
   weighing matrices (Turyn's self-conjugacy, Ma's lemma, Schmidt's field descent, McFarland's multiplier theorem,
   Iiams-Liebler-Smith, Tan) to signed difference sets, with a careful account of what fails (the First and Second
   Multiplier Theorems, two of Johnsen's conditions; explicit counterexamples), plus a number of new criteria and
   constructions. The Introduction singles out five new results: no CW(195,100); a "Sylow divisibility" theorem;
   a "cube rule" for elementary abelian 3-quotients; a field descent bound from multipliers; and the construction
   R - N from an affine relative difference set.
2. An application to Gordon's table: of the 22,325 cases open in version 2.0, 19,012 are settled (457 sets, 18,555
   nonexistence proofs), each by a Lean 4 theorem; 252 more are verified; 3,061 remain.
3. A description of the Lean library (about 925,000 lines, 52,000 theorems) and of the trust base.

My assessment in one paragraph. I found no mathematical error in the five highlighted results or in the other proofs
I checked line by line. The formal side is described honestly and precisely. The new mathematics is correct but
modest in depth, and it contributes little to the census: by the paper's own Table 13, the five highlighted results
exclude on their own 66 + 123 + 0 cases of the table (Sylow divisibility, cube rule, F-bound from multipliers), plus
one weighing matrix outside the table and a handful of sets. The census is driven by classical criteria and by
searches. The value of the paper is the systematic theory in one place, the formal certificates, and the census as
a reference. The overlap with Johnson's dataset is large (it decides 18,997 of the 19,012 settled cases, with Lean
proofs for 16,519 of them, published 18 days after the paper's own records); this is stated in Appendix C but should
be stated in the Introduction. Credit to Gokanakonda and to He and Wu at the statements is thinner than the paper's
own rule asks. At 125 pages the paper is too long for a journal in its present form.

**Recommendation for a journal: major revision** (shorten and split; reframe what is new; fix the credits listed
below). **Fit to send to Gordon as a preprint on Monday: yes, after the text changes listed in Section 6**; none of
them needs a new computation or a new Lean proof.

---

## 2. Assessment

### 2.1 Significance

- **The census.** Settling 85.2% of the open cases of a table maintained by a leading researcher in the field, each
  case by a kernel-checked theorem, is a useful contribution to the field's reference data. The reader can trust a
  settled case more than a case decided by an unchecked program. This is the strongest part of the paper.
- **The theory chapter (Sections 2 to 9).** It is a competent and careful survey of what carries over to signed
  difference sets, with proofs. A specialist will find it useful as a reference, in the way Tan's paper on group
  invariant weighing matrices is. Most results are routine transfers; the paper says so (Table 1, Section 1.2).
- **The five highlighted results.** All are correct (Section 3 below). In depth they are modest:
  - Theorem 4.12 (no CW(195,100)) is a two-line consequence of Turyn's argument; the paper itself notes that it also
    follows from the nonexistence of a CW(65,25) by Arasu's reduction theorem. It closes a case that Arasu, Gordon and
    Zhang list as open (I confirmed: arXiv:1908.08447v3, Table 10 lists (195,100); Table 9 has the contraction to
    m = 39 with t = 5). Small but real, and of direct interest to Gordon.
  - Theorem 4.22 (Sylow divisibility): for even e it is Turyn's Lemma 3 plus Fourier inversion (see Major issue 2);
    new are the half step for odd e and the exact power of 2 in part (b). Table 13: 222 cases settled by proof, 66
    excluded by no other criterion.
  - Theorem 4.24 (cube rule): the most interesting of the five. The proof is a neat combination of the Frobenius map
    on Z_3[H], inversion and Parseval. The bound is attained by the Paley sets in GF(27) and GF(243), as the paper
    says, and (my computation) also by the Paley sets in GF(3^7), GF(3^13) and GF(3^23), the other odd r <= 25
    for which (3^r + 1)/4 is a prime; so the bound appears sharp along the Paley family. Table 13: 26 by proof, 123
    excluded by no other.
  - Theorem 6.4 (F-bound from multipliers): an elementary averaging argument once McFarland's theorem gives one
    translate fixed by all multipliers. Example 6.5 shows it can beat Schmidt's F(u, n). But Table 13 gives 0 cases
    that no other criterion excludes.
  - Theorem 9.6 (R - N): a two-line computation, but a nice observation: it explains three sporadic sets of Gordon's
    Table 1, (20,11,2), (51,19,3), (104,29,4), as one family, and gives (300,55,6) and (455,71,7) in the table range.
    I checked the family by machine for n = 2, 3, 4, 6 with Bose's relative difference sets (Section 3.5).

  So the significance lies in the census and the survey, not in the five results. The Introduction should say so in
  one sentence (Major issue 1).

### 2.2 Correctness

I checked line by line the five highlighted results, Lemma 6.2, Theorem 6.7, Corollary 5.7, Theorem 5.10, Theorem 8.2,
Theorem 9.7, Proposition 3.6, Theorems 3.1 and 3.4, Lemma 4.3, and the numerical examples listed in "Checked and found
correct". I found no false statement and no proof gap. Two proof steps are written loosely (minor issues m2, m3). The
non-formalized parts (daggers, "(not formalized)", computed claims) are marked as such throughout, with the
exceptions listed in Major issue 5.

### 2.3 Novelty and credit

- Johnson (dataset, four preprints): credited carefully and often, statement by statement ("first public in his
  dataset"). Theorem 7.11 is formalized and attributed to him in the heading. Fair.
- 4ndrxxs: credited at Section 5.2 ("also in [1]", "contains Corollary 5.7"). Fair.
- ProofXiv notes: credited at Theorem 3.1, Corollary 3.2, Theorem A.1, Section 9.2. Fair.
- Masselot: credited in Section 1.4, Example 10.1 and Table 16. Fair.
- Gordon: Definition, Lemma 1.1, Theorem 5.1, sporadic sets, search method; fair.
- Classical literature (Turyn, Ma, Schmidt, Leung-Ma-Schmidt, Arasu, Arasu-Ma, Tan, Iiams-Liebler-Smith, Davis-
  Jedwab, McFarland, Johnsen, Miller): cited at each statement, with theorem numbers. Fair and thorough.
- **He and Wu**: credited for the contraction lemma, Result 2.3, Result 2.7, Theorem 4.21(a) with r = 1, part of
  d = 1, and their total count (45,364). But their Theorem 3.2, the self-conjugate prime obstruction for signed
  difference sets (v_p(n) even), which alone excluded 44,872 cases of version 1.2, is cited only once, in
  Section 10.5. Where the paper uses exactly this fact (p. 15 and p. 37) it cites Turyn and Gordon-Schmidt only.
  See Major issue 4.
- **Gokanakonda**: Table 16 counts him as the first public record of 2,966 of the cases settled here (2,964 without
  a set), the second largest share after the paper itself. In the main text he appears only in a parenthesis about
  an elementary proof (p. 15) and for two sets (p. 59, 60). See Major issue 3.

### 2.4 The line between "a Lean theorem", "computed" and "claimed by others"

This line is kept well, better than in most computational papers: the dagger convention, "(not formalized)" in the
running text, the labels E and N, Table 5's split of the cases not settled here by kind of evidence ("a formal proof in
another source, compiled here", "a script that recomputes the case, not run here", "a written proof, not checked here",
"claimed without public evidence"), and Section 11.5. The exceptions are in Major issue 5.

### 2.5 Presentation

The writing is precise, consistent in its terms and short in its sentences. Statements carry their hypotheses. The
labels Result, Theorem, dagger are explained on p. 6 and used consistently. Weak points for a specialist reader:

- The paper has no reader's guide to what is new: Table 1 helps, but the reader cannot see from the Introduction how
  much of the census each new result carries. A column "cases excluded by no other criterion" in Table 1, taken from
  Table 13, would fix this.
- Appendix A (21 pages) mixes general criteria with results for single parameter sets (Theorem A.5 for
  (256,246,182), Proposition A.4, Proposition A.13 for Z_3^3). A specialist will use only a few of them.
- The notation e is overloaded (exponent of G, p^e | n, the prime e of Theorem 6.7, the group E). Minor.

### 2.6 Length

125 pages: 75 of main text, 21 of Appendix A, 4 of Appendix B, 11 of tables, 7 of Lean index, 7 of references. For a
journal this is not justified. The mathematics of Sections 2 to 9 with the five results, the counterexamples to the
multiplier theorems and the constructions would make a 35 to 45 page paper. Section 10 and 11 with Appendices A to D
are a data and formalization report and belong in supplementary material or a second paper (a data paper, or a
formalization venue such as ITP or CPP for Section 11). As a preprint for Gordon the length is acceptable, since he will
use the tables.

---

## 3. Line-by-line check of the five highlighted results

### 3.1 Theorem 4.12, no CW(195,100) (PDF p. 19, `sections/characters.tex:257`)

Setting (M) with p = 5, b = 1 (25 | 100), H = Z_5 x Z_13 a quotient of Z_195 with c = 3, K = Z_13, 5 self-conjugate
modulo 13 (5^2 = -1 mod 13). Proposition 4.11 with q_1 = 2, j_1 = 1: 4 | 100, 2 does not divide 65, 2 self-conjugate
modulo 65 (2^6 = 64 = -1 mod 65). Bound 5 * 2 = 10 <= 2c = 6 fails. Correct. The claim that 2 and 5 are not
self-conjugate modulo 195 is right (script: both fail). The proof of Proposition 4.11 is right: both congruences hold
for a(h + u) - a(h), whose absolute value is at most 2c. The credit "[9, Table 10] list this case as open" is right
(arXiv:1908.08447v3, read). Correct.

### 3.2 Theorem 4.22, Sylow divisibility (PDF p. 25, `sections/characters.tex:543-590`)

(a) v_pi(n) >= e*phi, 2 v_pi(chi(a)) = v_pi(n), and e*phi/2 >= l*phi + 1 with l = ceil(e/2) - 1 holds for even and odd
e because phi >= 2 for odd p. The integer p^t a(0) - s lies in pi^(l*phi+1) O, so its p-adic valuation is at least
l + 1. Correct.
(b) For 2^w || m, v_pi(chi(a)) = w*phi exactly, so chi(a) = pi^(w*phi) beta; then chi(a) + sigma(chi(a)) =
pi^(w*phi) (beta + u sigma(beta)) with u = (-zeta^(-1))^(w*phi) = 1 mod pi and sigma(beta) = beta mod pi, so the sum is
in pi^(w*phi+1) O. The characters with values +-1 are 2^(t') - 1 in number, odd, so mT = 2^w mod 2^(w+1), and t >= w+1
gives s = 2^w mod 2^(w+1). Correct. Example 4.23 recomputed: s^2 = 2304 = 48^2, 16 | 48. Correct.
Comment: see Major issue 2 on "No self-conjugacy is assumed".

### 3.3 Theorem 4.24, cube rule (PDF p. 26, `sections/characters.tex`, around line 600-650)

Checked every step: the inert primes of m divide chi(a); pi^3 = (x^3 + y^3 - 3xy^2) + 3xy(x - y) omega; gamma_0 =
m^3 (x + y) mod 3 and p = (x + y)^2 mod 3; the sign epsilon is common to all chi because (A + B omega)^3 = A + B = s
mod 3; the Frobenius step gives kappa_g = 0 mod 3 for g != 0; each conjugate pair with chi(g) != 1 contributes
(omega - omega-bar)(chi-bar(g) - chi(g)) = +-3, so beta_g is a sum of 3^(r-1) signs, odd; Parseval gives
3 sum beta_g^2 = 3^r (3^r - 1); the bound follows. Correct. The claim that w depends on p alone is right (xy(x - y)
changes at most its sign under the 12 representations of p by the form x^2 - xy + y^2), but the paper gives no reason
(minor m1). Examples 4.25 recomputed. Script `cube_rule_paley.py`: the Paley sets in GF(3^r) with prime
(3^r + 1)/4 satisfy the bound with equality for r = 3, 5, 7, 13, 23.

### 3.4 Theorem 6.4, F-bound from multipliers (PDF p. 34, `sections/fielddescent.tex`)

Lemma 6.2: chi(Fh) is a d-th root of unity, equal to 1 exactly when Fh = 0 (chi faithful); averaging over j gives
chi(Y) = chi(Y_S); summing |psi(Y_S)|^2 over all psi gives phi(u) n <= u F c^2. Correct. Theorem 6.4: Corollary 2.12 gives
one translate fixed by all t = 1 + Fj in M(n, u) prime to u. Correct. Example 6.5 recomputed: 11^j = 1 + 10j mod 100,
all prime to 100; 40 * 121 = 4840 > 4000; F(100,121) = 20 from Tan's definition (m_11 = 20, ord = 2, b(2) = 3,
b(5) = 1), bound n <= 200. Correct.

### 3.5 Theorem 9.6, R - N (PDF p. 59, `sections/constructions.tex`)

(R - N)(R - N)^(-1) = q + (lambda - 2)(G - N) + nN by (9.2); the N-coefficient vanishes exactly when lambda = n + 2,
that is q = (n + 1)^2. Correct. The existence claim (Bose, not formalized) checked by machine: for n = 2, 3, 4, 6 the
trace-1 elements of GF(Q^2), Q = (n + 1)^2, projected to Z_(n(Q+1)) and translated so that the missed coset is N, give
R - N with parameters (20,11,2), (51,19,3), (104,29,4), (300,55,6), all autocorrelations off 0 equal to n (script
`lane4_rds.py`). The case n = 7, (455,71,7), is a case of the table settled here with a set (cases.tsv row N58470).

---

## 4. Major issues

Rank in brackets, as in ADRIAN.md.

### M1. What is new, and what it contributes, is not stated where a reader looks for it [unclear]

PDF p. 1 (abstract), p. 5 to 6 (Section 1.3), p. 6 (Section 1.4); `sections/introduction.tex:115-160`.

Problem. A reader of the abstract and Introduction will assume that the new criteria drive the census. Table 13
(p. 103) shows otherwise: excluded by no other criterion, Sylow divisibility 66, cube rule 123, F-bound from
multipliers 0; Theorem 4.12 is not a case of the table. The bulk comes from Turyn's congruence (6,067 cases settled by
proof), McFarland's multipliers (4,213) and searches. Second, Section 1.4 says Lean proofs were given before in
Johnson's dataset, but not how many: by `cases.tsv`, Johnson's dataset decides 18,997 of the 19,012 settled cases, with
Lean proofs for 16,519 of them (column `claims`, `johnson:none:lean`), published on 25 November 2026, while 13,138 of
the paper's own first records date from 7 November 2026. Both facts are in Appendix C; neither is in the Introduction.

Why it matters. An editor and Gordon will judge significance from the first six pages. A specialist who later finds
Table 13 and Table 16 will feel the Introduction oversold the new criteria and undersold the overlap.

Fix. Add at the end of Section 1.3: "Most cases are settled by the classical criteria of Table 1 and by searches; the
five results above exclude 189 cases of the table that no other criterion excludes (Table 13)." Add to Section 1.4,
after the sentence on earlier formal certificates: "Johnson's dataset [56], public from 25 November 2026, decides
18,997 of the 19,012 cases settled here, with Lean proofs for 16,519 of them; our public records of 13,834 of these
cases are earlier (Table 16)." (Recompute the numbers with the paper's generators; mine come from `cases.tsv`.)

### M2. "No self-conjugacy is assumed" in Theorem 4.22 says more than the theorem does [overclaimed]

PDF p. 5 (Section 1.3, second bullet), p. 4 (Table 1, "without self-conjugacy"), p. 23 (Section 4.3, first
paragraph), p. 25; `sections/introduction.tex:73`, `:125`; `sections/characters.tex:9`, `:501`.

Problem. By the paper's own definition (Section 2.1, p. 7: e' is the largest divisor of e prime to q), a prime p is
self-conjugate modulo p^J, since e' = 1. Result 4.1 (Turyn's Lemma 3) therefore applies on every p-group quotient. For
even e it gives chi(a) = 0 mod p^(e/2), and (4.1) gives p^min(t, e/2) | s at once. What Theorem 4.22 adds is the half
step for odd e (ceil(e/2) in place of floor(e/2)) and, in (b), the exact power 2^w of s when w < t. Those additions are
correct and worth stating; the phrase "No self-conjugacy is assumed" suggests a release of a hypothesis that is in fact
automatic.

Why it matters. A specialist (Turyn's definition, Pott Def. 1.2.13, Schmidt) knows that p is self-conjugate modulo a
power of itself. The sentence reads as a misunderstanding and can cost the paper credibility.

Fix. Introduction bullet: replace "No self-conjugacy is assumed; the proof extends Turyn's argument [88, Lemma 3] to
the ramified prime p." by "Here p divides the order of the quotient, where Corollary 4.2 does not apply. For even e the
divisibility follows from Turyn's lemma, since p is self-conjugate modulo a power of itself; new are the bound
ceil(e/2) for odd e and, for p = 2, the exact power of 2 in s." Table 1 row: "Character values on quotients of
prime-power order: the half step at the ramified prime, the exact power of 2". Section 4.3, p. 23: replace "No
self-conjugacy is assumed." by "There p is self-conjugate modulo p^J, but it divides the order of the quotient, so
Corollary 4.2 does not apply; the factorization of p in Z[zeta_(p^J)] is used directly." Same change in
`characters.tex:9` ("without self-conjugacy" becomes "at the prime that divides the order").

### M3. Credit to Gokanakonda at the statement, and the meaning of "decides" in Table 16 [unclear; credit]

PDF p. 15 (after Corollary 4.2), p. 4 (Table 1), p. 111 to 112 (Section C.4, Table 16);
`sections/characters.tex:43`, `sections/introduction.tex:50`, `sections/tables.tex:77-103`.

Problem. Table 16 makes Gokanakonda [33] the first public record of 2,966 cases settled here (2,964 without a set).
By `cases.tsv` these are settled mainly by Turyn's congruence (2,703, sieve criterion `turyn`) and the interval bound
(134, `box`). The paper's rule (p. 3) is "Where a statement of this paper is also in one of them, or is contained in a
result there, we say so at the statement." At Corollary 4.2 the only mention is "For H = G see [33, Thm. 3.1]", attached
to the remark on an elementary proof for j = 1. Table 1, which marks "(in part in [56])" and "(in part in [1])" on other
rows, has no such mark on the Turyn row. A reader of the main text cannot learn that a 2026 preprint first decided
about 3,000 of these cases.
Second, the Zenodo record of [33] (version 1.0.0, 13 September 2026, read on zenodo.org) describes "exact modular
certificates excluding 38 listed group-specific cases". So the count 2,968 in Table 16 must count the cases to which a
theorem of [33] applies, not the cases whose answer [33] states. That differs from the definition on p. 111 ("the
earliest public statement of the answer"), and it is not how the table treats the classical literature (Turyn's lemma
applies to any element of Z[G], yet "literature" is the first record of only 21 cases).

Why it matters. Credit to a living independent author is the point Gordon is most likely to check, and an unexplained
2,968 next to a deposit that lists 38 cases invites the question whether the paper inflates or deflates his share.

Fix. (a) After Corollary 4.2, replace "For H = G see [33, Thm. 3.1]." by a neutral clause that says what [33] has:
"For H = G and j = 1 the congruence is Gokanakonda's [33, Thm. 3.1]." (Adjust to what [33, Thm. 3.1] states; I could
not open the PDF of [33].) Note: review-decisions.md l.39 decided that credit lines at statements carry no "first";
the proposed clause respects that. The present "see" reads as a pointer to an alternative proof, not as a credit. (b) In Table 1, Turyn row:
add "(for H = G, j = 1, in [33])". (c) In Section C.4, after the definition of first public record: "A source decides a
case if it states the answer or proves a theorem about signed difference sets whose hypotheses the case satisfies; for
Gokanakonda [33] the second applies to all but 38 of the cases counted." (State the convention that the generator
actually uses.)

### M4. He and Wu's self-conjugate prime obstruction is used without their name [unclear; credit]

PDF p. 15 (after Corollary 4.2: "since p divides n to an even power by the first half of Turyn's [88, Lemma 3] (not
formalized)"), p. 37 (after Corollary 7.2: "Such a prime divides n to an even power ... see [42, Results 2.2, 2.3]"),
p. 64 (Section 10.1); `sections/characters.tex:44`, `sections/multipliers.tex:64-66`, `sections/census.tex:17`.

Problem. He and Wu, arXiv:2608.22936v2 (20 September 2026, read), Theorem 3.2: if m | exp G and p^j = -1 (mod m), then
v_p(n) is even for every signed difference set in G; their Example 3.4 says it excluded 44,872 of the 67,823 open cases.
This is exactly the fact used on p. 15 and p. 37 for signed difference sets. The paper cites it only in Section 10.5.
Section 10.1 says that He and Wu decided 45,364 cases "by four nonexistence criteria" without naming them (Theorem 3.2,
Theorem 4.2 = Theorem 4.21(a) here, Theorem 4.4 with Corollary 4.5, Theorem 4.7).

Why it matters. He and Wu are the authors whose work reduced the table to the starting point of this paper. A reader
should see at the statement which of their results is used.

Fix. p. 15: replace "by the first half of Turyn's [88, Lemma 3] (not formalized)" by "by the first half of Turyn's
[88, Lemma 3], which He and Wu state for signed difference sets [47, Thm. 3.2] (not formalized here)". p. 37: add
"for signed difference sets this is [47, Thm. 3.2]". p. 64, Section 10.1: "He and Wu [47] decided 45,364 of the open
cases: 45,361 by four nonexistence criteria, above all their self-conjugate prime obstruction [47, Thm. 3.2], and 3 by
constructions."

### M5. A few places blur "Lean theorem", "computed" and "reviewed" [overclaimed]

(a) PDF p. 6, Section 1.4, `sections/introduction.tex:147`: "Each criterion that settles a case is proved once in Lean,
in general form." Section 2 (p. 7) and Appendix D say that criteria with a finite hypothesis (Appendix A, Theorem 4.21,
the rows "as a test") are formalized only as the soundness of their check, and that the check computes the printed
condition "by construction, not a theorem". Fix: "Each criterion that settles a case is proved once in Lean, in general
form or, for a criterion with a finite hypothesis, as the soundness of its check (Section 2)." Note: review-decisions.md
(the user's read of 2026-12-13, point R2) decided that Section 1.4 keeps "each criterion proved once in Lean" with a
pointer to Sections 2 and 11, and the pointer is there. So (a) is a decided point; I list it only because the six
extra words would remove the overstatement without moving the conventions out of Section 2.

(b) PDF p. 100, Appendix B.3, `sections/searches.tex:124`: a search counts as exhaustive (label E) if every reduction it
uses "is a formalized theorem, a published result or was examined in a review by an AI agent", and 114 of the 532 cases
labelled E rest on such a review only. An AI review is not evidence of the same kind as a proof. Since E settles nothing,
this is not an error, but Table 8 and Section 10.4 print "E" next to cases that Gordon may read as decided by an
exhaustive search. Fix: give these 114 cases their own label, for example "E*: exhaustive, one reduction checked only by
an AI review", or count them under N.

(c) PDF p. 6, Section 1.3, last bullet, `sections/introduction.tex:137`: "Such R exist in cyclic groups whenever m + 1
is a prime power (Bose; Section 9.2)." The text of Section 9.2 marks this "(not formalized; the set for n = 6 is checked
formally)", the Introduction does not. Fix: add "(classical, not formalized)".

(d) PDF p. 70, Section 10.6, `sections/census.tex:222`: "They do not exist, in any group ... The library has the cyclic
case". The non-cyclic case is a printed proof only. Fix: "(formalized for the cyclic group only)".

### M6. Length and organization for a journal [unclear]

See Section 2.6. Fix for the journal version: split into (i) a mathematical paper, Sections 2 to 9 with the criteria of
Appendix A that are general (A.2, A.15, A.18, A.21, A.23, A.28), about 40 pages; (ii) a data and formalization report,
Sections 10 and 11 with Appendices B to D, as supplementary material or a separate paper. Single-case results
(Theorem A.5, Proposition A.4, Proposition A.13, Proposition 8.5) go to the supplement. Not needed for Monday.

### M7. The provenance of the paper is stated at p. 118 only, and less plainly than for the sources it cites [unclear]

PDF p. 118 ("Use of AI"), p. 119 to 124 (references [54] to [58], [79], [80]); `sections/ai.tex:1-9`.

Problem. The reference list describes Johnson's preprints as "produced by AI systems, not checked by a person, as the
preprint states", and the ProofXiv notes as "generated with AI tools". The paper's own statement, after the appendices,
says that AI tools "found and proved the new nonexistence criteria and constructions ... and wrote ... this text" and
"I am responsible for the content", but not whether a person has checked the human-readable proofs of the
non-formalized statements. The same standard should apply to the paper as to its sources.

Why it matters. Gordon and an editor will compare the two descriptions. A plain statement protects the paper: the
settled cases do not depend on it, only the daggered and computed claims do.

Fix. In `sections/ai.tex`, after "I am responsible for the content of this paper.", add: "The printed proofs have not
been checked line by line by a professional mathematician; the settled and verified cases do not depend on them, since
each is a Lean theorem." And in Section 1.4, last sentence: "The paper was produced with AI tools under the author's
direction (see Use of AI, p. 118)." Note: the wording and the place of "Use of AI" are decided (review-decisions.md,
decision 2c and the entries of 2026-12-05 and 2026-12-06: the user's own wording, end matter in the first person). The
point here is new only in its angle, the asymmetry with how the paper describes its AI-generated sources; whether to add
the sentence is the author's call.

---

## 5. Minor issues

**m1** [unclear]. PDF p. 5 and p. 26, `sections/introduction.tex:129`: "The bound depends on p alone." True but not
shown. Add after the proof: "The value w does not depend on the choice of x and y: the twelve representations of p by
x^2 - xy + y^2 come from pi by units and conjugation, which change xy(x - y) at most in sign." Optional: "The bound is
attained by the Paley sets in GF(3^r) whenever (3^r + 1)/4 is prime, for r = 3, 5, 7, 13, 23 (computed)."

**m2** [minor]. PDF p. 25, `sections/characters.tex:578`: "chi(a) + sigma(chi(a)) = 2 pi^(w phi) beta = 0 (mod
pi^(w phi+1))": the first congruence holds modulo pi^(w phi+1) only. Write: "chi(a) + sigma(chi(a)) = pi^(w phi)(beta +
u sigma(beta)) with u = (-zeta^(-1))^(w phi), and beta + u sigma(beta) = 2 beta = 0 (mod pi), so chi(a) + sigma(chi(a))
lies in pi^(w phi+1) O."

**m3** [minor]. PDF p. 49, `sections/lines.tex:75`: "we may take delta = +-1" is degenerate for p = 2, where 1 = -1
modulo 2 and both representations describe the same Y. The conclusion holds (for p = 2 the hypothesis gives q + 1 > 2c,
and the coefficient q + 1 occurs in either form). Add: "(for p = 2 both choices give a coefficient q + 1 > cp, so the
case is excluded at once)".

**m4** [minor]. PDF p. 35, Theorem 6.7: the letter e denotes a prime here, and elsewhere the exponent of G (Section 10.5),
the exponent of p in n (Theorem 4.22), the order of E (Section 3.2). Rename the prime to r.

**m5** [unclear]. PDF p. 5, first bullet: say in the Introduction what p. 19 says, that the theorem "also follows from
the nonexistence of a CW(65,25) by Arasu's reduction theorem [5]". Proposed: "The proof is Turyn's argument with the two
primes 2 and 5, which are self-conjugate modulo 65 but not modulo 195; equivalently, half of the contraction to Z_65
would be a CW(65,25), which Ma's lemma excludes."

**m6** [minor]. PDF p. 65, Example 10.1: (25,12,1) in Z_5 x Z_5 is not one of the 457 sets of the paper (version 2.0
decides the case), yet it opens Section 10.3 "The signed difference sets of this paper". Add: "it is not among the 457
cases, as version 2.0 decides it".

**m7** [unclear]. PDF p. 5, Theorem 6.4 bullet: as it excludes no case that no other criterion excludes (Table 13), say
so, or name instead a result with an exclusive contribution. Proposed addition: "In the table it duplicates other
criteria; Example 6.5 shows a case where it is stronger than Result 6.1."

**m8** [minor]. PDF p. 73, Section 11.6: the command "lake build --wfail SignedDifferenceSets" is given without the
cost. Add: "(about 110 hours of single-process time and up to 12.3 GB of memory for one module, Section 11.3)".

**m9** [minor]. PDF p. 3, Section 1.1: "two ProofXiv notes [79, 80] and the repository of 4ndrxxs [1]": add the
provenance in the same sentence as for the others, or nowhere; at present the AI provenance of the sources is given in
Section C.4 and the references, not where they are introduced. Proposed: "... all of them recent and, except
Gokanakonda's, generated with AI tools, as their deposits state."

**m10** [minor]. PDF p. 103, Table 13: the example for Theorem 6.4 is (63,45,2) in Z_63, while Example 6.5 in the text is
(200,139,18) in Z_2 x Z_100. Not wrong, but a reader looks for the same example; cite Example 6.5 in the table if it is
settled by that criterion.

---

## 6. Monday: fit to send to Gordon as a preprint?

Yes. The mathematics I checked is correct, the formal claims are precise, and the tables will be useful to him. Before
sending, these text changes are needed (each a sentence or two; no new computation, no Lean change):

1. M2: remove "No self-conjugacy is assumed" (Introduction bullet, Table 1, Section 4.3) and say what is new in
   Theorem 4.22. Gordon will notice this one.
2. M3 (a) and (b): Gokanakonda credit at Corollary 4.2 and in Table 1; M3 (c): one sentence in Section C.4 on what
   "decides" means for a source, so that 2,968 against "38 listed cases" is explained.
3. M4: He and Wu's Theorem 3.2 named at p. 15, p. 37 and in Section 10.1.
4. M1: two sentences in Sections 1.3 and 1.4 on the exclusive contribution of the five results and the overlap with
   Johnson's dataset.
5. M5 (c), (d): two wording fixes; M5 (b): relabel or flag the 114 E cases that rest on an AI review.

Author's call (touches decided text): M5 (a) and M7. Desirable but not needed for Monday: M6 (split), m1 to m10.

The four items that R158 required before sending (DOI placeholder, axiom scan at baseline 8, the "obtained
independently" sentence, citation of Gordon's 2026 paper) are all fixed in this PDF: the DOI is printed (p. 73, 119),
the scan is reported at `p2-baseline-8` (p. 72), the sentence is gone, and Gordon's paper is [41] (p. 9).

---

## 7. Checked and found correct

- Theorem 4.12 with Proposition 4.11; self-conjugacy of 2 mod 65 and 5 mod 13, non-self-conjugacy of 2 and 5 mod 195
  (script); AGZ Table 10 and Table 9 entries (arXiv:1908.08447v3).
- Theorem 4.22 (a) and (b), Example 4.23 (s = 48).
- Theorem 4.24 and its proof step by step; Example 4.25; the attainment claims for GF(27), GF(243); extra attainment for
  r = 7, 13, 23 (script).
- Lemma 6.2, Theorem 6.4, Example 6.5 (numbers and F(100,121) = 20).
- Theorem 9.6; Bose family for n = 2, 3, 4, 6 by machine; Theorem 9.7 (a), (b) algebra.
- Theorem 6.7, both cases, including the choice p | y, the orbit argument and the analysis of R.
- Corollary 5.7, Example 5.8, Example 5.11 (t = 4, 13^5 = 4 mod 69, 3^3 = 4 mod 23, s = 42, weights {0, 11, 12, 23}).
- Theorem 5.10 (a) and (b).
- Theorem 3.1, Corollary 3.2, Example 3.3; Theorem 3.4, Example 3.5 (110 <= 106 fails).
- Proposition 3.6 (a), (b).
- Lemma 4.3 and the worked case of Section 11.2, (45,37,21) in Z_3 x Z_15: six residues fail divisibility, (31, t0 = 3)
  gives S1 = S2 = 1 against bound -2, (-31, t0 = 1) gives S2 = 12 against bound 9.
- Corollary 4.7, Theorem 4.8, Corollary 4.10 and its attained case G - 2[0], Proposition 4.14, Corollary 4.15,
  Theorem 4.16 (a), (b); Example 4.17.
- Theorem 8.2 and Example 8.3 (q = 16, 21 < 22, 7 does not divide 17).
- Proposition 7.15, Proposition 7.16, Example 7.17 (T has 15 elements, the 95 multiples of 5 are the free elements,
  s = 236; script).
- Example 10.1: the set is a (25,12,1) signed difference set with s = 6 (script).
- Abstract and Figure 4 arithmetic: 457 + 18,555 = 19,012; 19,012 / 22,325 = 85.2%; the chain 22,325 to 3,061 adds up;
  Table 16 first records 13,834 + 2,966 + 2,156 + 10 + 5 + 36 + 5 = 19,012 and sets 51 + 2 + 394 + 10 = 457.
- First-record dates in `cases.tsv`: ours 7, 19 and 30 November 2026; Johnson 25 and 29 November, 4 December;
  Gokanakonda 13 September 2026.
- He and Wu arXiv:2608.22936v2: Lemma 4.1 (contraction), Theorem 4.2 (even order gives n square), Corollary 4.5,
  Theorem 3.2 as quoted above. Gordon arXiv:2212.10630v1: Lemma 1.1, Theorem 5.1, Lemma 5.2, no relative difference set
  construction. Tan arXiv:2608.18468 abstract: CW(195,100) is not among its eight cases.

## 8. Not covered

- Appendix A beyond Theorems A.1, A.2, Corollary A.3, Proposition A.4, Theorem A.5 (read) and the statements of A.6 to
  A.29 (read, proofs skimmed); Section 8.2 proofs (Corollary 8.8, Theorem 8.9) skimmed only; Proposition 8.5 (daggered)
  skimmed.
- The explicit sets of Tables 2 and 14 and Propositions 7.4 to 7.7 (lane 1 recomputes them).
- Lean statements against printed statements (lanes 1 and 5).
- Counts beyond those listed (lane 5).
- Not checked (could not open): Gokanakonda [33] PDF (Zenodo file returned 404; only the record page was read);
  Arasu [5]; Johnson [54] to [58]; the ProofXiv notes; Masselot [71]; 4ndrxxs [1].

---

## Comparison with R158

Read after this report was written. R158 (2026-12-07) reviewed an earlier build of the same 125-page paper. I also
read, after writing, the entries of `papers/P2/drafts/review-decisions.md` that bear on my points (credits at
statements, Section 1.4, Use of AI) and marked decided points in the findings above.

| This report | Mark | Note |
|---|---|---|
| Summary, assessment, recommendation (major revision; send after small changes) | known: R158 Summary, Recommendation | Same verdicts reached independently. |
| M1 exclusive contribution of the five results | known: R158 M2 (ii) | R158 asked for the table; I give the numbers from Table 13 (66, 123, 0). |
| M1 Johnson overlap in Section 1.4 (18,997 cases, 16,519 with Lean) | new | R158 M3 treats priority dates, not the overlap of formal proofs. |
| M2 "No self-conjugacy is assumed" | new | R158 M2 notes that 4.22 follows Turyn's Lemma 3, but not that p is self-conjugate modulo p^J by the paper's own definition. |
| M3 (a), (b) Gokanakonda at Corollary 4.2 and in Table 1 | new; (a) partly decided | review-decisions l.39 asks for the credit clause at Turyn's congruence; it is there, but as "see". |
| M3 (c) meaning of "decides" (2,968 against "38 listed cases") | new | Contradicts R158 M3 (ii), which says the data apply one rule (an answer stated in public) to every source. |
| M4 He and Wu's Theorem 3.2 | new | |
| M5 (a) "proved once in Lean" | new; decided | review-decisions, user's read 2026-12-13, R2. R158 m11 asked for the sentence now on p. 7. |
| M5 (b) label E resting on AI review | new | |
| M5 (c) Bose existence in the Introduction | new | |
| M5 (d) RDS (469, ...) non-cyclic not formalized | new | Related to R158 m14 (Section 10.6 computed claims). |
| M6 length, split | known: R158 M1 | |
| M7 AI provenance stated as for the sources | new angle on a decided text | Related to R158 m15 (mark unrefereed sources). |
| m1 "depends on p alone" without reason | new | R158 calls the cube rule's dependence on p alone a point of interest, without asking for the reason. |
| m2 congruence in the proof of 4.22(b) | new | |
| m3 delta = +-1 for p = 2 in Theorem 8.2 | new | |
| m4 letter e overloaded | new | |
| m5 Theorem 4.12 framing in the Introduction | known: R158 M2 (i) | |
| m6 Example 10.1 is not one of the 457 | new | |
| m7 Theorem 6.4 contributes 0 exclusive cases | known in part: R158 M2 (ii) | |
| m8 build time at Section 11.6 | known in part: R158 M4 (c) | Section 11.3 now gives the time; 11.6 does not. |
| m9 provenance of sources where introduced | new | Related to R158 m15. |
| m10 Table 13 example for Theorem 6.4 | new | |
| AGZ table number | resolved | R158 m6 read arXiv v2 (Table 7); the paper now names v3, where it is Table 10, as I confirmed. |

R158 findings not raised here: M3 (i) (dates and commits of the first records in the paper), M4 (d) (keycheck as the
one non-Lean link), M5 (results of unrefereed sources quoted as facts, for example "by [1] there is none with
n/p <= 30", p. 28), m2 to m4, m9, m10, m12 to m15. I did not check whether these are fixed; M5 of R158 is still visible
in this PDF (p. 28: "by [1] there is none with n/p <= 30"; p. 30: "By [1], a signed difference set ... has p < w").

## Counts by rank (for the summary)

- wrong: 0
- overclaimed: 5 (M2; M5 (a) decided, (b), (c), (d))
- unclear or unidiomatic: 8 (M1, M3, M4, M6, M7, m1, m5, m7)
- minor: 7 (m2, m3, m4, m6, m8, m9, m10)

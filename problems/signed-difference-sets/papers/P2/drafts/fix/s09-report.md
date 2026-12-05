# Report s09: Section 9, Constructions

Output: `sections/new/constructions.tex` (2026-12-02). Frozen text: `sections/constructions.tex`, lines 1–293 (3,157
words). Old numbers below are those of `build/main-pre-fix.pdf` (Section 8 there).
Check tool, last run: `built: build/fix-constructions/section.pdf, 7 pages, 2788 words, 0 overfull lines`; no finding
of the mechanical rules, no duplicate label. Budget 2,800: met. Undefined references in the log are labels of other
files (`sec:setsfound`, `app:searches`, `thm:ma`, `thm:pds`, `eq:sds`, `thm:halving`) and citations. Pages looked at
(70 dpi): no overfull line, every display fits, no dense block.
Own scripts (problem folder, `scratch/s09w/`): `check_rds.py` (the formulas of 9.2 on Bose's sets and a semiregular
set), `check_octic.py` (the two octic families at p = 89, 601, 1289), `trim1.py`, `trim2.py` (text edits);
`hs.txt`, `po.txt` (pdftotext of `scratch/r-credits3/pdf/hs.pdf`, `po.pdf`).

## 1. Items of `items-s09.md` (74)

| # | Item | Mark | What was done |
|---|---|---|---|
| 1 | `structure-review.md:29` St1 | not applicable | Whole paper. |
| 2 | `:34` St6 | applied | The section holds 9.1–9.4 only; one pointer sentence to Section `sec:setsfound` in the opening, one in 9.2 (twice), one in 9.4. |
| 3 | `:64` Mt1 | not applicable | Lines 319–348, not this part; see part 6. |
| 4 | `:65` Mt2 | not applicable | The paragraph of method names is lines 300–315, not this part; see part 6. |
| 5 | `:88` Ap3 | not applicable | Tables appendix. |
| 6 | `:106` En4 | applied | Theorem `thm:doubling` restated (part 2a). `prop:skewpds` keeps "if r, s are integers with …" (part 5, point 7). |
| 7 | `:107` En5 | not applicable | Multiplier section. |
| 8 | `:109` En7 | applied | Headings are names: "(transfer)", "(doubling)"; credit once, in the paragraph after the statement. |
| 9 | `:112` En10 | applied | Old Remark 8.5 is Corollary† `rem:nl` with a proof that names its two sources. |
| 10 | `:113` En11 | applied | "Lean proves the bound without characters" is gone. |
| 11 | `:116` En14 | applied | (a)–(d) in `thm:transfer`, (a), (b) in `thm:rdscomb`, (a)–(c) in `thm:doubling`. |
| 12 | `:117` En15 | applied | Names for old 8.6, 8.7: "R − N for an affine relative difference set", "further combinations of R, N and G". |
| 13 | `:137` Cv7 | applied | Both "not opened" sentences are gone; Davis–Jedwab, Dillon, ALMNR were read on disk (part 2c). `dissett`, `kohnert` are no longer cited. |
| 14 | `:147` Cv12 | applied | No "Lean", no Lean name. |
| 15 | `:149` Cv14 | applied | All count macros of lines 1–293 are out (part 3). |
| 16 | `:168` Cv23 | applied for this section | "Lean checks each set directly" (five times in lines 1–293, in varying words) is gone; the statement of Result `thm:pds` is not repeated; the seven groups of order 243 stay once (Example `ex:twins`). |
| 17 | `:183` Cv28 | not applicable | Lines 366–370. |
| 18 | `:184` Cv29 | applied | "order" only for groups, elements, subgroups and "cyclotomic classes of order 8". |
| 19 | `:188` Cv33 | applied | No row number, file name, experiment number. |
| 20 | `:197` Cv37 | applied | 2,788 words, 7 pages alone. |
| 21 | `:207` Vo5 | applied | "we did not compare the sets", "cited, not formalized", "We did not open these two papers" are gone (part 3). |
| 22 | `:208` Vo6 | applied | "We call a method a construction only where Lean proves it as a general theorem" is gone. |
| 23 | `:245` | not applicable | Section 8. |
| 24 | `source-check.md:29` D1 | applied | Opening: "a signed form of Davis and Jedwab's covering extended building sets". |
| 25 | `:33` D2 | applied in substance | The heading is the name only (En7); the corrected credit ("part (d) is the signed form", Thm 2.4, Dillon §4) is in the paragraph after Corollary `cor:transferbound`. |
| 26 | `:37` D3 | applied | Paragraph rewritten from the sources, without "is ours" (part 2c, part 3). |
| 27 | `:56` D4 | not applicable to the text | `credits.tsv` and the methods table are other writers'. The example does not name the pieces a "building set"; that they are a signed (36, 9, 3, −) covering extended building set is for the credit table (part 4). |
| 28 | `:81` Dl1 | applied | Dillon: "from the generalized dihedral extension of an abelian group to every abelian group that contains it with index 2". |
| 29 | `:85` Dl2 | not applicable | Lines 300–302; see part 6. |
| 30 | `:113` A1 | applied | Heading "(doubling)"; credit after the proof with `arasu-dillon`. |
| 31 | `:118` A2 | applied | "…[almnr06, Thm. 2.3], who note that it was mentioned by Arasu and Dillon [arasu-dillon]; see also [akks10, Thm. 4]." |
| 32 | `:124` A3 | not applicable | `technical.tex`. |
| 33 | `:218` | applied | `\cite[\S1.1]{pott}` kept for the definition. |
| 34 | `:220` | applied | `\cite[Thm.~2.2.12]{pott}` and `\cite[Lemma~1.1.12]{pott}`, each at its step. |
| 35 | `support-audit.md:258` | applied in part, one part open | WP1.8 (the series of Feng, Momihara and Xiang) and WP1.11 (the sets beyond the table, the clause on (361,316,141)) are in 9.4, paragraph "Sets from cyclotomy". WP1.13 ("what doubling does not reach") is NOT written: part 5, point 9. |
| 36 | `:261` | not applicable | Table header. |
| 37 | `:263` | applied | Opening rewritten; the count `\ourExists`, the rule sentence and the list of "ours" are out (part 3). |
| 38 | `:264` | applied | `thm:transfer`: content unchanged; (c)(i), (c)(ii) are now (c), (d). |
| 39 | `:265` | applied | Sources read; heading without credit. |
| 40 | `:266` | applied | Character proof kept (shortened, part 2b); cf. Hagita–Schmidt Lemma 4.2 kept. |
| 41 | `:267` | applied | "ours, nowhere in print" out; Dillon corrected. |
| 42 | `:268` | applied | The paragraph "As to its use" (two counts) is out (part 3). |
| 43 | `:269` | applied | "(computed; found by an integer program)" is "A computer search (Appendix `app:searches`) finds …"; the appendix must describe it (part 4). |
| 44 | `:270` | open for the check | `ebert85` is not on disk; `refs.bib` says "opened 2026-12-01 … Thm 3 and Section 5". Frozen wording and locator kept; I did not check it. |
| 45 | `:271` | applied | "The four cases were open … posted before ours in Johnson's dataset" out (part 3). |
| 46 | `:272` | applied | Last sentence of Example `ex:twins`. |
| 47 | `:273` | applied | `ex:pds` is one sentence at the head of 9.2; its list of partial difference sets is in part 3. |
| 48 | `:274` | applied | Corollary† `rem:nl`; `dissett`, `kohnert`, `polhill08`, `jedwab-li` no longer cited (part 3). |
| 49 | `:275` | applied | Definition as the group ring equation, `\cite[\S1.1]{pott}`. |
| 50 | `:276` | applied | `thm:rdsminus` unchanged. |
| 51 | `:277` | applied | Bose's sets from Pott, with the projection step and the translation (part 5, point 3). |
| 52 | `:278` | applied | The proof of `thm:rdscomb` is complete now (it was a sketch), through the new equation (9.2). |
| 53 | `:279` | applied in part | He–Wu's (125,28,3) and Gordon's (78,53,28) kept; `gordon-db` and Gokanakonda's families out (part 3; part 5, point 1). "4q = (n−2)² forces n = 4(λ+1)" is in the proof. |
| 54 | `:280` | applied | `thm:doubling` restated. |
| 55 | `:281` | applied | ALMNR read; the (54,38,2) set is Example `ex:doubling`. |
| 56 | `:282` | applied | `prop:skewpds` unchanged. |
| 57 | `:283` | applied | "We found the identity nowhere in print" out (part 3). |
| 58 | `:284` | applied | Example `ex:skewpds`: computation only; Lean names and "is computed" out (part 3). |
| 59–63 | `:285`, `:287`, `:288`, `:289`, `:290` | not applicable | Lines 294–end. |
| 64–66 | `:291`, `:292`, `:293` | not applicable | `ex:n49` and "The structure of our sets" are at lines 350–370, outside this part (the map row `ex:n49 → s09` is the Section 10.3 writer's; part 6). |
| 67 | `:369` | not applicable here | Method section. This section adds two pointers to Appendix `app:searches` for computations (part 4). |
| 68 | `:503` | applied | `cor:transferbound` and `prop:skewpds` are plain numbered statements (formalized). |
| 69 | `:518` | see 44 | |
| 70 | `:532` | applied | |
| 71 | `:533` | applied | |
| 72 | `:535` | applied | Not cited any more. |
| 73 | `:536` | applied | Not cited any more. |
| 74 | `b1-log.md:68` | applied | The pointer `Section~\ref{sec:method}` of old l. 5 is gone with the sentence; both search pointers go to `Appendix~\ref{app:searches}`. |

## 2. Statements

| Frozen | Old no. | Now | New no. | Change |
|---|---|---|---|---|
| `thm:transfer` | Thm 8.1 | Theorem `thm:transfer` (transfer), (a)–(d) | 9.1 | (c)(i) → (c), (c)(ii) → (d); `D∘β⁻¹` written `Σ_x D(x)[βx]`; "D: G → {0,±1}" written "D ∈ Z[G] with coefficients in {0,±1}"; "k nonzero values" → "k nonzero coefficients". No hypothesis or conclusion changed. |
| `cor:transferbound` | Cor 8.2 | Corollary `cor:transferbound` (size of the subgroup) | 9.2 | unchanged; proof shortened (2b) |
| `ex:twins` | Ex 8.3 | Example `ex:twins` | 9.3 | same four sets; provenance out |
| `ex:pds` | Ex 8.4 | one sentence at the head of 9.2; **label gone** | – | part 4 lists the references to it |
| `rem:nl` | Rem 8.5 | Corollary† `rem:nl` (an infinite family), with proof | 9.4 | same family; parameters in r = 2^{m−1}+1 (2a); dagger: only the members m = 3, 4, 6 are formalized |
| `thm:rdsminus` | Thm 8.6 | Theorem `thm:rdsminus` (R − N for an affine relative difference set) | 9.5 | unchanged |
| `thm:rdscomb` | Thm 8.7 | Theorem `thm:rdscomb` (further combinations of R, N and G), (a), (b) | 9.6 | 1., 2. → (a), (b); "|N| = n" moved to the paragraph before; proof completed |
| `thm:doubling` | Thm 8.8 | Theorem `thm:doubling` (doubling), (a)–(c) | 9.7 | restated (2a) |
| – | – | Example `ex:doubling` (new) | 9.8 | from the frozen sentence on the (54,38,2) set |
| `prop:skewpds` | Prop 8.9 | Proposition `prop:skewpds` (skew Hadamard minus partial) | 9.9 | unchanged; the description of Q − B as a map moved into the proof |
| `ex:skewpds` | Ex 8.10 | Example `ex:skewpds` | 9.10 | computation only |
| `ex:n49` | Ex 8.11 | not in this part (line 350) | – | Section 10.3 |

New equation labels: `eq:pieces` (9.1), `eq:rdscomb` (9.2). Daggers: one, Corollary† 9.4. New running-text claims
without a statement number: part 5, points 2, 3.

### 2a. Restatements, each with its derivation

**Doubling (`thm:doubling`).** Frozen: "Let k ≥ 0 and λ be integers, and let k′ ≥ 0, λ′ and k″ be integers with
4k′ = k + λ, 2λ′ = λ and 4k″ = k − λ"; part 1: u of order 2, ρ: G → H onto with kernel {0,u}, Z, T with at most one
of Z(g), Z(g+u), T(g), T(g+u) nonzero, Z̄ (with Z̄(ρ(g)) = Z(g) + Z(g+u)) a signed difference set (|H|, k′, λ′),
(1 − [u])TT^(−1) = k″(1 − [u]); then D = (1+[u])Z + (1−[u])T is one with (|G|, k, λ). Part 2: k″ ≥ 0, Z, T signed
difference sets on K with (|K|, k′, λ′), (|K|, k″, 0), disjoint supports; then D(0,y) = Z + T, D(1,y) = Z − T is one
with (2|K|, k, λ). Part 3: k″ ≥ 0, 2^i x = −x on K for some i ≥ 1; then Z₂ × K has one with (2|K|, k, λ) iff K has
Z and T as in part 2.

New: "Let k and λ be integers and n = k − λ." (a) as part 1 with the parameters of π(Z) written
(v/2, (k+λ)/4, λ/2) and the constant written n/4. (b) as part 2 with (|K|, (k+λ)/4, λ/2) and (|K|, n/4, 0). (c): "Let
|K| be odd, 4 ∣ n, and 2 self-conjugate modulo exp K. Then Z₂ × K has a signed difference set with parameters
(2|K|, k, λ) if and only if K has signed difference sets Z and T as in (b)."

Derivation, step by step:
1. The three frozen equations have at most one solution: k′ = (k+λ)/4, λ′ = λ/2, k″ = (k−λ)/4 = n/4. So "integers
   k′, λ′, k″ with …" is the statement that these three numbers are integers, and the frozen parts are the new parts
   with these numbers substituted.
2. In the new (a) and (b) the three numbers are integers by hypothesis: (k+λ)/4 and λ/2 are parameters of a signed
   difference set (the definition has integer parameters), and n/4 is the coefficient of [0] on the right of
   (1 − [u])TT^(−1) = (n/4)(1 − [u]), an element of Z[G] (in (b): a parameter).
3. k′ ≥ 0: it is the number of nonzero coefficients of π(Z) (of Z in (b)). k″ ≥ 0 (frozen parts 2, 3): in (b) it is
   the number of nonzero coefficients of T. k ≥ 0 (frozen first line): the coefficient of [0] in (1−[u])TT^(−1) is
   Σ T(x)² − Σ T(x)T(x+u) = Σ T(x)², as T(x)T(x+u) = 0 by the support condition; so n/4 ≥ 0 also in (a), and
   k = 2(k+λ)/4 + 2(n/4) ≥ 0. So every sign hypothesis of the frozen text follows from the new hypotheses.
4. ρ, H, Z̄ of the frozen part 1 are π, H, π(Z): the contraction of Section 2.2 has π(Z)(π(g)) = Z(g) + Z(g+u) for
   kernel {0,u}. The Iverson display "Σ_x T(x)T(x+g) − Σ_x T(x)T(x+g+u) = k″([g=0] − [g=u])" is the coefficient of
   [g] in (1 − [u])TT^(−1) = k″(1 − [u]) (the coefficient of [g] in TT^(−1) is Σ_x T(x+g)T(x), and u = −u); only the
   group ring form is printed.
5. (c), hypothesis: "2^i x = −x for all x ∈ K and some i ≥ 1" is "|K| odd and 2 self-conjugate modulo exp K" (the
   frozen proof says so): 2^i ≡ −1 (mod exp K) forces exp K odd; conversely Section 2.1's definition gives
   2^f ≡ −1 (mod exp K) with f ≥ 0, and f = 0 only for exp K = 1, where i = 1 works. This is the wording of Theorem
   `thm:halving`(b).
6. (c), the integers: the frozen part 3 assumes that k′, λ′, k″ exist. The new (c) assumes only 4 ∣ n. "If": the
   sets of (b) exist, so their parameters are integers, and (b) applies. "Only if": Theorem `thm:halving`(b) (as
   printed in Section 4.2) gives λ even, 4 ∣ k + λ and the two sets.

**Exact difference to the formalized statements.** `isSDS_double`, `isSDS_double_quot` (part (a)) and
`isSDS_double_prod` (part (b)) take k, k′ (and k″ in the product form) as natural numbers and λ, λ′ (k″ in the
general form) as integers with the three equations as hypotheses; the printed (a), (b) are these with the unique
solution substituted, and steps 2, 3 show that the printed hypotheses supply every one of them. Nothing is more
general. `hasSDS_prod_iff` (part (c)) has the three equations as hypotheses in both directions; the printed (c) has
4 ∣ n only and so is `hasSDS_prod_iff` together with `exists_halves_params` (`HalvingParams.lean`: under 2^i x = −x
and 4 ∣ k − λ a signed difference set on Z₂ × K yields k′, k″ ∈ ℕ and λ′). Both are formalized; the printed (c) is
their conjunction, not a single Lean theorem. For the Lean index.

**Corollary† `rem:nl`.** Frozen: NL_n(r) has parameters (n², r(n+1), −n+r²+3r, r²+r); for n = 2^m, r = n/2 + 1 a
signed difference set (n², (n+1)(n/2+1)+1, (n/2+1)(n/2+2)) in Z₂^{2m} for every m ≥ 3. New: the letter u for
Polhill's n (n is |N| later in the subsection and k − λ elsewhere), and the parameters (2^{2m}, (2^m+1)r+1, r(r+1))
with r = 2^{m−1}+1. Check: (n+1)(n/2+1)+1 = (2^m+1)r+1; (n/2+1)(n/2+2) = r(r+1); by Result `thm:pds` the parameters
are (v, k_P+1, μ_P) = (u², r(u+1)+1, r²+r). At m = 3: (64, 46, 30).

**Transfer (c), (d).** (c)(i) and (c)(ii) shared the line "Let D be a signed difference set with parameters
(v,k,λ). Then H has a signed difference set with parameters (v,k,λ) in each of the following cases"; each new part
repeats it.

### 2b. Proof steps that differ from the frozen proofs (same statements)

- `cor:transferbound`. Frozen: the Fourier transform of the cross-correlation of A_t and A_u at ψ is
  conj(ψ(A_t))ψ(A_u) "up to a root of unity"; sum |χ(D)|² = n over the characters χ above ψ to get
  Σ_t|ψ(A_t)|² = n; hence exactly one piece is nonzero and n = |ψ(A_t)|² ≤ |N|². New: with fixed representatives
  x_t, cross-constancy is "A_u A_t^(−1) is a multiple of N", so ψ(A_u)·conj(ψ(A_t)) = 0 (no root of unity); then for
  ONE character χ above ψ, χ(D) = Σ_t χ(x_t)ψ(A_t) has at most one nonzero term, so n = |χ(D)|² ≤ |N|². The sum over
  the characters above ψ is not needed. The frozen by-product "for n > 0 exactly one piece has ψ(A_t) ≠ 0, of
  absolute value √n" follows the same way and is not printed.
- `thm:rdsminus`, `thm:rdscomb`. One identity (9.2), (bR+cN)(bR+cN)^(−1) = b²q + (b²λ+2bc)(G−N) + c²nN, for an
  affine R with R ∩ N = ∅, proved in the line before it; `thm:rdsminus` is (b,c) = (1,−1). For `thm:rdscomb` the
  frozen proof said "the coefficients of G − N and of N∖{0} agree exactly under the stated conditions"; the new proof
  prints (R ± N)(R ± N)^(−1) = n² + (n ± 2)G for the semiregular case and the expansion of
  (G−bR−cN)(G−bR−cN)^(−1) for the affine case, with the two conditions n = 4λ+4, 4n = λ+4 and their forms in q.
  Recomputed by hand and checked numerically (`scratch/s09w/check_rds.py`: Bose's sets give (20,11,2), (51,19,3),
  (104,29,4), (300,55,6) as R − N, (80,72,36) as G − 2R − N, (78,53,28) and (200,151,102) as G − R − 2N; a semiregular
  set in Z₃³ gives (27,10,1) and (27,17,8); R − N at q ≠ (n+1)² is not a signed difference set).
- `thm:doubling`. "(1+[u])X depends only on the image of X in Z[H]" is "the coefficient of (1+[u])X at g is that of
  π(X) at π(g)".
- `prop:skewpds`. Frozen: the support of Q − B has |Q| + |B| − 2|Q ∩ B| = |Q| elements, "since B = B^(−1) lies in
  Q ∪ Q^(−1) and meets Q in |B|/2 elements". New: the two coefficients of the displayed equation add up to k = |Q|
  (Section 2.1: the coefficient of [0] is the number of nonzero coefficients). The frozen count is not needed.

### 2c. Published statements and credits, with the place read

| In the text | Source, place read |
|---|---|
| covering extended building sets: subsets with sizes a,…,a,a±m, every nontrivial character nonzero on exactly one, absolute value m | Davis–Jedwab 1997, pp. 22–23 ("(a, m, h, ±) extended building set … covering in the case U = {1}"; building block with modulus m, p. 20). `scratch/lit-p2-txt/davis-jedwab-1997.txt` l. 533–545, 690–717 |
| they give a difference set with n = m² in every group containing N with index h | ibid., Theorem 2.4, p. 24 (l. 756–766): a (h|G|, ah±m, ah±m−m², m²)-difference set "in any group G′ containing G as a subgroup of index h" |
| m divides |N| | ibid., p. 24 (l. 808–810): "for h > 1, m divides |G| and m | a" |
| (read, not cited) | ibid., Theorem 9.1 and its proof, pp. 71–72: B_iB_j^(−1) = c_ij G from the character condition |
| Dillon, index 2 | Dillon 1985, §4, the unnumbered Theorem on p. 16 (`dillon-1985.txt` l. 410–413), proof pp. 17–18 |
| Hagita–Schmidt Thms 4.5, 4.6; Lemma 4.2 | Hagita–Schmidt, DCC 24 (2001) 243–254, `scratch/r-credits3/pdf/hs.pdf` (text: `scratch/s09w/hs.txt`): Definition 4.4, Theorem 4.5 (a)–(c), Theorem 4.6 ("If the character values of D essentially lie in Q(ζ_{p·exp T}) then D is p-foldable"), p-folding Z_{p^m} × T → P × T; Lemma 4.2 (one piece carries the character value) |
| negative Latin square type parameters; existence for m ≥ 5 | Polhill 2009, `scratch/r-credits3/pdf/po.pdf`: abstract (the parameters), Theorem 5.2 (p. 275), "D_A ∪ D_D gives us r = 2^{s+1}+1" (p. 276), Corollary 6.1 (p. 279: G = Z₂⁴ or Z₄², G′ = Z₂^{2s}, s ≥ 3). With m = s + 2 this is m ≥ 5 in Z₂^{2m} and Z₄² × Z₂^{2m−4} |
| relative difference set | Pott 1995, §1.1, p. 11 (`pott-1995.txt` l. 707–716) |
| Bose's set | ibid., Theorem 2.2.12, p. 47: parameters ((q^d−1)/(q−1), q−1, q^{d−1}, q^{d−2}), the elements of trace 1; d = 2 gives (Q+1, Q−1, Q, 1) |
| image in a quotient | ibid., Lemma 1.1.12 (Elliott, Butson), p. 14: (m, n/u, k, λu) relative to N/U |
| Gordon's sporadic sets | Gordon, Signed difference sets, Table 1 (`reviews/R66/lit/gordon2212.txt` l. 392–437): rows 20 11 2, 51 19 3, 78 53 28, 104 29 4 |
| He–Wu Thm 5.3 (spreads), Thm 5.6 ((125,28,3)) | `scratch/refuter/c37/lit/he-wu.txt` l. 525, 657 |
| doubling of weighing matrices | ALMNR 2006, Theorem 2.3, p. 113 (`almnr-2006.txt` l. 131–143), and the sentence before it: "The construction has been mentioned in [4] and we present the more general version"; [4] = Arasu–Dillon 1999 |
| the series of Feng, Momihara and Xiang | FMX 2016, Lemma 2.5 with equation (2.3) and §4.3 (`fmx-2016.txt` l. 485–505, 1015–1040): three periods −3, q−3, 2q−3, t = q, |I₁| = (q−1)²/3, |I₃| = 1; (2.3) with their "q" = q³ gives (I₁−I₃)(I₁−I₃)^(−1) = q + c·Z_N. They assume ord_{3(q−1)}(q) = 3; it holds for every q ≡ 1 (mod 3) (3(q−1) divides q³−1 but not q−1 or q²−1), so the text says "for a prime power q ≡ 1 (mod 3)" |

**Published form not checked (not on disk); frozen wording and locators kept**: `calderbank-kantor` (the sets for
m = 3, 4), `ma94`, `malandro-smith`, `ebert85` (Thm 3 and §5), `paley33`, `bvls73`, `akks10` (Thm 4, "see also"),
`arasu-dillon` (cited through ALMNR's sentence only). New, also not on disk, cited with "see": `lehmer53`,
`li-momihara`, `huczynska-kalayci` (the records are C114 and R126).

## 3. Removed from the text; must not be lost

**Credits to non-archival sources** (for the Introduction's related-work paragraph and the sources table):

- Gokanakonda's preprint (`gokanakonda`), three places. (i) old Example 8.4: the partial difference set from the
  hyperoval of PG(2,4) is "the case q = 4 of Gokanakonda's family [Thm 2.4], the same P − [0], published before
  ours". (ii) old Remark 8.5: "for m = 3 such a set [(64,46,30) in Z₂⁶] was published first by Gokanakonda
  [Thm 2.4], at q = 4". (iii) after old Theorem 8.7: "For n = q = 2^m and G = GF(q)³ let R consist of 0 and the
  nonzero points of the lines through the points of a hyperoval of PG(2,q) other than one point h₀, and let N be the
  line through h₀. By [gokanakonda, Lemma 2.1] the nontrivial characters trivial on N vanish on R and the others have
  absolute value q there, so R is a semiregular relative difference set, and the two sets of part 1 are Gokanakonda's
  families [Thms 2.2, 2.4], published before ours; at q = 4 they settle the cases (64,18,2) and (64,46,30) in Z₂⁶, for
  which we have sets of our own. Part 1 for every semiregular R, and part 2, are ours." Also the opening's "two
  infinite families of the second were published before ours". See part 5, point 1.
- Johnson's dataset (`johnson-sds`), old Example 8.3: "The four cases were open. The building sets and the sets are
  ours; sets for the four cases were posted before ours in Johnson's dataset."
- Gordon's repository (`gordon-db`), after old Theorem 8.7: part 2 gives sets with the parameters "of the
  (80,72,36) and (200,151,102) sets of his repository" (both confirmed by `check_rds.py`: G − 2R − N at n = 8, q = 9
  and G − R − 2N at n = 4, q = 49).

**"Is ours", priority, "nowhere in print"**, each with its statement:

- Opening: "One construction is published: the passage from a partial difference set (Result `thm:pds`). Ours are
  the transfer theorem …, with the bound |N|² ≥ n …; the signed combinations of a relative difference set …; doubling
  for λ ≠ 0 …; and a skew Hadamard difference set minus a partial difference set."
- `thm:transfer`: "Parts (b) and (c)(i) and Corollary `cor:transferbound` are ours; we found them nowhere in print."
  (Source check D3: "the bound for signed difference sets and every cross-constant D is ours".) "Our hypothesis is
  combinatorial (cross-constancy), and our bijections are any that respect the translations by N; a one-step folding
  is of this form." (The text keeps: "in (b) the bijection is arbitrary and the condition is cross-constancy"; the
  claim on one-step foldings is not printed, I did not verify it.) "The proof uses only autocorrelations, so the
  signed form is what Section `sec:carryover` predicts."
- `rem:nl`: "Only this reading is ours."
- `thm:doubling`: "The extension to λ ≠ 0 and the weaker condition on T … are ours, and so are the
  `\excount{doubling}` sets it gives."
- `prop:skewpds`: "We found the identity nowhere in print."
- `ex:skewpds`: "it is our set on Z₃⁵, found as a union of Frobenius orbits of cyclotomic classes".
- the series of Feng, Momihara and Xiang: that the two sets with parameters (127,109,90), (217,193,168) were "found
  independently" (WP1.8) is not said; the text says that the series has these parameters at q = 19, 25.
- the sets beyond the table: "found in no source" (WP1.11) is not said.

**Counts** (all macros): `\ourExists` ("we settle … cases by exhibiting a set"); `\exTransferReach`,
`\exTransferExplains` ("As to its use: applied to our stored sets, Theorem 8.1 carries a stored set to … other
cases, all of which have a set, and reaches no open case (computed; not checked in Lean). The sets of the transfer
class of Table `tab:methods` were found by a search, which carries a set fibre by fibre and checks the result; the
theorem reaches … of them from a set stored for another group."); `\excount{pds}`; `\excount{rdsMinus}`,
`\excount{rdsComb}`; `\excount{doubling}`.

**Sources of the sets of old Example 8.4** (for Table `tab:credits`): from the hyperoval of PG(2,4); from three
cyclotomic classes of order 5 in GF(256) [`calderbank-kantor`]; from the partial congruence partition of three
subgroups in H × H with |H| = 8 [`ma94`]; from partial difference sets in Z₂² × Z₄², Z₈² and Z₁₆², "those in the
cyclic-square groups from Malandro and Smith's lists" [`malandro-smith`]. "This is the step in He and Wu's
Theorem 5.3, where P comes from a spread in Z₂^{2m}."

**Old Remark 8.5, clauses dropped**: Polhill's set "as a disjoint union of two sets of a product construction (see
also [polhill08, jedwab-li]); members were found earlier by computer for m = 5 [dissett] and m = 6 [kohnert]".
`dissett` and `kohnert` were never obtained (support audit), so they cannot be cited.

**Lean facts, for the index**: `thm:transfer`: `Transfer.card_sq_mul_sum` (a), `Transfer.isSDS_comp_symm` (b),
`Transfer.hasSDS_of_quotientEquiv` (c), `Transfer.hasSDS_of_flat` (d). `cor:transferbound`:
`Transfer.sub_le_card_sq` ("Lean proves the bound without characters": by the centred pieces, `Transfer/Bound.lean`).
`ex:twins`: `Answer.N14602.hasSDS`, `Answer.N14600.hasSDS`, `Answer.N14599.hasSDS`, `Answer.N14598.hasSDS` (the sets;
that they are cross-constant with coset sums 36, 36, 27 is computed, and so is the character property of the
pieces). `rem:nl`: "Lean has the step (Result `thm:pds`) and the members m = 3, 4 and 6 as sets
(`Answer.N735.hasSDS`, `Answer.N17201.hasSDS`, `O33.hasSDS`), not the family." `thm:rdsminus`:
`IsRDS.isSDS_rMinusN_affine_sq`, `exists_isSDS_rMinusN_affine_iff_sq`; "the existence of Bose's sets for all n is
cited, not formalized"; the (300,55,6) set in Z₃₀₀ is checked directly. `thm:rdscomb`: `isSDS_rMinusN_semiregular`,
`isSDS_gMinusRMinusN_semiregular`, `isSDS_gMinusTwoRMinusN_sq`, `isSDS_gMinusRMinusTwoN_sq`. `thm:doubling`: (2a).
`ex:doubling`: `Doubling.N448.hasSDS` (with `isSDS_z`, `isSDS_t`, `z_t_disjoint`). `prop:skewpds`: `isSDS_skewMinus`,
`skewMinus_params`, `hasSDS_skewMinus`. `ex:skewpds`: `Tests.SkewPdsO64.isSkewHadamard_q`, `isPDS_b`,
`skewMinus_eq`, `isSDS_sds`, `params` ("Lean checks that Q and B are what we say and that Q − B is the stored set;
that they are Paley's and Berlekamp, van Lint and Seidel's sets is computed"). Sets beyond the table:
`BeyondSets.O530.hasSDS` (601,225,9), `O531` (1289,484,20), `O532` (4201,2625,65); (87641,32865,1369) is computed
only; the classification (C114) is not formalized.

**Other sentences**: "Lean checks each set by evaluating the definition (Section `sec:method`), however it was
found, so a set needs no theory." "Most of our sets come from searches. Section `sec:setsfound` says how each set was
found and what is known in print behind it (Tables `tab:methods` and `tab:credits`); Table `tab:triples` in Appendix
`app:data` lists the parameters of all our sets with their groups." The lead-in of old 8.1 ("A signed difference set
on G often gives one on another group of the same order …") is two sentences now. "The integers k′, λ′ and k″ are
hypotheses, as in Theorem `thm:halving`." "(we did not compare the sets)" for Gordon's three sporadic sets: the text
says "the parameters of".

**Not written (WP1.13), text for the searches appendix or the open-problems section** (from
`drafts/completeness-a.md`, rows I21 and C99): 37 open rows on Z₂ × K whose halved case has a known set; doubling
found T for 8; N963 (72,60,24) fails on the complements of 9 halved sets; N16017, N16018, N16152 (n/4 = 25 on K of
order 125) need a structured T; N9540 (198,148,48), N9542 (198,150,50) on Z₃ × Z₆₆ reduce by part (c) to T with
TT^(−1) = 25 inside the zeros of the twin-prime-power (99,49,24) set; N9799, N9829 need a (100,45,20) set in
Z₄ × Z₅². See part 5, point 9.

## 4. New entries, labels, edits in files I may not touch

**Bibliography (`refs.bib`), three new keys**: `lehmer53` (E. Lehmer, On residue difference sets, Canad. J. Math. 5
(1953) 425–432, doi 10.4153/CJM-1953-047-3; data from `scratch/signed-lehmer/notes.md` and
`scratch/lit-checks/report.md`); `li-momihara` (arXiv:2507.18045; the cyclotomic numbers of order 8 for f even,
Table 1; title and authors' first names to be taken from the arXiv record); `huczynska-kalayci` (S. Huczynska,
T. Kalaycı, Cyclotomic skew partial difference sets and partial difference families, arXiv:2605.19596v1, appendix: the
table for f odd; R126). No longer cited from this section: `gokanakonda`, `johnson-sds`, `gordon-db`, `dissett`,
`kohnert`, `polhill08`, `jedwab-li`. Still cited: `davis-jedwab`, `dillon85`, `hagita-schmidt`, `ebert85`, `he-wu`,
`calderbank-kantor`, `ma94`, `malandro-smith`, `polhill09`, `pott`, `gordon`, `almnr06`, `arasu-dillon`, `akks10`,
`paley33`, `bvls73`, `fmx`.

**Labels.** Kept: `sec:family8`, `sec:transfer`, `sec:pdsrds`, `sec:doubling`, `sec:skewpds`, `thm:transfer`,
`cor:transferbound`, `ex:twins`, `rem:nl`, `thm:rdsminus`, `thm:rdscomb`, `thm:doubling`, `prop:skewpds`,
`ex:skewpds`. New: `ex:doubling`, `eq:pieces`, `eq:rdscomb`. Gone: **`ex:pds`**, referred to in `appendix.tex` l. 90
and `appendix.py` l. 131 (the row duplicates the row of Result `thm:pds`, l. 23 / l. 61), `existence.py` l. 46
("Result thm:pds, Example ex:pds"), `overview.py` l. 679, `sieve.py` l. 161 (`("pds", "ex:pds", …)`): each should
point to `thm:pds`. Not in this file: `sec:setsfound` (moves to Section 10.3), `ex:n49`, `tab:methods`, `tab:credits`.

**Part letters changed.** `thm:transfer`(c)(i) → (c), (c)(ii) → (d); `thm:rdscomb` 1, 2 → (a), (b); `thm:doubling`
1, 2, 3 → (a), (b), (c). Places: `data/existence/credits.tsv` l. 13 (`Theorem~\ref{thm:rdscomb}(1)`, twice) and the
frozen lines 334–335 ("Theorem `thm:rdscomb`(1) gives the (64,18,2) sets …"), which go to the tables appendix;
`drafts/completeness-a.md` says "thm:doubling part 3".

**Other files.**
- `main.tex`: the section file.
- Lean index (`appendix.py`, `appendix.tex`): `rem:nl` is "Cor.†" with the three member names; a row for
  `ex:doubling` (`Doubling.N448.hasSDS`), taken out of the row of `thm:doubling`; `thm:doubling`(c) names
  `hasSDS_prod_iff` and `exists_halves_params` (2a); the row `ex:pds` goes; a place for `BeyondSets.O530`–`O532`.
- `data/existence/credits.tsv`: row `building-sets` per source check D4 (the pieces of Example `ex:twins` are a
  signed (36, 9, 3, −) covering extended building set, Davis–Jedwab pp. 22–23, Thm 2.4); row `doubling` per A1
  (Arasu–Dillon); row `singer-projection` and `first_public.tsv` for the two sets of the series of Feng, Momihara and
  Xiang (source check X1); rows `rds-hyperoval` etc. keep the Gokanakonda credit that left this section.
- Searches appendix (`app:searches`): this section points there for (i) the search that found the three pieces of
  Example `ex:twins` (an integer program; the support audit notes that no Experiment records it), (ii) the
  computation behind the signed unions of classes of order 8 (claim C114, reviews R123, R126:
  `scratch/signed-lehmer/notes.md`) and the exhaustive search over prime powers q ≤ 10⁵ (Experiment E6). Both need a
  paragraph there, or the pointers must change.
- Introduction, related work: the Gokanakonda, Johnson and Gordon-repository credits of part 3; Section 1's list of
  results can carry "to our knowledge new" for Theorems 9.1 (b), (c), 9.5, 9.6, 9.7 (λ ≠ 0), Proposition 9.9 and
  Corollary 9.2.
- `sections/characters.tex` l. 362 ("The converse construction is Theorem `thm:doubling`"): still right.
- `sections/data.tex` l. 95, 103 and `sections/problems.tex` l. 15 refer to Example `ex:twins`: still right.

## 5. Points of judgment and doubts

1. **Gokanakonda's preprint is not cited** (the guide: unrefereed and non-archival sources leave the theory
   sections). Consequence: Theorem 9.6(a) appears without its precursor, although the two hyperoval families of that
   preprint are special cases of it and one member of Corollary† 9.4 (m = 3) was published there first; and the
   hyperoval example of a semiregular R is gone with the citation (I did not want to print the construction without
   its source). If the user wants the precursor at the statement, the sentence is ready in part 3 (iii); about 60
   words, which the budget does not hold without a cut elsewhere.
2. **The signed unions of classes of order 8** (C114) are three sentences of running text in 9.4, introduced by
   "a computation (Appendix `app:searches`) determines …", not a dagger statement: a Proposition† would need its
   proof, which is a case analysis of 501 classes × 4 cases and does not fit. It settles no case of the table. The
   wording follows R126: "Up to negation, shifts of the classes and change of the primitive root", "for a suitable
   primitive root". Its sources are cited with "see" (`lehmer53`, `li-momihara`, `huczynska-kalayci`; none on disk;
   R126 read the last through a web summarizer). "Lehmer's difference sets E with G − E and G − 2E" stands for C114
   (i), (ii) without Lehmer's conditions on p, which I could not read; Gordon's Proposition 2.1 (G − 2E) is not cited
   there (it is general, and the budget). I checked the two families at p = 89, 601, 1289 (`check_octic.py`: a signed
   difference set for about half of the primitive roots, the stated parameters). The user decides whether this
   stays as text, becomes a Proposition† with the proof in an appendix, or leaves the paper.
3. **Bose's sets: "a translate".** The frozen text says they "satisfy the hypotheses for every prime power n + 1".
   For odd Q the set of trace-1 elements contains 1/2 ∈ GF(Q), so it meets the forbidden subgroup, and only a
   translate has R ∩ N = ∅ (`check_rds.py`: "meets N untranslated: True" for Q = 9, 25, 49). The text says "a
   translate of such an image", names the projection step (Pott, Lemma 1.1.12) and adds "n ≥ 2". The resulting
   sentence ("the cyclic group of order n((n+1)²+1) has a signed difference set … whenever n + 1 is a prime power")
   is an existence claim that rests on the cited theorem and is not formalized; it is prose, as in the frozen text.
4. **"Needed when G does not split over ⟨u⟩, as for Z_{2r} × K with r ≥ 2"** (frozen, after `thm:doubling`). For odd
   r the group Z_{2r} × K does split, so the example is wrong as stated. The text says: "The weaker condition on T
   matters when ⟨u⟩ is not a direct factor of G." (If G = ⟨u⟩ × K, write T = T₀ + [u]T₁; then (1−[u])T =
   (1−[u])(T₀−T₁) and the condition is (T₀−T₁)(T₀−T₁)^(−1) = n/4, the condition of (b).)
5. **Doubling (c)** is `hasSDS_prod_iff` plus `exists_halves_params` (2a): no dagger, since both are formalized, but
   it is not one Lean theorem.
6. **n in 9.2.** n is |N| there (as in the frozen text and in Pott's (m, n, k, λ)); Section 2 fixes n = k − λ. One
   sentence says so. In Corollary† 9.4 the letter n of the frozen text is avoided.
7. **`prop:skewpds` keeps "if v > 1 and r, s are integers with r + s = −1 and rs = μ_B − |B|"**. The identity
   4n = v + 1 + 4(|B| − μ_B) holds without r and s, but that form is more general than `skewMinus_params`, so I left
   the frozen form.
8. **New Example `ex:doubling`** (the (54,38,2) set): the two sets in Z₃³ are not printed (27 coefficients each, in
   `Doubling/N448.lean` as bit masks); the example states that they exist. If an example must be checkable from the
   page, it needs the two sets or goes.
9. **WP1.13 ("what doubling does not reach") is not written.** The decision asks for counts as macros; none exist
   for it, the content is the reach of a search on open cases (the guide moves that out of the theory sections), and
   the budget is full. The material is in part 3.
10. **Example `ex:twins`** gives two groups in its first sentence ("in Z₉ × Z₂₇ and in Z₃ × Z₉²"); the script that
    reads examples will see the first. The pieces A_t are not printed (as in the frozen text).
11. **Names**: Corollary 9.2 "(size of the subgroup)", Proposition 9.9 "(skew Hadamard minus partial)", Corollary† 9.4
    "(an infinite family)", paragraph "Sets from cyclotomy". "Sets of Paley type with parameters (p, p−1, −1)" and
    "the trivial ones" (±[0], ±G, ±(G−[0]), ±(G−2[0])) are not defined further.
12. **Example `ex:pds` became a sentence**, since it listed sources of sets; Result `thm:pds` has no example in
    Section 9 now (Corollary† 9.4 is its application).
13. **The clause on (25,12,1) and (361,316,141)** (last sentence of 9.4) rests on Experiment E6 (prime powers
    q ≡ 1 mod 8, q ≤ 10⁵; hits at 9 fields, of which 25 and 361 are not prime). It says "further sets", meaning
    other than trivial and of Paley type; if that is too loose, it is the first sentence to cut.
14. Not said in the text, though the source check offers it: that the proof of Davis–Jedwab's Theorem 9.1 derives
    cross-constancy from the character condition; that FLSS §4 has a "building set property".
15. If more must be cut, in this order: the last sentence of 9.4 (point 13); Example `ex:doubling`; the sentence on
    Hagita and Schmidt; the sentence "At n = 5 …" after Theorem 9.6; the second half of Example `ex:twins` ("In the
    same way … ovoids").

## 6. What Section 10 and the appendices must take from lines 294–end (not this part)

- l. 294: `\label{sec:setsfound}` → Section 10.3. This section refers to it four times.
- l. 296–298 and l. 317 (`\input{build/existence-methods}`, Table `tab:methods`) → Section 10.3.
- l. 300–315, the paragraph of search-method names (Mt2) → searches appendix; with source check Dl2 ("Dillon's
  trick") and D4 ("signed building sets").
- l. 319–327, Table `tab:credits` with its lead-in and the sentence on the (64,22,6) sets (exhaustive search for a
  (64,21,8,6) partial difference set; `proofxiv-a`; `ma94` Thm 5.6(b)) → tables appendix (Mt1).
- l. 329–340 "As to priority" → Introduction (related work) and tables appendix; its sentence on
  `Theorem~\ref{thm:rdscomb}(1)` must say (a).
- l. 342–348 "The parameters" → tables appendix, next to Table `tab:triples`.
- l. 350–361 Example `ex:n49` → Section 10.3 (the map lists it under s09).
- l. 363–370 "The structure of our sets" (with Cv28: "numerical multiplier" → "multiplier up to sign", Section 2.4)
  → Section 10.3 or out; Section 7 has the multiplier counts.

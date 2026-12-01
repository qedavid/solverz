# Source check of P2 against the newly obtained sources (2026-12-01)

Sources: `scratch/lit-p2/*.pdf`, read with pdftotext (text in `scratch/lit-p2-txt/`). Page numbers are the journal's
(Davis–Jedwab, Dillon, ALMNR, FLSS, Pott print them; FMX and Gordon 2022 are online-first PDFs without page numbers, so
they are cited by section and number only). sections/*.tex were not edited; refs.bib was (end of file).

Each correction: **where**, **now** (exact current text), **source** (what it says, page, number), **fix** (text to use).
Items marked **NEW CREDIT** are results in the sources that P2 does not credit yet.

---

## 1. Davis–Jedwab, JCTA 80 (1997) 13–78 (`davis-jedwab`)

Read: §1–2 (pp. 13–25), §9 (pp. 71–73), Thm 5.4 (p. 41), references.

Terms: a *building set* (BS, p. 20–21) is a family of blocks with "exactly one block nonzero for characters
**nonprincipal on U**, none for characters principal on U"; Thm 2.2 (p. 22) turns a BS into a **semi-regular relative
difference set**. The object that gives **difference sets** is the *covering extended building set* (EBS, pp. 22–23):
`(a, m, h, ±)` EBS = h blocks with modulus m, h−1 of size a and one of size a±m, every nonprincipal character of the
subgroup nonzero on exactly one block (covering: U = {1}). **Thm 2.4 (p. 24):** a covering EBS on G gives a
`(h|G|, ah±m, ah±m−m², m²)` difference set "in any group G′ containing G as a subgroup of index h" (via Lemma 2.3, p. 23).
**Thm 9.1(ii) (p. 71)**, "based on techniques due to Dillon [20]", extends this to nonabelian G′ with G central; its
proof (p. 72) shows from the character condition that `B_i B_j^(−1) = c_ij G` for i ≠ j, i.e. cross-constancy, and
computes DD^(−1) from it. **p. 24:** "for h > 1, m divides |G| and m | a", i.e. √n divides |N|.

So: P2's cross-constancy = DJ's character condition on the pieces; Thm transfer (c)(ii) (σ one value on all cosets but
one) is exactly the shape of a covering EBS (sizes a, …, a, a±m), and its difference-set case is DJ Thm 2.4.

**D1. constructions.tex:7–8 (section intro).**
Now: "is a signed form of Davis and Jedwab's building sets,"
Fix: "is a signed form of Davis and Jedwab's covering extended building sets,"

**D2. constructions.tex:28 (thm:transfer heading).**
Now: `\begin{theorem}[transfer; signed form of Davis and Jedwab's building sets~{\cite{davis-jedwab}}; cf.\ Dillon~{\cite{dillon85}}, ...`
Fix: `\begin{theorem}[transfer; part~(c)(ii) is a signed form of Davis and Jedwab's covering extended building sets~{\cite[Thm.~2.4]{davis-jedwab}}; cf.\ Dillon~{\cite[\S4]{dillon85}}, ...`

**D3. constructions.tex:84–91 (paragraph after Corollary cor:transferbound).** Contains the "not opened" sentence.
Now: "In character terms cross-constancy says that every nontrivial character of $N$ is nonzero on at most one piece. This is
the property of the building sets of Davis and Jedwab~\cite{davis-jedwab}, which give difference sets in every group that
contains a given subgroup with a given index; part~(c)(ii) is its signed form, and for index $2$ the passage between two
such groups is Dillon's~\cite{dillon85}. We did not open these two papers and state their content from secondary
sources. Hagita and Schmidt ... Parts~(b) and~(c)(i) and Corollary~\ref{cor:transferbound} are
ours; we found them nowhere in print."
Source: as above; Dillon: see 2.
Fix (replace from "This is" to "secondary sources." and the last sentence):
"This is the defining property of the covering extended building sets of Davis and
Jedwab~\cite[pp.~22--23]{davis-jedwab}, whose pieces have sizes $a,\dots,a,a\pm\sqrt n$; such pieces give a difference set
in every group that contains the subgroup with the given index~\cite[Thm.~2.4]{davis-jedwab}, and the proof
of~\cite[Thm.~9.1]{davis-jedwab} derives from the character condition that the pieces are cross-constant. Part~(c)(ii) is
the signed form of their Theorem~2.4. For index $2$, Dillon~\cite[\S4, Theorem on p.~16]{dillon85} carries a difference set
from the generalized dihedral group of $H$, where cross-constancy is forced, to every abelian group containing $H$ with
index $2$. [Hagita and Schmidt ... unchanged ...] Parts~(b) and~(c)(i) are ours; we found them nowhere in print. For
difference sets with pieces as in~(c)(ii), Davis and Jedwab show that $\sqrt n$ divides $|N|$~\cite[p.~24]{davis-jedwab},
which contains Corollary~\ref{cor:transferbound} there; the bound for signed difference sets and every cross-constant $D$ is ours."

**D4. data/existence/credits.tsv row `building-sets` (prints in tab:credits) and constructions.tex:305, ex:twins.**
Now (tsv): "building sets in the sense of Davis and Jedwab~\cite{davis-jedwab}, here signed and of index $3$; ..."
Source: ex:twins's pieces (sums 36, 36, 27; each nontrivial ψ nonzero on exactly one, |ψ| = 9) are a signed
`(36, 9, 3, −)` covering EBS (pp. 22–23).
Fix (tsv): "covering extended building sets in the sense of Davis and Jedwab~\cite[pp.~22--23, Thm.~2.4]{davis-jedwab},
here signed, $(a,m,h) = (36,9,3)$; ..." and in constructions.tex:305 / tab:methods label "Signed building sets of index 3"
→ "Signed covering extended building sets of index 3" (or define "signed building set" once as short for it).

Confirmed: DJ Thm 5.4 (p. 41) is "the following special case of Theorem 4.33 of Lander [32], based on results of Turyn",
an exponent bound; this supports P2's `[lander, Thm. 4.33]` for Turyn's exponent bound (technical.tex:241,
characters.tex:26), without checking Lander itself.

## 2. Dillon, JCTA 40 (1985) 9–21 (`dillon85`)

Read in full. Contents: §2 the McFarland construction with E normal/central (Theorem and two Corollaries, pp. 11–12);
§3 2-groups (Remark on products, p. 13; Theorem and Corollaries, pp. 14–15); §4 groups of order 16 (pp. 15–18); §5
spreads (Thms 5.1–5.3, pp. 18–20).

The index-2 result is the unnumbered **Theorem in §4 (p. 16; proof pp. 17–18):** "Let H be an abelian group and let G
be the generalized dihedral extension of H; i.e., G = ⟨Q, H⟩, Q² = 1, QhQ = h⁻¹. If G contains a difference set, then so
does every abelian group which contains H as a subgroup of index 2." Proof: D = X + QY in G forces
`XX^(−1) + YY^(−1) = n + λH` and `YX^(−1) = (λ/2)H` (eq. (*)), i.e. the two pieces are cross-constant; then
C = X + θY works in any abelian K ⊃ H of index 2. Corollary: if Z_{2m} has no difference set, neither has the dihedral
group of order 2m. The word "trick" does not occur.

**Dl1. constructions.tex:87** — "for index $2$ the passage between two such groups is Dillon's" is inaccurate: Dillon
goes from the generalized dihedral (nonabelian) group to the abelian ones, not between two abelian groups. Fixed in D3.
The abelian-to-abelian index-2 transfer of a cross-constant difference set is the case h = 2 of DJ Thm 2.4.

**Dl2. constructions.tex:300–302 (sec:setsfound).**
Now: "through a quotient of order 2 for \excount{transferTwo}{} sets, which is Dillon's trick~\cite{dillon85}, of order $3$ ..."
Fix: "through a quotient of order 2 for \excount{transferTwo}{} sets (for difference sets the index-$2$ case
of~\cite[Thm.~2.4]{davis-jedwab}, after Dillon's passage from the generalized dihedral group~\cite[\S4]{dillon85}), of
order $3$ ..."
(If "Dillon's trick" is kept as a name: it is the name used for the index-2 transfer of perfect ternary arrays, which
R96 z1 credits to Arasu–Dillon 1999, `arasu-dillon`; that chapter is still unread. Dillon 1985 has the dihedral-to-abelian
theorem only.)

## 3. ALMNR, DCC 41 (2006) 111–123 (`almnr06`)

Read in full.

- **Thm 2.3 (p. 113) is the doubling**, confirmed: G with a central ξ of order 2; B a W(G, k); C with coefficients 0, ±1
  and ρ(C) a W(G/⟨ξ⟩, k); B, ξB, C, ξC pairwise disjoint ⇒ `A = (1 − ξ)B + (1 + ξ)C` is a W(G, 4k). P2's description
  ("At λ = 0 and with TT^(−1) = k″ in place of the condition on (1−[u])TT^(−1) this is the doubling") is right
  (T ↔ B, Z ↔ C). ALMNR allow nonabelian G (ξ central); their Example 2.4 (cyclic groups) still has BB^(−1) = k, so P2's
  weaker condition on T stays ours.
- **"Type II" (p. 114):** "a proper W(G, 2^{2t}) is called Type II if it is constructed by using Theorem 2.3 (i.e. it can
  be written in the form of (1))"; Type I: |G| odd; Type III: neither. §5 (pp. 120–122) uses it for weight 16 (Result
  5.3: a CW(|G|,16) that is not Type II is one of four listed). So the weight-16 "Type II construction" is the doubling
  of Thm 2.3, defined in this DCC paper. The FFA paper `almnr` (weight 16) is its ref. [6], "in press"; it was not read.
- **NEW CREDIT (first source of the doubling):** p. 113: "The construction has been mentioned in [4] and we present the
  more general version", [4] = Arasu–Dillon 1999, Perfect ternary arrays (`arasu-dillon`, in refs.bib).
- Thm 2.1 (p. 113, "well-known, see e.g. [1]" = Ang's thesis 2003): an (m, 2n, k, λ) RDS D = X ∪ ξY in ⟨ξ⟩ × H relative
  to ⟨ξ⟩ × N gives the proper W(H, k) A = X − Y. It is the relative-difference-set form of P2's fold (rem:fold), by the
  same map ξ ↦ −1 (see also Pott Lemma 3.3.1, §7 below). It does not settle the DS fold's credit (credit-checks point 6).

**A1. constructions.tex:213 (thm:doubling heading).**
Now: `[doubling; signed form of the doubling of weighing matrices of Arasu, Leung, Ma, Nabavi and Ray-Chaudhuri~{\cite[Thm.~2.3]{almnr06}}, see~{\cite[Thm.~4]{akks10}}]`
Fix: `[doubling; signed form of the doubling of weighing matrices, mentioned by Arasu and Dillon~{\cite{arasu-dillon}} and stated in general by Arasu, Leung, Ma, Nabavi and Ray-Chaudhuri~{\cite[Thm.~2.3]{almnr06}}]`
(akks10 Thm 4 may stay as "see"; it is later, 2010.)

**A2. constructions.tex:250–252.**
Now: "weighing matrices~\cite[Thm.~2.3]{almnr06}, \cite[Thm.~4]{akks10}; we quote the first from the second, not having opened
it. The extension to ..."
Fix: "weighing matrices~\cite[Thm.~2.3]{almnr06}, which they note was mentioned in~\cite{arasu-dillon}; see
also~\cite[Thm.~4]{akks10}. The extension to ..."

**A3. technical.tex:970–972.**
Now: "the even branch is the Type~II construction of Arasu, Leung, Ma, Nabavi and Ray-Chaudhuri~\cite{almnr} for
$\lambda = 0$ and~\cite[Thm.~3.1]{tan26}."
Fix: "the even branch is the Type~II construction of Arasu, Leung, Ma, Nabavi and
Ray-Chaudhuri~\cite[Thm.~2.3 and p.~114]{almnr06} for $\lambda = 0$ (the doubling, Theorem~\ref{thm:doubling}) and~\cite[Thm.~3.1]{tan26}."
(If `almnr` is cited nowhere else afterwards, it can stay in refs.bib unused.)

**A4. refs.bib `almnr06`:** the printed note "Thm. 2.3; not opened (paywalled), stated in akks10 and
arXiv:1711.02502" removed (done).

## 4. FLSS, J. Algebra 403 (2014) 29–47 (`flss`)

Read: §§1–5, §4 definitions. Journal numbering = preprint numbering: **Theorem 5.1 (p. 39)** "a Hadamard difference set
with u = 2^a 3^b in an abelian group with cyclic Sylow 3-subgroup ⇒ 2^a > 3^b"; its proof derives
`D = (1 − w)Y + ZP` (eq. (15)), "ρ(D) ≡ 0 (mod 3) ... since D has coefficients 0, 1 only, this implies D = PZ ... impossible
by Result 2.1". **Remark 5.2 (pp. 39–40)** extends the conclusion to every prime p | gcd(v, n) with cyclic Sylow
p-subgroup. P2's paraphrase ("the coefficients 0 and 1 force D = PZ, which is impossible") is correct.

**F1. characters.tex:189–190 (after prop:maedge).**
Now: "(the $G/P$ step of~\cite{flss})"
Fix: "(the $G/P$ step in the proof of~\cite[Thm.~5.1]{flss}, for every prime in~\cite[Rem.~5.2]{flss})"
See also P1 (Pott/Turyn) below: an earlier use of the same method, which should be credited in the same sentence.

FLSS §4 (p. 35) defines a "building set property" (cf. DJ): a character nontrivial on H × P is nonzero on exactly one
piece D_i. Not needed by P2; optional "cf." in the transfer paragraph.

refs.bib comment for flss updated (done).

## 5. FMX, JACo 43(4) (2016) 851–875 (`fmx`)

Read: §§1–2.1, 4.3, 4.6, Table 1, Table 2. Journal numbering confirmed: **Lemma 2.5** (three rational Gauss periods in
arithmetic progression θ₁ = θ₂ − t, θ₃ = θ₂ + t; sizes of I₁, I₂, I₃ and eq. (2.3):
`(I₁ − I₃)(I₁ − I₃)^(−1) = (q/t²)·1 + c·Z_N` in Q[Z_N]); **Proposition 2.6** (the CW case); **§4.3 "Examples from union
of 1-dimensional subspaces"**: q ≡ 1 (mod 3), N = (q³ − 1)/(3(q − 1)) = (q² + q + 1)/3, three periods −3, q − 3, 2q − 3
in AP with t = q, |I₁| = (q − 1)²/3, |I₂| = q − 1, |I₃| = 1; **Table 1** (§4.6, computer search, AP column). So the arXiv
fallback is not needed; refs.bib `fmx` now points to the journal version (done).

Eq. (2.3) is the signed-difference-set equation for I₁ − I₃: values in {0, ±1}, k = |I₁| + |I₃|, n = q/t², λ = c.

**NEW CREDIT X1 — §4.3 is the O35/O36 series.** With q = 3t′ + 1 a prime power (t′ = P2's t): v = 3t′² + 3t′ + 1,
k = 3t′² + 1, λ = 3t′(t′ − 1), n = q. q = 19 gives (127,109,90), q = 25 gives (217,193,168), P2's O35/O36 (N3486,
N11650), now credited as "ours ... found independently" plus Gordon's repository of 2026-11-12 (credits.tsv row
`singer-projection`; first_public.tsv: "ours"). FMX 2016 is the first source of the series (as the group-ring identity,
not named a signed difference set).
Fix (credits.tsv `singer-projection`, Known column): append "; the series $((q^2+q+1)/3,(q-1)^2/3+1,(q-1)^2/3+1-q)$,
$q\equiv1\pmod 3$, is~\cite[\S4.3 with Lemma~2.5]{fmx}"; ours column: "found independently ...". The planned §8 remark
(completeness-decisions WP1.8) cites `\cite[\S4.3, Lemma~2.5]{fmx}`. first_public.tsv for N3486, N11650: FMX, not "ours"
(the researcher decides how census.py counts a literature source that predates every repository).

**NEW CREDIT X2 — Table 1 contains O34 = (79,61,38) in Z₇₉, now "ours".** Row (p, f, N) = (23, 3, 79): periods
−7^58, 16^18, 39^3, an AP with t = 23; q = 23³, n = q/t² = 23, k = 58 + 3 = 61, λ = 38. N1164 is listed as ours
(first_public.tsv, cases.tsv). FMX 2016 has it.

**NEW CREDIT X3 — Table 1 row (11, 6, 399):** periods −37^295, 84^86, 205^18, t = 121, n = 121: (399,313,192) in Z₃₉₉
(N44153, counted as decided first by Gordon v2.0, 2026-11-12). FMX 2016 is earlier.

**X4 — the seven sets already credited to FMX** (credits.tsv row `fmx`: N9959 N11635 N22837 N24490 N36846 N47229
N70459) are confirmed row by row in Table 1: (37,3,201) → (201,169,132); (67,3,217) → (217,169,102); (61,3,291) →
(291,241,180); (79,3,301) → (301,241,162); (83,3,367) → (367,301,218); (53,3,409) → (409,361,308); (139,3,499) →
(499,397,258). `\cite[Lemma~2.5, Table~1]{fmx}` is right. But first_public.tsv says "johnson" for all seven; FMX (2016)
predates Johnson's dataset (2026-11-25).
Other AP rows of Table 1 inside Gordon's range — (19,13,2), (67,49,20), (67,49,12), (89,33,1), (93,73,48),
(219,172,108) — are cases Gordon v1.2 already decides; nothing to change.

**X5.** existence.py:53 and methods.tsv label the method "three-valued Gauss periods (FMX 2015)" → "(FMX 2016)".

## 6. Gordon, JACo 55 (2022) 109–115 (`gordon20`)

Read in full. Journal numbering has separate counters: Theorem 1 (Arasu's (352,27,2)), **Lemma 1** (G = Z_p × H,
gcd(p,|H|) = 1, m a multiplier, s minimal with m^s ≡ 1 mod exp H: the orbits under m^s are (O, h); |H| fixed orbits
(0, h); all others of size o = ord_p(m^s)), Theorem 2 (no solution of k = ao + b (1), b(b − 1) ≤ λ(|H| − 1) (2),
a·o(o − 1) ≤ λ(p − 1) (3) ⇒ no difference set), Theorems 3–5. "Lemma 1" is right (credit-checks "Other observations"
closed: the arXiv one-counter numbering differs, the journal's does not).

**G1. technical.tex:541–542.** "every sum of $D$ over a $t$-invariant set is congruent, modulo the gcd of the orbit
lengths there, to the sum over the fixed points (cf.~\cite[Lemma~1]{gordon20})" — acceptable as "cf." (Lemma 1 gives the
fixed points and equal orbit lengths; the count is eq. (1) of Thm 2). Optional: `(cf.~\cite[Lemma~1 and~(1)]{gordon20})`.
Same for descent.tex:410–411.

**G2. descent.tex:431–432 — credit.**
Now: "orbit-pair counts are in~\cite{gordon20}."
Source: Gordon, abstract and §1–2: the method is "a generalization of [Arasu's] argument", Arasu, Arch. Math. 53 (1989)
622–624 (Theorem 1 = Arasu's (352,27,2)); Thm 2's (2), (3) are the counts.
Fix: "orbit-pair counts are Arasu's~\cite{arasu89}, in general form~\cite[Thm.~2]{gordon20}." (`arasu89` added to refs.bib.)

**G3 (bib, optional).** Gordon 2022 calls his database "the La Jolla Difference Set Repository [7]" (§5; ref. [7]:
"La Jolla difference set repository. https://www.dmgordon.org/diffset (2020)"). credit-checks point 10 found that name
"nowhere"; it is the author's own name for it. `gordon-ds-db` could take that title back; not changed.

## 7. Pott, Finite Geometry and Character Theory, LNM 1601 (1995) (`pott`)

Read: preface, contents, §§1.1–1.3, 2.2–2.4, 3.3, 5.2, 6.3.

Confirmed:
- constructions.tex:151 `\cite[\S1.1]{pott}` for the RDS definition: §1.1, p. 11 (divisible difference sets, λ₁ = 0 is
  a relative difference set, N "forbidden"). Right.
- constructions.tex:172 `\cite[Thm.~2.2.12]{pott}`: Thm 2.2.12 (Bose; Elliott–Butson), p. 47: cyclic RDS
  ((q^d − 1)/(q − 1), q − 1, q^{d−1}, q^{d−2}) in GF(q^d)^×, the elements of trace 1. Right. P2's
  set needs d = 2 with q = (n + 1)² and then the projection of the forbidden subgroup to order n; that step is
  Lemma 1.1.12 (Elliott–Butson), p. 14. Suggested: `\cite[Thm.~2.2.12, Lemma~1.1.12]{pott}`.
- technical.tex:32 `see~\cite[\S5.2]{pott}` for 2 ∥ n or 3 ∥ n: §5.2 is on affine difference sets; Result 5.2.12
  (p. 125) and the paragraph after it say the corresponding planar results are Wilbrink's (and Jungnickel–Vedder).
  Acceptable; more precise: `see~\cite[p.~125, after Result~5.2.12]{pott}`.
- primeonce.tex:191 "unramified case goes back to Wilbrink, Arasu and Pott": Prop. 6.3.6 (Arasu–Pott [17], pp. 164–165)
  and the remark after it ("under this assumption [n ≡ 2 mod 4] the theorem is already in Arasu [2]"). Supported; a
  precise pointer: `\cite[Prop.~6.3.6]{pott}`.

**P0. primeonce.tex:20 (thm:modq heading) — wrong item.**
Now: `\begin{result}[{\cite[Prop.~1.2.16]{pott}}; cf.\ {\cite[\S4.2]{lander}}]`
Source: Prop. 1.2.16 (p. 25) is the rank statement (the K-rank of a group-invariant matrix is the number of characters
with χ(A) ≠ 0, and the column-space criterion). The statement of thm:modq is on **p. 160 (§6.3)**: "all characters are
from the abelian group G into a field of characteristic p ... The prime p divides the order n ... The standard equation
DD^(−1) = n + λG in Z[G] shows that at least one of the character values χ(D) or χ(D^(−1)) is 0 for non-principal
characters χ (using χ(G) = 0)." It is used in the proof of Prop. 6.3.6 (Arasu–Pott), which is P2's proof of
thm:wilbrink for signed sets (χ(D)² = χ(D) from the multiplier 2, χ(D)χ(D^(−1)) = 0).
Fix: `\begin{result}[{\cite[\S6.3, p.~160]{pott}}; cf.\ {\cite[\S4.2]{lander}}]`, and after thm:wilbrink's proof
add "Our proof follows that of~\cite[Prop.~6.3.6]{pott} (Arasu and Pott), which is Arasu's~\cite{arasu-wilbrink} for
$n\equiv2\pmod 4$." (P2 states thm:modq as published for difference sets; Pott's sentence is the published form.)

**NEW CREDIT P1 — Turyn already used the passage to G/P with the autocorrelation of the image (prop:maedge).**
Pott **Thm 2.4.11 (Turyn [167]), p. 61:** the Sylow 2-subgroup of an abelian Hadamard difference set of even order is
not cyclic. Proof: project to the cyclic S, then to S/S′; by Prop. 1.2.12 (Ma–Schmidt) the coefficients of the image are
divisible by 2^t; divide and read the coefficient of the identity of D″D″^(−1) modulo 2. That is P2's argument
(divisibility of the image on G/P from Ma's lemma, then the autocorrelation of the image modulo p), with the identity
coefficient in place of a shift g ≠ 0. P2 says "for signed difference sets we use the autocorrelation of the contraction
instead" as if this were new.
Fix (characters.tex:188–191): "The proposition is ours. Its argument is Ma's lemma followed by the passage to $G/P$
and the autocorrelation there, as in Turyn's proof that an abelian Hadamard difference set of even order has no cyclic
Sylow $2$-subgroup (\cite{turyn}; see~\cite[Thm.~2.4.11]{pott}); Feng, Leung, Schmidt and Smith use the same $G/P$ step
(\cite[proof of Thm.~5.1, Rem.~5.2]{flss}), where the coefficients $0$ and $1$ force $D = PZ$, which is impossible."
(Turyn's own theorem number in Turyn 1965 not checked here; Pott attributes it to Turyn [167].)

**NEW CREDIT P2 — rem:defect's identity and bound are Arasu–Davis–Jedwab's for Hadamard difference sets.**
Pott pp. 62–63 (before Thm 2.4.12, "a trick due to Arasu, Davis and Jedwab [5]" = `adj95`, Combinatorica 15 (1995)):
ρ(D) = p^a X + PY on G/K (Ma's lemma), w_g = |X ∩ Pg|; the identity coefficients of the images on ρ(G) and on
ρ(G)/P ((2.21), (2.22)) combine to `Σ_g (p w_g − w_g²) = u²(p − 1)/p^{2a}`, with `0 < p w_g − w_g² ≤ (p² − 1)/4` on a
varying coset, giving (2.23). With δ(C) = p^{2a}(p w − w²) this is exactly P2's `Σ_C δ(C) = (p − 1)n` and
"δ(C) is 0 or at least (p − 1)p^{2b}", for Hadamard parameters (n = u², λ = u² − u, fibres of size p^a). At u = p^a
it leaves one varying coset with w ∈ {1, p − 1}, which is thm:block's shape.
Fix (technical.tex:179 heading and :189–190):
Now (heading): `[coset defects; proved on paper; for $\lambda = 0$, $c = 1$, $n = p^{2r}$: Arasu and Ma~{\cite[Thm.~3.1]{arasu-ma01}}]`
Fix: `[coset defects; proved on paper; for Hadamard difference sets Arasu, Davis and Jedwab~{\cite{adj95}}, see {\cite[(2.21)--(2.23)]{pott}}; for $\lambda = 0$, $c = 1$, $n = p^{2r}$: Arasu and Ma~{\cite[Thm.~3.1]{arasu-ma01}}]`
Now (text): "The identity is in~\cite[(4.2)--(4.3)]{he-wu} and~\cite[Lemma~5.2]{gordon} in another form; general $c$ and
$\lambda$ are ours."
Fix: "The identity and the bound are Arasu, Davis and Jedwab's for Hadamard difference sets~\cite{adj95} (see~\cite[pp.~62--63]{pott}),
and the identity is in~\cite[(4.2)--(4.3)]{he-wu} and~\cite[Lemma~5.2]{gordon} in another form; the form for every
$(v,k,\lambda)$ and every fibre size is ours."
technical.tex:238, now "The divisibility is Ma's~\cite{ma-thesis,ma-schmidt}; the block structure is ours." →
"The divisibility is Ma's~\cite{ma-thesis,ma-schmidt}, and the count that leaves one coset is that of
Remark~\ref{rem:defect} (Arasu, Davis and Jedwab for Hadamard difference sets); the block structure for signed
difference sets is ours."
(adj95 itself was not read; its content is from Pott's account. adj95 added to refs.bib with Crossref data.)

**P3 — rule B (prop:blockB), credit-checks point 7.** Pott's Thm 2.4.12 (ADJ, pp. 63–64) uses several projections
G → G/H_i (one per complement H_i), locates in each the cosets that carry the defect and counts that different
projections cannot share them, to bound the rank of K. That is the same kind of argument as rule B (each map's defect on
one owner fibre; fibres own distinct maps; count). Statement and setting differ (rank of K for Hadamard sets vs. ≥ |V|
maps with r_i = 1). Verdict: rule B is not folklore in Pott, but a "cf." is owed. technical.tex:318 area / after
prop:blockB: "The four propositions are ours; the counting over several projections is that of~\cite[Thm.~2.4.12]{pott}
(Arasu, Davis and Jedwab~\cite{adj95})."

**P4 (optional).** Ma's lemma and its generalization are stated in Pott as Cor. 1.2.14 ("Ma's Lemma [124]", p. 23;
[124] = Ma, Linear Algebra Appl. 69 (1985) 213–230) and Prop. 1.2.12 (Ma–Schmidt, p. 22); rem:ma-general's form
z = p^b X₁ + P X₂ is Cor. 1.2.14. Pott notes the lemma "has been (at least implicitly) known before Ma has used it".
thm:ma and rem:ma-general could add "see~\cite[Cor.~1.2.14, Prop.~1.2.12]{pott}". Turyn's self-conjugacy step is
Pott's Lemma 1.2.15 (p. 24), optional "see" for thm:turyn.

**P5 (related to rem:fold, not a fix).** Pott Lemma 3.3.1 (Mullin–Stanton, p. 96): an (m, 2, k, λ) RDS E + Fi in
G × {1, i} extending D exists iff D = E ∪ F with (E − F)(E − F)^(−1) = k, the λ = 0 signed set E − F. Like ALMNR
Thm 2.1, this is the relative-difference-set form of the fold's map; the fold for difference sets was not found in Pott.

## 8. Lander, Symmetric Designs (1983), partial (`lander`)

The six pages are front matter only: the LMS Lecture Note Series list (nos. 1–74), the title page, the imprint
(CUP 1983, reissued 2008, ISBN 978-0-521-28693-0), the dedication and a blank page. No text of the book. Nothing can be
checked: not §4.4, not thm:rigid's question (whether the rigid image for λ > 0 is stated), not Thms 4.17, 4.33, 5.3, 5.6,
5.10, Lemmas 4.35, 4.36, Table 6-1, §4.2. Bib entry (LMS LNS 74, CUP 1983) matches the title page. Still for the user:
Lander §4.4 (pp. 147–174).

---

## refs.bib changes made

- `fmx`: @misc arXiv preprint → @article, Feng, Tao and Momihara, Koji and Xiang, Qing, JACo 43(4) 851–875 (2016),
  doi 10.1007/s10801-016-0664-z (PDF metadata and Crossref).
- `almnr06`: note "Thm. 2.3; not opened (paywalled), stated in akks10 and arXiv:1711.02502" removed (it printed).
- `dillon85`: number 1 (Crossref).
- `flss`: the comment "check the theorem number in the journal version" replaced by the confirmed numbers.
- New, not yet cited: `adj95` (Arasu, Davis, Jedwab, Combinatorica 15(3) (1995) 311–317, doi 10.1007/BF01299738) and
  `arasu89` (Arasu, Arch. Math. 53(6) (1989) 622–624, doi 10.1007/BF01199823), both from Crossref.
- Checked and unchanged: `davis-jedwab`, `gordon20`, `pott`, `lander`, `flss` fields.

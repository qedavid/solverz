# P2 preliminaries: the five \todo statements (refuter, 2026-11-26)

## Summary

| # | Statement | Verdict | One line |
|---|-----------|---------|----------|
| 3 | `thm:planar` (C60) | FIX, false as written | Missing hypothesis "2 is a multiplier" (Lean `h2`: 2 ≡ p^f mod exp G for p \| d − 1); counterexample (13, 4, 1) = {0,1,3,9} ⊂ Z_13, j = 4. "Order d" should be order d − 1. Neither Hall 1947 nor Wilbrink 1985 states this; it is ours. |
| 4 | converse in `thm:pds` (C68 D) | FIX, false as written | Needs D(0) = 0 and λ ≡ v − 2 (mod 4) (Lean `h0`, `h4`); counterexample Paley (7, 6, −1): minus set {3,5,6} is skew. HRS Thm 4 / HCG Lemma 3.1 are the forward λ − μ = −1 construction; the converse is ours; part 1 (λ' − μ = 2) is He–Wu's Thm 5.3 computation. |
| 2 | `thm:halving` (C26, C37, C74) | FIX | Must be over a quotient H with fibre c; halved k' = (k+λ)/4, λ' = λ/2, but the support bound is Σ\|Z\| ≤ k/2, Σ\|Z\| ≡ s/2 (mod 2), not Lemma contraction's Σ\|Z\| ≤ k' (fails: (16, 6, 2) in Z_4 × Z_4, c = 4). Sources are λ = 0, c = 1; Tan Thm 4.23 does not halve. |
| 1 | `thm:leungschmidt` (C56, C72) | FIX | LS Thms A, B are decompositions only; the bound p(p−1)n ≤ (m/p)(p²−1) and the n = p nonexistence are ours. C72's t-certificate implies p² ∤ F(p²w, n) (Thm A with F_u = p); C56's t-hypotheses are always satisfiable (CRT), so its result is unconditional. |
| 5 | positivity in `thm:ramified` (C92) | FIX | The condition used is n1 = q^{E−1} r^e > v + λ − 2\|s\| (Menon on G ∓ D), not Miller's n1/gcd(n1, v) > λ; Arasu–Xiang (via Arasu–Seberry Thm 12) is λ = 0 with an M-function condition. |

Scripts: `scratch/refuter/p2-todos/halving_check.py`, `planar_check.py`, `pds_check.py`.
Overall verdict (end of file): REFUTED as drafted; all five fixable, the Lean claims stand.


Target: `papers/P2/sections/preliminaries.tex`, the five statements marked `\todo`. For each: the
source's exact statement, the step to SDS, the project claim's (Lean) form, verdict OK / FIX /
UNCLEAR, and replacement LaTeX in the file's style (additive notation, `[x]` for group elements,
`% Cn` comments). Sources read: project library `scratch/library/text/papers/` (main folder).

## 1. Theorem `thm:leungschmidt` (lines 140-149): FIX

**Source** (Leung, Schmidt 2005, DCC 36, library L54, Section 3). Both theorems are *decomposition*
theorems; neither states a bound on n nor a nonexistence result.

- Def. 2.6: for m = Π p_i^{c_i}, F(m, n) = Π p_i^{b_i} is the least multiple of rad(m) such that for
  every prime p_i | m and prime q | n: (a) q = p_i and (p_i, b_i) ≠ (2, 1), or (b) b_i = c_i, or
  (c) q ≠ p_i and q^{ord_{m_q}(q)} ≢ 1 (mod p_i^{b_i+1}), where m_q = Π_{p_i ≠ q} p_i if m is odd
  or q = 2, and 4 Π_{p_i ≠ 2, q} p_i otherwise.
- **Thm A.** G = ⟨a⟩ × H abelian, u = o(a) and w = exp H coprime, n coprime to w, D ∈ Z[G] with
  |χ(D)|² = n for every χ with χ(a) a primitive u-th root of unity. Let F_u = gcd(u, F(uw, n)) and
  A ≤ ⟨a⟩ of order F_u. Then D = g D_A + Σ_i ⟨a^{u/p_i}⟩ x_i with g ∈ G, D_A ∈ Z[A × H],
  x_i ∈ Z[G], p_1..p_r the primes of u.
- **Thm B.** Same setting, p an odd prime divisor of u, m(q) the largest divisor of uw prime to pq.
  If (i) p² ∤ F(uw, n), (ii) ord_p(q) = p − 1 and (iii) gcd(ord_{m(q)}(q), p − 1) = 1 for every
  prime q ≠ p of n, then with B ≤ ⟨a⟩ of order F_u/p, t a primitive root mod p and a_p of order p:
  D = h D_B Σ_{i=1}^{p−1} ((−1)^ℓ g)^i a_p^{t^i} + Σ_i ⟨a^{u/p_i}⟩ x_i, g, h ∈ G, o(g) | p − 1,
  ℓ ∈ {0,1}, D_B ∈ Z[B × H].
- Step to SDS: every nontrivial character of an SDS (or of its contraction to a quotient) has
  |χ|² = n, so the character hypothesis holds; nothing else is needed.

**Findings.**

1a. Part 1 of the current text attributes to Thm A a bound p(p − 1)n ≤ (m/p)(p² − 1) under "an
admissible inertia element (as in Thm A)". Thm A has no inertia element and no bound. The bound is the
project's own count (C72 A3; `Confinement.lean`, `mul_le_of_confined`; C72's corrected credit:
"the A3 count (cf. Arasu–Ma 2001 Thm 3.1): ours"). Only the confinement step (A2) is Thm A.

1b. C72's certificate implies Thm A's hypothesis. `ConfineCert` (`Confinement.lean` l. 756-777)
asks t ≡ 1 (mod m/p), t ≢ 1 (mod m) ((t−1)b0 = m/p), and t ≡ r^e (mod m/r^a) for each prime r | n.
For q | n, q ≠ p (so q ∤ m as gcd(n, w) = 1): q^e ≡ 1 (mod pw), q^e ≢ 1 (mod p²), so with
o = ord_{p·rad w}(q) | e also q^o ≢ 1 (mod p²): condition (c) with b_p = 1. For q = p, (a) holds (p
odd). Hence p² ∤ F(p²w, n), F_u = p, and Thm A with ⟨a⟩ = Z_{p²}, H = Z_w gives D = g D_A + P x
with D_A supported on the subgroup pZ_m: off g + pZ_m, D is constant on the cosets of P. This is
C72's A2, as the module doc of `Confinement.lean` says.

1c. Side remark (not a paper error): Thm A's proof gets one shift for all levels from Result 2.5
(= Arasu–Ma 1998 Lemma 1, needs gcd(|H|, n) = 1 and t in the decomposition group mod exp G), so
C72's uniformity subset check (`uniform`, `hsub`) is an extra hypothesis of the Lean route, not of
the mathematics. The results section must state the bound with the Lean's hypotheses (including
the subset check) or say it is stronger than needed.

1d. The bound needs D itself ±1-valued on G = Z_m (`mul_le_of_confined` takes
`hf1 : f h = -1 ∨ f h = 0 ∨ f h = 1`; `not_hasSDS_of_confineRow` concludes `¬ HasSDS (ZMod m) k lam`).
C72's title line "(or a row that contracts to it)" is not what the Lean proves; the paper's
"G = Z_m" is right. The p = 2 form (`ConfinementTwo.lean`, F = 4, t ≡ 5 mod 2^a) is separate.

1e. Part 2 (n = p): Thm B gives only the decomposition; the nonexistence is C56's own argument
(C56 corrected credit: "signed form at n = p: ours"). Its hypothesis on t is vacuous: by CRT take t
a primitive root mod p with t ≡ 1 (mod e); then t^{p−1} ≡ 1 (mod pe) and t − 1 is a unit mod p
(p ≥ 3), so every hypothesis of `false_of_inertia` (`InertiaDescent.lean` l. 604-608: `hte`,
`htm`, `htw`, `hgen`) is met. The Lean result is unconditional in t: for odd primes p ≠ e no
integer function on Z_{pe} has autocorrelation p[g = 0] + μ, so no SDS with n = p has a quotient
Z_{pe} (equivalently pe | exp G). Thm B applies here with ⟨a⟩ = Z_p, H = Z_e: F(pe, p) = pe,
F_u = p, (i) holds, (ii)-(iii) are vacuous, B = 0, D_B ∈ Z[Z_e].

**Replacement** for lines 140-149 (the theorem as the source states it; the two consequences
marked as ours, to be stated with their Lean hypotheses in the results section):

```latex
\begin{theorem}[Leung and Schmidt~{\cite[Thms.~A, B]{leung-schmidt}}]\label{thm:leungschmidt} % C56, C72
Let $G = \langle a\rangle\oplus H$ with $u = o(a)$ and $w = \exp H$ coprime, $P_1,\dots,P_r$ the subgroups of
prime order of $\langle a\rangle$, $n$ prime to $w$, and $D\in\mathbb{Z}[G]$ with $|\chi(D)|^2 = n$ for every
character $\chi$ with $\chi(a)$ a primitive $u$-th root of unity. Let $F_u = \gcd(u, F(uw,n))$ with $F$ as
in~\cite[Def.~2.6]{leung-schmidt}.
\begin{enumerate}
\item There are $g\in G$, $D_A\in\mathbb{Z}[A\oplus H]$ for the subgroup $A\le\langle a\rangle$ of order $F_u$,
  and $X_i\in\mathbb{Z}[G]$ with $D = [g]D_A + \sum_i P_iX_i$.
\item Let $p$ be an odd prime dividing $u$, and for each prime $q\mid n$ let $m(q)$ be the largest divisor of
  $uw$ prime to $pq$. If $p^2\nmid F(uw,n)$, and $\operatorname{ord}_p(q) = p-1$ and
  $\gcd(\operatorname{ord}_{m(q)}(q),p-1)=1$ for every prime $q\neq p$ dividing $n$, then
  \[ D = [h]D_B\sum_{i=1}^{p-1}(-1)^{\ell i}[ig + t^ia_p] + \sum_i P_iX_i \]
  for some $g,h\in G$ with $o(g)\mid p-1$, $\ell\in\{0,1\}$, $D_B\in\mathbb{Z}[B\oplus H]$ for the subgroup
  $B\le\langle a\rangle$ of order $F_u/p$, and $X_i\in\mathbb{Z}[G]$; here $t$ is a primitive root modulo $p$
  and $a_p$ has order $p$.
\end{enumerate}
\end{theorem}

The hypothesis on $\chi$ holds for a signed difference set and for each of its contractions. We use
the theorem twice. On $\mathbb{Z}_m$, $m = p^2w$ with $p$ odd and $\gcd(n,w)=1$: if some $t\equiv 1\pmod{m/p}$,
$t\not\equiv 1\pmod m$, lies in the decomposition group modulo $m$ of every prime divisor of $n$, then
$p^2\nmid F(m,n)$, and part~1 makes a translate of $D$ constant on the cosets of the subgroup of order $p$
outside $p\mathbb{Z}_m$; the bound $p(p-1)n\le (m/p)(p^2-1)$ we derive from this is
Theorem~\ref{thm:confinement}. For $n = p$ and a quotient $\mathbb{Z}_{pe}$, $e\neq p$ an odd prime, part~2
applies with $\langle a\rangle = \mathbb{Z}_p$, $H = \mathbb{Z}_e$ and $B = 0$; that no such signed
difference set exists is Theorem~\ref{thm:inertia}.
```

(`thm:confinement`, `thm:inertia`: whatever labels the results section gives C72 and C56. If
Thm B's formula is not needed in the paper, part 2 can shrink to "Thm B: under (i)-(iii), D_A in
part 1 factors through a Gauss-sum-like element over the subgroup of order p".)

## 2. Theorem `thm:halving` (lines 169-174): FIX

**Sources** (all for weighing matrices, λ = 0, and for D itself on a cyclic group, c = 1).

- Arasu 1998, Australas. J. Combin. 18 (L1085), **Thm 4**: if a WC(p^a m, p^{2b} u²) exists, p prime,
  (p, m) = (p, u) = 1, and p^f ≡ −1 (mod m) for some f, then (i) p = 2 and b = 1, and (ii) a
  WC(2^{a−1} m, u²) exists. Proof: Ma gives P − N = 2X_1 + QX_2, so the image of P − N in
  G/⟨h⟩ (o(h) = 2) has coefficients 0, ±2 and half of it is the WC. No (1 + u)Z + (1 − u)T form.
- Schmidt, Smith 2013 (L11), **Lemma 6.2**: only for CW(v, 36), v = 2^a 3^b: Dh = (1 − g)X + (1 + g)Y,
  X with coefficients 0, ±1 on distinct ⟨g⟩-cosets, ρ(Y) a CW(24, 9) (after a translate; ρ(Y) a
  CW(v/2, 9) in the proof). The general decomposition is in the proof, not the statement. Their Y
  is the paper's Z, their X the paper's T.
- Tan 2018 (L4): **Thm 4.22** (CW(60, 36)) uses "[35, Lem. 6.2]" outside its stated range
  (60 ≠ 2^a 3^b) to get S = (1 − g)X + (1 + g)Y with ρ(Y) a CW(30, 9); **Thm 4.23** (no CW(60, 36))
  argues by Weil numbers and does not use the halving. Cite "proof of Thm 4.22" only.

**What the claims use.** C26 (c = 1: Z an SDS (v/2, (k + λ)/4, λ/2); general c: parity), C37 (a)
(G = Z_2 × K: Z an SDS ((k + λ)/4, λ/2), T an SDS ((k − λ)/4, 0) on K, disjoint supports), C74 (H)
(`Halving.exists_halved`, `Halving.lean` l. 258-267: on H = Z_{2r} × K with fibre c, Z = W/2 on
Z_r × K has |Z| ≤ c, ΣZ = ±s/2, 4ΣZ² = k + λ(2c − 1), 2·(autocorrelation off 0) = λc, Σ|Z| ≤ K' with
K' ≡ s/2 (mod 2) and k < 2K' + 4). So for general c the halved data are k' = (k + λ)/4,
λ' = λ/2, n' = n/4, s' = s/2, fibre c (|H/⟨u⟩| = |H|/2, v/2 points): ΣZ² = k' + λ'(c − 1) and
correlation λ'c, as the current text says.

**Findings.**

2a. "satisfies the equations of Lemma `lem:contraction` for the halved parameters" is false for the
lemma's last condition when c > 1: Σ|Z| ≤ k' with k' − Σ|Z| even does not follow, only Σ|Z| ≤ k/2
and Σ|Z| ≡ s/2 (mod 2) (what `exists_halved` proves). Exact input: the (16, 6, 2) difference set
D = {(0,0), (0,1), (0,2), (1,0), (2,1), (3,2)} in Z_4 × Z_4, H = Z_4 via (x, y) ↦ x (c = 4), a =
(3, 1, 1, 1), even mod 2 on ⟨2⟩-cosets (Ma at p = 2, 4 | n); Z = (2, 1) on Z_2 has ΣZ² = 5 =
k' + λ'(c − 1), correlation 4 = λ'c, ΣZ = 3 = s/2, but Σ|Z| = 3 > k' = 2 and k' − Σ|Z| odd.
Script `scratch/refuter/p2-todos/halving_check.py`. At c = 1 the condition holds (Z is an SDS).

2b. The current text puts the hypothesis on "the contraction of D along G → G/⟨u⟩" (fibre 2) and
writes D = (1 + [u])Z + (1 − [u])T in Z[G]: that is only the c = 1 case. C74 (H) halves the
contraction a to a quotient H with u ∈ H, fibre c; the decomposition is a = (1 + [u])Z + (1 − [u])T
in Z[H]. The statement should be over H.

2c. Credit: the sources give λ = 0, c = 1, cyclic G (Arasu: the halved WC; Schmidt–Smith: the
decomposition). λ ≠ 0 (C37's corrected credit), general c and the parity (C26: "not found in
print"; C74: "the halving and the join: ours") are the project's; the theorem's attribution should
say so ("for weighing matrices").

2d. Check of the halved data at c = 1 against C26: (v/2, (k + λ)/4, λ/2), n' = n/4, s'² = s²/4 =
k' + λ'(v/2 − 1): consistent. 4 | k + λ and 2 | λ follow from evenness (4ΣZ² = k + λ(2c − 1),
2·corr = λc at c = 1); in general 2 | λc and 4 | k + λ(2c − 1).

**Replacement** for lines 169-174:

```latex
\begin{theorem}[for weighing matrices: Arasu~{\cite[Thm.~4]{arasu98}}; Schmidt and Smith~{\cite[proof of Lemma~6.2]{schmidt-smith}}; {\cite[proof of Thm.~4.22]{tan}}]\label{thm:halving} % C26, C37, C74
Let $D$ be a signed difference set with parameters $(v,k,\lambda)$ on $G$, $a$ its contraction to a quotient $H$
with fibres of size $c$, and $u\in H$ of order $2$ with $a(h+u)\equiv a(h)\pmod 2$ for all $h$ (by
Theorem~\ref{thm:ma} with $p=2$, $b=1$ when $H=\mathbb{Z}_{2^j}\times K$ and $u$ is the element of order $2$ of
$\mathbb{Z}_{2^j}$). Then $a = (1+[u])Z + (1-[u])T$ with $Z,T\in\mathbb{Z}[H]$. The contraction $\bar Z$ of $Z$ to
$H/\langle u\rangle$, half the contraction of $D$, satisfies, with $k' = (k+\lambda)/4$ and $\lambda' = \lambda/2$,
\[
  |\bar Z(h)|\le c,\quad \sum_h \bar Z(h) = \tfrac{s}{2},\quad \sum_h \bar Z(h)^2 = k'+\lambda'(c-1),\quad
  \sum_h \bar Z(h)\bar Z(h+g) = \lambda'c\ (g\neq 0),
\]
and $\sum_h|\bar Z(h)|\le k/2$ with $\sum_h|\bar Z(h)|\equiv s/2\pmod 2$. If $c=1$, $\bar Z$ is a signed difference set
with parameters $(v/2,k',\lambda')$; if moreover $G=\langle u\rangle\oplus K$, then $D(x)=Z(x)+T(x)$ and
$D(x+u)=Z(x)-T(x)$ for $x\in K$, where $Z,T$ restricted to $K$ have disjoint supports and $T$ is a signed difference
set with parameters $(v/2,(k-\lambda)/4,0)$ on $K$.
\end{theorem}
The sources treat $\lambda=0$ and $c=1$; the signed form and general $c$ are ours.
```


Note to 2: in the replacement, "where $Z,T$ restricted to $K$" means: choosing $Z,T$ supported on $K$ (the decomposition is not unique); say so in the final text.

## 3. Theorem `thm:planar` (lines 190-194): FIX (the statement as written is false)

**Sources.** Hall 1947 (L312) and Wilbrink 1985 (L873/L1513) have no text in the library (Hall is
paywalled); I read them through Baumert 1971 (`books/Baumert_1971_Cyclic_Difference_Sets.txt`,
§IV Thm 4.3 and Cor. 4.4), Jungnickel–Pott 1999 (`books/Pott_et_al_1999_...txt`, Cor. 5.7,
Thms 8.1-8.3) and Pott 1995 (Result 5.2.12 and the remark after it). What they attribute:

- Hall 1947: every divisor of the order n of a planar abelian DS is a multiplier (J–P Cor. 5.7);
  Thm 4.3 (stated by Mann 1952, "used but not explicitly stated by Hall"): multipliers t1..t4 with
  t1 − t2 ≡ t3 − t4 (mod v) force (t1 − t2)(t1 − t3) ≡ 0 (mod v); with 1, 2, 3 (Evans–Mann 1951,
  Baumert Cor. 4.4) no planar DS has n ≡ 0 (mod 6). This is the "multipliers 2 and 3" statement.
- Wilbrink 1985 (with Jungnickel–Vedder 1984): planar abelian DS of order n: n even ⇒ n ∈ {2, 4}
  or 8 | n (J–P Thm 8.2); 3 | n ⇒ n = 3 or 9 | n (J–P Thm 8.3); both from Wilbrink's identity
  for p ‖ n with p a multiplier fixing D (J–P Thm 8.1).

Neither source states "2^j of order 3 without nonzero fixed points and 3 ∤ d ⇒ nonexistence".
That statement is C60's own (corrected credit: "the SDS transfer: ours"); its proof is the Hall–Mann
counting (Baumert Thm 4.3's idea with 0 in place of a multiplier).

**Findings.**

3a. Missing hypothesis: the current text never says 2 is a multiplier of Z. The Lean theorem
(`PlanarZeros.lean` l. 84-92, `IsSDS.false_of_planarZeros`) assumes `h2`: for every prime p | d − 1,
2x = p^f x on G (so C9 makes 2 a multiplier fixing a translate Z'). Without it the statement is false.
Exact input: Z = {0, 1, 3, 9} ⊂ Z_13, the (13, 4, 1) planar set: d = 4, 1_Z has autocorrelation
3[g = 0] + 1, j = 4 gives x ↦ 16x = 3x of order 3 with no nonzero fixed point, 3 ∤ 4; Z exists.
(2 is no multiplier: 2 ∉ ⟨3⟩ mod 13.) Script `scratch/refuter/p2-todos/planar_check.py`.

3b. "planar difference set of order d (1_Z has autocorrelation (d − 1)[g = 0] + 1)" contradicts
itself: that autocorrelation is a (v, d, 1) set of order n = d − 1 (v = d² − d + 1). The Lean uses
d = |Z| = v − k with d(d − 1) = v − 1 and d ≥ 2 (`hd`, `hd2`, `hd3 : ¬ 3 ∣ d`).

3c. The Lean's form is narrower than Hall's: for even d − 1, Hall's multiplier theorem makes 2 a
multiplier with no condition on the odd primes of d − 1, but `h2` asks 2 ≡ p^f for them too. The
paper must state `h2` (what is proved), optionally remarking that 2 | d − 1 would suffice by Hall.

3d. Range check (no counterexample to the fixed statement): for the known planar sets with 2 a
multiplier and 3 ∤ d ((21, 5, 1), (273, 17, 1)) every 2^j of order 3 has nonzero fixed points
(gcd(2^j − 1, v) = 3), so the hypotheses fail as they must; (7, 3, 1) and (73, 9, 1) have 3 | d.

**Replacement** for lines 190-194:

```latex
\begin{theorem}\label{thm:planar} % C60
Let $Z\subseteq G$ be a planar difference set with $|Z| = d\ge 2$, so that $1_Z$ has autocorrelation $(d-1)[g=0]+1$
and $v = d^2-d+1$, and suppose $2\equiv p^{f_p}\pmod{\exp G}$ for every prime $p\mid d-1$. If some $x\mapsto 2^jx$ has
order $3$ on $G$ without nonzero fixed points and $3\nmid d$, then $Z$ does not exist.
\end{theorem}
By Theorem~\ref{thm:mcfarland} a translate $Z'$ of $Z$ is fixed by $x\mapsto 2x$, hence permuted by $x\mapsto 2^jx$ in
orbits of sizes $1$ and $3$ with $0$ the only fixed point; $3\nmid d$ puts $0$ in $Z'$, and for $x\in Z'\setminus\{0\}$ the
pairs $(0,x)$ and $(x,2x)$ give the difference $x$ twice. This is the counting of Hall~\cite{hall47} and
Mann~\cite[Thm.~4.3]{baumert}; the results in print for planar sets with multipliers $2$ and $3$ ($6\nmid n$, Hall and
Evans--Mann, \cite[Cor.~4.4]{baumert}) and for $2\| n$ or $3\| n$ (Wilbrink~\cite{wilbrink}; see~\cite[\S5.2]{pott}) are
different statements. Zero sets of signed difference sets that are planar go back to Wallis and
Whiteman~\cite{wallis-whiteman}.
```

(If the paper wants Hall's weaker hypothesis, it needs a new Lean statement; the current one
proves only the congruence form.)

## 4. The converse in Theorem `thm:pds` (lines 196-201): FIX (the converse as written is false)

**Sources.**

- Hollon, Rangaswamy, Setlur 2019, J. Algebr. Comb. 50 (L3373), **Thm 4**: for a (v, k, λ, μ) PDS D in
  abelian G (1 ∉ D, D = D^(−1) used via DD^(−1) = D²), S = D − (G − D) + 1 has side lobes
  v + 4(μ − k) − 2 off D and v + 4(λ − k) + 2 on D; if μ − λ = 1, one side lobe: S is an SDS
  (v, v − 1, v + 4(μ − k) − 2). Forward direction only.
- He, Chen, Ge 2024 (L2), **Lemma 3.1**: a regular (v, k, λ, μ) PDS D' (D' = D'^(−1), 0 ∉ D') with
  λ − μ = −1 gives the SDS P − N, P = D', N = G − P − 0_G, with parameters (v, v − 1, v − 4k + 4μ − 2).
  Forward only. (Lemma 3.2 there: such abelian PDS are Paley or (243, 22, 1, 2), (243, 220, 199, 200).)
- He, Wu (L3) **Thm 5.3**: one PCP-type P with λ_P − μ_P = 2; its proof is the computation
  (P − 0)(P − 0)^(−1) = (k_P − μ_P + 1) + μ_P G, i.e. part 1 of `thm:pds` (C11) for that P.

No source states the converse; C68's credit calls D1 "the converse of He–Chen–Ge Lemma 3.1".

**What the Lean proves** (`FullWeight.lean`): for an SDS (v, v − 1, λ) with `h0 : D 0 = 0`,
`autocorr_eq` (l. 111): λ = v − 2 − 4t + 2e(g) + 2e(−g) + 4N(g) for g ≠ 0 (t = |E|,
N(g) = #{x ∈ E : x + g ∈ E}); with `h4 : 4 ∣ λ − v + 2`, `e_neg` (l. 151): E = −E, and `e_add_N`
(l. 163): 4(e(g) + N(g)) = λ − v + 2 + 4t. Neither assumes v odd (only `parity`, D2, does). So E is a
PDS (v, t, μ − 1, μ) with μ = t + (λ − v + 2)/4.

**Findings.**

4a. Two hypotheses are missing from "if k = v − 1, the set where D = −1 is a PDS with λ' − μ = −1":
(i) the normalization D(0) = 0 (`h0`), (ii) λ ≡ v − 2 (mod 4) (`h4`). Exact inputs
(`scratch/refuter/p2-todos/pds_check.py`): the Paley SDS (7, 6, −1), D = Legendre symbol mod 7,
D(0) = 0: E = {3, 5, 6}, −E = {1, 2, 4} ≠ E, no PDS (here λ − v + 2 = −6 ≡ 2 mod 4); same for p = 11.
The Paley SDS (13, 12, −1) translated by 1 (D(x) = (x + 1 | 13), zero at 12): minus set not
symmetric, no PDS. With both hypotheses, p = 13, 17 give the Paley PDS (13, 6, 2, 3), (17, 8, 3, 4).

4b. When λ − v + 2 ≡ 2 (mod 4) and v is odd, `autocorr_eq` gives e(g) + e(−g) = 1 for g ≠ 0 and
N constant: E is a skew difference set (v, (v − 1)/2, (λ − v + 4t)/4), as in (7, 6, −1). For v even,
an involution g gives 4(e(g) + N(g)) = λ − v + 2 + 4t, so (ii) is automatic. (Hand derivation from
`autocorr_eq`; not in Lean, not needed by the paper.)

4c. Attribution of part 1: HRS Thm 4 and HCG Lemma 3.1 are the λ' − μ = −1, k = v − 1 construction
P − (G − P − [0]), not P − [0] with λ' − μ = 2. The latter is He–Wu's computation in the proof of
Thm 5.3. The converse inverts the HRS/HCG construction, which the current text never states.

**Replacement** for lines 196-201:

```latex
\begin{theorem}[{\cite[proof of Thm.~5.3]{he-wu}}; Hollon, Rangaswamy and Setlur~{\cite[Thm.~4]{hrs}}; {\cite[Lemma~3.1]{hcg}}]\label{thm:pds} % C11, C68 (D)
Let $P$ be a partial difference set in $G$ with $P = P^{(-1)}$, $0\notin P$ and parameters $(v,k_P,\lambda',\mu)$.
\begin{enumerate}
\item If $\lambda'-\mu = 2$, then $P-[0]$ is a signed difference set with parameters $(v,k_P+1,\mu)$.
\item If $\lambda'-\mu = -1$, then $P-(G-P-[0])$ is a signed difference set with parameters $(v,v-1,v-4k_P+4\mu-2)$.
\end{enumerate}
Conversely, let $D$ be a signed difference set with parameters $(v,v-1,\lambda)$ and $D(0)=0$, and $E$ the set where
$D=-1$. If $\lambda\equiv v-2\pmod 4$, then $E=E^{(-1)}$ and $E$ is a partial difference set with parameters
$(v,|E|,\mu-1,\mu)$, $\mu = |E|+(\lambda-v+2)/4$; so is $G-E-[0]$, and $D$ is the set of part~2 built from it.
\end{theorem}
Part~1 is the computation in~\cite[Thm.~5.3]{he-wu}, part~2 is~\cite[Thm.~4]{hrs} and~\cite[Lemma~3.1]{hcg}; the
converse is ours. Without $\lambda\equiv v-2\pmod 4$ it fails: for the Paley set $(7,6,-1)$ the set $E$ is skew.
```

## 5. The positivity condition in Theorem `thm:ramified` (lines 110-114): FIX

**Sources.**

- Miller, arXiv:2511.10231 (L5), **Thm 7**: D an abelian (v, k, λ) *difference set*, t prime to v,
  n1 | n such that every prime p | n1 is (1) self-conjugate mod v* or (2) t ≡ p^{j_p}
  (mod v*/p^{ν_p(v*)}). If n1/gcd(n1, v) > λ **or** gcd(v, M̃(n·gcd(n1, v)/n1, k·gcd(n1, v)/n1)) = 1,
  then t is a multiplier. The "positivity condition" is n1/gcd(n1, v) > λ (Menon's argument: by
  Lemma 4 there, X = D^(t)D^(−1) − λG is a point mass iff X ∈ N[G]; coefficients ≥ −λ). Proof omitted
  ("similar to [4, Thm 3.1]").
- Arasu–Xiang 1995 (L97): paywalled, not read. As quoted in Arasu–Seberry 1998, Australas. J.
  Combin. 17 (L13), **Thm 12**: R ∈ Z[G] with RR^(−1) = a ≠ 0 (so λ = 0), k1 | a, a1 = gcd(v, k1),
  k2 = k1/a1; a prime p_i | v* is replaced by any f_i ≡ p_i (mod u), v* = p_i^r u; if each q_i^{f} ≡ t
  or ≡ −1 (mod v*) and gcd(v, M(k2)) = 1, t is a multiplier. That is the ramified exemption with an
  M-function condition, no positivity condition, and only λ = 0.

**What the Lean proves** (`MultiplierRam.lean`). `RM.pow_dvd_cross_ram` (l. 347-352): for any
a : G → Z with autocorrelation n[g = 0] + μ, n = q^E n', q ∤ n', |G| = qv', q ∤ v', t prime to |G|,
t ≡ q^f (mod v'): q^{E−1} | W(g), W = a^(t)a^(−1) − μG. `RMHyps` (l. 700-708) adds an optional second
prime q2 ≠ q, q2 ∤ v, t ≡ q2^{f2} modulo every cyclic factor (so mod exp G), n = q^{E−1}·q2^{E2}·m,
and the positivity condition
  **v − 2s + λ < n1 := q^{E−1}·q2^{E2}**, with s² = k + λ(v − 1) (either root; the conclusion is
  for the translate of D or −D with sum s).
Then t is a multiplier (`exists_multiplier_of_dvd`, l. 527-534, with L = 0: |a| ≤ 1,
c²v − 2cs + μ < n1(L + 1)) and fixes a translate (`exists_translate_fixed_of_mult`, l. 679, one t
at a time). The source of v − 2s + λ: F = G − D has coefficients in {0, 1, 2} and
FF^(−1) = n + (v − 2s + λ)G, and F^(t)F^(−1) − (v − 2s + λ)G = W; Menon's argument needs n1 > v − 2s + λ.

**Findings.**

5a. The current text defers to "the positivity condition of [miller, Thm 7]", which is n1/gcd(n1, v)
> λ for 0/1 difference sets; for an SDS the condition actually used is n1 > v + λ − 2|s| (choose the
sign of D). They differ: e.g. for a difference set read as an SDS (s = k) it gives v + λ − 2k, the
complement's λ, not λ. The C92 form must be stated.

5b. With n1 = q^E r^e (r ∤ v), q ‖ v: n1/gcd(n1, v) = q^{E−1} r^e, so the Lean's n1 is Miller's
n1/gcd(n1, v); Miller's alternative M̃ condition and his self-conjugacy exemption (1) are not used by
C92 and should not be implied.

5c. Arasu–Xiang (via Arasu–Seberry Thm 12) is for RR^(−1) = a (λ = 0) and uses gcd(v, M(k2)) = 1,
not positivity; cite it for the ramified exemption only. The paper's refs.bib has no
Arasu–Seberry entry; the AX paper itself is unread (paywalled).

5d. Minor: "n = q^E n′" should say q ∤ n′ (`hn'`); "with a fixed translate" holds for each t
separately (`exists_translate_fixed_of_mult`), not for all such t at once; the current wording
"a multiplier of D with a fixed translate" is right if read per t.

**Replacement** for lines 110-114:

```latex
\begin{theorem}[for difference sets Miller~{\cite[Thm.~7]{miller}}; for $\lambda=0$ Arasu and Xiang~\cite{arasu-xiang}]\label{thm:ramified} % C92
Let $D$ be a signed difference set on $G$ with $|G| = qv'$, $q$ a prime, $q\nmid v'$, $n = q^En'$ with $E\ge 1$ and
$q\nmid n'$, and $t$ prime to $v$ with $t\equiv q^f\pmod{v'}$. Then $q^{E-1}$ divides every coefficient of
$D^{(t)}D^{(-1)}-\lambda G$. Let $n_1 = q^{E-1}r^e$, where $e=0$ or $r\neq q$ is a prime with $r\nmid v$, $r^e\mid n'$ and
$t\equiv r^{f'}\pmod{\exp G}$. If
\[
  n_1 > v+\lambda-2|s|,
\]
then $t$ is a multiplier of $D$ and some translate of $D$ is fixed by $t$.
\end{theorem}
The condition comes from Menon's argument applied to $G\mp D$, whose coefficients lie in $\{0,1,2\}$ and whose
autocorrelation is $n+(v+\lambda\mp 2s)G$; for difference sets Miller's condition $n_1/\gcd(n_1,v)>\lambda$ is the same
argument applied to $D$ itself.
```

## Literature

Opened (project library, main folder `scratch/library/text/`): Leung–Schmidt 2005 (L54, Def. 2.6,
Thms A, B, Result 2.5); Arasu 1998 (L1085, Thm 4); Schmidt–Smith 2013 (L11, Lemma 6.2); Tan 2018 (L4,
Thms 4.22, 4.23); Miller 2025 (L5, Lemma 4, Thm 7); Arasu–Seberry 1998 (L13, Thm 12, quoting
Arasu–Xiang); Hollon–Rangaswamy–Setlur 2019 (L3373, Thm 4); He–Chen–Ge 2024 (L2, Lemmas 3.1, 3.2);
He–Wu (L3, Thm 5.3); books: Baumert 1971 (§IV Thm 4.3, Cor. 4.4), Jungnickel–Pott in Pott et al.
1999 (Cor. 5.7, Thms 8.1-8.3), Pott 1995 (Result 5.2.12 and remark).
Not read (no text in the library): Hall 1947 (L312, paywalled), Wilbrink 1985 (L873/L1513),
Arasu–Xiang 1995 (L97, paywalled); their content above is as the secondary sources state it.
Web search 2026-11-26, "Hall 1947 cyclic projective planes multiplier 2 fixed line planar
difference set 2 and 3 theorem": no statement of the C60 form found; nothing used from it.

## Verdict

REFUTED as drafted: items 3 and 4 are false as written (counterexamples (13, 4, 1) with j = 4, and
the Paley SDS (7, 6, −1)); item 2's "equations of Lemma `lem:contraction`" fails at c = 4 for the
(16, 6, 2) set; items 1 and 5 attribute to the sources statements they do not contain. Every
item is FIX with the replacement above; the Lean theorems behind C56, C60, C68 (D), C72, C74, C92
are not affected (each fix states what the Lean already proves).

Addendum to 1e: `scratch/refuter/p2-todos/inertia_t_check.py` builds the CRT witness t (primitive
root mod p, t ≡ 1 mod e) and w = (t − 1)^{-1} mod p for all 240 ordered pairs of distinct odd primes
p, e < 60; every hypothesis of `false_of_inertia` holds for each pair (0 failures).

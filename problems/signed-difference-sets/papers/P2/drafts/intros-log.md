# §3 opening paragraphs (decision 41), 2026-11-29

Edits in `sections/results.tex`, uncommitted. No numbered statement, hypothesis or Lean citation touched; no typed counts
(each intro points to Table `tab:overview`). Build `latexmk -outdir=build/intros`: no undefined references, no warnings,
the same 37 over/underfull boxes as before; 46 pages.

| Unit | Status |
| --- | --- |
| §3 opening | tightened: the overview table lists the criteria "in the order of the subsections" (so the intros can say "Table~\ref{tab:overview}" without row ranges) |
| 3.1 Counting on the support | new intro (replaces "The simplest criteria count pairs of points by their values.") |
| Full weight | rewritten (was one sentence) |
| 3.2 A prime dividing n once | extended: obstruction, idea, what it buys |
| 3.3 Characters of p-group quotients | new intro |
| Quotients of exponent 2, 3 and 4 | kept (already says the idea) |
| 3.4 Field descent | new intro (had none) |
| 3.5 Self-conjugacy and Ma's lemma | new intro |
| The box bound | lead sentence added |
| Ma with self-conjugate moduli (no heading) | kept ("Theorems … combine over coprime moduli.") |
| Rigid images | new intro (had none) |
| Halving | new intro (had none) |
| The divided contraction | tightened (now says which contraction is divisible) |
| Coset types and blocks | new intro (opened with a remark) |
| 3.6 Multipliers | extended: what the point-mass step buys |
| Orbits of a multiplier | kept |
| 3.7 Lines | extended: what the criteria buy; last sentence shortened |
| 3.8 Channels and joins | rewritten: obstruction, idea, what it buys |
| Joins | lead sentence added |

## Texts

**§3 opening, first sentence.** Table~\ref{tab:overview} lists the criteria in the order of the subsections, with the shape
of their hypotheses, the cases each settles, its example and its Lean name.

**3.1.** A signed difference set takes only the values $0$ and $\pm1$, and its autocorrelation is $\lambda$ at every
$g\neq0$. The criteria of this subsection count the pairs $(x,x+g)$ by the values at their two ends. For $v$ odd and
$\lambda$ even, parity forces the zeros to cover every difference (Theorem~\ref{thm:parity}); the nonnegativity of $1-D$
bounds the minus points (Theorem~\ref{thm:complement}); and for $k = v-1$ and $\lambda\equiv v-2\pmod 4$ the minus set is a
partial difference set (Theorem~\ref{thm:pdsconverse}). They settle cases with few zeros or with large $s$
(Table~\ref{tab:overview}).

**Full weight.** For $k = v-1$ the zero set is a single point, and the minus set $E$ determines $D$; expanding $DD^{(-1)}$
gives a converse of Theorem~\ref{thm:pds} and Remark~\ref{rem:pds}. For $v$ odd and $\lambda\equiv v-2\pmod 4$, so that
$\lambda$ is odd and Theorem~\ref{thm:parity} does not apply, a parity count on $E$ restricts $|E|$
(Corollary~\ref{cor:fullweight}).

**3.2** (after the existing first sentence). There the classical tools give little: McFarland's multiplier theorem needs
$\gcd(v,n) = 1$ (Theorem~\ref{thm:mcfarland}), and the congruences of Turyn and Ma give nothing at $p$ unless $p^2\mid n$
(Theorems~\ref{thm:turyn} and~\ref{thm:ma}). The idea is to cut $D$ into slices along $\mathbb{Z}_p$ and compare them in
characteristic $p$, where $p^2\nmid n$ makes the products of their Fourier transforms vanish (Theorem~\ref{thm:slice}). Of
its consequences, rule P excludes every case with $v = pw$ and $3\le w\le p-2$, and rules W and R restrict the slices for a
search (Table~\ref{tab:overview}).

**3.3.** On a quotient of order $p^t$ and exponent $p^J$ the character values of the contraction lie in
$\mathbb{Z}[\zeta_{p^J}]$ and have absolute value squared $n$, so the factorization of $n$ in that ring restricts them.
Fourier inversion, \eqref{eq:inversion} below, turns the restriction into a condition on $s$ or on the quotient: at the
ramified prime $p$ a congruence for $s$ (Theorem~\ref{thm:sylow}); on $\mathbb{Z}_3^r$, when $n$ is a prime
$\equiv1\pmod 3$ times the square of a product of primes $\equiv2\pmod 3$, a bound on $r$ (Theorem~\ref{thm:cube}); and on
quotients of exponent $2$, $3$ or $4$ a finite list of choices (Theorem~\ref{thm:smallexp}). The tests use only the
parameters and the quotient, with no search over coset sums (Table~\ref{tab:overview}).

**3.4.** On a cyclic quotient $\mathbb{Z}_u$ the character values of the contraction have absolute value squared $n$, while
its values are bounded by the fibre size $c$; Schmidt's field descent turns this into the bound $\phi(u)\,n\le uFc^2$
(Theorem~\ref{thm:fbound}). The criteria of this subsection relate the character values at $z$ and at $tz$ for suitable
$t$: multipliers (Theorem~\ref{thm:unram}), an element of an inertia group (Theorem~\ref{thm:inertia}), or a twist checked
level by level (Theorem~\ref{thm:confinement}). In the first the character values become those of the restriction to a
subgroup of order $F$, in the last the function becomes constant on the cosets of a subgroup of order $p$ outside
$p\mathbb{Z}_u$, and Parseval or a count of pairs bounds $n$; in the inertia theorem no integer function on
$\mathbb{Z}_{pe}$ survives at $n = p$ (Table~\ref{tab:overview}).

**3.5.** When $p^2\mid n$ for a prime $p$ that is self-conjugate modulo the exponent of a quotient, or of its part prime to
$p$, the coset sums on that quotient are congruent modulo a power of $p$: all of them by Turyn's theorem
(Theorem~\ref{thm:turyn}), those along the subgroup $P$ of order $p$ by Ma's lemma (Theorem~\ref{thm:ma}). A signed
difference set fails to exist when no coset sums meet these congruences together with their moments
(Lemma~\ref{lem:contraction}) and the box $|a|\le c$. The criteria of this subsection test this in turn: by a variance
bound in the box, by combining coprime moduli, by the rigid shape at $n = q^2$, by halving at $p = 2$, by dividing the
coset sums by $p$, and by counting the cosets of $P$ on which they vary (Table~\ref{tab:overview}).

**The box bound** (lead). The first test asks whether coset sums that are congruent modulo $q$ can have the moments of
Lemma~\ref{lem:contraction} and still lie in the box $|a|\le c$.

**Rigid images.** When $n = q^2$ and every prime of $q$ is self-conjugate, Turyn's theorem makes the coset sums constant
modulo $q$. Their moments then leave a single shape, constant except at one point, and the searches start from it.

**Halving.** When Ma's lemma applies to $G$ itself with $p = 2$ and $b = 1$, it gives $D(x+h)\equiv D(x)\pmod 2$ for the
element $h$ of order $2$. The contraction along $h$ then takes only the values $0$ and $\pm2$, and half of it is a signed
difference set on $G/\langle h\rangle$, with smaller parameters.

**The divided contraction.** When Ma's lemma applies with $b\ge1$, the contraction one level down, to $H/P$, is divisible
by $p$. Its quotient by $p$ is again a vector with known moments, and the tests ask whether such a vector exists.

**Coset types and blocks.** The last criteria of this subsection ask on how many cosets of $P$ the coset sums can vary.
Each such coset costs a fixed share of a total of $(p-1)\,n$, which bounds their number; at $n = p^{2a}$ a single coset
varies, and it carries a fixed shape.

**3.6** (after equation `eq:complement`). The point-mass lemma below takes this step once, for $n_1>v-2s+\lambda$; so the
multiplier theorems of this subsection apply when $s$ is large. A translate of $D$ is then fixed by $t$, and the orbits of
$t$ restrict $D$ further (Table~\ref{tab:overview}).

**3.7** (replaces the last sentence). The criteria of this subsection use all of them together (the tomography rows of
Table~\ref{tab:overview}). The first is the following identity, which recovers a function on $\mathbb{Z}_p^r$ from its sums
along hyperplanes.

**3.8.** A contraction to a quotient sees only the characters of $G$ that are trivial on the kernel. A character of a
subgroup, extended to $G$, twists the contraction to the quotient by that subgroup; the twisted contraction is a
\emph{channel}, and it sees characters that the contraction misses; its autocorrelation is $n[g=0]$
(Remark~\ref{rem:tan}). Tan's theorem gives multipliers for channels. The criteria of this subsection use them to fix the
shape of a contraction (Theorems~\ref{thm:signedam} and~\ref{thm:dichotomy}) or reassemble a contraction from several
channels, the joins; a case dies when no shape they leave fits (Table~\ref{tab:overview}).

**Joins** (lead). Several channels together determine a contraction: over an elementary abelian $2$-group, Fourier
inversion recovers the contraction from its channels, and each channel is restricted on its own.

## Sources of the claims

Each claim is proved or cited in §3 or §2: 3.1 by Thms. parity, complement, pdsconverse and the text after complement
("they bite when $s>0$ is large"); 3.2 by Thms. mcfarland, turyn, ma (statements), the slice lemma's proof and
Cor. ruleP; 3.3 by the proofs of Thms. sylow, cube, smallexp; 3.4 by Thm. fbound and the proofs of unram, inertia,
confinement; 3.5 by Thms. turyn, ma, Lemma contraction, Rem. defect, Thm. block; 3.6 by Lemma pointmass; 3.8 by Rem. tan
and eq. join.

If statements move (`sec3-structure.md`), these intros name them and need a line each: 3.1 (pdsconverse), 3.4
(confinement), 3.5 ("counting the cosets of $P$"), 3.8 (signedam, dichotomy).

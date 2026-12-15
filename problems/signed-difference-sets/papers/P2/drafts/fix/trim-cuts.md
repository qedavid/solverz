# Text cut in the trim pass (2026-12-02), kept for the record

## Section 5: the written-out proof of Wilbrink's theorem

```
\begin{proof}
By Corollary~\ref{thm:mcfarland} we may replace $D$ by a translate with $D^{(2)} = D$. Let $\mathbb{F}$ and
$\mathfrak p$ be as above for $p = 2$ and $H = G$, let $\psi\colon G\to\mathbb{F}^\times$ be a nontrivial character,
and put $A = \psi(D)$ and $B = \psi(D^{(-1)})$. Squaring is additive on $\mathbb{F}$, and $D(x)^2\equiv D(x)\pmod2$, so
\[
  A^2 = \sum_xD(x)\,\psi(2x) = \psi(D^{(2)}) = A ,
\]
and likewise $B^2 = B$. So $A$ and $B$ lie in $\{0,1\}$, and $AB = 0$ by Corollary~\ref{thm:modq}.

Let $\chi$ be the complex character with reduction $\psi$. If $A = B = 0$, then by~\eqref{eq:lift} both $\chi(D)$
and $\overline{\chi(D)}$ lie in $\mathfrak p$, so $n = \chi(D)\overline{\chi(D)}$ lies in $\mathfrak p^2$ and
$4\mid n$, which is excluded. Hence $A+B = 1$ for every
$\psi\neq1$, while $A+B = 2s = 0$ for $\psi = 1$. Since $v$ is odd, $G-1$ has the same values under all $\psi$, and
therefore
\[
  D+D^{(-1)}\equiv G-1\pmod 2 .
\]
So for every $g\neq0$ exactly one of $D(g)$ and $D(-g)$ is nonzero. Counting the nonzero coefficients gives
$k = (v-1)/2$ if $D(0) = 0$ and $k = (v+1)/2$ otherwise.
\end{proof}

The proof follows that of~\cite[Prop.~6.3.6]{pott} for difference sets, which for $n\equiv2\pmod 4$ is
Arasu's~\cite{arasu-wilbrink}; Wilbrink~\cite{wilbrink} treated planar difference sets.


```

## Section 6: the proof of the chain form of the field descent bound

```
\begin{proof}
The argument is that of~\cite[Thm.~2.2.8]{schmidt-lnm}, one step for each $i$. Let $X = \chi(a)$ for the
character $\chi$ with $\chi(1) = \zeta_u$, and suppose that $\zeta_u^jX\in\mathbb{Q}(\zeta_{d_i})$ for some $j$, as
holds for $i = 0$. For every prime $q\mid n$ the automorphism $\sigma_t$ of~(c) fixes the prime ideals above $q$
and acts on $\mathbb{Q}(\zeta_{d_i})$ as $\sigma\colon\zeta_{d_i}\mapsto\zeta_{d_i}^{1+d_{i+1}}$. So
\[
  \sigma(\zeta_u^jX) = \eta\,\zeta_u^jX
\]
for a root of unity $\eta$, by Result~\ref{res:selfconjvalue}. Condition~(a) gives $\eta^{p_i} = 1$, so
$\eta = \zeta/\sigma(\zeta)$ for a $d_i$-th root of unity $\zeta$, and $\zeta\zeta_u^jX$ is fixed by $\sigma$, that
is, it lies in $\mathbb{Q}(\zeta_{d_{i+1}})$.

After $r$ steps the translate $Y = [j]\,a$ has $\chi(Y) = \zeta_u^jX\in\mathbb{Q}(\zeta_F)$ for some $j$, and then
every character of order $u$ has its value on $Y$ in $\mathbb{Q}(\zeta_F)$. By~(b) every $t = 1+Fj'$ is prime to
$u$, and $\sigma_t$ fixes $\mathbb{Q}(\zeta_F)$. So Lemma~\ref{lem:descentbound} applies to $Y$, with
$\mu = \lambda c$.
\end{proof}
```

## Section 4: hypotheses now stated once as setting (M)

```
\begin{corollary}[Ma's lemma for coset sums]\label{thm:ma} % C21
Let $D$ be a signed difference set in $G$, $p$ a prime with $p^{2b}\mid n$, and $H = \mathbb{Z}_{p^j}\times K$ a
quotient of $G$ with fibres of size $c$, where $j\ge1$, $p\nmid|K|$ and $p$ is self-conjugate modulo $\exp K$ ($K$ may
be trivial). Let $u$ generate the subgroup $P$ of order $p$ of $H$. 
```

## Section 3: the second instance of the complement bounds

```
 In the same way there is
none with parameters $(54,52,16)$ in $\mathbb{Z}_3\times\mathbb{Z}_{18}$ or in $\mathbb{Z}_3^2\times\mathbb{Z}_6$: for
$s = 30$ we get $k_- = 11$ and $\mu' = 10$, and~\eqref{eq:comp1} reads $110\le 53\cdot2$.
```

## Section 3: the written-out proof of the one-zero proposition

```
\begin{proof}
Such a $D$ has one zero, and for $n\equiv1\pmod4$ it is symmetric up to a translate~\cite[Thm.~2.1 and \S2, remark~(ii)]{dgs71}, so we may assume
$D(0) = 0$ and $D^{(-1)} = D$. Its minus points then form a partial difference set~\cite{ajmp}, whose eigenvalues have
integral multiplicities. In terms of $D$, every $\chi(D)$ is real, so $\chi(D) = \pm\sqrt n$ for $\chi\neq\chi_0$
by~\eqref{eq:sdschar}. If $m_\pm$ is the number of $\chi\neq\chi_0$ with $\chi(D) = \pm\sqrt n$, then Fourier
inversion at $0$ gives
\[
  s+(m_+-m_-)\sqrt n = \sum_\chi\chi(D) = v\,D(0) = 0 .
\]
If $s\neq0$, then $\sqrt n$ is rational, hence an integer $m$, and $m$ divides $s$.
\end{proof}
```

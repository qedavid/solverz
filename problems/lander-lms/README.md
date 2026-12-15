# Lander's conjecture, the open case p = 2

Is there an abelian difference set whose order is a power of 2 and whose Sylow 2-subgroup is cyclic? Leung, Ma and
Schmidt (2010) reduced this case of Lander's conjecture to one family and left it open for every t ≥ 3.
**Status:** open; finite ranges settled in exploration (reviewed, not yet in Lean), see Working on it.

## Solutions
None yet.

## Problem
A (v, k, λ) difference set in a finite abelian group G of order v is a k-subset D such that every g ≠ 0 is a
difference a − b of elements of D in exactly λ ways; n = k − λ is its order. Lander conjectured that if a prime p
divides both n and v, the Sylow p-subgroup of G is not cyclic; Leung, Ma and Schmidt (Des. Codes Cryptogr. 56 (2010)
79–84, Thm 1.3) prove it for n = 2^b and 3^b except in a few families. For p = 2 what is left is n = 4^t with Sylow
2-subgroup ℤ₂: (i) v ≡ λ ≡ 2 (mod 4), and (ii) (9·2^(2t−1) − 2, 3·2^(2t−1), 2^(2t−1)); t ≤ 2 is settled by tables.
After complementing, both are one family: λ = 2m with m ∣ 4^t − 1, k = 4^t + 2m, v = 2w with
w = 4^(t−1)(4^t − 1)/m + 4^t + m, which is odd; m = 4^t − 1 is the complement of (ii), m = 1 are the biplanes
(λ = 2). The reduction is LMS's Lemma 3.5 and complementation (checked in [../signed-difference-sets](../signed-difference-sets/README.md), review R114).
**Goal:** for every t ≥ 3 and every m ∣ 4^t − 1, no abelian group of order v contains a (v, 4^t + 2m, 2m) difference
set; Lean `LanderLms.Goal`, pending the user's approval. Module find: each member (t, m) is an Instance in
[instances.csv](instances.csv), `none` once no abelian group of its order has one (to be filled from the finite
ranges below).

## Literature
- Leung, Ma, Schmidt, "On Lander's conjecture for difference sets whose order is a power of 2 or 3", Des. Codes
  Cryptogr. 56 (2010) 79–84 ([preprint](https://personal.ntu.edu.sg/bernhard/Publications/pub/lander23.pdf)):
  Thm 1.3; Remark 3.8: "it seems difficult to prove this for all t".
- Gordon et al. 2020 ([arXiv:2007.07292](https://arxiv.org/abs/2007.07292)): no biplane (m = 1) for t ≤ 15, cyclic
  groups only.
- Gordon, La Jolla Difference Set Repository: every member with t ≤ 4 listed "No"; family (ii) also t = 6, 7
  (Lander 4.27). Baumert–Gordon (t = 3, cyclic, k ≤ 150); Dickey–Hughes (λ = 2, k ≤ 5000), as quoted by
  Osifodunrin, not opened.
- Aschbacher 1971, Lemma 4.1(iv) (fixed points of a biplane automorphism; the idea of Lemma S); Kantor 1969, Lemma 9.5
  (a sub-biplane's size); both seen through Alavi, Daneshkhah, Praeger, arXiv:2004.04535.
- Searched 2026-11-30 (round 1, ../signed-difference-sets R114) and 2026-12-04 (web, reviews R133 to R136): no source for t ≥ 8
  beyond these, and no claim that the case is solved.

## Working on it
State: [state.md](state.md) (the current work; it may hold unchecked proposals).
Kind: prove. Modules: find. Estimate: the goal for every t hinges on a new idea (even fibres for difference sets,
open problem 2 of ../signed-difference-sets's paper P2); single members close by computation and need Lean certificates (the multiplier
2 and its common centre, rigid character values, coset searches), feasible for small t; ranges resting on large
number searches (to 2^37) stay computed, not formal.
Origin: rounds 1 and 2 ran in [../signed-difference-sets](../signed-difference-sets/README.md) (reviews R94, R114, R133 to R136); their notes were copied
into this problem's scratch at setup.

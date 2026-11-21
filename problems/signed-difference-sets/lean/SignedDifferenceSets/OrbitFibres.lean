module

public import SignedDifferenceSets.FibreRules
public import SignedDifferenceSets.IndexQ
public import SignedDifferenceSets.LiftSearch
public import SignedDifferenceSets.MultiplierPartial

/-!
# Orbit fibres: R73's rules 1 and 2 (orbit-count lift, value sets one level up)

Let `D` be an SDS on `G = Grp ms` with `n = k − λ = q²` prime to `v`, `K = Grp es` and
`H = Grp ds` quotients (`ρ : G → K`, `κ : K → H`, `ψ = κ ∘ ρ`), every prime of `q`
self-conjugate on `H`. C9 (`IsSDS.exists_translate_fixed'`) gives a translate `D'` fixed by every
multiplier `t` (`t ≡ p^f` on every factor for each prime `p ∣ q`, `MultOk`), with `Σ D' = s ≥ 0`.
Its coset sums on `H` are rigid, `b + ε q [h₀]` (`FibreBlock.IsSDS.rigid_fibres`), `h₀` fixed by
the multipliers. Write `Y` for its coset sums on `K`. Over `h ∈ H` the fibre has sum
`b + ε q [h = h₀]`, square sum `fsq h = Σ_{κ y = h} Y(y)²` and weight `fwt h = Σ_{ψ x = h} |D' x|`;
a multiplier maps the fibre over `h` onto the one over `t h` keeping all three. So with the
classes of `H` (`Cls`: a representative, its members `t · rep`, the `K`-points over it in groups,
the `G`-points over a group in blocks `t · head` on which `D'` is constant and which spread equally
over the group's `K`-points), `Σ_cls |cls| (fsq, fwt)(rep) = (q² + λ c', k)` (C3 on `K`; `|D'|`
adds to `k`). The tables are bit sets: a group's (value, weight) (`gMask`), a fibre's
(sum, squares, weight) (`fibMask`), the knapsack's (squares, weight) over the classes
(`knapsack`), each state at a linear index, so only exact index arithmetic is used; for each sign
`ε` and fixed point `h₀` (`jobOk`) the bit of `(q² + λ c', k)` is clear. Weights enter with the
factor `f ∈ {0, 1}`. Rule 1 is `K = G` (`c' = 1`), rule 2 a `K` one level above `H`. The mechanism
for `λ = 0`, case by case: Arasu–Gordon–Zhang 2021 (arXiv 1908.08447).
-/

@[expose] public section

namespace SignedDifferenceSets

namespace OrbitFibres

open OrbitSearch LiftSearch CosetSearch

/-! ### Bit sets with linear indices -/

/-- `m` shifted by `δ`: left for `δ ≥ 0`, right otherwise. -/
def shiftZ (m : ℕ) (δ : ℤ) : ℕ := if 0 ≤ δ then m <<< δ.toNat else m >>> (-δ).toNat

/-- Bit `z ≥ 0` of `m` is set. -/
def BitAt (m : ℕ) (z : ℤ) : Prop := 0 ≤ z ∧ m.testBit z.toNat = true

theorem bitAt_shiftZ {m : ℕ} {z δ : ℤ} (h : BitAt m z) (h0 : 0 ≤ z + δ) :
    BitAt (shiftZ m δ) (z + δ) := by
  obtain ⟨hz, hb⟩ := h
  refine ⟨h0, ?_⟩
  unfold shiftZ
  split_ifs with hδ
  · have e : (z + δ).toNat - δ.toNat = z.toNat := by omega
    rw [Nat.testBit_shiftLeft, e, hb, Bool.and_true, decide_eq_true_eq]
    omega
  · have e : (-δ).toNat + (z + δ).toNat = z.toNat := by omega
    rw [Nat.testBit_shiftRight, e, hb]

theorem bitAt_or_left {a b : ℕ} {z : ℤ} (h : BitAt a z) : BitAt (a ||| b) z :=
  ⟨h.1, by rw [Nat.testBit_lor, h.2, Bool.true_or]⟩

theorem bitAt_or_right {a b : ℕ} {z : ℤ} (h : BitAt b z) : BitAt (a ||| b) z :=
  ⟨h.1, by rw [Nat.testBit_lor, h.2, Bool.or_true]⟩

theorem bitAt_extract {m base : ℕ} {z : ℤ} {L : ℕ} (h : BitAt m ((base : ℤ) + z)) (hz : 0 ≤ z)
    (hL : z < L) : BitAt ((m >>> base) % 2 ^ L) z := by
  refine ⟨hz, ?_⟩
  have e : base + z.toNat = ((base : ℤ) + z).toNat := by omega
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, e, h.2, Bool.and_true, decide_eq_true_eq]
  omega

theorem bitAt_mask {m L : ℕ} {z : ℤ} (h : BitAt m z) (hL : z < L) :
    BitAt (m &&& (2 ^ L - 1)) z := by
  have h1 := h.1
  refine ⟨h1, ?_⟩
  rw [Nat.testBit_land, h.2, Nat.testBit_two_pow_sub_one, Bool.true_and, decide_eq_true_eq]
  omega

theorem bitAt_one_shift (z : ℕ) : BitAt (1 <<< z) (z : ℤ) :=
  ⟨by positivity, by simp [Nat.testBit_shiftLeft]⟩

theorem bitAt_foldl_or {α : Type} (X : α → ℕ) {z : ℤ} :
    ∀ (l : List α) (r : ℕ), (BitAt r z ∨ ∃ a ∈ l, BitAt (X a) z) →
      BitAt (l.foldl (fun r a => r ||| X a) r) z
  | [], _, h => h.resolve_right (by simp)
  | a :: l, r, h => by
    refine bitAt_foldl_or X l _ ?_
    rcases h with h | ⟨a', ha', h⟩
    · exact Or.inl (bitAt_or_left h)
    · rcases List.mem_cons.1 ha' with rfl | ha'
      · exact Or.inl (bitAt_or_right h)
      · exact Or.inr ⟨a', ha', h⟩

/-- The set bits `lo + i`, `i < 2^d`, of `m`, by halving. -/
def bitsOf : ℕ → ℕ → ℕ → List ℕ
  | 0, m, lo => if m % 2 = 1 then [lo] else []
  | d + 1, m, lo =>
    if m = 0 then [] else bitsOf d (m % 2 ^ 2 ^ d) lo ++ bitsOf d (m >>> 2 ^ d) (lo + 2 ^ d)

theorem mem_bitsOf : ∀ (d m lo i : ℕ), i < 2 ^ d → m.testBit i = true → lo + i ∈ bitsOf d m lo
  | 0, m, lo, i, hi, hb => by
    obtain rfl : i = 0 := by simpa using hi
    rw [Nat.testBit_zero, decide_eq_true_eq] at hb
    simp [bitsOf, hb]
  | d + 1, m, lo, i, hi, hb => by
    have hm : m ≠ 0 := by
      rintro rfl
      simp at hb
    simp only [bitsOf, hm, ↓reduceIte, List.mem_append]
    by_cases hid : i < 2 ^ d
    · left
      refine mem_bitsOf d _ lo i hid ?_
      rw [Nat.testBit_mod_two_pow, hb, Bool.and_true, decide_eq_true_eq]
      exact hid
    · right
      have h2 : i - 2 ^ d < 2 ^ d := by rw [pow_succ] at hi; omega
      have := mem_bitsOf d (m >>> 2 ^ d) (lo + 2 ^ d) (i - 2 ^ d) h2 (by
        rw [Nat.testBit_shiftRight, Nat.add_sub_cancel' (by omega)]
        exact hb)
      rwa [add_assoc, Nat.add_sub_cancel' (by omega)] at this

/-- A depth for `bitsOf` that covers every set bit of `m`. -/
def bitDepth (m : ℕ) : ℕ := m.log2.log2 + 1

theorem lt_log2_of_testBit {m w : ℕ} (h : m.testBit w = true) : w < m.log2 + 1 := by
  by_contra hw
  have hlt : m < 2 ^ w :=
    Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [Nat.testBit_lt_two_pow hlt] at h
  exact absurd h (by simp)

theorem lt_two_pow_bitDepth {m i : ℕ} (h : m.testBit i = true) : i < 2 ^ bitDepth m := by
  have h1 := lt_log2_of_testBit h
  have h2 : m.log2 < 2 ^ (m.log2.log2 + 1) := Nat.lt_log2_self
  unfold bitDepth
  omega

/-- `m` shifted by `δ + n w` for every set bit `w` of `wm`, joined. -/
def spreadZ (m : ℕ) (δ : ℤ) (n wm : ℕ) : ℕ :=
  (bitsOf (bitDepth wm) wm 0).foldl (fun r w => r ||| shiftZ m (δ + ((n * w : ℕ) : ℤ))) 0

theorem bitAt_spreadZ {m : ℕ} {z δ : ℤ} {n wm w : ℕ} (h : BitAt m z) (hw : wm.testBit w = true)
    (h0 : 0 ≤ z + (δ + ((n * w : ℕ) : ℤ))) :
    BitAt (spreadZ m δ n wm) (z + (δ + ((n * w : ℕ) : ℤ))) :=
  bitAt_foldl_or (fun w => shiftZ m (δ + ((n * w : ℕ) : ℤ))) _ 0 (Or.inr ⟨w, by
    simpa using mem_bitsOf _ wm 0 w (lt_two_pow_bitDepth hw) hw, bitAt_shiftZ h h0⟩)

/-! ### The certificate -/

/-- A point with a multiplier `t` and its exponents (one per prime of `q`). -/
abbrev Entry := ℕ × ℕ × List ℕ

/-- The points of a block. -/
def pts (B : List Entry) : List ℕ := B.map Prod.fst

/-- An M-class of `H`: its representative, its members `t · rep`, and over the representative
the `K`-points in groups, each with its `G`-points in blocks `t · head`. -/
structure Cls where
  rep : ℕ
  mem : List Entry
  groups : List (List ℕ × List (List Entry))

/-- No repeats, with the seen numbers as bits. -/
def nodupBits : List ℕ → ℕ → Bool
  | [], _ => true
  | x :: l, seen => !seen.testBit x && nodupBits l (seen ||| 1 <<< x)

theorem nodup_of_nodupBits : ∀ (l : List ℕ) (seen : ℕ), nodupBits l seen = true →
    l.Nodup ∧ ∀ x ∈ l, seen.testBit x = false
  | [], _, _ => ⟨List.nodup_nil, by simp⟩
  | x :: l, seen, h => by
    simp only [nodupBits, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hl, hy⟩ := nodup_of_nodupBits l _ h.2
    have hy' : ∀ y ∈ l, y ≠ x ∧ seen.testBit y = false := fun y hy0 => by
      have := hy y hy0
      rw [Nat.testBit_lor, Bool.or_eq_false_iff] at this
      refine ⟨fun e => ?_, this.1⟩
      subst e
      have h2 := this.2
      simp [Nat.testBit_shiftLeft] at h2
    refine ⟨List.nodup_cons.2 ⟨fun hx => (hy' x hx).1 rfl, hl⟩, fun y hy0 => ?_⟩
    rcases List.mem_cons.1 hy0 with rfl | hy0
    · exact h.1
    · exact (hy' y hy0).2

/-- `t` is a multiplier: prime to `v`, `≡ p^f` on every factor for each listed prime `p`. -/
def MultOk (v : ℕ) (ms qs : List ℕ) (t : ℕ) (fs : List ℕ) : Bool :=
  Nat.gcd t v == 1 && fs.length == qs.length &&
    (qs.zip fs).all fun p => ms.all fun m => t % m == p.1 ^ p.2 % m

/-- Each point of the block is `t · head` for a multiplier `t`. -/
def blockOk (v : ℕ) (ms qs : List ℕ) (addG : ℕ → ℕ → ℕ) : List Entry → Bool
  | [] => true
  | e₀ :: es => es.all fun e => MultOk v ms qs e.2.1 e.2.2 && mulIdx addG e₀.1 e.2.1 e.2.1 == e.1

/-- A block's points over the group's first `K`-point. -/
def blockC (kI : ℕ → ℕ) (kp : List ℕ) (B : List Entry) : ℕ :=
  ((pts B).filter fun x => kI x == kp.headD 0).length

/-- A group: distinct points `< v` over its `K`-points, `c2` over each; each block spreads
equally over the `K`-points and is an orbit piece `t · head`. -/
def groupOk (v : ℕ) (ms qs : List ℕ) (addG : ℕ → ℕ → ℕ) (kI : ℕ → ℕ) (c2 : ℕ)
    (g : List ℕ × List (List Entry)) : Bool :=
  !g.1.isEmpty && nodupBits g.1 0 && nodupBits (g.2.map pts).flatten 0 &&
    (g.2.map pts).flatten.all (fun x => decide (x < v) && g.1.contains (kI x)) &&
    g.1.all (fun y => ((g.2.map pts).flatten.filter fun x => kI x == y).length == c2) &&
    g.2.all (fun B => g.1.all fun y =>
      ((pts B).filter fun x => kI x == y).length == blockC kI g.1 B) &&
    g.2.all (blockOk v ms qs addG)

/-- A class: members `t · rep`; its groups' `K`-points are the `cK` points over `rep`. -/
def classOk (v NH NK : ℕ) (ms qs : List ℕ) (addG addH : ℕ → ℕ → ℕ) (kI hK : ℕ → ℕ)
    (c2 cK : ℕ) (cl : Cls) : Bool :=
  decide (cl.rep < NH) &&
    cl.mem.all (fun e => MultOk v ms qs e.2.1 e.2.2 && mulIdx addH cl.rep e.2.1 e.2.1 == e.1) &&
    nodupBits (cl.groups.map Prod.fst).flatten 0 &&
    (cl.groups.map Prod.fst).flatten.all (fun y => decide (y < NK) && hK y == cl.rep) &&
    (cl.groups.map Prod.fst).flatten.length == cK &&
    cl.groups.all (groupOk v ms qs addG kI c2)

/-- The classes' members are the numbers `< NH`, each once. -/
def partitionOk (NH : ℕ) (classes : List Cls) : Bool :=
  nodupBits (classes.map fun cl => pts cl.mem).flatten 0 &&
    (classes.map fun cl => pts cl.mem).flatten.all (· < NH) &&
    (classes.map fun cl => pts cl.mem).flatten.length == NH

/-! ### The tables -/

/-- The offset of a group's values: its blocks' points over one `K`-point. -/
def gOff (kI : ℕ → ℕ) (kp : List ℕ) (bl : List (List Entry)) : ℕ := (bl.map (blockC kI kp)).sum

/-- One block more: value `d ∈ {−1, 0, 1}` moves the index by `d c Wg + |d| |B| f`. -/
def gStepB (kI : ℕ → ℕ) (kp : List ℕ) (Wg f : ℕ) (G : ℕ) (B : List Entry) : ℕ :=
  G ||| shiftZ G ((blockC kI kp B * Wg + B.length * f : ℕ) : ℤ) |||
    shiftZ G (-((blockC kI kp B * Wg : ℕ) : ℤ) + ((B.length * f : ℕ) : ℤ))

/-- A group's (value, weight) set, index `(y + gOff) Wg + w f`. -/
def gMask (kI : ℕ → ℕ) (kp : List ℕ) (Wg f : ℕ) (bl : List (List Entry)) : ℕ :=
  bl.foldl (gStepB kI kp Wg f) (1 <<< (gOff kI kp bl * Wg))

/-- One group more on a fibre set: each value `y` of the group (`p` `K`-points) adds `p y` to
the sum, `p y²` to the squares and its weights. -/
def fibStepAux (p O Wg G S W F : ℕ) : ℕ :=
  (List.range (2 * O + 1)).foldl (fun r (j : ℕ) => r ||| spreadZ F
    (((p : ℤ) * ((j : ℤ) - O) * S + p * ((j : ℤ) - O) * ((j : ℤ) - O)) * W) 1
    ((G >>> (j * Wg)) % 2 ^ Wg)) 0

/-- One group more on a fibre set. -/
def fibStep (kI : ℕ → ℕ) (c2 f S W : ℕ) (F : ℕ) (g : List ℕ × List (List Entry)) : ℕ :=
  fibStepAux g.1.length (gOff kI g.1 g.2) (g.1.length * c2 * f + 1)
    (gMask kI g.1 (g.1.length * c2 * f + 1) f g.2) S W F

/-- The offset of a fibre's sums. -/
def fOff (kI : ℕ → ℕ) (groups : List (List ℕ × List (List Entry))) : ℕ :=
  (groups.map fun g => g.1.length * gOff kI g.1 g.2).sum

/-- A fibre's (sum, squares, weight) set, index `((sum + fOff) S + squares) W + w f`. -/
def fibMask (kI : ℕ → ℕ) (c2 f S W : ℕ) (groups : List (List ℕ × List (List Entry))) : ℕ :=
  groups.foldl (fibStep kI c2 f S W) (1 <<< (fOff kI groups * S * W))

/-- `m` shifted by `n (p / W1 · W2 + p % W1)` for every set bit `p` of `wm`, joined: a
(squares, weight) bit of width `W1` moved to width `W2`, times `n`. -/
def spreadK (m n W1 W2 wm : ℕ) : ℕ :=
  (bitsOf (bitDepth wm) wm 0).foldl
    (fun r p => r ||| shiftZ m ((n * (p / W1 * W2 + p % W1) : ℕ) : ℤ)) 0

/-- One class more in the knapsack: `n` fibres with one (squares, weight) option at sum `tgt`. -/
def knapStep (n OF S W1 W2 L : ℕ) (tgt : ℤ) (F acc : ℕ) : ℕ :=
  spreadK acc n W1 W2 ((F >>> Int.toNat ((tgt + (OF : ℤ)) * (S : ℤ) * (W1 : ℤ))) % 2 ^ (S * W1))
    &&& (2 ^ L - 1)

/-- The knapsack over the classes for sign `ε` and fixed point `h0`, index `A W2 + B f`. -/
def knapsack (q : ℕ) (s : ℤ) (NH S W1 W2 L : ℕ) (ε : ℤ) (h0 : ℕ)
    (sets : List (Cls × ℕ × ℕ)) : ℕ :=
  sets.foldl (fun acc p => knapStep p.1.mem.length p.2.2 S W1 W2 L
    ((s - ε * q) / NH + if p.1.rep = h0 then ε * q else 0) p.2.1 acc) 1

/-- For each sign `ε` with `NH ∣ s − ε q` and each `h0` fixed by `fixTs`, `(T, k)` is out. -/
def jobOk (NH : ℕ) (addH : ℕ → ℕ → ℕ) (fixTs : List (ℕ × List ℕ)) (q : ℕ) (s T : ℤ)
    (k f S W1 W2 L : ℕ) (sets : List (Cls × ℕ × ℕ)) : Bool :=
  [(1 : ℤ), -1].all fun ε => !((s - ε * q) % NH == 0) || (List.range NH).all fun h0 =>
    !(fixTs.all fun p => mulIdx addH h0 p.1 p.1 == h0) ||
      !((knapsack q s NH S W1 W2 L ε h0 sets).testBit (T.toNat * W2 + k * f))

/-- The row check on `G = Grp ms`, `K = Grp es`, `H = Grp ds` (`T = q² + λ c'`; the widths
`S > T`, `W1 > c f` and `W2 > v f` exceed every square sum and weight, so no two states of a
fibre or of the knapsack share an index). -/
def rowCheck (ms es ds : List ℕ) (k : ℕ) (lam : ℤ) (q : ℕ) (s : ℤ) (qs : List ℕ)
    (fixTs : List (ℕ × List ℕ)) (f : ℕ) (classes : List Cls) : Bool :=
  onGrp ms fun v addG => onGrp ds fun NH addH =>
    decide (f ≤ 1) && fixTs.all (fun p => MultOk v ms qs p.1 p.2) && partitionOk NH classes &&
      classes.all (classOk v NH es.prod ms qs addG addH (qIdx ms es) (qIdx es ds) (v / es.prod)
        (es.prod / NH)) &&
      jobOk NH addH fixTs q s (q * q + lam * ((v / es.prod : ℕ) : ℤ)) k f
        ((q * q + lam * ((v / es.prod : ℕ) : ℤ)).toNat + 1 + v / NH * (v / es.prod))
        (es.prod / NH * (v / es.prod) * f + 1) (v * f + 1)
        ((q * q + lam * ((v / es.prod : ℕ) : ℤ)).toNat * (v * f + 1) + k * f + 1)
        (classes.map fun cl => (cl, fibMask (qIdx ms es) (v / es.prod) f
          ((q * q + lam * ((v / es.prod : ℕ) : ℤ)).toNat + 1 + v / NH * (v / es.prod))
          (es.prod / NH * (v / es.prod) * f + 1) cl.groups, fOff (qIdx ms es) cl.groups))

theorem bitAt_spreadK {m : ℕ} {z : ℤ} {n W1 W2 wm p : ℕ} (h : BitAt m z)
    (hp : wm.testBit p = true) :
    BitAt (spreadK m n W1 W2 wm) (z + ((n * (p / W1 * W2 + p % W1) : ℕ) : ℤ)) :=
  bitAt_foldl_or (fun p => shiftZ m ((n * (p / W1 * W2 + p % W1) : ℕ) : ℤ)) _ 0 (Or.inr ⟨p, by
    simpa using mem_bitsOf _ wm 0 p (lt_two_pow_bitDepth hp) hp,
    bitAt_shiftZ h (by have := h.1; positivity)⟩)

/-! ### Soundness of the tables -/

theorem bitAt_gStepB {kI : ℕ → ℕ} {kp : List ℕ} {Wg f G : ℕ} {B : List Entry} {z d : ℤ}
    (h : BitAt G z) (hd : d = -1 ∨ d = 0 ∨ d = 1)
    (h0 : 0 ≤ z + d * (blockC kI kp B * Wg : ℕ) + (d.natAbs * (B.length * f) : ℕ)) :
    BitAt (gStepB kI kp Wg f G B) (z + d * (blockC kI kp B * Wg : ℕ) +
      (d.natAbs * (B.length * f) : ℕ)) := by
  unfold gStepB
  rcases hd with rfl | rfl | rfl
  · refine bitAt_or_right ?_
    have := bitAt_shiftZ h (δ := -((blockC kI kp B * Wg : ℕ) : ℤ) + ((B.length * f : ℕ) : ℤ))
      (by push_cast at h0 ⊢; linarith)
    convert this using 1
    push_cast
    ring
  · simpa using bitAt_or_left (b := shiftZ G (-((blockC kI kp B * Wg : ℕ) : ℤ) +
      ((B.length * f : ℕ) : ℤ))) (bitAt_or_left (b := shiftZ G
        ((blockC kI kp B * Wg + B.length * f : ℕ) : ℤ)) h)
  · refine bitAt_or_left (bitAt_or_right ?_)
    have := bitAt_shiftZ h (δ := ((blockC kI kp B * Wg + B.length * f : ℕ) : ℤ))
      (by push_cast at h0 ⊢; linarith)
    convert this using 1
    push_cast
    ring

theorem bitAt_gMask_aux (kI : ℕ → ℕ) (kp : List ℕ) (Wg f : ℕ) (δ : List Entry → ℤ) (O : ℤ) :
    ∀ (bl : List (List Entry)) (G : ℕ) (y0 : ℤ) (w0 : ℕ),
      (∀ B ∈ bl, δ B = -1 ∨ δ B = 0 ∨ δ B = 1) →
      BitAt G ((y0 + O) * Wg + (w0 * f : ℕ)) →
      (((bl.map (blockC kI kp)).sum : ℕ) : ℤ) ≤ y0 + O →
      BitAt (bl.foldl (gStepB kI kp Wg f) G)
        ((y0 + (bl.map fun B => δ B * (blockC kI kp B : ℤ)).sum + O) * Wg +
          ((w0 + (bl.map fun B => (δ B).natAbs * B.length).sum) * f : ℕ))
  | [], G, y0, w0, _, h, _ => by simpa using h
  | B :: bl, G, y0, w0, hδ, h, hO => by
    simp only [List.map_cons, List.sum_cons, Nat.cast_add] at hO ⊢
    have hrest : (0 : ℤ) ≤ (((bl.map (blockC kI kp)).sum : ℕ) : ℤ) := by positivity
    have hd := hδ B List.mem_cons_self
    have hc0 : (0 : ℤ) ≤ (blockC kI kp B : ℤ) := by positivity
    have hy1 : (((bl.map (blockC kI kp)).sum : ℕ) : ℤ) ≤ y0 + δ B * blockC kI kp B + O := by
      rcases hd with h1 | h1 | h1 <;> rw [h1] <;> linarith
    have hWg : (0 : ℤ) ≤ Wg := by positivity
    have hnn : 0 ≤ (y0 + δ B * blockC kI kp B + O) * Wg +
        (((w0 + (δ B).natAbs * B.length) * f : ℕ) : ℤ) :=
      add_nonneg (mul_nonneg (by linarith) hWg) (by positivity)
    have h1 := bitAt_gStepB (kI := kI) (kp := kp) (Wg := Wg) (f := f) (B := B) h hd (by
      convert hnn using 1
      push_cast
      ring)
    have h1' : BitAt (gStepB kI kp Wg f G B)
        ((y0 + δ B * blockC kI kp B + O) * Wg + (((w0 + (δ B).natAbs * B.length) * f : ℕ))) := by
      convert h1 using 1
      push_cast
      ring
    have ih := bitAt_gMask_aux kI kp Wg f δ O bl _ _ _
      (fun B' hB' => hδ B' (List.mem_cons_of_mem _ hB')) h1' hy1
    simp only [List.foldl_cons]
    convert ih using 1
    push_cast
    ring

theorem abs_sum_le_blockC (kI : ℕ → ℕ) (kp : List ℕ) (δ : List Entry → ℤ) :
    ∀ (bl : List (List Entry)), (∀ B ∈ bl, δ B = -1 ∨ δ B = 0 ∨ δ B = 1) →
      |(bl.map fun B => δ B * (blockC kI kp B : ℤ)).sum| ≤ (((bl.map (blockC kI kp)).sum : ℕ) : ℤ)
  | [], _ => by simp
  | B :: bl, hδ => by
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    have ih := abs_sum_le_blockC kI kp δ bl fun B' hB' => hδ B' (List.mem_cons_of_mem _ hB')
    have h1 : |δ B * (blockC kI kp B : ℤ)| ≤ (blockC kI kp B : ℤ) := by
      rcases hδ B List.mem_cons_self with h | h | h <;> rw [h] <;> simp
    exact (abs_add_le _ _).trans (add_le_add h1 ih)

theorem bitAt_fibStepAux {p O Wg G S W F f : ℕ} {y : ℤ} {wg : ℕ} {zF : ℤ}
    (hG : BitAt G ((y + O) * Wg + (wg * f : ℕ))) (hy : |y| ≤ O) (hw : wg * f < Wg)
    (hF : BitAt F zF) (h0 : 0 ≤ zF + (((p : ℤ) * y * S + p * y * y) * W + (wg * f : ℕ))) :
    BitAt (fibStepAux p O Wg G S W F)
      (zF + (((p : ℤ) * y * S + p * y * y) * W + (wg * f : ℕ))) := by
  have hyO : 0 ≤ y + O := by rw [abs_le] at hy; linarith
  set j := (y + O).toNat with hj
  have hjz : (j : ℤ) = y + O := Int.toNat_of_nonneg hyO
  have hjr : j ∈ List.range (2 * O + 1) := by
    rw [List.mem_range]
    rw [abs_le] at hy
    omega
  have hext : BitAt ((G >>> (j * Wg)) % 2 ^ Wg) ((wg * f : ℕ) : ℤ) := by
    refine bitAt_extract ?_ (by positivity) (by exact_mod_cast hw)
    convert hG using 2
    rw [Nat.cast_mul, hjz]
  have hsp := bitAt_spreadZ (n := 1) (w := wg * f)
    (δ := ((p : ℤ) * ((j : ℤ) - O) * S + p * ((j : ℤ) - O) * ((j : ℤ) - O)) * W) hF (by
      have := hext.2
      rwa [Int.toNat_natCast] at this) (by rw [hjz]; simpa using h0)
  refine bitAt_foldl_or _ _ 0 (Or.inr ⟨j, hjr, ?_⟩)
  convert hsp using 2
  rw [hjz]
  push_cast
  ring

/-! ### Lists that cover a filter -/

theorem toFinset_eq_filter {L : List ℕ} {N : ℕ} {P : ℕ → Prop} [DecidablePred P] (hnd : L.Nodup)
    (hL : ∀ i ∈ L, i < N ∧ P i) (hlen : ((Finset.range N).filter P).card ≤ L.length) :
    L.toFinset = (Finset.range N).filter P :=
  Finset.eq_of_subset_of_card_le (fun i hi => by
    rw [List.mem_toFinset] at hi
    simpa using hL i hi) (by rw [List.toFinset_card_of_nodup hnd]; exact hlen)

theorem sum_filter_eq_list {M : Type} [AddCommMonoid M] {L : List ℕ} {N : ℕ} {P : ℕ → Prop}
    [DecidablePred P] (hnd : L.Nodup) (hL : ∀ i ∈ L, i < N ∧ P i)
    (hlen : ((Finset.range N).filter P).card ≤ L.length) (f : ℕ → M) :
    ∑ i ∈ (Finset.range N).filter P, f i = (L.map f).sum := by
  rw [← toFinset_eq_filter hnd hL hlen, List.sum_toFinset _ hnd]

theorem sum_map_const {M : Type} [AddCommMonoid M] {f : ℕ → M} {c : M} :
    ∀ {l : List ℕ}, (∀ x ∈ l, f x = c) → (l.map f).sum = l.length • c
  | [], _ => by simp
  | x :: l, h => by
    rw [List.map_cons, List.sum_cons, h x List.mem_cons_self,
      sum_map_const fun y hy => h y (List.mem_cons_of_mem _ hy), List.length_cons, succ_nsmul,
      add_comm]

/-- Splitting a list's sum over the nodup list `kp` of the values of `g`. -/
theorem sum_split {M : Type} [AddCommMonoid M] (g : ℕ → ℕ) (f : ℕ → M) {kp : List ℕ}
    (hkp : kp.Nodup) : ∀ {L : List ℕ}, (∀ x ∈ L, g x ∈ kp) →
      (kp.map fun y => ((L.filter fun x => g x == y).map f).sum).sum = (L.map f).sum
  | [], _ => by simp
  | x :: L, h => by
    have ih := sum_split g f hkp (L := L) fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx : (kp.map fun y => if g x = y then f x else 0).sum = f x := by
      rw [← List.sum_toFinset _ hkp, Finset.sum_ite_eq]
      simp [h x List.mem_cons_self]
    have e : (kp.map fun y => (((x :: L).filter fun x => g x == y).map f).sum) =
        (kp.map fun y => (if g x = y then f x else 0) +
          ((L.filter fun x => g x == y).map f).sum) := by
      refine List.map_congr_left fun y _ => ?_
      by_cases hy : g x = y <;> simp [hy]
    rw [e, List.sum_map_add, hx, ih, List.map_cons, List.sum_cons]

/-! ### The index-level argument -/

section Index

variable (v NK : ℕ) (kI hK : ℕ → ℕ) (F : ℕ → ℤ)

/-- The coset sum at the `K`-number `y`. -/
def Yi (y : ℕ) : ℤ := ∑ i ∈ (Finset.range v).filter (fun i => kI i = y), F i

/-- The weight over the `K`-number `y`. -/
def Wi (y : ℕ) : ℕ := ∑ i ∈ (Finset.range v).filter (fun i => kI i = y), (F i).natAbs

/-- The fibre sum over the `H`-number `h`. -/
def fsumI (h : ℕ) : ℤ := ∑ y ∈ (Finset.range NK).filter (fun y => hK y = h), Yi v kI F y

/-- The fibre's square sum over the `H`-number `h`. -/
def fsqI (h : ℕ) : ℤ :=
  ∑ y ∈ (Finset.range NK).filter (fun y => hK y = h), Yi v kI F y * Yi v kI F y

/-- The fibre's weight over the `H`-number `h`. -/
def fwtI (h : ℕ) : ℕ := ∑ y ∈ (Finset.range NK).filter (fun y => hK y = h), Wi v kI F y

variable {v NK kI hK F}

/-- What `MultOk` certifies: `t` prime to `v`, and for each prime `p ∣ q` an exponent `f` with
`t ≡ p^f` on every factor (`qs` primes, every prime of `q` among them). -/
theorem multOk_spec {v q : ℕ} {ms qs : List ℕ} {t : ℕ} {fs : List ℕ}
    (hqs : ∀ p ∈ qs, IsPrimeTD p) (hrad : qs.prod ^ q % q = 0)
    (h : MultOk v ms qs t fs = true) :
    Nat.Coprime t v ∧ ∀ p : ℕ, p.Prime → p ∣ q → ∃ f, ∀ m ∈ ms, t % m = p ^ f % m := by
  simp only [MultOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨hg, hlen⟩, hz⟩ := h
  refine ⟨hg, fun p hp hpq => ?_⟩
  have h1 : p ∣ qs.prod :=
    hp.dvd_of_dvd_pow (hpq.trans (Nat.dvd_of_mod_eq_zero hrad))
  obtain ⟨a, ha, hpa⟩ := (Prime.dvd_prod_iff hp.prime).1 h1
  have hpa' : p = a := (Nat.prime_dvd_prime_iff_eq hp (hqs a ha).prime).1 hpa
  subst hpa'
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  have hi' : i < fs.length := by omega
  refine ⟨fs[i], fun m hm => ?_⟩
  have hmem : (qs[i], fs[i]) ∈ qs.zip fs := by
    have := List.getElem_mem (l := qs.zip fs) (n := i) (by simp; omega)
    rwa [List.getElem_zip] at this
  have := hz _ hmem m hm
  simpa using this

/-- A block's value: `F` at its head (`0` when empty). -/
def blockVal (F : ℕ → ℤ) : List ℕ → ℤ
  | [] => 0
  | x :: _ => F x

/-- A group's true value (at its first `K`-point), offset and width, and weight bound. -/
theorem group_real {ms qs : List ℕ} {addG : ℕ → ℕ → ℕ} {c2 : ℕ}
    (hF : ∀ i < v, F i = -1 ∨ F i = 0 ∨ F i = 1)
    (hfix : ∀ t fs, MultOk v ms qs t fs = true → ∀ i < v, F (mulIdx addG i t t) = F i)
    (hc2 : ∀ y < NK, ((Finset.range v).filter (fun i => kI i = y)).card = c2)
    {g : List ℕ × List (List Entry)} (hkpN : ∀ y ∈ g.1, y < NK)
    (hg : groupOk v ms qs addG kI c2 g = true) (Wg f : ℕ) :
    (∀ yk ∈ g.1, Yi v kI F yk = Yi v kI F (g.1.headD 0)) ∧
      |Yi v kI F (g.1.headD 0)| ≤ (gOff kI g.1 g.2 : ℤ) ∧
      (g.1.map (Wi v kI F)).sum ≤ g.1.length * c2 ∧
      BitAt (gMask kI g.1 Wg f g.2) ((Yi v kI F (g.1.headD 0) + gOff kI g.1 g.2) * Wg +
        (((g.1.map (Wi v kI F)).sum * f : ℕ) : ℤ)) := by
  obtain ⟨kp, bl⟩ := g
  simp only [groupOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq,
    Bool.not_eq_true', List.isEmpty_eq_false_iff] at hg
  obtain ⟨⟨⟨⟨⟨⟨hne, hkp⟩, hfl⟩, hmem⟩, hcnt⟩, hspr⟩, hblk⟩ := hg
  have hkp' := (nodup_of_nodupBits _ _ hkp).1
  have hfl' := (nodup_of_nodupBits _ _ hfl).1
  simp only at hkpN ⊢
  -- `F` is constant on each block
  have hconst : ∀ B ∈ bl, ∀ x ∈ pts B, F x = blockVal F (pts B) := by
    intro B hB x hx
    have hB' := hblk B hB
    obtain ⟨e₀, es, rfl⟩ : ∃ e₀ es, B = e₀ :: es := by
      cases B with
      | nil => simp [pts] at hx
      | cons e₀ es => exact ⟨e₀, es, rfl⟩
    simp only [pts, List.map_cons, List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | ⟨e, he, rfl⟩
    · rfl
    · simp only [blockOk, List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at hB'
      obtain ⟨hm, he1⟩ := hB' e he
      rw [← he1]
      have hx₀ : e₀.1 < v := (hmem e₀.1 (List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨_, hB, rfl⟩,
        List.mem_cons_self⟩)).1
      exact hfix _ _ hm e₀.1 hx₀
  have hδ : ∀ B ∈ bl, blockVal F (pts B) = -1 ∨ blockVal F (pts B) = 0 ∨
      blockVal F (pts B) = 1 := by
    intro B hB
    cases hpB : pts B with
    | nil => simp [blockVal]
    | cons x xs =>
      exact hF x (hmem x (List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨_, hB, rfl⟩,
        by rw [hpB]; exact List.mem_cons_self⟩)).1
  -- the coset sum at each `K`-point of the group
  have hY : ∀ y ∈ kp, Yi v kI F y = (bl.map fun B => blockVal F (pts B) *
      (blockC kI kp B : ℤ)).sum := by
    intro y hy
    have hL : ∀ i ∈ (bl.map pts).flatten.filter (fun x => kI x == y), i < v ∧ kI i = y := by
      intro i hi
      rw [List.mem_filter, beq_iff_eq] at hi
      exact ⟨(hmem i hi.1).1, hi.2⟩
    rw [Yi, sum_filter_eq_list (hfl'.filter _) hL (by rw [hc2 y (hkpN y hy), hcnt y hy]),
      List.filter_flatten, List.map_flatten, List.sum_flatten, List.map_map, List.map_map,
      List.map_map]
    refine congrArg List.sum (List.map_congr_left fun B hB => ?_)
    simp only [Function.comp_apply]
    rw [sum_map_const (c := blockVal F (pts B)) fun x hx =>
      hconst B hB x (List.mem_filter.1 hx).1, nsmul_eq_mul, mul_comm, hspr B hB y hy]
  have hhead : kp.headD 0 ∈ kp := by
    cases kp with
    | nil => exact absurd rfl hne
    | cons a l => exact List.mem_cons_self
  have hYall : ∀ yk ∈ kp, Yi v kI F yk = Yi v kI F (kp.headD 0) := fun yk hyk => by
    rw [hY yk hyk, hY _ hhead]
  -- the weight of the group
  have hW : (kp.map (Wi v kI F)).sum =
      (bl.map fun B => (blockVal F (pts B)).natAbs * B.length).sum := by
    have e1 : kp.map (Wi v kI F) = kp.map fun y =>
        (((bl.map pts).flatten.filter fun x => kI x == y).map fun i => (F i).natAbs).sum := by
      refine List.map_congr_left fun y hy => ?_
      have hL : ∀ i ∈ (bl.map pts).flatten.filter (fun x => kI x == y), i < v ∧ kI i = y := by
        intro i hi
        rw [List.mem_filter, beq_iff_eq] at hi
        exact ⟨(hmem i hi.1).1, hi.2⟩
      exact sum_filter_eq_list (hfl'.filter _) hL (by rw [hc2 y (hkpN y hy), hcnt y hy]) _
    rw [e1, sum_split kI _ hkp' fun x hx => List.contains_iff_mem.1 (hmem x hx).2,
      List.map_flatten, List.sum_flatten, List.map_map, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun B hB => ?_)
    simp only [Function.comp_apply]
    rw [sum_map_const (c := (blockVal F (pts B)).natAbs) fun x hx => by
      rw [hconst B hB x hx], smul_eq_mul, mul_comm]
    simp [pts]
  -- each `K`-weight is at most `c2`
  have hWle : ∀ y ∈ kp, Wi v kI F y ≤ c2 := by
    intro y hy
    rw [Wi, ← hc2 y (hkpN y hy)]
    refine (Finset.sum_le_card_nsmul _ _ 1 fun i hi => ?_).trans (by simp)
    have hi' := (Finset.mem_filter.1 hi).1
    rcases hF i (Finset.mem_range.1 hi') with h | h | h <;> rw [h] <;> simp
  refine ⟨hYall, ?_, ?_, ?_⟩
  · rw [hY _ hhead]
    exact abs_sum_le_blockC kI kp _ bl hδ
  · have := List.sum_le_length_nsmul (kp.map (Wi v kI F)) c2 fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact hWle y hy
    rwa [List.length_map, smul_eq_mul] at this
  · have h0 : BitAt (1 <<< (gOff kI kp bl * Wg)) ((0 + (gOff kI kp bl : ℤ)) * Wg +
        ((0 * f : ℕ) : ℤ)) := by
      have := bitAt_one_shift (gOff kI kp bl * Wg)
      convert this using 1
      push_cast
      ring
    have h1 := bitAt_gMask_aux kI kp Wg f (fun B => blockVal F (pts B)) (gOff kI kp bl) bl _ 0 0
      hδ h0 (by rw [gOff]; simp)
    rw [hY _ hhead, hW]
    unfold gMask
    convert h1 using 1
    push_cast
    ring

theorem bitAt_fib_aux (kI : ℕ → ℕ) (c2 f S W : ℕ) (OF : ℤ)
    (yv : List ℕ × List (List Entry) → ℤ) (wv : List ℕ × List (List Entry) → ℕ) :
    ∀ (gs : List (List ℕ × List (List Entry))), (∀ g ∈ gs,
      BitAt (gMask kI g.1 (g.1.length * c2 * f + 1) f g.2)
        ((yv g + gOff kI g.1 g.2) * ((g.1.length * c2 * f + 1 : ℕ) : ℤ) + ((wv g * f : ℕ) : ℤ)) ∧
      |yv g| ≤ (gOff kI g.1 g.2 : ℤ) ∧ wv g ≤ g.1.length * c2) →
    ∀ (F : ℕ) (s0 q0 : ℤ) (w0 : ℕ), BitAt F (((s0 + OF) * S + q0) * W + ((w0 * f : ℕ) : ℤ)) →
      0 ≤ q0 → (((gs.map fun g => g.1.length * gOff kI g.1 g.2).sum : ℕ) : ℤ) ≤ s0 + OF →
      BitAt (gs.foldl (fibStep kI c2 f S W) F)
        (((s0 + (gs.map fun g => (g.1.length : ℤ) * yv g).sum + OF) * S +
          (q0 + (gs.map fun g => (g.1.length : ℤ) * yv g * yv g).sum)) * W +
          (((w0 + (gs.map wv).sum) * f : ℕ) : ℤ))
  | [], _, F, s0, q0, w0, h, _, _ => by simpa using h
  | g :: gs, hg, F, s0, q0, w0, h, hq0, hO => by
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul] at hO ⊢
    obtain ⟨hG, hy, hw⟩ := hg g List.mem_cons_self
    have hyO := abs_le.1 hy
    have hp : (0 : ℤ) ≤ g.1.length := by positivity
    have hpy : -((g.1.length : ℤ) * gOff kI g.1 g.2) ≤ (g.1.length : ℤ) * yv g := by
      nlinarith
    have hrest : (0 : ℤ) ≤ (((gs.map fun g => g.1.length * gOff kI g.1 g.2).sum : ℕ) : ℤ) := by
      positivity
    have hs1 : (((gs.map fun g => g.1.length * gOff kI g.1 g.2).sum : ℕ) : ℤ) ≤
        s0 + g.1.length * yv g + OF := by linarith
    have hq1 : 0 ≤ q0 + g.1.length * yv g * yv g := by
      have : 0 ≤ (g.1.length : ℤ) * yv g * yv g := by
        rw [mul_assoc]; exact mul_nonneg hp (mul_self_nonneg _)
      linarith
    have hnn : 0 ≤ ((s0 + g.1.length * yv g + OF) * S + (q0 + g.1.length * yv g * yv g)) * W +
        (((w0 + wv g) * f : ℕ) : ℤ) := by
      have : 0 ≤ s0 + g.1.length * yv g + OF := by linarith
      positivity
    have hwg : wv g * f < g.1.length * c2 * f + 1 :=
      Nat.lt_succ_of_le (Nat.mul_le_mul_right f hw)
    have h1 := bitAt_fibStepAux (p := g.1.length) (S := S) (W := W) hG hy hwg h (by
      convert hnn using 1
      push_cast
      ring)
    have h1' : BitAt (fibStep kI c2 f S W F g)
        (((s0 + g.1.length * yv g + OF) * S + (q0 + g.1.length * yv g * yv g)) * W +
          (((w0 + wv g) * f : ℕ) : ℤ)) := by
      unfold fibStep
      convert h1 using 1
      push_cast
      ring
    have ih := bitAt_fib_aux kI c2 f S W OF yv wv gs
      (fun g' hg' => hg g' (List.mem_cons_of_mem _ hg')) _ _ _ _ h1' hq1 hs1
    simp only [List.foldl_cons]
    convert ih using 1
    push_cast
    ring

theorem bitAt_knap_aux {q : ℕ} {s : ℤ} {NH S W1 W2 L : ℕ} {ε : ℤ} {h0 f k : ℕ} {T : ℤ}
    (a : Cls → ℤ) (wf : Cls → ℕ)
    (hL : ∀ (A : ℤ) (B : ℕ), 0 ≤ A → A ≤ T → B ≤ k → A * W2 + ((B * f : ℕ) : ℤ) < L) :
    ∀ (ps : List (Cls × ℕ × ℕ)),
      (∀ p ∈ ps, BitAt ((p.2.1 >>> Int.toNat (((s - ε * q) / NH +
          (if p.1.rep = h0 then ε * q else 0) + (p.2.2 : ℤ)) * (S : ℤ) * (W1 : ℤ))) %
          2 ^ (S * W1)) (a p.1 * W1 + ((wf p.1 * f : ℕ) : ℤ))) →
      (∀ p ∈ ps, 0 ≤ a p.1) → (∀ p ∈ ps, wf p.1 * f < W1) →
      ∀ (acc : ℕ) (A : ℤ) (B : ℕ), BitAt acc (A * W2 + ((B * f : ℕ) : ℤ)) → 0 ≤ A →
        A + (ps.map fun p => (p.1.mem.length : ℤ) * a p.1).sum ≤ T →
        B + (ps.map fun p => p.1.mem.length * wf p.1).sum ≤ k →
        BitAt (ps.foldl (fun acc p => knapStep p.1.mem.length p.2.2 S W1 W2 L
            ((s - ε * q) / NH + if p.1.rep = h0 then ε * q else 0) p.2.1 acc) acc)
          ((A + (ps.map fun p => (p.1.mem.length : ℤ) * a p.1).sum) * W2 +
            (((B + (ps.map fun p => p.1.mem.length * wf p.1).sum) * f : ℕ) : ℤ))
  | [], _, _, _, acc, A, B, h, _, _, _ => by simpa using h
  | p :: ps, hp, ha, hwf, acc, A, B, h, hA, hT, hk => by
    simp only [List.map_cons, List.sum_cons] at hT hk ⊢
    have hps : 0 ≤ (ps.map fun p => (p.1.mem.length : ℤ) * a p.1).sum :=
      List.sum_nonneg fun x hx => by
        obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hx
        exact mul_nonneg (by positivity) (ha p' (List.mem_cons_of_mem _ hp'))
    have hp0 := ha p List.mem_cons_self
    have hsl := hp p List.mem_cons_self
    have hw1 := hwf p List.mem_cons_self
    have hW1 : 0 < W1 := by omega
    have hn0 : (0 : ℤ) ≤ (p.1.mem.length : ℤ) * a p.1 := mul_nonneg (by positivity) hp0
    have hz : a p.1 * W1 + ((wf p.1 * f : ℕ) : ℤ) =
        ((wf p.1 * f + (a p.1).toNat * W1 : ℕ) : ℤ) := by
      push_cast
      rw [Int.toNat_of_nonneg hp0]
      ring
    rw [hz] at hsl
    have hb := hsl.2
    rw [Int.toNat_natCast] at hb
    have hsp := bitAt_spreadK (n := p.1.mem.length) (W1 := W1) (W2 := W2) h hb
    have hdiv : (wf p.1 * f + (a p.1).toNat * W1) / W1 = (a p.1).toNat := by
      rw [Nat.add_mul_div_right _ _ hW1, Nat.div_eq_of_lt hw1, zero_add]
    have hmod : (wf p.1 * f + (a p.1).toNat * W1) % W1 = wf p.1 * f := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hw1]
    rw [hdiv, hmod] at hsp
    have hidx : A * W2 + ((B * f : ℕ) : ℤ) +
        ((p.1.mem.length * ((a p.1).toNat * W2 + wf p.1 * f) : ℕ) : ℤ) =
        (A + p.1.mem.length * a p.1) * W2 + (((B + p.1.mem.length * wf p.1) * f : ℕ) : ℤ) := by
      push_cast
      rw [Int.toNat_of_nonneg hp0]
      ring
    rw [hidx] at hsp
    have h1 : BitAt (knapStep p.1.mem.length p.2.2 S W1 W2 L
        ((s - ε * q) / NH + if p.1.rep = h0 then ε * q else 0) p.2.1 acc)
        ((A + p.1.mem.length * a p.1) * W2 + (((B + p.1.mem.length * wf p.1) * f : ℕ) : ℤ)) :=
      bitAt_mask hsp (hL _ _ (by linarith) (by linarith) (by omega))
    have ih := bitAt_knap_aux a wf hL ps (fun p' hp' => hp p' (List.mem_cons_of_mem _ hp'))
      (fun p' hp' => ha p' (List.mem_cons_of_mem _ hp'))
      (fun p' hp' => hwf p' (List.mem_cons_of_mem _ hp')) _ _ _ h1 (by linarith) (by linarith)
      (by omega)
    simp only [List.foldl_cons]
    convert ih using 1
    push_cast
    ring

/-- The index-level argument: true data meeting the checks would set the bit of `(T, k)`. -/
theorem false_of_check {NH c2 cK k f S W1 W2 : ℕ} {ms qs : List ℕ} {addG addH : ℕ → ℕ → ℕ}
    {fixTs : List (ℕ × List ℕ)} {q : ℕ} {s T b ε : ℤ} {h0 : ℕ} {classes : List Cls}
    (hfixTs : fixTs.all (fun p => MultOk v ms qs p.1 p.2) = true)
    (hpart : partitionOk NH classes = true)
    (hcls : classes.all (classOk v NH NK ms qs addG addH kI hK c2 cK) = true)
    (hS : T.toNat < S) (hW1 : cK * c2 * f < W1)
    (hjob : jobOk NH addH fixTs q s T k f S W1 W2
      (T.toNat * W2 + k * f + 1)
      (classes.map fun cl => (cl, fibMask kI c2 f S W1 cl.groups,
        fOff kI cl.groups)) = true)
    (hF : ∀ i < v, F i = -1 ∨ F i = 0 ∨ F i = 1)
    (hfix : ∀ t fs, MultOk v ms qs t fs = true → ∀ i < v, F (mulIdx addG i t t) = F i)
    (hc2 : ∀ y < NK, ((Finset.range v).filter (fun i => kI i = y)).card = c2)
    (hkI : ∀ i < v, kI i < NK)
    (hcK : ∀ h < NH, ((Finset.range NK).filter (fun y => hK y = h)).card = cK)
    (hhK : ∀ y < NK, hK y < NH)
    (hε : ε = 1 ∨ ε = -1) (hh0N : h0 < NH) (hbs : (NH : ℤ) * b + ε * q = s)
    (hrig : ∀ h < NH, fsumI v NK kI hK F h = b + if h = h0 then ε * q else 0)
    (hh0 : ∀ t fs, MultOk v ms qs t fs = true → mulIdx addH h0 t t = h0)
    (hinv : ∀ t fs, MultOk v ms qs t fs = true → ∀ h < NH,
      fsqI v NK kI hK F (mulIdx addH h t t) = fsqI v NK kI hK F h ∧
      fwtI v NK kI hK F (mulIdx addH h t t) = fwtI v NK kI hK F h)
    (hT : ∑ y ∈ Finset.range NK, Yi v kI F y * Yi v kI F y = T)
    (hk : ∑ i ∈ Finset.range v, (F i).natAbs = k) : False := by
  simp only [partitionOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hpart
  obtain ⟨⟨hpnd, hplt⟩, hplen⟩ := hpart
  rw [List.all_eq_true] at hcls
  have hNH : 0 < NH := by omega
  -- totals over `H`
  have hsqT : ∑ h ∈ Finset.range NH, fsqI v NK kI hK F h = T := by
    rw [← hT]
    exact Finset.sum_fiberwise_of_maps_to (fun y hy => Finset.mem_range.2
      (hhK y (Finset.mem_range.1 hy))) _
  have hwtk : ∑ h ∈ Finset.range NH, fwtI v NK kI hK F h = k := by
    rw [← hk]
    unfold fwtI Wi
    rw [Finset.sum_fiberwise_of_maps_to (fun y hy => Finset.mem_range.2
      (hhK y (Finset.mem_range.1 hy)))]
    exact Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_range.2
      (hkI i (Finset.mem_range.1 hi))) _
  have hsq0 : ∀ h, 0 ≤ fsqI v NK kI hK F h := fun h =>
    Finset.sum_nonneg fun y _ => mul_self_nonneg _
  have hT0 : 0 ≤ T := hsqT ▸ Finset.sum_nonneg fun h _ => hsq0 h
  have hsqle : ∀ h < NH, fsqI v NK kI hK F h ≤ T := by
    intro h hh
    rw [← hsqT]
    exact Finset.single_le_sum (fun j _ => hsq0 j) (Finset.mem_range.2 hh)
  have hwtle : ∀ h < NH, fwtI v NK kI hK F h ≤ k := by
    intro h hh
    rw [← hwtk]
    exact Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_range.2 hh)
  -- the class sums
  have hHall : ∀ {M : Type} [AddCommMonoid M] (g : ℕ → M),
      (∀ cl ∈ classes, ∀ h ∈ pts cl.mem, g h = g cl.rep) →
      ∑ h ∈ Finset.range NH, g h = (classes.map fun cl => cl.mem.length • g cl.rep).sum := by
    intro M _ g hg
    have := sum_filter_eq_list (P := fun _ => True) (N := NH)
      (nodup_of_nodupBits _ _ hpnd).1 (fun i hi => ⟨hplt i hi, trivial⟩) (by
        rw [Finset.filter_true_of_mem fun _ _ => trivial, Finset.card_range, hplen]) g
    rw [Finset.filter_true_of_mem fun _ _ => trivial] at this
    rw [this, List.map_flatten, List.sum_flatten, List.map_map, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun cl hcl => ?_)
    simp only [Function.comp_apply]
    rw [sum_map_const (c := g cl.rep) (hg cl hcl)]
    simp [pts]
  have hmemeq : ∀ cl ∈ classes, ∀ h ∈ pts cl.mem,
      fsqI v NK kI hK F h = fsqI v NK kI hK F cl.rep ∧
        fwtI v NK kI hK F h = fwtI v NK kI hK F cl.rep := by
    intro cl hcl h hh
    have hc := hcls cl hcl
    simp only [classOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hc
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hh
    obtain ⟨hm, he1⟩ := hc.1.1.1.1.2 e he
    rw [← he1]
    exact hinv _ _ hm cl.rep hc.1.1.1.1.1
  have hA : (classes.map fun cl => (cl.mem.length : ℤ) * fsqI v NK kI hK F cl.rep).sum = T := by
    rw [← hsqT, hHall _ fun cl hcl h hh => (hmemeq cl hcl h hh).1]
    simp
  have hB : (classes.map fun cl => cl.mem.length * fwtI v NK kI hK F cl.rep).sum = k := by
    rw [← hwtk, hHall _ fun cl hcl h hh => (hmemeq cl hcl h hh).2]
    simp [smul_eq_mul]
  -- each representative's true data are in its fibre set
  have hWi : ∀ y < NK, Wi v kI F y ≤ c2 := by
    intro y hy
    rw [Wi, ← hc2 y hy]
    refine (Finset.sum_le_card_nsmul _ _ 1 fun i hi => ?_).trans (by simp)
    have hi' := (Finset.mem_filter.1 hi).1
    rcases hF i (Finset.mem_range.1 hi') with h | h | h <;> rw [h] <;> simp
  have hfwt : ∀ h < NH, fwtI v NK kI hK F h ≤ cK * c2 := by
    intro h hh
    rw [fwtI, ← hcK h hh]
    refine (Finset.sum_le_card_nsmul _ _ c2 fun y hy =>
      hWi y (Finset.mem_range.1 (Finset.mem_filter.1 hy).1)).trans (by simp)
  have hslab : ∀ cl ∈ classes, BitAt ((fibMask kI c2 f S W1 cl.groups >>>
      Int.toNat ((fsumI v NK kI hK F cl.rep + (fOff kI cl.groups : ℤ)) *
        (S : ℤ) * (W1 : ℤ))) % 2 ^ (S * W1))
      (fsqI v NK kI hK F cl.rep * (W1 : ℤ) +
        ((fwtI v NK kI hK F cl.rep * f : ℕ) : ℤ)) := by
    intro cl hcl
    have hc := hcls cl hcl
    simp only [classOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨⟨hrep, -⟩, hknd⟩, hkall⟩, hklen⟩, hgr⟩ := hc
    have hKcov : ∀ i ∈ (cl.groups.map Prod.fst).flatten, i < NK ∧ hK i = cl.rep :=
      fun i hi => hkall i hi
    have hsplit : ∀ {M : Type} [AddCommMonoid M] (g : ℕ → M),
        ∑ y ∈ (Finset.range NK).filter (fun y => hK y = cl.rep), g y =
          (cl.groups.map fun gr => (gr.1.map g).sum).sum := by
      intro M _ g
      rw [sum_filter_eq_list (nodup_of_nodupBits _ _ hknd).1 hKcov (by rw [hcK _ hrep, hklen]),
        List.map_flatten, List.sum_flatten, List.map_map, List.map_map]
      rfl
    have hkpN : ∀ gr ∈ cl.groups, ∀ y ∈ gr.1, y < NK := fun gr hgr y hy =>
      (hKcov y (List.mem_flatten.2 ⟨gr.1, List.mem_map.2 ⟨gr, hgr, rfl⟩, hy⟩)).1
    have hreal := fun gr (hgr' : gr ∈ cl.groups) (Wg : ℕ) =>
      group_real (Wg := Wg) (f := f) hF hfix hc2 (hkpN gr hgr') (hgr gr hgr')
    let yv : List ℕ × List (List Entry) → ℤ := fun gr => Yi v kI F (gr.1.headD 0)
    let wv : List ℕ × List (List Entry) → ℕ := fun gr => (gr.1.map (Wi v kI F)).sum
    have hsumv : (cl.groups.map fun gr => (gr.1.length : ℤ) * yv gr).sum =
        fsumI v NK kI hK F cl.rep := by
      rw [fsumI, hsplit]
      refine congrArg List.sum (List.map_congr_left fun gr hg => ?_)
      rw [sum_map_const (c := yv gr) fun y hy => (hreal gr hg 1).1 y hy, nsmul_eq_mul]
    have hsqv : (cl.groups.map fun gr => (gr.1.length : ℤ) * yv gr * yv gr).sum =
        fsqI v NK kI hK F cl.rep := by
      rw [fsqI, hsplit]
      refine congrArg List.sum (List.map_congr_left fun gr hg => ?_)
      rw [sum_map_const (c := yv gr * yv gr) fun y hy => by rw [(hreal gr hg 1).1 y hy],
        nsmul_eq_mul, mul_assoc]
    have hwtv : (cl.groups.map wv).sum = fwtI v NK kI hK F cl.rep := by
      rw [fwtI, hsplit]
    have hOFle : 0 ≤ fsumI v NK kI hK F cl.rep + (fOff kI cl.groups : ℤ) := by
      have e : fsumI v NK kI hK F cl.rep + (fOff kI cl.groups : ℤ) =
          (cl.groups.map fun gr => ((gr.1.length : ℤ) * yv gr +
            (gr.1.length : ℤ) * (gOff kI gr.1 gr.2 : ℤ))).sum := by
        rw [List.sum_map_add, hsumv]
        congr 1
        simp [fOff, Nat.cast_list_sum, List.map_map, Function.comp_def]
      rw [e]
      refine List.sum_nonneg fun x hx => ?_
      obtain ⟨gr, hg, rfl⟩ := List.mem_map.1 hx
      have hy := abs_le.1 (hreal gr hg 1).2.1
      have hp : (0 : ℤ) ≤ gr.1.length := by positivity
      nlinarith
    have h0 : BitAt (1 <<< (fOff kI cl.groups * S * W1))
        (((0 + (fOff kI cl.groups : ℤ)) * (S : ℤ) + 0) * (W1 : ℤ) +
          ((0 * f : ℕ) : ℤ)) := by
      convert bitAt_one_shift (fOff kI cl.groups * S * W1) using 1
      push_cast
      ring
    have h1 := bitAt_fib_aux kI c2 f S W1 (fOff kI cl.groups) yv wv
      cl.groups (fun gr hg => ⟨(hreal gr hg (gr.1.length * c2 * f + 1)).2.2.2,
        (hreal gr hg 1).2.1, (hreal gr hg 1).2.2.1⟩) _ 0 0 0 h0 le_rfl (by simp [fOff])
    rw [hsumv, hsqv, hwtv, zero_add, zero_add, zero_add] at h1
    have hTn : ((T.toNat : ℕ) : ℤ) = T := Int.toNat_of_nonneg hT0
    have hb0 : 0 ≤ (fsumI v NK kI hK F cl.rep + (fOff kI cl.groups : ℤ)) *
        (S : ℤ) * (W1 : ℤ) := by
      have := hOFle
      positivity
    have hbase := Int.toNat_of_nonneg hb0
    have hsqc := hsqle _ hrep
    have hwc := hwtle _ hrep
    have hz0 : 0 ≤ fsqI v NK kI hK F cl.rep * (W1 : ℤ) +
        ((fwtI v NK kI hK F cl.rep * f : ℕ) : ℤ) := by
      have := hsq0 cl.rep
      positivity
    refine bitAt_extract ?_ hz0 ?_
    · rw [hbase]
      unfold fibMask
      convert h1 using 1
      push_cast
      ring
    · have hwf : fwtI v NK kI hK F cl.rep * f ≤ cK * c2 * f :=
        Nat.mul_le_mul_right f (hfwt _ hrep)
      have h5 : fsqI v NK kI hK F cl.rep + 1 ≤ (S : ℤ) := by
        have : ((T.toNat : ℕ) : ℤ) < S := by exact_mod_cast hS
        rw [hTn] at this
        linarith
      have h6 : (((fwtI v NK kI hK F cl.rep * f : ℕ) : ℤ)) < (W1 : ℤ) := by
        exact_mod_cast lt_of_le_of_lt hwf hW1
      have h7 := mul_le_mul_of_nonneg_right h5 (show (0 : ℤ) ≤ W1 by positivity)
      push_cast at h6 h7 ⊢
      nlinarith
  -- the job for `ε` and `h0`
  have hNH' : (NH : ℤ) ≠ 0 := by exact_mod_cast hNH.ne'
  have hdvd : (s - ε * q) % NH = 0 := by
    rw [← hbs, add_sub_cancel_right, Int.mul_emod_right]
  have hbq : (s - ε * q) / NH = b := by
    rw [← hbs, add_sub_cancel_right, Int.mul_ediv_cancel_left _ hNH']
  simp only [jobOk, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hjob
  have hj := hjob ε (by rcases hε with rfl | rfl <;> simp)
  rw [hdvd] at hj
  simp only [beq_self_eq_true, Bool.true_eq_false, false_or, List.mem_range] at hj
  have hj2 := hj h0 hh0N
  have hfx : (fixTs.all fun p => mulIdx addH h0 p.1 p.1 == h0) = true := by
    simp only [List.all_eq_true, beq_iff_eq]
    intro p hp
    simp only [List.all_eq_true] at hfixTs
    exact hh0 _ _ (hfixTs p hp)
  rw [hfx] at hj2
  simp only [Bool.true_eq_false, false_or] at hj2
  -- the knapsack reaches `(T, k)`
  have hTn : ((T.toNat : ℕ) : ℤ) = T := Int.toNat_of_nonneg hT0
  have hL : ∀ (A : ℤ) (B : ℕ), 0 ≤ A → A ≤ T → B ≤ k →
      A * (W2 : ℤ) + ((B * f : ℕ) : ℤ) <
        ((T.toNat * W2 + k * f + 1 : ℕ) : ℤ) := by
    intro A B hA0 hAT hBk
    have h3 : A * (W2 : ℤ) ≤ T * (W2 : ℤ) :=
      mul_le_mul_of_nonneg_right hAT (by positivity)
    have h4 : ((B * f : ℕ) : ℤ) ≤ ((k * f : ℕ) : ℤ) := by
      exact_mod_cast Nat.mul_le_mul_right f hBk
    push_cast at h3 h4 ⊢
    rw [hTn]
    linarith
  have hKn := bitAt_knap_aux (q := q) (s := s) (NH := NH) (S := S)
    (W1 := W1) (W2 := W2) (L := T.toNat * W2 + k * f + 1) (ε := ε) (h0 := h0) (f := f)
    (k := k) (T := T) (fun cl => fsqI v NK kI hK F cl.rep) (fun cl => fwtI v NK kI hK F cl.rep)
    hL (classes.map fun cl => (cl, fibMask kI c2 f S W1 cl.groups,
      fOff kI cl.groups)) (by
      intro p hp
      obtain ⟨cl, hcl, rfl⟩ := List.mem_map.1 hp
      have hc := hcls cl hcl
      simp only [classOk, Bool.and_eq_true, decide_eq_true_eq] at hc
      have htgt : (s - ε * q) / NH + (if cl.rep = h0 then ε * q else 0) =
          fsumI v NK kI hK F cl.rep := by
        rw [hbq, hrig _ hc.1.1.1.1.1]
      simp only
      rw [htgt]
      exact hslab cl hcl) (fun p _ => hsq0 _) (by
      intro p hp
      obtain ⟨cl, hcl, rfl⟩ := List.mem_map.1 hp
      have hc := hcls cl hcl
      simp only [classOk, Bool.and_eq_true, decide_eq_true_eq] at hc
      exact lt_of_le_of_lt (Nat.mul_le_mul_right f (hfwt _ hc.1.1.1.1.1)) hW1) 1 0 0
    ⟨by simp, by simp⟩ le_rfl (by rw [List.map_map, zero_add]; exact le_of_eq hA)
    (by rw [List.map_map, zero_add]; exact le_of_eq hB)
  rw [List.map_map, List.map_map, zero_add, zero_add] at hKn
  have hA' : (classes.map ((fun p : Cls × ℕ × ℕ => (p.1.mem.length : ℤ) *
      fsqI v NK kI hK F p.1.rep) ∘
        fun cl => (cl, fibMask kI c2 f S W1 cl.groups,
          fOff kI cl.groups))).sum = T := hA
  have hB' : (classes.map ((fun p : Cls × ℕ × ℕ => p.1.mem.length *
      fwtI v NK kI hK F p.1.rep) ∘
        fun cl => (cl, fibMask kI c2 f S W1 cl.groups,
          fOff kI cl.groups))).sum = k := hB
  rw [hA', hB'] at hKn
  have hidx : (T * (W2 : ℤ) + ((k * f : ℕ) : ℤ)).toNat =
      T.toNat * W2 + k * f := by
    have e : T * (W2 : ℤ) + ((k * f : ℕ) : ℤ) =
        ((T.toNat * W2 + k * f : ℕ) : ℤ) := by
      push_cast
      rw [hTn]
    rw [e, Int.toNat_natCast]
  have hbit := hKn.2
  rw [hidx] at hbit
  rw [knapsack] at hj2
  rw [hj2] at hbit
  exact absurd hbit (by simp)

end Index

/-! ### On the groups -/

section Group

/-- `t` keeps the sums of a `t`-invariant function over the fibres of `π`: the fibre over
`t y` is `t ·` the fibre over `y`. -/
theorem sum_fibre_nsmul {A B : Type*} [AddCommGroup A] [Fintype A] [AddCommGroup B]
    [DecidableEq B] (π : A →+ B) {t : ℕ} (hA : Function.Bijective fun x : A => t • x)
    (hB : Function.Injective fun x : B => t • x) {M : Type*} [AddCommMonoid M] (f : A → M)
    (hf : ∀ x, f (t • x) = f x) (y : B) :
    ∑ x ∈ Finset.univ.filter (fun x => π x = t • y), f x =
      ∑ x ∈ Finset.univ.filter (fun x => π x = y), f x := by
  rw [Finset.sum_filter, Finset.sum_filter,
    ← Fintype.sum_bijective _ hA (fun x => if π (t • x) = t • y then f (t • x) else 0)
      (fun x => if π x = t • y then f x else 0) (fun _ => rfl)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_nsmul, hf]
  by_cases hx : π x = y
  · simp [hx]
  · have hx' : ¬ t • π x = t • y := fun e => hx (hB e)
    simp [hx, hx']

variable {G : Type*} [AddCommGroup G] [Indexed G] [Fintype G]

theorem sum_univ_equiv {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ x : G, f (Indexed.equiv x) = ∑ i ∈ Finset.range (Indexed.size G), f i := by
  rw [Equiv.sum_comp Indexed.equiv (fun i => f i), Fin.sum_univ_eq_sum_range]

omit [Fintype G] in
theorem val_equiv_inj {a b : G} : (Indexed.equiv a : ℕ) = Indexed.equiv b ↔ a = b :=
  ⟨fun h => Indexed.equiv.injective (Fin.ext h), fun h => h ▸ rfl⟩

omit [Fintype G] in
theorem exists_equiv {i : ℕ} (hi : i < Indexed.size G) : ∃ x : G, (Indexed.equiv x : ℕ) = i :=
  ⟨Indexed.equiv.symm ⟨i, hi⟩, by simp⟩

end Group

/-- A row for the orbit-fibre check: `K = Grp es` a quotient of `G = Grp ms`, `H = Grp ds` one
of `K` with `|H| > 1` prime to `q`; `n = k − λ = q²` prime to `v`; `qs` primes with every prime
of `q` among them; each prime of `q` self-conjugate on `H` (`d ∣ p^i + 1`); `s ≥ 0` with
`s² = k + λ (v − 1)`. -/
def OFRow (ms es ds : List ℕ) (k : ℕ) (lam : ℤ) (q : ℕ) (s : ℤ) (qs : List ℕ) : Prop :=
  Dvds es ms ∧ Dvds ds es ∧ (∀ x ∈ ms, 0 < x) ∧ (∀ x ∈ es, 0 < x) ∧ (∀ x ∈ ds, 0 < x) ∧
    (k : ℤ) - lam = (q : ℤ) * q ∧ 0 < q ∧ 1 < ds.prod ∧ Nat.Coprime ds.prod q ∧
    Nat.Coprime ms.prod q ∧ (∀ p ∈ qs, IsPrimeTD p) ∧ qs.prod ^ q % q = 0 ∧
    (∀ p ∈ List.range (q + 1), q % p = 0 → IsPrimeTD p →
      ∃ i ∈ List.range (ds.prod + 1), 0 < i ∧ ∀ d ∈ ds, (p ^ i + 1) % d = 0) ∧
    0 ≤ s ∧ s * s = k + lam * ((ms.prod : ℤ) - 1)

instance (ms es ds : List ℕ) (k : ℕ) (lam : ℤ) (q : ℕ) (s : ℤ) (qs : List ℕ) :
    Decidable (OFRow ms es ds k lam q s qs) := by
  unfold OFRow; infer_instance

/-- R73's rules 1 and 2: a row meeting `OFRow` and `rowCheck` has no SDS. -/
theorem not_hasSDS_of_row {ms es ds : List ℕ} {k : ℕ} {lam : ℤ} {q : ℕ} {s : ℤ} {qs : List ℕ}
    {fixTs : List (ℕ × List ℕ)} {f : ℕ} {classes : List Cls} (h : OFRow ms es ds k lam q s qs)
    (hc : rowCheck ms es ds k lam q s qs fixTs f classes = true) (inst : Fintype (Grp ms)) :
    ¬ @HasSDS (Grp ms) _ inst k lam := by
  rintro ⟨D₀, hD₀⟩
  obtain ⟨hem, hde, hms, hes, hds, hn, hq0, hN1, hcop, hcopv, hqs, hrad, hsc, hs0, hss⟩ := h
  obtain ⟨hms', hc1⟩ := onGrp_spec hc
  obtain ⟨hds', hc2⟩ := onGrp_spec hc1
  simp only [Bool.and_eq_true] at hc2
  obtain ⟨⟨⟨⟨-, hfixTs⟩, hpart⟩, hcls⟩, hjob⟩ := hc2
  let iG : Indexed (Grp ms) := Grp.indexed ms hms'
  let fK : Fintype (Grp es) := Grp.fintype es hes
  let iK : Indexed (Grp es) := Grp.indexed es hes
  let fH : Fintype (Grp ds) := Grp.fintype ds hds
  let iH : Indexed (Grp ds) := Grp.indexed ds hds'
  have hvG : Indexed.size (Grp ms) = ms.prod := size_grp ms hms'
  have hvK : Indexed.size (Grp es) = es.prod := size_grp es hes
  have hvH : Indexed.size (Grp ds) = ds.prod := size_grp ds hds'
  have hcG : Fintype.card (Grp ms) = ms.prod := Grp.card_eq ms
  have hcK : Fintype.card (Grp es) = es.prod := Grp.card_eq es
  have hcH : Fintype.card (Grp ds) = ds.prod := Grp.card_eq ds
  have hdvdK : es.prod ∣ ms.prod := Dvds.prod_dvd _ _ hem
  have hdvdH : ds.prod ∣ es.prod := Dvds.prod_dvd _ _ hde
  have hq' : (q : ℤ) ≠ 0 := by exact_mod_cast hq0.ne'
  -- every prime of `q` is self-conjugate on `H`
  have hscH : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ q →
      ∃ i : ℕ, 0 < i ∧ ∀ x : Grp ds, p ^ i • x = -x := by
    intro p hp hpq
    have hpq' : p ∣ q := Int.natCast_dvd_natCast.1 hpq
    obtain ⟨i, -, hi, hdi⟩ := hsc p (List.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd hq0 hpq')))
      (Nat.mod_eq_zero_of_dvd hpq') (isPrimeTD_of_prime hp)
    refine ⟨i, hi, fun x => ?_⟩
    have := Grp.nsmul_eq_zero (N := p ^ i + 1) ds
      (fun d hd' => Nat.dvd_of_mod_eq_zero (hdi d hd')) x
    rw [add_smul, one_smul] at this
    exact eq_neg_of_add_eq_zero_left this
  -- `t ∈ ts` acts bijectively on `G`, `K` and `H`
  have hbij : ∀ (L : List ℕ) [Fintype (Grp L)], L.prod ∣ ms.prod →
      ∀ t (fs : List ℕ), MultOk (Indexed.size (Grp ms)) ms qs t fs = true →
       
      Function.Bijective fun x : Grp L => t • x := by
    intro L _ hL t fs ht
    refine Finite.injective_iff_bijective.1 ?_
    simpa only [natCast_zsmul] using zsmul_injective_of_isCoprime (G := Grp L) (z := t)
      (Nat.isCoprime_iff_coprime.2 (by
        rw [Grp.card_eq]
        exact Nat.Coprime.coprime_dvd_right hL (hvG ▸ (multOk_spec hqs hrad ht).1)))
  have hbG := hbij ms dvd_rfl
  have hbK := hbij es hdvdK
  have hbH := hbij ds (hdvdH.trans hdvdK)
  -- an SDS with sign sum `s` dies
  have key : ∀ D : Grp ms → SignType, IsSDS k lam D → ∑ x, (D x : ℤ) = s → False := by
    intro D hD hsum
    have hn0 : (k : ℤ) - lam ≠ 0 := by rw [hn]; exact mul_ne_zero hq' hq'
    have hcopn : IsCoprime (Fintype.card (Grp ms) : ℤ) ((k : ℤ) - lam) := by
      rw [hn, hcG]
      exact (Nat.isCoprime_iff_coprime.2 hcopv).mul_right (Nat.isCoprime_iff_coprime.2 hcopv)
    obtain ⟨a, ha⟩ := hD.exists_translate_fixed' hn0 hcopn
    set D' : Grp ms → SignType := fun x => D (x + a) with hD'def
    have hD' : IsSDS k lam D' := hD.translate a
    have hfixG : ∀ t (fs : List ℕ), MultOk (Indexed.size (Grp ms)) ms qs t fs = true →
        ∀ x, D' (t • x) = D' x := by
      intro t fs ht x
      obtain ⟨htv, hpf⟩ := multOk_spec hqs hrad ht
      refine ha t (by rw [hcG, ← hvG]; exact htv) (fun p hp hpn => ?_) x
      rw [hn] at hpn
      have hpq : p ∣ q := Int.natCast_dvd_natCast.1
        (((Nat.prime_iff_prime_int.1 hp).dvd_or_dvd hpn).elim id id)
      obtain ⟨e, he⟩ := hpf p hp hpq
      exact ⟨e, Grp.nsmul_eq_of_mod ms he⟩
    have hsum' : ∑ x, (D' x : ℤ) = s := by
      rw [← hsum]
      exact Fintype.sum_equiv (Equiv.addRight a) _ _ fun _ => rfl
    have hρs := quot_surjective ms es hem
    have hκs := quot_surjective es ds hde
    set ρ := quot ms es hem with hρ
    set κ := quot es ds hde with hκ
    have hψs : Function.Surjective (κ.comp ρ) := hκs.comp hρs
    have hcardK : Fintype.card (Grp ms) = ms.prod / es.prod * Fintype.card (Grp es) := by
      rw [hcG, hcK, Nat.div_mul_cancel hdvdK]
    have hcardH : Fintype.card (Grp es) = es.prod / ds.prod * Fintype.card (Grp ds) := by
      rw [hcK, hcH, Nat.div_mul_cancel hdvdH]
    obtain ⟨b, h₀, ε, hε, hY, hbs⟩ := FibreBlock.IsSDS.rigid_fibres hD' hψs hn hq0.ne' hscH
      (by rw [hcH]; exact Nat.isCoprime_iff_coprime.2 hcop) (by rw [hcH]; omega)
    -- invariance under `ts`
    have hYinv : ∀ t (fs : List ℕ), MultOk (Indexed.size (Grp ms)) ms qs t fs = true →
        ∀ y, contract ρ D' (t • y) = contract ρ D' y := fun t fs ht y =>
      sum_fibre_nsmul ρ (hbG t fs ht) (hbK t fs ht).1 (fun x => (D' x : ℤ))
        (fun x => by rw [hfixG t fs ht]) y
    have hWinv : ∀ t (fs : List ℕ), MultOk (Indexed.size (Grp ms)) ms qs t fs = true →
        ∀ y, ∑ x ∈ Finset.univ.filter (fun x => ρ x = t • y),
        (D' x : ℤ).natAbs = ∑ x ∈ Finset.univ.filter (fun x => ρ x = y), (D' x : ℤ).natAbs :=
      fun t fs ht y => sum_fibre_nsmul ρ (hbG t fs ht) (hbK t fs ht).1 (fun x => (D' x : ℤ).natAbs)
        (fun x => by rw [hfixG t fs ht]) y
    have hψinv : ∀ t (fs : List ℕ), MultOk (Indexed.size (Grp ms)) ms qs t fs = true →
        ∀ h, contract (κ.comp ρ) D' (t • h) = contract (κ.comp ρ) D' h :=
      fun t fs ht h => sum_fibre_nsmul (κ.comp ρ) (hbG t fs ht) (hbH t fs ht).1
        (fun x => (D' x : ℤ))
        (fun x => by rw [hfixG t fs ht]) h
    have hh0 : ∀ t (fs : List ℕ), MultOk (Indexed.size (Grp ms)) ms qs t fs = true →
        t • h₀ = h₀ := by
      intro t fs ht
      by_contra hne
      have h1 := hψinv t fs ht h₀
      rw [hY, hY] at h1
      simp only [hne, ↓reduceIte, add_zero] at h1
      have h2 : ε * q = 0 := by linarith
      rcases mul_eq_zero.1 h2 with h3 | h3
      · rcases hε with rfl | rfl <;> simp at h3
      · exact hq' h3
    -- numbers
    let F : ℕ → ℤ := fun i =>
      if hi : i < Indexed.size (Grp ms) then (D' (Indexed.equiv.symm ⟨i, hi⟩) : ℤ) else 0
    have hFe : ∀ x : Grp ms, F (Indexed.equiv x) = D' x := fun x => by simp [F]
    have hkIx : ∀ x : Grp ms, qIdx ms es (Indexed.equiv x) = (Indexed.equiv (ρ x) : ℕ) :=
      qIdx_spec ms es hem hms' hes
    have hhKy : ∀ y : Grp es, qIdx es ds (Indexed.equiv y) = (Indexed.equiv (κ y) : ℕ) :=
      qIdx_spec es ds hde hes hds'
    have hYi : ∀ y : Grp es, Yi (Indexed.size (Grp ms)) (qIdx ms es) F (Indexed.equiv y) =
        contract ρ D' y := by
      intro y
      unfold Yi contract
      rw [Finset.sum_filter, ← sum_univ_equiv (G := Grp ms)
        (fun i => if qIdx ms es i = Indexed.equiv y then F i else 0), Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [hkIx, val_equiv_inj, hFe]
    have hWi : ∀ y : Grp es, Wi (Indexed.size (Grp ms)) (qIdx ms es) F (Indexed.equiv y) =
        ∑ x ∈ Finset.univ.filter (fun x => ρ x = y), (D' x : ℤ).natAbs := by
      intro y
      unfold Wi
      rw [Finset.sum_filter, ← sum_univ_equiv (G := Grp ms)
        (fun i => if qIdx ms es i = Indexed.equiv y then (F i).natAbs else 0), Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [hkIx, val_equiv_inj, hFe]
    -- sums over the `K`-numbers over an `H`-point
    have hKsum : ∀ {M : Type} [AddCommMonoid M] (f : ℕ → M) (h : Grp ds),
        ∑ y ∈ (Finset.range es.prod).filter (fun y => qIdx es ds y = Indexed.equiv h), f y =
          ∑ y ∈ Finset.univ.filter (fun y : Grp es => κ y = h), f (Indexed.equiv y) := by
      intro M _ f h
      rw [← hvK, Finset.sum_filter, ← sum_univ_equiv (G := Grp es)
        (fun i => if qIdx es ds i = Indexed.equiv h then f i else 0), Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [hhKy, val_equiv_inj]
    have hfsum : ∀ h : Grp ds, fsumI (Indexed.size (Grp ms)) es.prod (qIdx ms es) (qIdx es ds) F
        (Indexed.equiv h) = contract (κ.comp ρ) D' h := by
      intro h
      unfold fsumI
      rw [hKsum, MF.contract_comp_sum]
      exact Finset.sum_congr rfl fun y _ => hYi y
    have hfsq : ∀ h : Grp ds, fsqI (Indexed.size (Grp ms)) es.prod (qIdx ms es) (qIdx es ds) F
        (Indexed.equiv h) = ∑ y ∈ Finset.univ.filter (fun y => κ y = h),
          contract ρ D' y * contract ρ D' y := by
      intro h
      unfold fsqI
      rw [hKsum]
      exact Finset.sum_congr rfl fun y _ => by rw [hYi]
    have hfwt : ∀ h : Grp ds, fwtI (Indexed.size (Grp ms)) es.prod (qIdx ms es) (qIdx es ds) F
        (Indexed.equiv h) = ∑ y ∈ Finset.univ.filter (fun y => κ y = h),
          ∑ x ∈ Finset.univ.filter (fun x => ρ x = y), (D' x : ℤ).natAbs := by
      intro h
      unfold fwtI
      rw [hKsum]
      exact Finset.sum_congr rfl fun y _ => by rw [hWi]
    have hc1K : 1 ≤ ms.prod / es.prod := one_le_of_card hcardK
    refine false_of_check (v := Indexed.size (Grp ms)) (NK := es.prod) (kI := qIdx ms es)
      (hK := qIdx es ds) (F := F) (b := b) (ε := ε) (h0 := (Indexed.equiv h₀ : ℕ))
      hfixTs hpart hcls (by omega) (Nat.lt_succ_self _) hjob
      ?hF ?hfix ?hc2 ?hkI ?hcK ?hhK hε (Indexed.equiv h₀).isLt ?hbs ?hrig ?hh0
      ?hinv ?hT ?hk
    case hF =>
      intro i hi
      obtain ⟨x, rfl⟩ := exists_equiv (G := Grp ms) hi
      rw [hFe]
      cases D' x <;> simp
    case hfix =>
      intro t fs ht i hi
      obtain ⟨x, rfl⟩ := exists_equiv (G := Grp ms) hi
      rw [← Indexed.equiv_nsmul x t t le_rfl, hFe, hFe, hfixG t fs ht]
    case hc2 =>
      intro y hy
      rw [← hvK] at hy
      obtain ⟨y, rfl⟩ := exists_equiv (G := Grp es) hy
      rw [Finset.card_filter, ← sum_univ_equiv (G := Grp ms)
        (fun i => if qIdx ms es i = Indexed.equiv y then 1 else 0)]
      simp only [hkIx, val_equiv_inj]
      rw [← Finset.card_filter, hvG]
      exact card_fibre_eq hρs hcardK y
    case hkI =>
      intro i hi
      obtain ⟨x, rfl⟩ := exists_equiv (G := Grp ms) hi
      rw [hkIx, ← hvK]
      exact (Indexed.equiv (ρ x)).isLt
    case hcK =>
      intro h hh
      obtain ⟨h, rfl⟩ := exists_equiv (G := Grp ds) hh
      rw [Finset.card_eq_sum_ones, hKsum (fun _ => 1), ← Finset.card_eq_sum_ones, hvH]
      exact card_fibre_eq hκs hcardH h
    case hhK =>
      intro y hy
      rw [← hvK] at hy
      obtain ⟨y, rfl⟩ := exists_equiv (G := Grp es) hy
      rw [hhKy]
      exact (Indexed.equiv (κ y)).isLt
    case hbs =>
      rw [hvH, ← hcH, hbs, hsum']
    case hrig =>
      intro h hh
      obtain ⟨h, rfl⟩ := exists_equiv (G := Grp ds) hh
      rw [hfsum, hY]
      simp only [val_equiv_inj]
    case hh0 =>
      intro t fs ht
      rw [← Indexed.equiv_nsmul h₀ t t le_rfl, hh0 t fs ht]
    case hinv =>
      intro t fs ht h hh
      obtain ⟨h, rfl⟩ := exists_equiv (G := Grp ds) hh
      rw [← Indexed.equiv_nsmul h t t le_rfl, hfsq, hfsq, hfwt, hfwt]
      refine ⟨sum_fibre_nsmul κ (hbK t fs ht) (hbH t fs ht).1 _ (fun y => by rw [hYinv t fs ht]) h,
        sum_fibre_nsmul κ (hbK t fs ht) (hbH t fs ht).1 _ (fun y => hWinv t fs ht y) h⟩
    case hT =>
      have hsq := hD'.contract_sq ρ
      rw [card_fibre_eq hρs hcardK 0] at hsq
      rw [← hvK, ← sum_univ_equiv (G := Grp es) (fun y => Yi (Indexed.size (Grp ms))
        (qIdx ms es) F y * Yi (Indexed.size (Grp ms)) (qIdx ms es) F y)]
      simp only [hYi]
      rw [hsq, hvG, hvK, Nat.cast_sub hc1K, Nat.cast_one]
      linear_combination hn
    case hk =>
      have h1 := hD'.sum_abs
      rw [← sum_univ_equiv (G := Grp ms) (fun i => (F i).natAbs)]
      simp only [hFe]
      have h2 : ((∑ x, (D' x : ℤ).natAbs : ℕ) : ℤ) = k := by
        rw [Nat.cast_sum]
        simp only [Int.natCast_natAbs]
        exact h1
      exact_mod_cast h2
  -- the sign of `Σ D`
  have hsq := hD₀.sum_sq
  rw [hcG] at hsq
  have hss' : (∑ x, (D₀ x : ℤ)) * (∑ x, (D₀ x : ℤ)) = s * s := by rw [← sq, hsq, hss]
  rcases mul_self_eq_mul_self_iff.1 hss' with h1 | h1
  · exact key D₀ hD₀ h1
  · refine key (fun x => -D₀ x) hD₀.neg ?_
    simp only [SignType.coe_neg, Finset.sum_neg_distrib, h1, neg_neg]


end OrbitFibres

end SignedDifferenceSets

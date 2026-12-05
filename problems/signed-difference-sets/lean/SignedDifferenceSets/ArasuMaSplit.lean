module

public import SignedDifferenceSets.ArasuMa

/-!
# Splitting the `X₀` search over several declarations

The kernel keeps every reduction of one declaration in memory, so `x0Search` on `ZMod 44` or
`ZMod 70` (tens of thousands of nodes) is split: `frontier0` lists the nodes `d` levels down
that `valSearch0` does not cut (as `CosetSearch.Node`s, `ab = mm = 0`), `x0Top` checks the
cycle labels and their number, `x0Slice` runs a slice of them, and `x0Search_of_slices` joins
slices covering every node (`CosetSearch.all_of_slices`).
-/

@[expose] public section

namespace SignedDifferenceSets.ArasuMa

open CosetSearch OrbitSearch

/-- The nodes `d` levels below `valSearch0`'s node that it does not cut. -/
def frontier0 (C QN ST : ℕ) :
    ℕ → List (ℕ × ℕ) → ℕ → List ℕ → ℕ → ℕ → List Node
  | 0, cls, rem, pre, su, sq => [⟨cls, rem, pre, su, sq, 0, 0⟩]
  | _ + 1, [], rem, pre, su, sq => [⟨[], rem, pre, su, sq, 0, 0⟩]
  | d + 1, (_, z) :: cls, rem, pre, su, sq =>
    flatNat (fun u => if keepN C QN ST z rem su sq u then
        frontier0 C QN ST d cls (rem - z) (u :: pre) (su + z * u)
          (sq + z * (ndist C u * ndist C u))
      else [])
      (spanN C ST z rem su).1 (spanN C ST z rem su).2

/-- `valSearch0` from a node. -/
def run0 (Ws : List (List (List ℕ))) (C QN ST : ℕ) (nd : Node) : Bool :=
  valSearch0 Ws C QN ST nd.cls nd.rem nd.pre nd.su nd.sq

/-- `valSearch0` holds at a node when it holds at every node of its frontier. -/
theorem valSearch0_of_frontier {Ws : List (List (List ℕ))} {C QN ST : ℕ} :
    ∀ (d : ℕ) (cls : List (ℕ × ℕ)) (rem : ℕ) (pre : List ℕ) (su sq : ℕ),
      (∀ nd ∈ frontier0 C QN ST d cls rem pre su sq, run0 Ws C QN ST nd = true) →
      valSearch0 Ws C QN ST cls rem pre su sq = true
  | 0, _, _, _, _, _, h => h _ List.mem_cons_self
  | _ + 1, [], _, _, _, _, h => h _ List.mem_cons_self
  | d + 1, (r, z) :: cls, rem, pre, su, sq, h => by
    simp only [valSearch0_cons, allNat_iff]
    intro u h1 h2
    cases hk : keepN C QN ST z rem su sq u
    · rfl
    · simp only [Bool.not_true, Bool.false_or]
      refine valSearch0_of_frontier d cls _ _ _ _ fun nd hn => h nd ?_
      simp only [frontier0, mem_flatNat]
      exact ⟨u, h1, h2, by simpa only [hk, ↓reduceIte] using hn⟩

/-- `x0Search`'s nodes `d` levels down. -/
def x0Nodes (w n t : ℕ) (s : ℤ) (d : ℕ) : List Node :=
  frontier0 2 n (s + 2 * w).toNat d (sortedCls w (fun a b => (a + b) % w) t)
    (wsumN (fun _ => 1) (sortedCls w (fun a b => (a + b) % w) t)) [] 0 0

/-- `x0Search` from a node. -/
def x0Run (w n t : ℕ) (s : ℤ) (nd : Node) : Bool :=
  run0 (shiftWs w (fun a b => (a + b) % w) t) 2 n (s + 2 * w).toNat nd

/-- The nodes `a, …, b − 1` of `x0Nodes` pass. -/
def x0Slice (w n t : ℕ) (s : ℤ) (d a b : ℕ) : Bool :=
  sliceOK (x0Nodes w n t s d) (x0Run w n t s) a b

/-- The top of the split search: labels checked, at most `N` nodes `d` levels down. -/
def x0Top (w n t : ℕ) (s : ℤ) (d N : ℕ) : Bool :=
  cycLabelsOK w (fun a b => (a + b) % w) t && decide ((x0Nodes w n t s d).length ≤ N)

/-- The split search: the top and slices from `0` past the last node give `x0Search`. -/
theorem x0Search_of_slices {w n t : ℕ} {s : ℤ} {d N : ℕ} (htop : x0Top w n t s d N = true)
    (cuts : List ℕ) (hs : SlicesPass (x0Slice w n t s d) (0 :: cuts))
    (hl : N ≤ lastCut 0 cuts) : x0Search w n t s = true := by
  simp only [x0Top, Bool.and_eq_true, decide_eq_true_eq] at htop
  unfold x0Search x0Check
  rw [htop.1, Bool.true_and]
  refine valSearch0_of_frontier d _ _ _ _ _ fun nd hn => ?_
  exact all_of_slices (P := x0Nodes w n t s d) (run := x0Run w n t s) cuts 0 hs
    (htop.2.trans hl) nd (by rw [List.drop_zero]; exact hn)

/-- `A1Row` from its parts (for rows whose searches are split). -/
theorem a1Row_of {m : ℕ} [NeZero m] {k : ℕ} {lam : ℤ} {n p w e t t' K b0 s : ℕ}
    (hB : A1Base m k lam n p w e t t' K b0) (hs : s * s = n) (h1 : x0Search w n p s = true)
    (h2 : x0Search w n p (-(s : ℤ)) = true) : A1Row m k lam n p w e t t' K b0 s := by
  unfold A1Row
  exact ⟨hB, hs, h1, h2⟩

end SignedDifferenceSets.ArasuMa

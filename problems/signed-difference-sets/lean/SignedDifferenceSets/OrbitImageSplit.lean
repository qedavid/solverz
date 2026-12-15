module

public import SignedDifferenceSets.OrbitImage

/-!
# Splitting a chained F2 search over several declarations

`OrbitImage.f2Check` runs one search through a chain of levels; its kernel check holds memory
in proportion to the nodes it visits. `front d` lists the nodes `d` steps below a node of that
search, in the order it visits them (a step: a level's start, one class's value, a leaf handing
its image to the next level), and drops the branches the search cuts. `run_of_front`: a node
passes when every node of its frontier does. `f2Top` counts the frontier of the whole check,
`f2Slice` checks the frontier nodes `a, …, b − 1`; `f2Check_of_slices` joins them (as
`CosetSearch.cosetSlice`), so each slice is its own declaration.
-/

@[expose] public section

namespace SignedDifferenceSets

namespace OrbitImage

open CosetSearch OrbitSearch OrbitFibres LiftSearch

/-- `f` on `Indexed`'s numbering of `Grp ds`; `dflt` unless every factor is positive. -/
def onGrpD {α : Type} (ds : List ℕ) (dflt : α) (f : ℕ → (ℕ → ℕ → ℕ) → α) : α :=
  if h : ∀ d ∈ ds, 0 < d then
    f (@Indexed.size (Grp ds) _ (Grp.indexed ds h))
      (@Indexed.addIdx (Grp ds) _ (Grp.indexed ds h))
  else dflt

/-- A node of the chained search: a level's start (`chainRun` on the levels `dss` above `dp`
with image `Z`) or a point inside level `ds` (the arguments of its `fSearch`, then the levels
`rest`). -/
inductive FNode where
  | start (dss : List (List ℕ)) (dp : List ℕ) (Z : List ℤ)
  | mid (ds : List ℕ) (rest : List (List ℕ)) (Z : List ℤ) (cls : List FCls) (rem : ℕ)
      (pre : List (ℕ × ℕ)) (su sq acc : ℕ)

section Run

variable (v : ℕ) (labG : ℕ → ℕ) (ms : List ℕ) (k : ℕ) (lam s : ℤ) (t : ℕ)

/-- The search from a node, as `chainRun` runs it. -/
def FNode.run : FNode → Bool
  | .start dss dp Z => chainRun v labG ms k lam s t dss dp Z
  | .mid ds rest Z cls rem pre su sq acc => onGrp ds fun NH addH =>
    fSearch (shiftWs NH addH t) (v / NH) (k + lam * (((v / NH : ℕ) : ℤ) - 1)).toNat k
      (s + ((v / NH * NH : ℕ) : ℤ)).toNat (lam * (v / NH : ℕ)) Z
      (fun pre => chainRun v labG ms k lam s t rest ds (vecOf NH (v / NH) (cycLab NH addH t) pre))
      cls rem pre su sq acc

/-- The nodes `d` steps below a node that the search does not cut, in its order. -/
def front : ℕ → FNode → List FNode
  | 0, n => [n]
  | _ + 1, .start [] dp Z => [.start [] dp Z]
  | d + 1, .start (ds :: rest) dp Z => onGrpD ds [.start (ds :: rest) dp Z] fun NH addH =>
    bif decide (Dvds ds ms) && decide (Dvds dp ds) && cycLabelsOK NH addH t &&
        (List.range v).all (fun i => qIdx ds dp (qIdx ms ds i) == qIdx ms dp i) then
      front d (.mid ds rest Z (lvlCls v (v / NH) labG (qIdx ms ds) NH addH t (qIdx ds dp) dp.prod)
        NH [] 0 0 1)
    else [.start (ds :: rest) dp Z]
  | d + 1, .mid ds rest Z [] rem pre su sq acc =>
    onGrpD ds [.mid ds rest Z [] rem pre su sq acc] fun NH addH =>
    bif (Nat.beq su (s + ((v / NH * NH : ℕ) : ℤ)).toNat &&
        Nat.beq sq (k + lam * (((v / NH : ℕ) : ℤ) - 1)).toNat && acc.testBit k) &&
        !leafKilledN (shiftWs NH addH t) (lam * (v / NH : ℕ)) (v / NH)
          (pre.reverse.map Prod.snd) then
      front d (.start rest ds (vecOf NH (v / NH) (cycLab NH addH t) pre))
    else []
  | d + 1, .mid ds rest Z (cl :: cls) rem pre su sq acc =>
    onGrpD ds [.mid ds rest Z (cl :: cls) rem pre su sq acc] fun NH _addH =>
    cl.opts.flatMap fun p =>
      bif keepN (v / NH) (k + lam * (((v / NH : ℕ) : ℤ) - 1)).toNat
          (s + ((v / NH * NH : ℕ) : ℤ)).toNat cl.size rem su sq p.1 &&
          !Nat.beq (accL k (v / NH) (Nat.sub rem cl.size) cl.size p.2 acc) 0 &&
          cl.chks.all (chkOK (v / NH) Z ((cl.root, p.1) :: pre)) then
        front d (.mid ds rest Z cls (Nat.sub rem cl.size) ((cl.root, p.1) :: pre)
          (Nat.add su (Nat.mul cl.size p.1))
          (Nat.add sq (Nat.mul cl.size (Nat.mul (ndist (v / NH) p.1) (ndist (v / NH) p.1))))
          (accL k (v / NH) (Nat.sub rem cl.size) cl.size p.2 acc))
      else []

theorem onGrp_pos {ds : List ℕ} (hds : ∀ d ∈ ds, 0 < d) (f : ℕ → (ℕ → ℕ → ℕ) → Bool) :
    onGrp ds f = f (@Indexed.size (Grp ds) _ (Grp.indexed ds hds))
      (@Indexed.addIdx (Grp ds) _ (Grp.indexed ds hds)) := by
  simp only [onGrp, dite_eq_left hds]

theorem onGrpD_pos {α : Type} {ds : List ℕ} (hds : ∀ d ∈ ds, 0 < d) (dflt : α)
    (f : ℕ → (ℕ → ℕ → ℕ) → α) :
    onGrpD ds dflt f = f (@Indexed.size (Grp ds) _ (Grp.indexed ds hds))
      (@Indexed.addIdx (Grp ds) _ (Grp.indexed ds hds)) := by
  simp only [onGrpD, dite_eq_left hds]

theorem onGrpD_neg {α : Type} {ds : List ℕ} (hds : ¬ ∀ d ∈ ds, 0 < d) (dflt : α)
    (f : ℕ → (ℕ → ℕ → ℕ) → α) : onGrpD ds dflt f = dflt := by
  simp only [onGrpD, dite_eq_right hds]

theorem fSearch_nil_of {Ws : List (List (List ℕ))} {C QN k ST : ℕ} {T : ℤ} {Z : List ℤ}
    {next : List (ℕ × ℕ) → Bool} {rem : ℕ} {pre : List (ℕ × ℕ)} {su sq acc : ℕ}
    (h : ((Nat.beq su ST && Nat.beq sq QN && acc.testBit k) &&
      !leafKilledN Ws T C (pre.reverse.map Prod.snd)) = true → next pre = true) :
    fSearch Ws C QN k ST T Z next [] rem pre su sq acc = true := by
  simp only [fSearch]
  cases hA : (Nat.beq su ST && Nat.beq sq QN && acc.testBit k) <;>
    cases hK : leafKilledN Ws T C (pre.reverse.map Prod.snd) <;> simp_all

theorem fSearch_cons_of {Ws : List (List (List ℕ))} {C QN k ST : ℕ} {T : ℤ} {Z : List ℤ}
    {next : List (ℕ × ℕ) → Bool} {cl : FCls} {cls : List FCls} {rem : ℕ} {pre : List (ℕ × ℕ)}
    {su sq acc : ℕ}
    (h : ∀ p ∈ cl.opts, (keepN C QN ST cl.size rem su sq p.1 &&
      !Nat.beq (accL k C (Nat.sub rem cl.size) cl.size p.2 acc) 0 &&
      cl.chks.all (chkOK C Z ((cl.root, p.1) :: pre))) = true →
      fSearch Ws C QN k ST T Z next cls (Nat.sub rem cl.size) ((cl.root, p.1) :: pre)
        (Nat.add su (Nat.mul cl.size p.1))
        (Nat.add sq (Nat.mul cl.size (Nat.mul (ndist C p.1) (ndist C p.1))))
        (accL k C (Nat.sub rem cl.size) cl.size p.2 acc) = true) :
    fSearch Ws C QN k ST T Z next (cl :: cls) rem pre su sq acc = true := by
  unfold fSearch
  rw [List.all_eq_true]
  intro p hp
  cases h1 : keepN C QN ST cl.size rem su sq p.1 <;>
    cases h2 : Nat.beq (accL k C (Nat.sub rem cl.size) cl.size p.2 acc) 0 <;>
    cases h3 : cl.chks.all (chkOK C Z ((cl.root, p.1) :: pre)) <;> simp_all

/-- A node passes when every node of its frontier does. -/
theorem run_of_front : ∀ (d : ℕ) (n : FNode),
    (∀ m ∈ front v labG ms k lam s t d n, m.run v labG ms k lam s t = true) →
      n.run v labG ms k lam s t = true
  | 0, n, h => h n (by simp [front])
  | _ + 1, .start [] dp Z, h => h _ (by simp [front])
  | d + 1, .start (ds :: rest) dp Z, h => by
    by_cases hds : ∀ x ∈ ds, 0 < x
    · simp only [front, onGrpD_pos hds] at h
      simp only [FNode.run, chainRun, onGrp_pos hds]
      cases hc : (decide (Dvds ds ms) && decide (Dvds dp ds) &&
          cycLabelsOK (@Indexed.size (Grp ds) _ (Grp.indexed ds hds))
            (@Indexed.addIdx (Grp ds) _ (Grp.indexed ds hds)) t &&
          (List.range v).all (fun i => qIdx ds dp (qIdx ms ds i) == qIdx ms dp i))
      · rw [hc] at h
        have h0 := h (.start (ds :: rest) dp Z) (by simp)
        simp only [FNode.run, chainRun, onGrp_pos hds, hc] at h0
        exact h0
      · rw [hc] at h
        have hm := run_of_front d _ h
        simp only [FNode.run, onGrp_pos hds] at hm
        simp only [Bool.true_and, hm]
    · simp only [front, onGrpD_neg hds] at h
      exact h _ (by simp)
  | d + 1, .mid ds rest Z [] rem pre su sq acc, h => by
    by_cases hds : ∀ x ∈ ds, 0 < x
    · simp only [front, onGrpD_pos hds] at h
      simp only [FNode.run, onGrp_pos hds]
      refine fSearch_nil_of fun hc => ?_
      rw [hc] at h
      exact run_of_front d _ h
    · simp only [front, onGrpD_neg hds] at h
      exact h _ (by simp)
  | d + 1, .mid ds rest Z (cl :: cls) rem pre su sq acc, h => by
    by_cases hds : ∀ x ∈ ds, 0 < x
    · simp only [front, onGrpD_pos hds] at h
      simp only [FNode.run, onGrp_pos hds]
      refine fSearch_cons_of fun p hp hc => ?_
      have hm := run_of_front d _ fun m hm => h m (List.mem_flatMap.2 ⟨p, hp, by
        simpa only [hc, Bool.cond_true] using hm⟩)
      simp only [FNode.run, onGrp_pos hds] at hm
      exact hm
    · simp only [front, onGrpD_neg hds] at h
      exact h _ (by simp)

end Run

/-! ### Slices -/

/-- The nodes `a, …, b − 1` of `P` pass `run`. -/
def sliceF {α : Type} (P : List α) (run : α → Bool) (a b : ℕ) : Bool :=
  ((P.drop a).take (b - a)).all run

/-- Slices from `a` up to a last cut past the end cover every node from `a` on. -/
theorem all_of_slicesF {α : Type} {P : List α} {run : α → Bool} :
    ∀ (cuts : List ℕ) (a : ℕ), SlicesPass (sliceF P run) (a :: cuts) →
      P.length ≤ lastCut a cuts → ∀ n ∈ P.drop a, run n = true
  | [], a, _, hl, n, hn => by
    simp only [lastCut] at hl
    rw [List.drop_eq_nil_of_le hl] at hn
    simp at hn
  | b :: cuts, a, h, hl, n, hn => by
    have h' : sliceF P run a b = true ∧ SlicesPass (sliceF P run) (b :: cuts) := h
    rw [← List.take_append_drop (b - a) (P.drop a), List.mem_append, List.drop_drop] at hn
    rcases hn with hn | hn
    · exact List.all_eq_true.1 h'.1 n hn
    · exact all_of_slicesF cuts b h'.2 hl n (List.drop_subset_drop_left P (by omega) hn)

/-- The frontier, `d` steps down, of a row's chained search. -/
def f2Front (ms : List ℕ) (k : ℕ) (lam s : ℤ) (t : ℕ) (dss : List (List ℕ)) (d : ℕ)
    (v : ℕ) (addG : ℕ → ℕ → ℕ) : List FNode :=
  front v (cycLab v addG t) ms k lam s t d (.start dss (ms.map fun _ => 1) [s])

/-- The split check's top: the cycles of `t` on `G`, and at most `N` frontier nodes. -/
def f2Top (ms : List ℕ) (k : ℕ) (lam s : ℤ) (t : ℕ) (dss : List (List ℕ)) (d N : ℕ) : Bool :=
  onGrp ms fun v addG =>
    cycLabelsOK v addG t && decide ((f2Front ms k lam s t dss d v addG).length ≤ N)

/-- The frontier nodes `a, …, b − 1` all pass. -/
def f2Slice (ms : List ℕ) (k : ℕ) (lam s : ℤ) (t : ℕ) (dss : List (List ℕ)) (d a b : ℕ) :
    Bool :=
  onGrp ms fun v addG => sliceF (f2Front ms k lam s t dss d v addG)
    (FNode.run v (cycLab v addG t) ms k lam s t) a b

/-- The check from its top and slices `[0, c₁), [c₁, c₂), …` of the frontier. -/
theorem f2Check_of_slices {ms : List ℕ} {k : ℕ} {lam s : ℤ} {t : ℕ} {dss : List (List ℕ)}
    {d : ℕ} (cuts : List ℕ) (htop : f2Top ms k lam s t dss d (lastCut 0 cuts) = true)
    (hsl : SlicesPass (f2Slice ms k lam s t dss d) (0 :: cuts)) :
    f2Check ms k lam s t dss = true := by
  obtain ⟨hms, htop⟩ := onGrp_spec htop
  simp only [Bool.and_eq_true, decide_eq_true_eq] at htop
  have e : f2Slice ms k lam s t dss d = fun a b =>
      sliceF (f2Front ms k lam s t dss d (@Indexed.size (Grp ms) _ (Grp.indexed ms hms))
        (@Indexed.addIdx (Grp ms) _ (Grp.indexed ms hms)))
        (FNode.run (@Indexed.size (Grp ms) _ (Grp.indexed ms hms))
          (cycLab (@Indexed.size (Grp ms) _ (Grp.indexed ms hms))
            (@Indexed.addIdx (Grp ms) _ (Grp.indexed ms hms)) t) ms k lam s t) a b := by
    funext a b
    simp only [f2Slice, onGrp_pos hms]
  rw [e] at hsl
  simp only [f2Check, onGrp_pos hms, htop.1, Bool.true_and]
  exact run_of_front _ _ _ _ _ _ _ d _ fun n hn =>
    all_of_slicesF cuts 0 hsl htop.2 n (by rwa [List.drop_zero])

end OrbitImage

end SignedDifferenceSets

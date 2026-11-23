module

public import SignedDifferenceSets.ComplementSearch

/-!
# Cheap level data for the complement exhaust (R89's RM rows)

`cplData`'s levels read every entry `W_g[i][j]` of every shift's count matrix by list walks,
about `r⁴` steps. `pkM` packs the matrices of all shifts entrywise first (`r³` additions,
`ent_pkM`), so a level reads two entries of one matrix (`lvData2`). `cplDataG2` is `cplDataG`
with these levels (`cplDataG2_eq`); `cplExhaust_of_tree2` is `cplExhaust_of_tree` on it.
-/

@[expose] public section

namespace SignedDifferenceSets

namespace CplSearch

open OrbitSearch

/-- `x + 2^b y` entrywise, missing entries `0`. -/
def hornRow (b : ℕ) : List ℕ → List ℕ → List ℕ
  | [], ys => ys.map (2 ^ b * ·)
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x + 2 ^ b * y) :: hornRow b xs ys

/-- `X + 2^b Y` entrywise, missing rows empty. -/
def hornMat (b : ℕ) : List (List ℕ) → List (List ℕ) → List (List ℕ)
  | [], Ys => Ys.map (hornRow b [])
  | X :: Xs, [] => X :: Xs
  | X :: Xs, Y :: Ys => hornRow b X Y :: hornMat b Xs Ys

/-- The matrices `Ws` packed entrywise in fields of `b` bits. -/
def pkM (b : ℕ) : List (List (List ℕ)) → List (List ℕ)
  | [] => []
  | W :: Ws => hornMat b W (pkM b Ws)

theorem getD_nil' {α : Type*} (c : ℕ) (d : α) : ([] : List α).getD c d = d := rfl

theorem getD_map_mul (b : ℕ) : ∀ (ys : List ℕ) (c : ℕ),
    (ys.map (2 ^ b * ·)).getD c 0 = 2 ^ b * ys.getD c 0
  | [], c => by rw [List.map_nil, getD_nil', mul_zero]
  | y :: ys, 0 => by rw [List.map_cons, List.getD_cons_zero, List.getD_cons_zero]
  | y :: ys, c + 1 => by
    rw [List.map_cons, List.getD_cons_succ, List.getD_cons_succ]
    exact getD_map_mul b ys c

theorem getD_hornRow (b : ℕ) : ∀ (xs ys : List ℕ) (c : ℕ),
    (hornRow b xs ys).getD c 0 = xs.getD c 0 + 2 ^ b * ys.getD c 0
  | [], ys, c => by rw [hornRow, getD_map_mul, getD_nil', zero_add]
  | x :: xs, [], c => by rw [hornRow, getD_nil', mul_zero, add_zero]
  | x :: xs, y :: ys, 0 => by
    rw [hornRow, List.getD_cons_zero, List.getD_cons_zero, List.getD_cons_zero]
  | x :: xs, y :: ys, c + 1 => by
    rw [hornRow, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ]
    exact getD_hornRow b xs ys c

theorem ent_hornMat (b : ℕ) : ∀ (X Y : List (List ℕ)) (a c : ℕ),
    ent (hornMat b X Y) a c = ent X a c + 2 ^ b * ent Y a c
  | [], [], a, c => by
    simp only [ent, hornMat, List.map_nil, getD_nil', mul_zero, add_zero]
  | [], Y :: Ys, 0, c => by
    simp only [ent, hornMat, List.map_cons, List.getD_cons_zero, getD_nil', getD_hornRow]
  | [], Y :: Ys, a + 1, c => by
    have ih := ent_hornMat b [] Ys a c
    simp only [ent, hornMat, List.map_cons, List.getD_cons_succ, getD_nil'] at ih ⊢
    exact ih
  | X :: Xs, [], a, c => by simp only [ent, hornMat, getD_nil', mul_zero, add_zero]
  | X :: Xs, Y :: Ys, 0, c => by
    simp only [ent, hornMat, List.getD_cons_zero, getD_hornRow]
  | X :: Xs, Y :: Ys, a + 1, c => by
    have ih := ent_hornMat b Xs Ys a c
    simp only [ent, hornMat, List.getD_cons_succ] at ih ⊢
    exact ih

theorem ent_pkM (b : ℕ) : ∀ (Ws : List (List (List ℕ))) (a c : ℕ),
    ent (pkM b Ws) a c = pkL b (Ws.map fun W => ent W a c)
  | [], a, c => by simp only [pkM, ent, getD_nil', List.map_nil, pkL]
  | W :: Ws, a, c => by
    rw [pkM, ent_hornMat, ent_pkM b Ws a c, List.map_cons, pkL]

/-- Level `i`'s data read from the packed matrix `P`. -/
def lvData2 (P : List (List ℕ)) (B : ℕ) (cls : List (ℕ × ℕ)) (i : ℕ) : ℕ × ℕ × List ℕ :=
  (reachMask B (cls.drop i), ent P i i,
    (List.range i).reverse.map fun j => ent P i j + ent P j i)

theorem lvData2_pkM (sh : List (List (List ℕ) × ℕ)) (b B : ℕ) (cls : List (ℕ × ℕ)) :
    lvData2 (pkM b (sh.map Prod.fst)) B cls = lvData sh b B cls := by
  funext i
  simp only [lvData2, lvData, ent_pkM, List.map_map, Function.comp_def]
  refine congrArg _ (congrArg _ (List.map_congr_left fun j _ => ?_))
  exact pkL_add b _ _ sh

/-- `cplData` with the levels of `lvData2`. -/
def cplData2 (v : ℕ) (add : ℕ → ℕ → ℕ) (k : ℕ) (lam : ℤ) (t : ℕ) (s : ℤ) (ord : List ℕ) :
    Bool × ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × List ℕ) × List (ℕ × ℕ) :=
  let sc := fun y => mulIdx add y t t
  let b := Nat.log2 v + 1
  match scan v b sc v 0 (0, 0, 0) with
  | (_, L, Ds) =>
    let cls := ordCls v (field b L) ord
    let sh := shiftsH v add (field b L) ord k lam s
    let bw := Nat.log2 (sh.map Prod.snd).sum + 1
    let P := pkM bw (sh.map Prod.fst)
    (labelsOK v sc (field b L) (field b Ds) && ord.isPerm (roots v (field b Ds)) &&
        sh.all (fun p => decide (p.2 < 2 ^ bw)),
      bw, sh.map Prod.snd, pkL bw (sh.map Prod.snd), v - k, (((k : ℤ) - s) / 2).toNat, v + 1,
      (List.range ord.length).map (lvData2 P (v + 1) cls), cls)

theorem cplData2_eq (v : ℕ) (add : ℕ → ℕ → ℕ) (k : ℕ) (lam : ℤ) (t : ℕ) (s : ℤ)
    (ord : List ℕ) : cplData2 v add k lam t s ord = cplData v add k lam t s ord := by
  simp only [cplData2, cplData, lvData2_pkM]

/-- `cplData2` on a row `Grp ms`. -/
def cplDataG2 (ms : List ℕ) (k : ℕ) (lam : ℤ) (t : ℕ) (s : ℤ) (ord : List ℕ) :
    Bool × ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × List ℕ) × List (ℕ × ℕ) :=
  if h : ∀ m ∈ ms, 0 < m then
    cplData2 (@Indexed.size (Grp ms) _ (Grp.indexed ms h))
      (@Indexed.addIdx (Grp ms) _ (Grp.indexed ms h)) k lam t s ord
  else (false, 0, [], 0, 0, 0, 0, [], [])

theorem cplDataG2_eq (ms : List ℕ) (k : ℕ) (lam : ℤ) (t : ℕ) (s : ℤ) (ord : List ℕ) :
    cplDataG2 ms k lam t s ord = cplDataG ms k lam t s ord := by
  unfold cplDataG2 cplDataG
  split_ifs <;> simp only [cplData2_eq]

/-- `cplExhaust` from `cplDataG2`'s prechecks and slices of a split tree's leaves. -/
theorem cplExhaust_of_tree2 {ms : List ℕ} {k : ℕ} {lam : ℤ} {t : ℕ} {s : ℤ} {ord : List ℕ}
    (T : STree) (ns : List ℕ) (h1 : (cplDataG2 ms k lam t s ord).1 = true)
    (h2 : CoversFrom (goRoot (cplDataG2 ms k lam t s ord)) T.leaves 0 ns) :
    cplExhaust ms k lam t s ord = true := by
  rw [cplDataG2_eq] at h1 h2
  exact cplExhaust_of_tree T ns h1 h2

end CplSearch

end SignedDifferenceSets

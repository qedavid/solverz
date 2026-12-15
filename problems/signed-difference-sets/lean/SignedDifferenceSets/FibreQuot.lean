module

public import SignedDifferenceSets.FibreData

/-!
# F3's block program on a quotient `Q × V` (hand-over H148)

The classes `ψ_j` of a quotient `Q` of `U` have bracket `N [y ∈ K₀]` on `ker ρ` (`N = |Q|`,
`K₀ = ker ρ ∩ ⋂ ker ψ_j`), so exact inversion (`inversion_quot`) gives at every `h`
`N Σ_{y ∈ K₀} D(h + y) = t_{ρ h} + Σ_j r_j prim_j(ψ_j h)`, the left side `N g` with `|g| ≤ |K₀|`.
On a fibre `c` read at points `e_c + y_i` (`y_i ∈ ker ρ`), the block lemma makes the right side
`t_c` plus, for each class the fibre owns, its vector `r p^a η (1_{w + P} − p [w])` at the points'
levels (`vecRow`); a class the fibre does not own adds `0`.

`go` searches these sums per fibre over the classes in order (none, or one of the class's vectors)
and prunes by checks that later classes cannot change (`Chk.kills`): block sums `N ∣ Σ`,
`|Σ| ≤ N W |b|` over blocks whose sums the later vectors keep, and residues mod `M ∣ N` that the
later vectors keep. Every completion that passes has its support (owned classes) in a list;
classes marked free (a suffix) are not enumerated. `coverNone` checks that no special support and
`np` plain supports partition the enumerated classes. `not_hasSDS_of_quot` puts it together; the
row's bracket, `|K₀|`, points and vectors are `decide` checks, the searches are shared per
quotient and fibre sum.
-/

@[expose] public section

open Finset

namespace SignedDifferenceSets

namespace FibreQuot

/-! ### Integer vectors and their checks -/

/-- Entrywise sum; the longer list's tail is kept. -/
def vadd : List ℤ → List ℤ → List ℤ
  | [], w => w
  | x :: v, [] => x :: v
  | x :: v, y :: w => (x + y) :: vadd v w

theorem getD_vadd : ∀ (v w : List ℤ) (i : ℕ), (vadd v w).getD i 0 = v.getD i 0 + w.getD i 0
  | [], w, i => by simp [vadd]
  | x :: v, [], i => by simp [vadd]
  | x :: v, y :: w, 0 => by simp [vadd]
  | x :: v, y :: w, i + 1 => by simp only [vadd, List.getD_cons_succ]; exact getD_vadd v w i

theorem vadd_nil (v : List ℤ) : vadd v [] = v := by cases v <;> rfl

theorem length_vadd : ∀ v w : List ℤ, (vadd v w).length = max v.length w.length
  | [], w => by simp [vadd]
  | x :: v, [] => by simp [vadd]
  | x :: v, y :: w => by simp [vadd, length_vadd v w, Nat.succ_max_succ]

/-- The sum of `v` over the points `b`. -/
def bsum (v : List ℤ) (b : List ℕ) : ℤ := (b.map fun i => v.getD i 0).sum

theorem bsum_vadd (v w : List ℤ) (b : List ℕ) : bsum (vadd v w) b = bsum v b + bsum w b := by
  induction b with
  | nil => simp [bsum]
  | cons i b ih =>
    simp only [bsum, List.map_cons, List.sum_cons, getD_vadd] at ih ⊢
    rw [ih]; ring

/-- A check on the summed vector after a level. -/
inductive Chk where
  /-- Block sums: `N ∣ Σ_b` and `|Σ_b| ≤ N W |b|` for each block `b`. -/
  | blocks (bs : List (List ℕ))
  /-- Residues: `M ∣` every entry. -/
  | res (M : ℤ)
  /-- Every entry: `N ∣ x`, `|x| ≤ N W` (kept by no nonempty vector). -/
  | pts

/-- The check passes on `v`. -/
def Chk.ok (N W : ℤ) (v : List ℤ) : Chk → Bool
  | .blocks bs => bs.all fun b => bsum v b % N == 0 && decide (-(N * W * b.length) ≤ bsum v b) &&
      decide (bsum v b ≤ N * W * b.length)
  | .res M => v.all fun x => x % M == 0
  | .pts => v.all fun x => x % N == 0 && decide (-(N * W) ≤ x) && decide (x ≤ N * W)

/-- Adding `v` does not change the check. -/
def Chk.kills (v : List ℤ) : Chk → Bool
  | .blocks bs => bs.all fun b => bsum v b == 0
  | .res M => v.all fun x => x % M == 0
  | .pts => v.isEmpty

/-- A residue check's modulus divides `N`. -/
def Chk.valid (N : ℤ) : Chk → Bool
  | .blocks _ => true
  | .res M => N % M == 0
  | .pts => true

theorem res_all_vadd {M : ℤ} : ∀ v w : List ℤ, (w.all fun x => x % M == 0) = true →
    ((vadd v w).all fun x => x % M == 0) = (v.all fun x => x % M == 0)
  | [], w, h => by simpa [vadd] using h
  | x :: v, [], _ => rfl
  | x :: v, y :: w, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp only [vadd, List.all_cons]
    rw [res_all_vadd v w h.2]
    have e : (x + y) % M = x % M := by rw [Int.add_emod, h.1, add_zero, Int.emod_emod]
    rw [e]

theorem Chk.ok_vadd {N W : ℤ} (c : Chk) (v w : List ℤ) (h : c.kills w = true) :
    c.ok N W (vadd v w) = c.ok N W v := by
  cases c with
  | blocks bs =>
    simp only [Chk.kills, List.all_eq_true, beq_iff_eq] at h
    simp only [Chk.ok]
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    refine forall_congr' fun b => imp_congr_right fun hb => ?_
    rw [bsum_vadd, h b hb, add_zero]
  | res M => exact res_all_vadd v w h
  | pts =>
    simp only [Chk.kills, List.isEmpty_iff] at h
    rw [h, vadd_nil]

/-- The sum of a list of vectors, starting from `acc`. -/
def final (acc : List ℤ) : List (Option (List ℤ)) → List ℤ
  | [] => acc
  | c :: cs => final (vadd acc (c.getD [])) cs

theorem getD_final : ∀ (acc : List ℤ) (cs : List (Option (List ℤ))) (i : ℕ),
    (final acc cs).getD i 0 = acc.getD i 0 + (cs.map fun c => (c.getD []).getD i 0).sum
  | acc, [], i => by simp [final]
  | acc, c :: cs, i => by
    rw [final, getD_final _ cs i, getD_vadd, List.map_cons, List.sum_cons]; ring

theorem length_final : ∀ (acc : List ℤ) (cs : List (Option (List ℤ))) (n : ℕ),
    acc.length = n → (∀ c ∈ cs, ∀ v, c = some v → v.length = n) → (final acc cs).length = n
  | acc, [], n, h, _ => h
  | acc, c :: cs, n, h, hc => by
    refine length_final _ cs n ?_ fun c' hc' => hc c' (List.mem_cons_of_mem _ hc')
    rw [length_vadd, h]
    cases hcv : c with
    | none => simp
    | some v => simp [hc c List.mem_cons_self v hcv]

/-- Every check in `cs` is kept by every option, so it reads the same on `final acc os`. -/
theorem Chk.ok_final {N W : ℤ} (c : Chk) : ∀ (acc : List ℤ) (os : List (Option (List ℤ))),
    (∀ o ∈ os, ∀ v, o = some v → c.kills v = true) → c.ok N W (final acc os) = c.ok N W acc
  | acc, [], _ => rfl
  | acc, o :: os, h => by
    rw [final, Chk.ok_final c _ os fun o' ho' => h o' (List.mem_cons_of_mem _ ho')]
    cases ho : o with
    | none => simp [vadd_nil]
    | some v => exact c.ok_vadd acc v (h o List.mem_cons_self v ho)

theorem getD_mem_or (v : List ℤ) (i : ℕ) : v.getD i 0 ∈ v ∨ v.getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD]
  rcases h : v[i]? with _ | x
  · right; rfl
  · left; exact List.mem_of_getElem? h

theorem dvd_bsum {N : ℤ} {v : List ℤ} (hg : ∀ i, N ∣ v.getD i 0) :
    ∀ b : List ℕ, N ∣ bsum v b
  | [] => by simp [bsum]
  | i :: b => by
    have := dvd_bsum hg b
    simp only [bsum, List.map_cons, List.sum_cons] at this ⊢
    exact dvd_add (hg i) this

theorem abs_bsum_le {B : ℤ} {v : List ℤ} (hg : ∀ i, |v.getD i 0| ≤ B) :
    ∀ b : List ℕ, |bsum v b| ≤ B * b.length
  | [] => by simp [bsum]
  | i :: b => by
    have := abs_bsum_le hg b
    simp only [bsum, List.map_cons, List.sum_cons, List.length_cons] at this ⊢
    push_cast
    calc |v.getD i 0 + (b.map fun i => v.getD i 0).sum|
        ≤ |v.getD i 0| + |(b.map fun i => v.getD i 0).sum| := abs_add_le _ _
      _ ≤ B + B * b.length := add_le_add (hg i) this
      _ = B * (b.length + 1) := by ring

/-- A vector whose entries are `N g`, `|g| ≤ W`, passes every valid check. -/
theorem Chk.ok_of_leaf {N W : ℤ} (hNW : 0 ≤ N * W) (c : Chk) (hc : c.valid N = true)
    (v : List ℤ) (hv : ∀ x ∈ v, N ∣ x ∧ |x| ≤ N * W) : c.ok N W v = true := by
  have hg : ∀ i, N ∣ v.getD i 0 ∧ |v.getD i 0| ≤ N * W := fun i => by
    rcases getD_mem_or v i with h | h
    · exact hv _ h
    · rw [h]; exact ⟨dvd_zero _, by simpa using hNW⟩
  cases c with
  | blocks bs =>
    simp only [Chk.ok, List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    intro b _
    exact ⟨⟨Int.emod_eq_zero_of_dvd (dvd_bsum (fun i => (hg i).1) b),
      (abs_le.1 (abs_bsum_le (fun i => (hg i).2) b)).1⟩,
      (abs_le.1 (abs_bsum_le (fun i => (hg i).2) b)).2⟩
  | res M =>
    simp only [Chk.valid, beq_iff_eq] at hc
    simp only [Chk.ok, List.all_eq_true, beq_iff_eq]
    intro x hx
    exact Int.emod_eq_zero_of_dvd ((Int.dvd_of_emod_eq_zero hc).trans (hv x hx).1)
  | pts =>
    simp only [Chk.ok, List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    intro x hx
    exact ⟨⟨Int.emod_eq_zero_of_dvd (hv x hx).1, (abs_le.1 (hv x hx).2).1⟩,
      (abs_le.1 (hv x hx).2).2⟩

/-! ### The search -/

/-- A level of the search: one class. -/
structure Lvl where
  /-- Not enumerated (free levels form a suffix). -/
  free : Bool
  /-- The class's vectors. -/
  opts : List (List ℤ)
  /-- The checks after this level. -/
  chks : List Chk

/-- The default level (free). -/
def Lvl.dflt : Lvl := ⟨true, [], []⟩

/-- The checks of `l` pass on `v`. -/
def Lvl.ok (N W : ℤ) (l : Lvl) (v : List ℤ) : Bool := l.chks.all fun c => c.ok N W v

/-- Each level's checks are valid and kept by every vector of every later level. -/
def lvsOk (N : ℤ) : List Lvl → Bool
  | [] => true
  | l :: ls => (l.chks.all fun c => c.valid N && ls.all fun l' => l'.opts.all fun v => c.kills v)
      && lvsOk N ls

/-- Free levels form a suffix. -/
def suffixFree : List Lvl → Bool
  | [] => true
  | l :: ls => if l.free then ls.all (·.free) else suffixFree ls

/-- Every completion of `acc` (supports so far `sup`, reversed) that passes the checks has its
support in `L`. -/
def go (N W : ℤ) (L : List (List Bool)) : List Lvl → List ℤ → List Bool → Bool
  | [], _, sup => L.contains sup.reverse
  | l :: ls, acc, sup =>
    if l.free then go N W L ls acc (false :: sup) else
      (!l.ok N W acc || go N W L ls acc (false :: sup)) &&
        l.opts.all fun v => !l.ok N W (vadd acc v) || go N W L ls (vadd acc v) (true :: sup)

/-- The support of the choices `cs`: owned classes of the enumerated levels. -/
def supOf : List Lvl → List (Option (List ℤ)) → List Bool
  | l :: ls, c :: cs => (!l.free && c.isSome) :: supOf ls cs
  | _, _ => []

/-- The choices fit the levels: a chosen vector is one of the level's. -/
def Fits : List Lvl → List (Option (List ℤ)) → Prop
  | [], [] => True
  | l :: ls, c :: cs => (∀ v, c = some v → v ∈ l.opts) ∧ Fits ls cs
  | _, _ => False

theorem go_free (N W : ℤ) (L : List (List Bool)) : ∀ (ls : List Lvl), ls.all (·.free) = true →
    ∀ (acc acc' : List ℤ) (sup : List Bool), go N W L ls acc sup = go N W L ls acc' sup
  | [], _, _, _, _ => rfl
  | l :: ls, h, acc, acc', sup => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [go, h.1, ite_true]
    exact go_free N W L ls h.2 acc acc' _

theorem suffixFree_of_all : ∀ ls : List Lvl, ls.all (·.free) = true → suffixFree ls = true
  | [], _ => rfl
  | l :: ls, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [suffixFree, h.1, h.2]

theorem kills_of_fits (ch : Chk) : ∀ (ls : List Lvl) (cs : List (Option (List ℤ))), Fits ls cs →
    (∀ l ∈ ls, ∀ v ∈ l.opts, ch.kills v = true) → ∀ o ∈ cs, ∀ v, o = some v → ch.kills v = true
  | [], [], _, _, o, ho, _, _ => by simp at ho
  | l :: ls, c :: cs, hf, hk, o, ho, v, hv => by
    rcases List.mem_cons.1 ho with rfl | ho'
    · exact hk l List.mem_cons_self v (hf.1 v hv)
    · exact kills_of_fits ch ls cs hf.2 (fun l' hl' => hk l' (List.mem_cons_of_mem _ hl')) o ho'
        v hv
  | [], _ :: _, hf, _, _, _, _, _ => hf.elim
  | _ :: _, [], hf, _, _, _, _, _ => hf.elim

theorem go_free_eq (N W : ℤ) (L : List (List Bool)) : ∀ (ls : List Lvl), ls.all (·.free) = true →
    ∀ (acc : List ℤ) (sup : List Bool),
      go N W L ls acc sup = L.contains (sup.reverse ++ List.replicate ls.length false)
  | [], _, _, sup => by simp [go]
  | l :: ls, h, acc, sup => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [go, h.1, ite_true, go_free_eq N W L ls h.2 acc (false :: sup), List.reverse_cons,
      List.length_cons, List.replicate_succ, List.append_assoc, List.singleton_append]

theorem valid_of_lvsOk {N : ℤ} : ∀ lvls : List Lvl, lvsOk N lvls = true →
    ∀ l ∈ lvls, ∀ ch ∈ l.chks, ch.valid N = true
  | [], _, l, hl, _, _ => by simp at hl
  | l :: ls, h, l', hl', ch, hch => by
    simp only [lvsOk, Bool.and_eq_true, List.all_eq_true] at h
    rcases List.mem_cons.1 hl' with rfl | hl''
    · exact (h.1 ch hch).1
    · exact valid_of_lvsOk ls h.2 l' hl'' ch hch

/-- The search is sound: a completion that fits the levels and passes every level's checks
has its support in `L`. -/
theorem go_sound {N W : ℤ} (L : List (List Bool)) :
    ∀ (lvls : List Lvl) (acc : List ℤ) (sup : List Bool) (cs : List (Option (List ℤ))),
      lvsOk N lvls = true → suffixFree lvls = true → Fits lvls cs →
      (∀ l ∈ lvls, ∀ ch ∈ l.chks, ch.ok N W (final acc cs) = true) →
      go N W L lvls acc sup = true → sup.reverse ++ supOf lvls cs ∈ L
  | [], acc, sup, [], _, _, _, _, h => by simpa [go, supOf] using h
  | l :: ls, acc, sup, c :: cs, hok, hsf, hfit, hall, h => by
    simp only [lvsOk, Bool.and_eq_true, List.all_eq_true] at hok
    obtain ⟨hchk, hok'⟩ := hok
    have hfit' := hfit.2
    obtain ⟨acc', hacc'⟩ : ∃ a, a = vadd acc (c.getD []) := ⟨_, rfl⟩
    have hfin : final acc (c :: cs) = final acc' cs := by rw [hacc']; rfl
    have hl : l.ok N W acc' = true := by
      simp only [Lvl.ok, List.all_eq_true]
      intro ch hch
      rw [← ch.ok_final acc' cs (kills_of_fits ch ls cs hfit' (hchk ch hch).2), ← hfin]
      exact hall l List.mem_cons_self ch hch
    have hall' : ∀ l' ∈ ls, ∀ ch ∈ l'.chks, ch.ok N W (final acc' cs) = true :=
      fun l' hl' ch hch => by rw [← hfin]; exact hall l' (List.mem_cons_of_mem _ hl') ch hch
    by_cases hfree : l.free
    · simp only [suffixFree, hfree, ite_true] at hsf
      simp only [go, hfree, ite_true] at h
      rw [go_free N W L ls hsf acc acc'] at h
      have := go_sound L ls acc' (false :: sup) cs hok' (suffixFree_of_all ls hsf) hfit' hall' h
      simpa [supOf, hfree, List.reverse_cons, List.append_assoc] using this
    · simp only [suffixFree, hfree, Bool.false_eq_true, ite_false] at hsf
      simp only [go, hfree, Bool.false_eq_true, ite_false, Bool.and_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', List.all_eq_true] at h
      cases hc : c with
      | none =>
        have hacc : acc' = acc := by rw [hacc', hc, Option.getD_none, vadd_nil]
        rw [hacc] at hl hall'
        have h1 := h.1.resolve_left (by rw [hl]; decide)
        have := go_sound L ls acc (false :: sup) cs hok' hsf hfit' hall' h1
        simpa [supOf, hfree, List.reverse_cons, List.append_assoc] using this
      | some v =>
        have hacc : acc' = vadd acc v := by rw [hacc', hc, Option.getD_some]
        rw [hacc] at hl hall'
        have hv : v ∈ l.opts := hfit.1 v hc
        have h1 := (h.2 v hv).resolve_left (by rw [hl]; decide)
        have := go_sound L ls (vadd acc v) (true :: sup) cs hok' hsf hfit' hall' h1
        simpa [supOf, hfree, List.reverse_cons, List.append_assoc] using this
  | [], _, _, _ :: _, _, _, hfit, _, _ => hfit.elim
  | _ :: _, _, _, [], _, _, hfit, _, _ => hfit.elim

/-- `go_sound` from the final sum's entries `N g`, `|g| ≤ W`. -/
theorem go_sound_leaf {N W : ℤ} (hNW : 0 ≤ N * W) (L : List (List Bool)) (lvls : List Lvl)
    (acc : List ℤ) (sup : List Bool) (cs : List (Option (List ℤ))) (hok : lvsOk N lvls = true)
    (hsf : suffixFree lvls = true) (hfit : Fits lvls cs)
    (hleaf : ∀ x ∈ final acc cs, N ∣ x ∧ |x| ≤ N * W) (h : go N W L lvls acc sup = true) :
    sup.reverse ++ supOf lvls cs ∈ L :=
  go_sound L lvls acc sup cs hok hsf hfit
    (fun l hl ch hch => ch.ok_of_leaf hNW (valid_of_lvsOk lvls hok l hl ch hch) _ hleaf) h

/-! ### Splitting a search into separate kernel checks

`goTop` runs `go`'s top `d` levels and leaves each node `d` levels down (its reversed support
and its sum) to the list `F`; each listed node is a separate check `go … (lvls.drop d) …`
(`go_of_goTop`). -/

/-- `go`'s top `d` levels, the nodes below left to `F`. -/
def goTop (N W : ℤ) (L : List (List Bool)) (F : List (List Bool × List ℤ)) :
    ℕ → List Lvl → List ℤ → List Bool → Bool
  | 0, _, acc, sup => F.contains (sup, acc)
  | _ + 1, [], _, sup => L.contains sup.reverse
  | d + 1, l :: ls, acc, sup =>
    if l.free then goTop N W L F d ls acc (false :: sup) else
      (!l.ok N W acc || goTop N W L F d ls acc (false :: sup)) &&
        l.opts.all fun v => !l.ok N W (vadd acc v) || goTop N W L F d ls (vadd acc v) (true :: sup)

theorem go_of_goTop {N W : ℤ} {L : List (List Bool)} {F : List (List Bool × List ℤ)} :
    ∀ (d : ℕ) (lvls : List Lvl) (acc : List ℤ) (sup : List Bool),
      (∀ x ∈ F, go N W L (lvls.drop d) x.2 x.1 = true) → goTop N W L F d lvls acc sup = true →
      go N W L lvls acc sup = true
  | 0, lvls, acc, sup, hF, h => by
    simp only [goTop, List.contains_iff_mem] at h
    simpa using hF _ h
  | _ + 1, [], acc, sup, _, h => by simpa [goTop, go] using h
  | d + 1, l :: ls, acc, sup, hF, h => by
    have hF' : ∀ x ∈ F, go N W L (ls.drop d) x.2 x.1 = true := fun x hx => by
      simpa using hF x hx
    by_cases hfree : l.free
    · simp only [goTop, hfree, ite_true] at h
      simp only [go, hfree, ite_true]
      exact go_of_goTop d ls acc _ hF' h
    · simp only [goTop, hfree, Bool.false_eq_true, ite_false, Bool.and_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', List.all_eq_true] at h
      simp only [go, hfree, Bool.false_eq_true, ite_false, Bool.and_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', List.all_eq_true]
      refine ⟨h.1.imp_right (go_of_goTop d ls acc _ hF'), fun v hv => ?_⟩
      exact (h.2 v hv).imp_right (go_of_goTop d ls _ _ hF')

/-! ### The cover -/

/-- Entrywise `a ∧ ¬ b`. -/
def bsub : List Bool → List Bool → List Bool
  | [], _ => []
  | x :: v, [] => x :: v
  | x :: v, y :: w => (x && !y) :: bsub v w

theorem getD_bsub : ∀ (v w : List Bool) (k : ℕ),
    (bsub v w).getD k false = (v.getD k false && !w.getD k false)
  | [], w, k => by simp [bsub]
  | x :: v, [], k => by cases k <;> simp [bsub]
  | x :: v, y :: w, 0 => by simp [bsub]
  | x :: v, y :: w, k + 1 => by simp only [bsub, List.getD_cons_succ]; exact getD_bsub v w k

theorem any_id_iff (v : List Bool) : v.any id = true ↔ ∃ k, v.getD k false = true := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨x, hx, hx1⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    exact ⟨k, by rw [List.getD_eq_getElem _ _ hk]; exact hx1⟩
  · rintro ⟨k, hk⟩
    rw [List.getD_eq_getElem?_getD] at hk
    rcases h : v[k]? with _ | x
    · rw [h] at hk; exact absurd hk (by decide)
    · rw [h] at hk; exact ⟨x, List.mem_of_getElem? h, hk⟩

/-- No `k` plain supports from `Lp` partition `rem`. -/
def noPart (Lp : List (List Bool)) : List Bool → ℕ → Bool
  | rem, 0 => rem.any id
  | rem, k + 1 => Lp.all fun S => (bsub S rem).any id || noPart Lp (bsub rem S) k

/-- No special support from `Ls` and `np` plain supports from `Lp` partition the enumerated
classes `E`. -/
def coverNone (E : List Bool) (Ls Lp : List (List Bool)) (np : ℕ) : Bool :=
  Ls.all fun S₀ => noPart Lp (bsub E S₀) np

section Cover

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem noPart_false {Lp : List (List Bool)} (E : List Bool) (S : V → List Bool)
    (owner : ℕ → V) (hS : ∀ c k, (S c).getD k false = (E.getD k false && decide (owner k = c))) :
    ∀ (l : List V), l.Nodup → (∀ c ∈ l, S c ∈ Lp) → ∀ rem : List Bool,
      (∀ k, rem.getD k false = (E.getD k false && decide (owner k ∈ l))) →
      noPart Lp rem l.length = false
  | [], _, _, rem, hrem => by
    simp only [noPart, List.length_nil]
    rw [← Bool.not_eq_true, any_id_iff]
    rintro ⟨k, hk⟩
    rw [hrem k] at hk
    simp at hk
  | c :: l, hnd, hL, rem, hrem => by
    simp only [noPart, List.length_cons, List.all_eq_false]
    refine ⟨S c, hL c List.mem_cons_self, ?_⟩
    rw [Bool.or_eq_true, not_or]
    refine ⟨?_, ?_⟩
    · rw [any_id_iff]
      rintro ⟨k, hk⟩
      rw [getD_bsub, hS, hrem] at hk
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not, List.mem_cons, not_or] at hk
      obtain ⟨⟨hE, rfl⟩, h2⟩ := hk
      rcases h2 with h2 | h2
      · rw [hE] at h2; exact absurd h2 (by decide)
      · exact h2.1 rfl
    · rw [noPart_false E S owner hS l (List.nodup_cons.1 hnd).2
        (fun c' hc' => hL c' (List.mem_cons_of_mem _ hc')) _ fun k => ?_]
      · decide
      rw [getD_bsub, hrem, hS]
      have hc : c ∉ l := (List.nodup_cons.1 hnd).1
      by_cases hk : owner k = c
      · subst hk; simp [hc]
      · simp [hk]

/-- The fibres' supports cannot all fit: no SDS. -/
theorem coverNone_false {Ls Lp : List (List Bool)} {np : ℕ} (E : List Bool) (S : V → List Bool)
    (owner : ℕ → V) (hS : ∀ c k, (S c).getD k false = (E.getD k false && decide (owner k = c)))
    (c₀ : V) (hs : S c₀ ∈ Ls) (hp : ∀ c, c ≠ c₀ → S c ∈ Lp) (hnp : Fintype.card V = np + 1) :
    coverNone E Ls Lp np = false := by
  simp only [coverNone, List.all_eq_false]
  refine ⟨S c₀, hs, ?_⟩
  set l := (univ.erase c₀).toList
  have hlen : l.length = np := by
    rw [Finset.length_toList, card_erase_of_mem (mem_univ _), card_univ, hnp]; rfl
  rw [← hlen, noPart_false E S owner hS l (Finset.nodup_toList _) (fun c hc => hp c (by
    simpa [l] using hc)) _ fun k => ?_]
  · decide
  rw [getD_bsub, hS]
  by_cases hk : owner k = c₀
  · simp [hk, l]
  · simp [hk, l]

end Cover

/-! ### From an SDS to the search -/

theorem fits_of : ∀ (lvls : List Lvl) (cs : List (Option (List ℤ))), lvls.length = cs.length →
    (∀ k v, cs.getD k none = some v → v ∈ (lvls.getD k Lvl.dflt).opts) → Fits lvls cs
  | [], [], _, _ => trivial
  | l :: ls, c :: cs, hl, h => ⟨fun v hv => h 0 v (by simpa using hv),
      fits_of ls cs (by simpa using hl) fun k v hv => h (k + 1) v (by simpa using hv)⟩
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

theorem getD_supOf : ∀ (lvls : List Lvl) (cs : List (Option (List ℤ))) (k : ℕ),
    lvls.length = cs.length →
      (supOf lvls cs).getD k false = (!(lvls.getD k Lvl.dflt).free && (cs.getD k none).isSome)
  | [], [], k, _ => by simp [supOf, Lvl.dflt]
  | l :: ls, c :: cs, 0, _ => by simp [supOf]
  | l :: ls, c :: cs, k + 1, hl => by
    simp only [supOf, List.getD_cons_succ]; exact getD_supOf ls cs k (by simpa using hl)
  | [], _ :: _, _, hl => by simp at hl
  | _ :: _, [], _, hl => by simp at hl

theorem getD_ofFn {α : Type} {J : ℕ} (f : Fin J → Option α) (k : ℕ) :
    (List.ofFn f).getD k none = if h : k < J then f ⟨k, h⟩ else none := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split_ifs <;> rfl

/-- A class's term at a point of level `Z` on a fibre whose root sits at `w`. -/
def clsTerm (p a r : ℕ) (η Z : ℤ) (w : ℕ) : ℤ :=
  if (p * (Z - w)) % ((r * p : ℕ) : ℤ) = 0 then
    (r : ℤ) * p ^ a * (η * (1 - p * if (Z - w) % ((r * p : ℕ) : ℤ) = 0 then 1 else 0))
  else 0

/-- A class's vector on the points `pts` of a fibre, root at `w`, sign `η`. -/
def vecRow (ms : List ℕ) (pts : List (List ℕ)) (p a : ℕ) (c : FibreBlock.ClsData) (w : ℕ)
    (η : ℤ) : List ℤ :=
  pts.map fun x => clsTerm p a c.r η (dotL ms (c.A.headD []) x : ℕ) w

/-- Every root and sign of the class gives one of `opts`. -/
def vecsOk (ms : List ℕ) (pts : List (List ℕ)) (p a : ℕ) (c : FibreBlock.ClsData)
    (opts : List (List ℤ)) : Bool :=
  (List.range (c.r * p)).all fun w => [1, -1].all fun η => opts.contains (vecRow ms pts p a c w η)

/-- Every check is a residue check. -/
def resOnly (lvls : List Lvl) : Bool :=
  lvls.all fun l => l.chks.all fun c => match c with
    | .res _ => true
    | .blocks _ => false
    | .pts => false

/-- `o ≡ v` entrywise mod `N`, same length. -/
def congrMod (N : ℤ) : List ℤ → List ℤ → Bool
  | [], [] => true
  | x :: o, y :: v => (x - y) % N == 0 && congrMod N o v
  | _, _ => false

theorem congrMod_getD {N : ℤ} : ∀ (o v : List ℤ), congrMod N o v = true →
    ∀ i, N ∣ o.getD i 0 - v.getD i 0
  | [], [], _, i => by simp
  | x :: o, y :: v, h, i => by
    simp only [congrMod, Bool.and_eq_true, beq_iff_eq] at h
    cases i with
    | zero => simpa using Int.dvd_of_emod_eq_zero h.1
    | succ i => simpa using congrMod_getD o v h.2 i
  | [], _ :: _, h, _ => by simp [congrMod] at h
  | _ :: _, [], h, _ => by simp [congrMod] at h

/-- Every root and sign of the class gives a vector congruent mod `N` to one of `opts`. -/
def vecsOkMod (N : ℤ) (ms : List ℕ) (pts : List (List ℕ)) (p a : ℕ) (c : FibreBlock.ClsData)
    (opts : List (List ℤ)) : Bool :=
  (List.range (c.r * p)).all fun w => [1, -1].all fun η =>
    opts.any fun o => congrMod N o (vecRow ms pts p a c w η)

section Link

open FibreBlock

variable {G V : Type} [AddCommGroup G] [Fintype G] [AddCommGroup V] [DecidableEq V]

/-- Exact inversion over a quotient: when `B(y) = N [y ∈ K₀]` on `ker ρ`,
`N Σ_{y ∈ K₀} f(h + y) = T(ρ h) + Σ_j r_j prim_j(ψ_j h)`. -/
theorem inversion_quot {p J : ℕ} (hp : 0 < p) (cls : Fin J → Cls G V p) (ρ : G →+ V)
    (hρ : ∀ j y, ((cls j).ψ y).2 = ρ y) (hr : ∀ j, 0 < (cls j).r)
    (htf : ∀ x : V, p • x = 0 → x = 0) {N : ℤ}
    (hId : ∀ y, ρ y = 0 → bracket cls y = N * if ∀ j, (cls j).ψ y = 0 then 1 else 0)
    (f : G → ℤ) (h : G) :
    N * ∑ y ∈ univ.filter (fun y => ρ y = 0 ∧ ∀ j, (cls j).ψ y = 0), f (h + y) =
      icontract ρ f (ρ h) +
        ∑ j, ((cls j).r : ℤ) * prim (cls j).r p (icontract (cls j).ψ f) ((cls j).ψ h) := by
  rw [← sum_bracket hp cls ρ hρ hr htf f h, ← filter_filter, sum_filter, mul_sum]
  refine sum_congr rfl fun y hy => ?_
  rw [hId y (mem_filter.1 hy).2]
  split_ifs <;> ring

omit [Fintype G] in
/-- A class's term `r prim(ψ (e + y))` at a point `e + y`, `y ∈ ker ρ` of level `Z`. -/
theorem r_prim_eq {p a r : ℕ} [NeZero (r * p)] (htf : ∀ x : V, p • x = 0 → x = 0)
    (ψ : G →+ ZMod (r * p) × V) (ρ : G →+ V) (hρ : ∀ y, (ψ y).2 = ρ y)
    {Y : ZMod (r * p) × V → ℤ} {h₀ : ZMod (r * p) × V} {η : ℤ}
    (hY : ∀ z, prim r p Y z = (p : ℤ) ^ a *
      if p • (z - h₀) = 0 then η * (1 - p * if z = h₀ then 1 else 0) else 0)
    (e y : G) (hy : ρ y = 0) (Z : ℕ) (hZ : (ψ y).1 = (Z : ZMod (r * p))) :
    (r : ℤ) * prim r p Y (ψ (e + y)) =
      if h₀.2 = ρ e then clsTerm p a r η Z (h₀.1 - (ψ e).1).val else 0 := by
  rw [hY]
  set w := h₀.1 - (ψ e).1 with hw
  have hwv : ((w.val : ℕ) : ZMod (r * p)) = w := ZMod.natCast_zmod_val w
  have e1 : (ψ (e + y) - h₀).1 = (Z : ZMod (r * p)) - ((w.val : ℕ) : ZMod (r * p)) := by
    rw [map_add, Prod.fst_sub, Prod.fst_add, hZ, hwv, hw]; ring
  have e2 : (ψ (e + y) - h₀).2 = ρ e - h₀.2 := by
    rw [map_add, Prod.snd_sub, Prod.snd_add, hρ, hρ, hy, add_zero]
  by_cases hc : h₀.2 = ρ e
  · rw [ite_eq_left hc]
    have hZd : ∀ m : ℤ, ((m : ZMod (r * p)) = 0) ↔ m % ((r * p : ℕ) : ℤ) = 0 := fun m => by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.dvd_iff_emod_eq_zero]
    have hs : p • (ψ (e + y) - h₀) = 0 ↔ ((p : ℤ) * ((Z : ℤ) - (w.val : ℕ))) % ((r * p : ℕ) : ℤ)
        = 0 := by
      rw [← hZd]
      push_cast
      constructor
      · intro h
        have := congrArg Prod.fst h
        rw [Prod.smul_fst, e1, nsmul_eq_mul] at this
        exact this
      · intro h
        refine Prod.ext ?_ ?_
        · rw [Prod.smul_fst, e1, nsmul_eq_mul]; exact h
        · rw [Prod.smul_snd, e2, hc, sub_self, smul_zero]; rfl
    have hq : ψ (e + y) = h₀ ↔ ((Z : ℤ) - (w.val : ℕ)) % ((r * p : ℕ) : ℤ) = 0 := by
      rw [← hZd, ← sub_eq_zero]
      push_cast
      constructor
      · intro h
        have := congrArg Prod.fst h
        rw [e1] at this
        exact this
      · intro h
        exact Prod.ext (by rw [e1]; exact h) (by rw [e2, hc, sub_self]; rfl)
    unfold clsTerm
    by_cases h1 : ((p : ℤ) * ((Z : ℤ) - (w.val : ℕ))) % ((r * p : ℕ) : ℤ) = 0
    · rw [ite_eq_left (hs.2 h1), ite_eq_left h1]
      by_cases h2 : ((Z : ℤ) - (w.val : ℕ)) % ((r * p : ℕ) : ℤ) = 0
      · rw [ite_eq_left (hq.2 h2), ite_eq_left h2]; ring
      · rw [ite_eq_right (fun h => h2 (hq.1 h)), ite_eq_right h2]; ring
    · rw [ite_eq_right (fun h => h1 (hs.1 h)), ite_eq_right h1, mul_zero, mul_zero]
  · rw [ite_eq_right hc]
    have hs : ¬ p • (ψ (e + y) - h₀) = 0 := fun h => hc (by
      have h' := congrArg Prod.snd h
      rw [Prod.smul_snd, e2] at h'
      exact (sub_eq_zero.1 (htf _ h')).symm)
    rw [ite_eq_right hs, mul_zero, mul_zero]

end Link

section Rows

open FibreBlock MaRows

variable {ms : List ℕ} {v : ℕ} {vs : List ℕ} [Fintype (Grp ms)] [Fintype (Grp (v :: vs))]

/-- An SDS on a row given as data, read on the fibres: rigid sums `b + ε q [c = c₀]`, each class
owned by one fibre with a root `w < r p` and a sign; each fibre's sum at the points is `N g`,
`|g| ≤ W`. -/
theorem exists_fibres {k : ℕ} {lam : ℤ} {p a i J n : ℕ} [hp : Fact p.Prime]
    (data : Fin J → ClsData) (vA Pρ : List (List ℕ)) (hρ : MapOk ms (v :: vs) vA)
    (hρs : SurjCert ms (v :: vs) vA Pρ) (hok : ∀ j, (data j).Ok ms v vs vA p)
    (hn : (k : ℤ) - lam = (p : ℤ) ^ (2 * a)) (hi : 0 < i)
    (hc : ∀ x : Grp (v :: vs), p ^ i • x = -x) {N W : ℤ} (hN : 0 ≤ N)
    (hId : ∀ y, linMap ms (v :: vs) vA hρ y = 0 →
      bracket (fun j => (data j).toCls (hok j)) y =
        N * if ∀ j, ((data j).toCls (hok j)).ψ y = 0 then 1 else 0)
    (hW : ((univ.filter fun y => linMap ms (v :: vs) vA hρ y = 0 ∧
      ∀ j, ((data j).toCls (hok j)).ψ y = 0).card : ℤ) ≤ W)
    (pts : List (List ℕ)) (hlenp : pts.length = n)
    (hpts : ∀ x ∈ pts, ModEqs (v :: vs) (evalMap ms x (v :: vs) vA) [])
    (hcop : IsCoprime (Fintype.card (Grp (v :: vs)) : ℤ) ((p ^ a : ℕ) : ℤ))
    (hV : 2 ≤ Fintype.card (Grp (v :: vs))) {D : Grp ms → SignType} (hD : IsSDS k lam D) :
    ∃ (b : ℤ) (c₀ : Grp (v :: vs)) (ε : ℤ) (own : Fin J → Grp (v :: vs))
      (w : Grp (v :: vs) → Fin J → ℕ) (η : Fin J → ℤ), (ε = 1 ∨ ε = -1) ∧
      (Fintype.card (Grp (v :: vs)) : ℤ) * b + ε * (p ^ a : ℕ) = ∑ x, (D x : ℤ) ∧
      (∀ j, η j = 1 ∨ η j = -1) ∧ (∀ c j, w c j < (data j).r * p) ∧
      ∀ c, ∀ x ∈ final (List.replicate n (b + if c = c₀ then ε * (p ^ a : ℕ) else 0))
        (List.ofFn fun j => if own j = c then some (vecRow ms pts p a (data j) (w c j) (η j))
          else none), N ∣ x ∧ |x| ≤ N * W := by
  have hp0 : 0 < p := hp.out.pos
  have htf := torsionFree_of_selfConj hi hc
  set ρ := linMap ms (v :: vs) vA hρ with hρdef
  have hρs' : Function.Surjective ρ := linMap_surjective hρ hρs
  set cls : Fin J → Cls (Grp ms) (Grp (v :: vs)) p := fun j => (data j).toCls (hok j) with hcls
  have hρc : ∀ j y, ((cls j).ψ y).2 = ρ y := fun j y => linMap_snd (hok j).1 hρ (hok j).2.2.2.1 y
  have hr : ∀ j, 0 < (cls j).r := fun j => (hok j).2.2.1
  obtain ⟨b, c₀, ε, hε, ht, hs⟩ := rigid_fibres_data hD hρ hρs hn hi hc hcop hV
  choose h₀ η hη hY using fun j => IsSDS.block_cls hD hn hi hc (cls j) (hr j)
    (cycloFacts_of_mem_maPairs (hok j).2.2.2.2) (linMap_surjective _ (hok j).2.1)
  choose e he using hρs'
  have hNZ : ∀ j, NeZero ((cls j).r * p) := fun j => ⟨Nat.mul_ne_zero (hr j).ne' hp0.ne'⟩
  refine ⟨b, c₀, ε, fun j => (h₀ j).2, fun c j => ((h₀ j).1 - ((cls j).ψ (e c)).1).val, η, hε,
    hs, hη, fun c j => ZMod.val_lt _, fun c => ?_⟩
  let ch : Grp (v :: vs) → Fin J → Option (List ℤ) := fun c j =>
    if (h₀ j).2 = c then
      some (vecRow ms pts p a (data j) ((h₀ j).1 - ((cls j).ψ (e c)).1).val (η j))
    else none
  let cs : Grp (v :: vs) → List (Option (List ℤ)) := fun c => List.ofFn (ch c)
  rw [← ht c]
  change ∀ x ∈ final (List.replicate n (contract ρ D c)) (cs c), N ∣ x ∧ |x| ≤ N * W
  intro x hx
  have hlenF : (final (List.replicate n (contract ρ D c)) (cs c)).length = n := by
    refine length_final _ _ n (by simp) fun o ho w hw => ?_
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 ho
    by_cases h : (h₀ j).2 = c
    · have hcj : ch c j = some (vecRow ms pts p a (data j)
          ((h₀ j).1 - ((cls j).ψ (e c)).1).val (η j)) := ite_eq_left h
      rw [hcj] at hw
      cases hw
      simp [vecRow, hlenp]
    · have hcj : ch c j = none := ite_eq_right h
      rw [hcj] at hw
      exact absurd hw (by simp)
  obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hx
  rw [hlenF] at hi'
  have hrep : (List.replicate n (contract ρ D c)).getD i 0 = contract ρ D c := by
    simp [hi']
  rw [← List.getD_eq_getElem _ 0, getD_final, hrep]
  set y := Grp.ofList ms (pts[i]'(by rw [hlenp]; exact hi')) with hy
  have hy0 : ρ y = 0 := by
    rw [hy, hρdef, linMap_ofList, Grp.ofList_eq_of_modEqs _ _ _ (hpts _ (List.getElem_mem _)),
      Grp.ofList_nil]
  have hterm : ∀ j, (((ch c j).getD []).getD i 0 : ℤ) =
      ((cls j).r : ℤ) * prim (cls j).r p (icontract (cls j).ψ fun x => (D x : ℤ))
        ((cls j).ψ (e c + y)) := by
    intro j
    have := r_prim_eq htf (cls j).ψ ρ (hρc j) (hY j) (e c) y hy0
      (dotL ms ((data j).A.headD []) (pts[i]'(by rw [hlenp]; exact hi'))) (by
        rw [hy]
        change (linMap ms ((data j).r * p :: v :: vs) (data j).A (hok j).1 _).1 = _
        rw [linMap_ofList]
        rfl)
    rw [this, he]
    by_cases h : (h₀ j).2 = c
    · have hcj : ch c j = some (vecRow ms pts p a (data j)
          ((h₀ j).1 - ((cls j).ψ (e c)).1).val (η j)) := ite_eq_left h
      rw [ite_eq_left h, hcj, Option.getD_some, vecRow,
        List.getD_eq_getElem _ 0 (by simp [hlenp, hi']), List.getElem_map]
      rfl
    · have hcj : ch c j = none := ite_eq_right h
      rw [ite_eq_right h, hcj]
      rfl
  have hsum : ((cs c).map fun o => (o.getD []).getD i 0).sum =
      ∑ j, ((cls j).r : ℤ) * prim (cls j).r p (icontract (cls j).ψ fun x => (D x : ℤ))
        ((cls j).ψ (e c + y)) := by
    simp only [cs, List.map_ofFn, List.sum_ofFn, Function.comp_def, hterm]
  rw [hsum]
  have hinv := inversion_quot hp0 cls ρ hρc hr htf hId (fun x => (D x : ℤ)) (e c + y)
  have hρe : ρ (e c + y) = c := by rw [map_add, he, hy0, add_zero]
  rw [hρe] at hinv
  change N * _ = contract ρ D c + _ at hinv
  rw [← hinv]
  refine ⟨dvd_mul_right _ _, ?_⟩
  rw [abs_mul, abs_of_nonneg hN]
  refine mul_le_mul_of_nonneg_left (le_trans (abs_sum_le_sum_abs _ _) (le_trans ?_ hW)) hN
  rw [card_eq_sum_ones, Nat.cast_sum]
  refine sum_le_sum fun z _ => ?_
  have h1 : ∀ s : SignType, |(s : ℤ)| ≤ 1 := fun s => by cases s <;> simp
  simpa using h1 (D (e c + y + z))

/-- The fibres' supports in their lists contradict the cover check. -/
theorem false_of_cover {V : Type} [Fintype V] [DecidableEq V] {J np : ℕ} (lvls : List Lvl)
    (hlen : lvls.length = J) (own : Fin J → V) (c₀ : V) (cs : V → List (Option (List ℤ)))
    (hcs : ∀ c, (cs c).length = J)
    (hsome : ∀ c (j : Fin J), ((cs c).getD j none).isSome = decide (own j = c))
    {Ls Lp : List (List Bool)} (hs : supOf lvls (cs c₀) ∈ Ls)
    (hp : ∀ c, c ≠ c₀ → supOf lvls (cs c) ∈ Lp) (hnp : Fintype.card V = np + 1)
    (hcov : coverNone (lvls.map fun l => !l.free) Ls Lp np = true) : False := by
  let owner : ℕ → V := fun k => if hk : k < J then own ⟨k, hk⟩ else c₀
  have hS : ∀ c k, (supOf lvls (cs c)).getD k false =
      ((lvls.map fun l => !l.free).getD k false && decide (owner k = c)) := by
    intro c k
    rw [getD_supOf _ _ _ (by rw [hlen, hcs])]
    have hE : (lvls.map fun l => !l.free).getD k false = !(lvls.getD k Lvl.dflt).free := by
      rw [show false = (fun l : Lvl => !l.free) Lvl.dflt from rfl, List.getD_map]
    rw [hE]
    by_cases hk : k < J
    · have h2 : owner k = own ⟨k, hk⟩ := dite_eq_left hk
      rw [h2, ← hsome c ⟨k, hk⟩]
    · have h3 : lvls.getD k Lvl.dflt = Lvl.dflt := List.getD_eq_default _ _ (by omega)
      have h4 : (cs c).getD k none = none := List.getD_eq_default _ _ (by rw [hcs]; omega)
      rw [h3, h4]
      rfl
  have := coverNone_false (lvls.map fun l => !l.free) (fun c => supOf lvls (cs c)) owner hS c₀
    hs hp hnp
  rw [hcov] at this
  exact absurd this (by decide)

theorem isSome_ofFn {α V : Type} [DecidableEq V] {J : ℕ} (own : Fin J → V) (f : V → Fin J → α)
    (c : V) (j : Fin J) :
    ((List.ofFn fun j => if own j = c then some (f c j) else none).getD j none).isSome =
      decide (own j = c) := by
  rw [getD_ofFn, dite_eq_left j.2]
  by_cases h : own j = c
  · rw [ite_eq_left h, decide_eq_true h]; rfl
  · rw [ite_eq_right h, decide_eq_false h]; rfl

theorem length_ofFn_opt {α V : Type} [DecidableEq V] {J : ℕ} (own : Fin J → V)
    (f : V → Fin J → α) (c : V) :
    (List.ofFn fun j => if own j = c then some (f c j) else none).length = J :=
  List.length_ofFn

/-- The quotient kill on a row given as data: the classes of a quotient `Q` (bracket
`N [y ∈ K₀]` on `ker ρ`, `|K₀| ≤ W`), points `pts` of `ker ρ`, levels `lvls` holding every
class vector (`vecsOk`), and per case of the rigid fibre sums `(b + ε q, b)` (`s ≥ 0`) the two
fibre searches and the cover. -/
theorem not_hasSDS_of_quot {k : ℕ} {lam : ℤ} {p a i J n np : ℕ} [hp : Fact p.Prime]
    (data : Fin J → ClsData) (vA Pρ : List (List ℕ)) (hρ : MapOk ms (v :: vs) vA)
    (hρs : SurjCert ms (v :: vs) vA Pρ) (hok : ∀ j, (data j).Ok ms v vs vA p)
    (hn : (k : ℤ) - lam = (p : ℤ) ^ (2 * a)) (hi : 0 < i)
    (hc : ∀ x : Grp (v :: vs), p ^ i • x = -x) {N W : ℤ} (hN : 0 ≤ N) (hW0 : 0 ≤ W)
    (hId : ∀ y, linMap ms (v :: vs) vA hρ y = 0 →
      bracket (fun j => (data j).toCls (hok j)) y =
        N * if ∀ j, ((data j).toCls (hok j)).ψ y = 0 then 1 else 0)
    (hW : ((univ.filter fun y => linMap ms (v :: vs) vA hρ y = 0 ∧
      ∀ j, ((data j).toCls (hok j)).ψ y = 0).card : ℤ) ≤ W)
    (pts : List (List ℕ)) (hlenp : pts.length = n)
    (hpts : ∀ x ∈ pts, ModEqs (v :: vs) (evalMap ms x (v :: vs) vA) [])
    (lvls : List Lvl) (hlen : lvls.length = J) (hlv : lvsOk N lvls = true)
    (hsf : suffixFree lvls = true)
    (hvec : ∀ j : Fin J, vecsOk ms pts p a (data j) (lvls.getD j Lvl.dflt).opts = true)
    (hcop : IsCoprime (Fintype.card (Grp (v :: vs)) : ℤ) ((p ^ a : ℕ) : ℤ))
    (hV : 2 ≤ Fintype.card (Grp (v :: vs))) (hnp : Fintype.card (Grp (v :: vs)) = np + 1)
    (hcase : ∀ s b ε : ℤ, s ^ 2 = k + lam * ((Fintype.card (Grp ms) : ℤ) - 1) →
      (ε = 1 ∨ ε = -1) → (Fintype.card (Grp (v :: vs)) : ℤ) * b + ε * (p ^ a : ℕ) = s →
      0 ≤ s → ∃ Ls Lp : List (List Bool),
        go N W Ls lvls (List.replicate n (b + ε * (p ^ a : ℕ))) [] = true ∧
        go N W Lp lvls (List.replicate n b) [] = true ∧
        coverNone (lvls.map fun l => !l.free) Ls Lp np = true) :
    ¬ HasSDS (Grp ms) k lam := by
  have hNW : 0 ≤ N * W := mul_nonneg hN hW0
  have key : ∀ D : Grp ms → SignType, IsSDS k lam D → 0 ≤ ∑ x, (D x : ℤ) → False := by
    intro D hD hs0
    obtain ⟨b, c₀, ε, own, w, η, hε, hs, hη, hw, hfib⟩ := exists_fibres data vA Pρ hρ hρs hok
      hn hi hc hN hId hW pts hlenp hpts hcop hV hD
    obtain ⟨Ls, Lp, hgs, hgp, hcov⟩ := hcase _ b ε hD.sum_sq hε hs hs0
    let f : Grp (v :: vs) → Fin J → List ℤ := fun c j => vecRow ms pts p a (data j) (w c j) (η j)
    let cs : Grp (v :: vs) → List (Option (List ℤ)) := fun c =>
      List.ofFn fun j => if own j = c then some (f c j) else none
    have hfits : ∀ c, Fits lvls (cs c) := fun c => by
      refine fits_of lvls (cs c) (by rw [hlen, length_ofFn_opt]) fun k u hu => ?_
      rw [getD_ofFn] at hu
      by_cases hk : k < J
      · rw [dite_eq_left hk] at hu
        by_cases hown : own ⟨k, hk⟩ = c
        · rw [ite_eq_left hown] at hu
          rw [← Option.some_injective _ hu]
          have hj := hvec ⟨k, hk⟩
          simp only [vecsOk, List.all_eq_true, List.mem_range, List.mem_cons, List.not_mem_nil,
            or_false, forall_eq_or_imp, forall_eq, List.contains_iff_mem] at hj
          change vecRow ms pts p a (data ⟨k, hk⟩) (w c ⟨k, hk⟩) (η ⟨k, hk⟩) ∈ _
          rcases hη ⟨k, hk⟩ with hη1 | hη1
          · rw [hη1]; exact (hj _ (hw c _)).1
          · rw [hη1]; exact (hj _ (hw c _)).2
        · rw [ite_eq_right hown] at hu
          exact absurd hu (by simp)
      · rw [dite_eq_right hk] at hu
        exact absurd hu (by simp)
    refine false_of_cover lvls hlen own c₀ cs (fun c => length_ofFn_opt own f c)
      (fun c j => isSome_ofFn own f c j) ?_ (fun c hc' => ?_) hnp hcov
    · have h0 := hfib c₀
      rw [ite_eq_left rfl] at h0
      simpa using go_sound_leaf hNW Ls lvls _ [] (cs c₀) hlv hsf (hfits c₀) h0 hgs
    · have h0 := hfib c
      rw [ite_eq_right hc', add_zero] at h0
      simpa using go_sound_leaf hNW Lp lvls _ [] (cs c) hlv hsf (hfits c) h0 hgp
  rintro ⟨D, hD⟩
  rcases le_or_gt 0 (∑ x, (D x : ℤ)) with h | h
  · exact key D hD h
  · refine key _ hD.neg ?_
    simp only [SignType.coe_neg, sum_neg_distrib]
    linarith

/-- `not_hasSDS_of_quot` with residue checks only: the levels hold, for every class vector, one
congruent to it mod `N` (`vecsOkMod`). -/
theorem not_hasSDS_of_quotRes {k : ℕ} {lam : ℤ} {p a i J n np : ℕ} [hp : Fact p.Prime]
    (data : Fin J → ClsData) (vA Pρ : List (List ℕ)) (hρ : MapOk ms (v :: vs) vA)
    (hρs : SurjCert ms (v :: vs) vA Pρ) (hok : ∀ j, (data j).Ok ms v vs vA p)
    (hn : (k : ℤ) - lam = (p : ℤ) ^ (2 * a)) (hi : 0 < i)
    (hc : ∀ x : Grp (v :: vs), p ^ i • x = -x) {N W : ℤ} (hN : 0 ≤ N) (_hW0 : 0 ≤ W)
    (hId : ∀ y, linMap ms (v :: vs) vA hρ y = 0 →
      bracket (fun j => (data j).toCls (hok j)) y =
        N * if ∀ j, ((data j).toCls (hok j)).ψ y = 0 then 1 else 0)
    (hW : ((univ.filter fun y => linMap ms (v :: vs) vA hρ y = 0 ∧
      ∀ j, ((data j).toCls (hok j)).ψ y = 0).card : ℤ) ≤ W)
    (pts : List (List ℕ)) (hlenp : pts.length = n)
    (hpts : ∀ x ∈ pts, ModEqs (v :: vs) (evalMap ms x (v :: vs) vA) [])
    (lvls : List Lvl) (hlen : lvls.length = J) (hlv : lvsOk N lvls = true)
    (hsf : suffixFree lvls = true) (hres : resOnly lvls = true)
    (hvec : ∀ j : Fin J, vecsOkMod N ms pts p a (data j) (lvls.getD j Lvl.dflt).opts = true)
    (hcop : IsCoprime (Fintype.card (Grp (v :: vs)) : ℤ) ((p ^ a : ℕ) : ℤ))
    (hV : 2 ≤ Fintype.card (Grp (v :: vs))) (hnp : Fintype.card (Grp (v :: vs)) = np + 1)
    (hcase : ∀ s b ε : ℤ, s ^ 2 = k + lam * ((Fintype.card (Grp ms) : ℤ) - 1) →
      (ε = 1 ∨ ε = -1) → (Fintype.card (Grp (v :: vs)) : ℤ) * b + ε * (p ^ a : ℕ) = s →
      0 ≤ s → ∃ Ls Lp : List (List Bool),
        go N W Ls lvls (List.replicate n (b + ε * (p ^ a : ℕ))) [] = true ∧
        go N W Lp lvls (List.replicate n b) [] = true ∧
        coverNone (lvls.map fun l => !l.free) Ls Lp np = true) :
    ¬ HasSDS (Grp ms) k lam := by
  have key : ∀ D : Grp ms → SignType, IsSDS k lam D → 0 ≤ ∑ x, (D x : ℤ) → False := by
    intro D hD hs0
    obtain ⟨b, c₀, ε, own, w, η, hε, hs, hη, hw, hfib⟩ := exists_fibres data vA Pρ hρ hρs hok
      hn hi hc hN hId hW pts hlenp hpts hcop hV hD
    obtain ⟨Ls, Lp, hgs, hgp, hcov⟩ := hcase _ b ε hD.sum_sq hε hs hs0
    let f : Grp (v :: vs) → Fin J → List ℤ := fun c j => vecRow ms pts p a (data j) (w c j) (η j)
    have hex : ∀ c (j : Fin J), ∃ o ∈ (lvls.getD (j : ℕ) Lvl.dflt).opts,
        congrMod N o (f c j) = true := by
      intro c j
      have hj := hvec j
      simp only [vecsOkMod, List.all_eq_true, List.mem_range, List.mem_cons, List.not_mem_nil,
        or_false, forall_eq_or_imp, forall_eq, List.any_eq_true] at hj
      change ∃ o ∈ _, congrMod N o (vecRow ms pts p a (data j) (w c j) (η j)) = true
      rcases hη j with hη1 | hη1
      · rw [hη1]; exact (hj _ (hw c j)).1
      · rw [hη1]; exact (hj _ (hw c j)).2
    choose rep hrep hcong using hex
    let cs : Grp (v :: vs) → List (Option (List ℤ)) := fun c =>
      List.ofFn fun j => if own j = c then some (f c j) else none
    let cs' : Grp (v :: vs) → List (Option (List ℤ)) := fun c =>
      List.ofFn fun j => if own j = c then some (rep c j) else none
    have hfits : ∀ c, Fits lvls (cs' c) := fun c => by
      refine fits_of lvls (cs' c) (by rw [hlen]; exact (length_ofFn_opt own rep c).symm)
        fun k u hu => ?_
      rw [getD_ofFn] at hu
      by_cases hk : k < J
      · rw [dite_eq_left hk] at hu
        by_cases hown : own ⟨k, hk⟩ = c
        · rw [ite_eq_left hown] at hu
          rw [← Option.some_injective _ hu]
          exact hrep c ⟨k, hk⟩
        · rw [ite_eq_right hown] at hu
          exact absurd hu (by simp)
      · rw [dite_eq_right hk] at hu
        exact absurd hu (by simp)
    -- the representatives' sums are `N`-divisible too, so every residue check passes
    have hall : ∀ (c : Grp (v :: vs)) (t : ℤ),
        (∀ x ∈ final (List.replicate n t) (cs c), N ∣ x ∧ |x| ≤ N * W) →
        ∀ l ∈ lvls, ∀ ch ∈ l.chks, ch.ok N W (final (List.replicate n t) (cs' c)) = true := by
      intro c t hF l hl ch hch
      have hval := valid_of_lvsOk lvls hlv l hl ch hch
      have hr : ∃ M, ch = .res M := by
        simp only [resOnly, List.all_eq_true] at hres
        have := hres l hl ch hch
        cases ch with
        | res M => exact ⟨M, rfl⟩
        | blocks bs => exact absurd this (by simp)
        | pts => exact absurd this (by simp)
      obtain ⟨M, rfl⟩ := hr
      simp only [Chk.valid, beq_iff_eq] at hval
      simp only [Chk.ok, List.all_eq_true, beq_iff_eq]
      intro x hx
      obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hx
      rw [← List.getD_eq_getElem _ 0]
      have hdiff : N ∣ (final (List.replicate n t) (cs' c)).getD i 0 -
          (final (List.replicate n t) (cs c)).getD i 0 := by
        rw [getD_final, getD_final, add_sub_add_left_eq_sub]
        simp only [cs, cs', List.map_ofFn, List.sum_ofFn, Function.comp_def, ← sum_sub_distrib]
        refine dvd_sum fun j _ => ?_
        by_cases hown : own j = c
        · rw [ite_eq_left hown, ite_eq_left hown, Option.getD_some, Option.getD_some]
          exact congrMod_getD _ _ (hcong c j) i
        · rw [ite_eq_right hown, ite_eq_right hown]
          simp
      have hF' : N ∣ (final (List.replicate n t) (cs c)).getD i 0 := by
        rcases getD_mem_or (final (List.replicate n t) (cs c)) i with h | h
        · exact (hF _ h).1
        · rw [h]; exact dvd_zero _
      have hx' : N ∣ (final (List.replicate n t) (cs' c)).getD i 0 := by
        have e : (final (List.replicate n t) (cs' c)).getD i 0 =
            (final (List.replicate n t) (cs c)).getD i 0 +
              ((final (List.replicate n t) (cs' c)).getD i 0 -
                (final (List.replicate n t) (cs c)).getD i 0) := by ring
        rw [e]
        exact dvd_add hF' hdiff
      exact Int.emod_eq_zero_of_dvd ((Int.dvd_of_emod_eq_zero hval).trans hx')
    refine false_of_cover lvls hlen own c₀ cs' (fun c => length_ofFn_opt own rep c)
      (fun c j => isSome_ofFn own rep c j) ?_ (fun c hc' => ?_) hnp hcov
    · have h0 := hfib c₀
      rw [ite_eq_left rfl] at h0
      simpa using go_sound Ls lvls _ [] (cs' c₀) hlv hsf (hfits c₀) (hall c₀ _ h0) hgs
    · have h0 := hfib c
      rw [ite_eq_right hc', add_zero] at h0
      simpa using go_sound Lp lvls _ [] (cs' c) hlv hsf (hfits c) (hall c _ h0) hgp
  rintro ⟨D, hD⟩
  rcases le_or_gt 0 (∑ x, (D x : ℤ)) with h | h
  · exact key D hD h
  · refine key _ hD.neg ?_
    simp only [SignType.coe_neg, sum_neg_distrib]
    linarith

end Rows

end FibreQuot

end SignedDifferenceSets

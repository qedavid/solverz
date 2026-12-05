module

public import SignedDifferenceSets.RuleDFast

/-!
# N7302, `Σ D = 95`: the vectors `Δ` closed by the joined columns

Each such `Δ` has one coset of mean `d₁ = 1` and six of mean `3`; its options
(`optsR`, by `decide +kernel` per vector) are one list, so one `fsearch` (`RuleDFast`,
split per first option) closes all of them.
-/

@[expose] public section

namespace SignedDifferenceSets.RuleDVecRows.Part01S1

open RuleD


/-- The options at the coset of mean `1`. -/
def optsS : List (ℤ × List ℤ) :=
  [(1, [0, 0, 0, 0, 5]),
    (-1, [0, 0, 0, 0, 5]),
    (1, [0, 0, 0, 5, 0]),
    (-1, [0, 0, 0, 5, 0]),
    (1, [0, 0, 5, 0, 0]),
    (-1, [0, 0, 5, 0, 0]),
    (1, [0, 5, 0, 0, 0]),
    (-1, [0, 5, 0, 0, 0]),
    (1, [5, 0, 0, 0, 0]),
    (-1, [5, 0, 0, 0, 0]),
    (-1, [1, 1, 1, 1, 1])]

/-- Direction 0's coded options. -/
def tS_0 : List (ℤ × ℕ) :=
  [(1, 3756174286863946851950531011881595573995599109898885),
    (-1, 3756174286863946851950531011881595573995599109898885),
    (1, 1900067207399680320081580109407167230581434273055365),
    (-1, 1900067207399680320081580109407167230581434273055365),
    (1, 1885566370841365737801353930481585759148511110267525),
    (-1, 1885566370841365737801353930481585759148511110267525),
    (1, 1885453083055753905127289663458729653902941398058245),
    (-1, 1885453083055753905127289663458729653902941398058245),
    (1, 1885452197994928812684523536372613590580710384681610),
    (-1, 1885452197994928812684523536372613590580710384681610),
    (-1, 2262542629231135125529055650320338361641839255192326)]

/-- Direction 1's coded options. -/
def tS_1 : List (ℤ × ℕ) :=
  [(1, 3770904381997017994979863198840485889139002855998085),
    (-1, 3770904381997017994979863198840485889139002855998085),
    (1, 1885452191080819818841178886834088229892843529912965),
    (-1, 1885452191080819818841178886834088229892843529912965),
    (1, 1885452191025945937942476748726507273122550183445125),
    (-1, 1885452191025945937942476748726507273122550183445125),
    (1, 1885452191025945937940879708600328448019932307866245),
    (-1, 1885452191025945937940879708600328448019932307866245),
    (1, 1885452191025945937940879708600281968034867398739210),
    (-1, 1885452191025945937940879708600281968034867398739210),
    (-1, 2262542629231135125529055650320338361641839255192326)]

/-- Direction 2's coded options. -/
def tS_2 : List (ℤ × ℕ) :=
  [(1, 1885452197994928838443183829718398000348266171024005),
    (-1, 1885452197994928838443183829718398000348266171024005),
    (1, 3756174286809501673444420391269219577507825225646725),
    (-1, 3756174286809501673444420391269219577507825225646725),
    (1, 1900067207453700145830266711087487693546085574410885),
    (-1, 1900067207453700145830266711087487693546085574410885),
    (1, 1885566370841787767691600107807452432657109053687045),
    (-1, 1885566370841787767691600107807452432657109053687045),
    (1, 1885453083055757202235807211719134104149910251192970),
    (-1, 1885453083055757202235807211719134104149910251192970),
    (-1, 2262542629231135125529055650320338361641839255192326)]

/-- Direction 3's coded options. -/
def tS_3 : List (ℤ × ℕ) :=
  [(1, 1885452197995354165440350614165147900616096235029125),
    (-1, 1885452197995354165440350614165147900616096235029125),
    (1, 1885566370841362414934200846914747485709989744558725),
    (-1, 1885566370841362414934200846914747485709989744558725),
    (1, 3756174286809504996311585756772709811103667648021765),
    (-1, 3756174286809504996311585756772709811103667648021765),
    (1, 1885453083110199057873155620897218380328914984714885),
    (-1, 1885453083110199057873155620897218380328914984714885),
    (1, 1900067207399254993085985412851868230450527663637130),
    (-1, 1900067207399254993085985412851868230450527663637130),
    (-1, 2262542629231135125529055650320338361641839255192326)]

/-- Direction 4's coded options. -/
def tS_4 : List (ℤ × ℕ) :=
  [(1, 1885452197994932135553273465870161474528990839521925),
    (-1, 1885452197994932135553273465870161474528990839521925),
    (1, 1900067207399254967325740749678073188501416134657285),
    (-1, 1900067207399254967325740749678073188501416134657285),
    (1, 1885453083056179232124456543114245053146954161275525),
    (-1, 1885453083056179232124456543114245053146954161275525),
    (1, 3756174286809501699203092966551655229649862137119365),
    (-1, 3756174286809501699203092966551655229649862137119365),
    (1, 1885566370895807593438714526387556862381973003387530),
    (-1, 1885566370895807593438714526387556862381973003387530),
    (-1, 2262542629231135125529055650320338361641839255192326)]

/-- Direction 5's coded options. -/
def tS_5 : List (ℤ × ℕ) :=
  [(1, 1885452198049373991189061973884726722044060688794885),
    (-1, 1885452198049373991189061973884726722044060688794885),
    (1, 1885453083055753879370214029315815225248639866798725),
    (-1, 1885453083055753879370214029315815225248639866798725),
    (1, 1885566370841362440692848664157925145262029652705925),
    (-1, 1885566370841362440692848664157925145262029652705925),
    (1, 1900067207399258290192906019972705695008392447345285),
    (-1, 1900067207399258290192906019972705695008392447345285),
    (1, 3756174286809927026200247564270519020646073620316810),
    (-1, 3756174286809927026200247564270519020646073620316810),
    (-1, 2262542629231135125529055650320338361641839255192326)]

theorem tblS_eq : tbl 5 (2 ^ (6 + 1)) optsS = [tS_0, tS_1, tS_2, tS_3, tS_4, tS_5] := by
  decide +kernel

theorem bndS : bndOK 5 optsS = true := by decide +kernel

theorem entS : entOK (0) (5) optsS = true := by decide +kernel

/-- Option 0: 736 nodes. -/
theorem stepS_0 : fstep 5 2 6 (95) (1) (0) (5)
    [tS_1, tS_2, tS_3, tS_4, tS_5] 0 0 0
    (1, 3756174286863946851950531011881595573995599109898885) = true := by decide +kernel

/-- Option 1: 736 nodes. -/
theorem stepS_1 : fstep 5 2 6 (95) (1) (0) (5)
    [tS_1, tS_2, tS_3, tS_4, tS_5] 0 0 0
    (-1, 3756174286863946851950531011881595573995599109898885) = true := by decide +kernel

/-- Option 2: 736 nodes. -/
theorem stepS_2 : fstep 5 2 6 (95) (1) (0) (5)
    [tS_1, tS_2, tS_3, tS_4, tS_5] 0 0 0
    (1, 1900067207399680320081580109407167230581434273055365) = true := by decide +kernel

/-- Option 3: 736 nodes. -/
theorem stepS_3 : fstep 5 2 6 (95) (1) (0) (5)
    [tS_1, tS_2, tS_3, tS_4, tS_5] 0 0 0
    (-1, 1900067207399680320081580109407167230581434273055365) = true := by decide +kernel

/-- Option 4: 736 nodes. -/
theorem stepS_4 : fstep 5 2 6 (95) (1) (0) (5)
    [tS_1, tS_2, tS_3, tS_4, tS_5] 0 0 0
    (1, 1885566370841365737801353930481585759148511110267525) = true := by decide +kernel

/-- Option 5: 736 nodes. -/
theorem stepS_5 : fstep 5 2 6 (95) (1) (0) (5)
    [tS_1, tS_2, tS_3, tS_4, tS_5] 0 0 0
    (-1, 1885566370841365737801353930481585759148511110267525) = true := by decide +kernel

/-- Option 6: 736 nodes. -/
theorem stepS_6 : fstep 5 2 6 (95) (1) (0) (5)
    [tS_1, tS_2, tS_3, tS_4, tS_5] 0 0 0
    (1, 1885453083055753905127289663458729653902941398058245) = true := by decide +kernel

/-- Option 7: 736 nodes. -/
theorem stepS_7 : fstep 5 2 6 (95) (1) (0) (5)
    [tS_1, tS_2, tS_3, tS_4, tS_5] 0 0 0
    (-1, 1885453083055753905127289663458729653902941398058245) = true := by decide +kernel

/-- Option 8: 736 nodes. -/
theorem stepS_8 : fstep 5 2 6 (95) (1) (0) (5)
    [tS_1, tS_2, tS_3, tS_4, tS_5] 0 0 0
    (1, 1885452197994928812684523536372613590580710384681610) = true := by decide +kernel

/-- Option 9: 736 nodes. -/
theorem stepS_9 : fstep 5 2 6 (95) (1) (0) (5)
    [tS_1, tS_2, tS_3, tS_4, tS_5] 0 0 0
    (-1, 1885452197994928812684523536372613590580710384681610) = true := by decide +kernel

/-- Option 10: 156 nodes. -/
theorem stepS_10 : fstep 5 2 6 (95) (1) (0) (5)
    [tS_1, tS_2, tS_3, tS_4, tS_5] 0 0 0
    (-1, 2262542629231135125529055650320338361641839255192326) = true := by decide +kernel

theorem fsS : fsearch 5 2 6 (95) (1) (0) (5)
    (tbl 5 (2 ^ (6 + 1)) optsS) 0 0 0 = true := by
  rw [tblS_eq]
  exact fsearch_cons_of (by unfold tS_0; exact List.forall_mem_cons.2 ⟨stepS_0,
      List.forall_mem_cons.2 ⟨stepS_1,
      List.forall_mem_cons.2 ⟨stepS_2,
      List.forall_mem_cons.2 ⟨stepS_3,
      List.forall_mem_cons.2 ⟨stepS_4,
      List.forall_mem_cons.2 ⟨stepS_5,
      List.forall_mem_cons.2 ⟨stepS_6,
      List.forall_mem_cons.2 ⟨stepS_7,
      List.forall_mem_cons.2 ⟨stepS_8,
      List.forall_mem_cons.2 ⟨stepS_9,
      List.forall_mem_cons.2 ⟨stepS_10,
      (by intro _ h; simp at h)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)

theorem opts_0 : optsR 5 2 80 (1)
    (reachL 80 ((others 7 0).map
      fun i => types 5 (([1, 3, 3, 3, 3, 3, 3] : List ℤ).getD i 0))) =
      optsS := by decide +kernel

/-- `Δ = [1, 3, 3, 3, 3, 3, 3]` dies on coset 0. -/
theorem vec_0 : vecCase 5 2 7 51 80 (95) [1, 3, 3, 3, 3, 3, 3] = true :=
  vecCase_of_at (vecCaseAt_of_jointAt (x0 := 0) (by norm_num)
    (jointAt_of (by decide) opts_0 bndS entS (by norm_num) fsS))

theorem opts_1 : optsR 5 2 80 (1)
    (reachL 80 ((others 7 1).map
      fun i => types 5 (([3, 1, 3, 3, 3, 3, 3] : List ℤ).getD i 0))) =
      optsS := by decide +kernel

/-- `Δ = [3, 1, 3, 3, 3, 3, 3]` dies on coset 1. -/
theorem vec_1 : vecCase 5 2 7 51 80 (95) [3, 1, 3, 3, 3, 3, 3] = true :=
  vecCase_of_at (vecCaseAt_of_jointAt (x0 := 1) (by norm_num)
    (jointAt_of (by decide) opts_1 bndS entS (by norm_num) fsS))

theorem opts_2 : optsR 5 2 80 (1)
    (reachL 80 ((others 7 2).map
      fun i => types 5 (([3, 3, 1, 3, 3, 3, 3] : List ℤ).getD i 0))) =
      optsS := by decide +kernel

/-- `Δ = [3, 3, 1, 3, 3, 3, 3]` dies on coset 2. -/
theorem vec_2 : vecCase 5 2 7 51 80 (95) [3, 3, 1, 3, 3, 3, 3] = true :=
  vecCase_of_at (vecCaseAt_of_jointAt (x0 := 2) (by norm_num)
    (jointAt_of (by decide) opts_2 bndS entS (by norm_num) fsS))

theorem opts_3 : optsR 5 2 80 (1)
    (reachL 80 ((others 7 3).map
      fun i => types 5 (([3, 3, 3, 1, 3, 3, 3] : List ℤ).getD i 0))) =
      optsS := by decide +kernel

/-- `Δ = [3, 3, 3, 1, 3, 3, 3]` dies on coset 3. -/
theorem vec_3 : vecCase 5 2 7 51 80 (95) [3, 3, 3, 1, 3, 3, 3] = true :=
  vecCase_of_at (vecCaseAt_of_jointAt (x0 := 3) (by norm_num)
    (jointAt_of (by decide) opts_3 bndS entS (by norm_num) fsS))

theorem opts_4 : optsR 5 2 80 (1)
    (reachL 80 ((others 7 4).map
      fun i => types 5 (([3, 3, 3, 3, 1, 3, 3] : List ℤ).getD i 0))) =
      optsS := by decide +kernel

/-- `Δ = [3, 3, 3, 3, 1, 3, 3]` dies on coset 4. -/
theorem vec_4 : vecCase 5 2 7 51 80 (95) [3, 3, 3, 3, 1, 3, 3] = true :=
  vecCase_of_at (vecCaseAt_of_jointAt (x0 := 4) (by norm_num)
    (jointAt_of (by decide) opts_4 bndS entS (by norm_num) fsS))

theorem opts_5 : optsR 5 2 80 (1)
    (reachL 80 ((others 7 5).map
      fun i => types 5 (([3, 3, 3, 3, 3, 1, 3] : List ℤ).getD i 0))) =
      optsS := by decide +kernel

/-- `Δ = [3, 3, 3, 3, 3, 1, 3]` dies on coset 5. -/
theorem vec_5 : vecCase 5 2 7 51 80 (95) [3, 3, 3, 3, 3, 1, 3] = true :=
  vecCase_of_at (vecCaseAt_of_jointAt (x0 := 5) (by norm_num)
    (jointAt_of (by decide) opts_5 bndS entS (by norm_num) fsS))

theorem opts_6 : optsR 5 2 80 (1)
    (reachL 80 ((others 7 6).map
      fun i => types 5 (([3, 3, 3, 3, 3, 3, 1] : List ℤ).getD i 0))) =
      optsS := by decide +kernel

/-- `Δ = [3, 3, 3, 3, 3, 3, 1]` dies on coset 6. -/
theorem vec_6 : vecCase 5 2 7 51 80 (95) [3, 3, 3, 3, 3, 3, 1] = true :=
  vecCase_of_at (vecCaseAt_of_jointAt (x0 := 6) (by norm_num)
    (jointAt_of (by decide) opts_6 bndS entS (by norm_num) fsS))

/-- The vectors closed by the joined columns. -/
def vj : List (List ℤ) := [
    [1, 3, 3, 3, 3, 3, 3], [3, 1, 3, 3, 3, 3, 3], [3, 3, 1, 3, 3, 3, 3], [3, 3, 3, 1, 3, 3, 3],
    [3, 3, 3, 3, 1, 3, 3], [3, 3, 3, 3, 3, 1, 3], [3, 3, 3, 3, 3, 3, 1]]

theorem vj_ok : ∀ l ∈ vj, vecCase 5 2 7 51 80 (95) l = true := by
  unfold vj
  exact List.forall_mem_cons.2 ⟨vec_0,
      List.forall_mem_cons.2 ⟨vec_1,
      List.forall_mem_cons.2 ⟨vec_2,
      List.forall_mem_cons.2 ⟨vec_3,
      List.forall_mem_cons.2 ⟨vec_4,
      List.forall_mem_cons.2 ⟨vec_5,
      List.forall_mem_cons.2 ⟨vec_6,
      (by intro _ h; simp at h)⟩⟩⟩⟩⟩⟩⟩

end SignedDifferenceSets.RuleDVecRows.Part01S1

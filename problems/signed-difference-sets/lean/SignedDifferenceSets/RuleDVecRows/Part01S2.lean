module

public import SignedDifferenceSets.RuleDFast

/-!
# N7302, `Σ D = -95`: the vectors `Δ` closed by the joined columns

Each such `Δ` has one coset of mean `d₁ = -1` and six of mean `-3`; its options
(`optsR`, by `decide +kernel` per vector) are one list, so one `fsearch` (`RuleDFast`,
split per first option) closes all of them.
-/

@[expose] public section

namespace SignedDifferenceSets.RuleDVecRows.Part01S2

open RuleD


/-- The options at the coset of mean `-1`. -/
def optsS : List (ℤ × List ℤ) :=
  [(1, [-5, 0, 0, 0, 0]),
    (-1, [-5, 0, 0, 0, 0]),
    (1, [0, -5, 0, 0, 0]),
    (-1, [0, -5, 0, 0, 0]),
    (1, [0, 0, -5, 0, 0]),
    (-1, [0, 0, -5, 0, 0]),
    (1, [0, 0, 0, -5, 0]),
    (-1, [0, 0, 0, -5, 0]),
    (1, [0, 0, 0, 0, -5]),
    (-1, [0, 0, 0, 0, -5]),
    (1, [-1, -1, -1, -1, -1])]

/-- Direction 0's coded options. -/
def tS_0 : List (ℤ × ℕ) :=
  [(1, 1885452184056963063197235880827950345489021707305600),
    (-1, 1885452184056963063197235880827950345489021707305600),
    (1, 1885451298996137970754469753741834282166790693928965),
    (-1, 1885451298996137970754469753741834282166790693928965),
    (1, 1885338011210526138080405486718978176921220981719685),
    (-1, 1885338011210526138080405486718978176921220981719685),
    (1, 1870837174652211555800179307793396705488297818931845),
    (-1, 1870837174652211555800179307793396705488297818931845),
    (1, 14730095187945023931228405318968362074132982088325),
    (-1, 14730095187945023931228405318968362074132982088325),
    (1, 1508361752820756750352703766880225574427892836794884)]

/-- Direction 1's coded options. -/
def tS_1 : List (ℤ × ℕ) :=
  [(1, 1885452191025945937940879708600281968034864693248000),
    (-1, 1885452191025945937940879708600281968034864693248000),
    (1, 1885452191025945937940879708600235488049799784120965),
    (-1, 1885452191025945937940879708600235488049799784120965),
    (1, 1885452191025945937939282668474056662947181908542085),
    (-1, 1885452191025945937939282668474056662947181908542085),
    (1, 1885452190971072057040580530366475706176888562074245),
    (-1, 1885452190971072057040580530366475706176888562074245),
    (1, 54873880901896218360078046930729235989125),
    (-1, 54873880901896218360078046930729235989125),
    (1, 1508361752820756750352703766880225574427892836794884)]

/-- Direction 2's coded options. -/
def tS_2 : List (ℤ × ℕ) :=
  [(1, 1885451298996134673645952205481429831919821840794240),
    (-1, 1885451298996134673645952205481429831919821840794240),
    (1, 1885338011210104108190159309393111503412623038300165),
    (-1, 1885338011210104108190159309393111503412623038300165),
    (1, 1870837174598191730051492706113076242523646517576325),
    (-1, 1870837174598191730051492706113076242523646517576325),
    (1, 14730095242390202437339025931344358561906866340485),
    (-1, 14730095242390202437339025931344358561906866340485),
    (1, 1885452184056963037438575587482165935721465920963205),
    (-1, 1885452184056963037438575587482165935721465920963205),
    (1, 1508361752820756750352703766880225574427892836794884)]

/-- Direction 3's coded options. -/
def tS_3 : List (ℤ × ℕ) :=
  [(1, 1870837174652636882795774004348695705619204428350080),
    (-1, 1870837174652636882795774004348695705619204428350080),
    (1, 1885451298941692818008603796303345555740817107272325),
    (-1, 1885451298941692818008603796303345555740817107272325),
    (1, 14730095242386879570173660427854124966064443965445),
    (-1, 14730095242386879570173660427854124966064443965445),
    (1, 1885338011210529460947558570285816450359742347428485),
    (-1, 1885338011210529460947558570285816450359742347428485),
    (1, 1885452184056537710441408803035416035453635856958085),
    (-1, 1885452184056537710441408803035416035453635856958085),
    (1, 1508361752820756750352703766880225574427892836794884)]

/-- Direction 4's coded options. -/
def tS_4 : List (ℤ × ℕ) :=
  [(1, 1885338011156084282443044890813007073687759088599680),
    (-1, 1885338011156084282443044890813007073687759088599680),
    (1, 14730095242390176678666450648908706419869954867845),
    (-1, 14730095242390176678666450648908706419869954867845),
    (1, 1885451298995712643757302874086318882922777930711685),
    (-1, 1885451298995712643757302874086318882922777930711685),
    (1, 1870837174652636908556018667522490747568315957329925),
    (-1, 1870837174652636908556018667522490747568315957329925),
    (1, 1885452184056959740328485951330402461540741252465285),
    (-1, 1885452184056959740328485951330402461540741252465285),
    (1, 1508361752820756750352703766880225574427892836794884)]

/-- Direction 5's coded options. -/
def tS_5 : List (ℤ × ℕ) :=
  [(1, 14730095241964849681511852930044915423658471670400),
    (-1, 14730095241964849681511852930044915423658471670400),
    (1, 1870837174652633585688853397227858241061339644641925),
    (-1, 1870837174652633585688853397227858241061339644641925),
    (1, 1885338011210529435188910753042638790807702439281285),
    (-1, 1885338011210529435188910753042638790807702439281285),
    (1, 1885451298996137996511545387884748710821092225188485),
    (-1, 1885451298996137996511545387884748710821092225188485),
    (1, 1885452184002517884692697443315837214025671403192325),
    (-1, 1885452184002517884692697443315837214025671403192325),
    (1, 1508361752820756750352703766880225574427892836794884)]

theorem tblS_eq : tbl 5 (2 ^ (6 + 1)) optsS = [tS_0, tS_1, tS_2, tS_3, tS_4, tS_5] := by
  decide +kernel

theorem bndS : bndOK 5 optsS = true := by decide +kernel

theorem entS : entOK (-5) (0) optsS = true := by decide +kernel

/-- Option 0: 736 nodes. -/
theorem stepS_0 : fstep 5 2 6 (-95) (-1) (-5) (0)
    [tS_1, tS_2, tS_3, tS_4, tS_5] 0 0 0
    (1, 1885452184056963063197235880827950345489021707305600) = true := by decide +kernel

/-- Option 1: 736 nodes. -/
theorem stepS_1 : fstep 5 2 6 (-95) (-1) (-5) (0)
    [tS_1, tS_2, tS_3, tS_4, tS_5] 0 0 0
    (-1, 1885452184056963063197235880827950345489021707305600) = true := by decide +kernel

/-- Option 2: 736 nodes. -/
theorem stepS_2 : fstep 5 2 6 (-95) (-1) (-5) (0)
    [tS_1, tS_2, tS_3, tS_4, tS_5] 0 0 0
    (1, 1885451298996137970754469753741834282166790693928965) = true := by decide +kernel

/-- Option 3: 736 nodes. -/
theorem stepS_3 : fstep 5 2 6 (-95) (-1) (-5) (0)
    [tS_1, tS_2, tS_3, tS_4, tS_5] 0 0 0
    (-1, 1885451298996137970754469753741834282166790693928965) = true := by decide +kernel

/-- Option 4: 736 nodes. -/
theorem stepS_4 : fstep 5 2 6 (-95) (-1) (-5) (0)
    [tS_1, tS_2, tS_3, tS_4, tS_5] 0 0 0
    (1, 1885338011210526138080405486718978176921220981719685) = true := by decide +kernel

/-- Option 5: 736 nodes. -/
theorem stepS_5 : fstep 5 2 6 (-95) (-1) (-5) (0)
    [tS_1, tS_2, tS_3, tS_4, tS_5] 0 0 0
    (-1, 1885338011210526138080405486718978176921220981719685) = true := by decide +kernel

/-- Option 6: 736 nodes. -/
theorem stepS_6 : fstep 5 2 6 (-95) (-1) (-5) (0)
    [tS_1, tS_2, tS_3, tS_4, tS_5] 0 0 0
    (1, 1870837174652211555800179307793396705488297818931845) = true := by decide +kernel

/-- Option 7: 736 nodes. -/
theorem stepS_7 : fstep 5 2 6 (-95) (-1) (-5) (0)
    [tS_1, tS_2, tS_3, tS_4, tS_5] 0 0 0
    (-1, 1870837174652211555800179307793396705488297818931845) = true := by decide +kernel

/-- Option 8: 736 nodes. -/
theorem stepS_8 : fstep 5 2 6 (-95) (-1) (-5) (0)
    [tS_1, tS_2, tS_3, tS_4, tS_5] 0 0 0
    (1, 14730095187945023931228405318968362074132982088325) = true := by decide +kernel

/-- Option 9: 736 nodes. -/
theorem stepS_9 : fstep 5 2 6 (-95) (-1) (-5) (0)
    [tS_1, tS_2, tS_3, tS_4, tS_5] 0 0 0
    (-1, 14730095187945023931228405318968362074132982088325) = true := by decide +kernel

/-- Option 10: 156 nodes. -/
theorem stepS_10 : fstep 5 2 6 (-95) (-1) (-5) (0)
    [tS_1, tS_2, tS_3, tS_4, tS_5] 0 0 0
    (1, 1508361752820756750352703766880225574427892836794884) = true := by decide +kernel

theorem fsS : fsearch 5 2 6 (-95) (-1) (-5) (0)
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

theorem opts_0 : optsR 5 2 80 (-1)
    (reachL 80 ((others 7 6).map
      fun i => types 5 (([-3, -3, -3, -3, -3, -3, -1] : List ℤ).getD i 0))) =
      optsS := by decide +kernel

/-- `Δ = [-3, -3, -3, -3, -3, -3, -1]` dies on coset 6. -/
theorem vec_0 : vecCase 5 2 7 51 80 (-95) [-3, -3, -3, -3, -3, -3, -1] = true :=
  vecCase_of_at (vecCaseAt_of_jointAt (x0 := 6) (by norm_num)
    (jointAt_of (by decide) opts_0 bndS entS (by norm_num) fsS))

theorem opts_1 : optsR 5 2 80 (-1)
    (reachL 80 ((others 7 5).map
      fun i => types 5 (([-3, -3, -3, -3, -3, -1, -3] : List ℤ).getD i 0))) =
      optsS := by decide +kernel

/-- `Δ = [-3, -3, -3, -3, -3, -1, -3]` dies on coset 5. -/
theorem vec_1 : vecCase 5 2 7 51 80 (-95) [-3, -3, -3, -3, -3, -1, -3] = true :=
  vecCase_of_at (vecCaseAt_of_jointAt (x0 := 5) (by norm_num)
    (jointAt_of (by decide) opts_1 bndS entS (by norm_num) fsS))

theorem opts_2 : optsR 5 2 80 (-1)
    (reachL 80 ((others 7 4).map
      fun i => types 5 (([-3, -3, -3, -3, -1, -3, -3] : List ℤ).getD i 0))) =
      optsS := by decide +kernel

/-- `Δ = [-3, -3, -3, -3, -1, -3, -3]` dies on coset 4. -/
theorem vec_2 : vecCase 5 2 7 51 80 (-95) [-3, -3, -3, -3, -1, -3, -3] = true :=
  vecCase_of_at (vecCaseAt_of_jointAt (x0 := 4) (by norm_num)
    (jointAt_of (by decide) opts_2 bndS entS (by norm_num) fsS))

theorem opts_3 : optsR 5 2 80 (-1)
    (reachL 80 ((others 7 3).map
      fun i => types 5 (([-3, -3, -3, -1, -3, -3, -3] : List ℤ).getD i 0))) =
      optsS := by decide +kernel

/-- `Δ = [-3, -3, -3, -1, -3, -3, -3]` dies on coset 3. -/
theorem vec_3 : vecCase 5 2 7 51 80 (-95) [-3, -3, -3, -1, -3, -3, -3] = true :=
  vecCase_of_at (vecCaseAt_of_jointAt (x0 := 3) (by norm_num)
    (jointAt_of (by decide) opts_3 bndS entS (by norm_num) fsS))

theorem opts_4 : optsR 5 2 80 (-1)
    (reachL 80 ((others 7 2).map
      fun i => types 5 (([-3, -3, -1, -3, -3, -3, -3] : List ℤ).getD i 0))) =
      optsS := by decide +kernel

/-- `Δ = [-3, -3, -1, -3, -3, -3, -3]` dies on coset 2. -/
theorem vec_4 : vecCase 5 2 7 51 80 (-95) [-3, -3, -1, -3, -3, -3, -3] = true :=
  vecCase_of_at (vecCaseAt_of_jointAt (x0 := 2) (by norm_num)
    (jointAt_of (by decide) opts_4 bndS entS (by norm_num) fsS))

theorem opts_5 : optsR 5 2 80 (-1)
    (reachL 80 ((others 7 1).map
      fun i => types 5 (([-3, -1, -3, -3, -3, -3, -3] : List ℤ).getD i 0))) =
      optsS := by decide +kernel

/-- `Δ = [-3, -1, -3, -3, -3, -3, -3]` dies on coset 1. -/
theorem vec_5 : vecCase 5 2 7 51 80 (-95) [-3, -1, -3, -3, -3, -3, -3] = true :=
  vecCase_of_at (vecCaseAt_of_jointAt (x0 := 1) (by norm_num)
    (jointAt_of (by decide) opts_5 bndS entS (by norm_num) fsS))

theorem opts_6 : optsR 5 2 80 (-1)
    (reachL 80 ((others 7 0).map
      fun i => types 5 (([-1, -3, -3, -3, -3, -3, -3] : List ℤ).getD i 0))) =
      optsS := by decide +kernel

/-- `Δ = [-1, -3, -3, -3, -3, -3, -3]` dies on coset 0. -/
theorem vec_6 : vecCase 5 2 7 51 80 (-95) [-1, -3, -3, -3, -3, -3, -3] = true :=
  vecCase_of_at (vecCaseAt_of_jointAt (x0 := 0) (by norm_num)
    (jointAt_of (by decide) opts_6 bndS entS (by norm_num) fsS))

/-- The vectors closed by the joined columns. -/
def vj : List (List ℤ) := [
    [-3, -3, -3, -3, -3, -3, -1], [-3, -3, -3, -3, -3, -1, -3], [-3, -3, -3, -3, -1, -3, -3],
    [-3, -3, -3, -1, -3, -3, -3], [-3, -3, -1, -3, -3, -3, -3], [-3, -1, -3, -3, -3, -3, -3],
    [-1, -3, -3, -3, -3, -3, -3]]

theorem vj_ok : ∀ l ∈ vj, vecCase 5 2 7 51 80 (-95) l = true := by
  unfold vj
  exact List.forall_mem_cons.2 ⟨vec_0,
      List.forall_mem_cons.2 ⟨vec_1,
      List.forall_mem_cons.2 ⟨vec_2,
      List.forall_mem_cons.2 ⟨vec_3,
      List.forall_mem_cons.2 ⟨vec_4,
      List.forall_mem_cons.2 ⟨vec_5,
      List.forall_mem_cons.2 ⟨vec_6,
      (by intro _ h; simp at h)⟩⟩⟩⟩⟩⟩⟩

end SignedDifferenceSets.RuleDVecRows.Part01S2

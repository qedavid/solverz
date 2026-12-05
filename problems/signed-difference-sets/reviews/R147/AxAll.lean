import SignedDifferenceSets

/-! R147 (copy of data/method/axioms/AxAll.lean, output redirected): the axioms of every constant the library's modules declare, at the baseline tag.

`collectAxioms` reads each imported declaration's axiom list, computed when its olean was written (over private bodies
too). Every constant whose module is `SignedDifferenceSets` or below is checked; prints a summary, writes offenders and
per-module counts next to this file. Controls: three local constants (standard, `sorry`, `native_decide`) must be
reported as clean, `sorryAx`, and an axiom outside the three (Lean 4.35's `native_decide` adds an auxiliary
`_native…ax` axiom per use). -/

open Lean

namespace A5Control
theorem std (p : Prop) : p ∨ ¬p := Classical.em p
theorem withSorry : (1 : Nat) = 2 := sorry
theorem withNative : 10 < 20 := by native_decide
end A5Control

/-- Where the details go (relative to the worktree root, where `lake env lean` runs). -/
def outDir : System.FilePath := "problems/signed-difference-sets/reviews/R147/axall"

def libRoot : Name := `SignedDifferenceSets

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def isBad (axs : Array Name) : Bool := axs.any (!allowed.contains ·)

#eval show CoreM Unit from do
  let env ← getEnv
  let mods := env.header.moduleNames
  -- controls (local constants: `collectAxioms` walks their bodies)
  let c1 ← collectAxioms ``A5Control.std
  let c2 ← collectAxioms ``A5Control.withSorry
  let c3 ← collectAxioms ``A5Control.withNative
  let controlsOk := !isBad c1 && c2.contains ``sorryAx && isBad c3
  IO.println s!"controls {if controlsOk then "ok" else "FAILED"}: std {c1}, sorry {c2}, native_decide {c3}"
  let libMods := mods.filter (libRoot.isPrefixOf ·)
  let mut n := 0
  let mut nThm := 0
  let mut nOutsideNs := 0
  let mut nNsOutsideLib := 0
  let mut union : NameSet := {}
  let mut bad : Array String := #[]
  let mut flags : Array String := #[]
  let mut perMod : Std.HashMap Name (Nat × NameSet) := {}
  for (c, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? c | continue
    let m := mods[idx.toNat]!
    unless libRoot.isPrefixOf m do
      if libRoot.isPrefixOf c then nNsOutsideLib := nNsOutsideLib + 1
      continue
    n := n + 1
    if ci matches .thmInfo _ then nThm := nThm + 1
    unless libRoot.isPrefixOf c || (`_private ++ libRoot).isPrefixOf c do nOutsideNs := nOutsideNs + 1
    let axs ← collectAxioms c
    union := axs.foldl (·.insert ·) union
    let (k, u) := perMod.getD m (0, {})
    perMod := perMod.insert m (k + 1, axs.foldl (·.insert ·) u)
    if isBad axs then bad := bad.push s!"{c}\t{m}\t{axs}"
    if ci matches .axiomInfo _ then flags := flags.push s!"axiom-decl\t{c}\t{m}"
    if ci.isUnsafe then flags := flags.push s!"unsafe\t{c}\t{m}"
    if ci matches .opaqueInfo _ then flags := flags.push s!"opaque\t{c}\t{m}"
    if isExtern env c then flags := flags.push s!"extern\t{c}\t{m}"
    if (Compiler.getImplementedBy? env c).isSome then flags := flags.push s!"implemented_by\t{c}\t{m}"
  let modLines := libMods.toList.map fun m =>
    let (k, u) := perMod.getD m (0, {})
    s!"{m}\t{k}\t{u.toList.map toString |>.toArray.qsort (· < ·)}"
  IO.FS.writeFile (outDir / "offenders.tsv") ("\n".intercalate bad.toList ++ "\n")
  IO.FS.writeFile (outDir / "flags.tsv") ("\n".intercalate flags.toList ++ "\n")
  IO.FS.writeFile (outDir / "per-module.tsv") ("module\tconstants\taxioms\n" ++ "\n".intercalate modLines ++ "\n")
  IO.println s!"library modules loaded: {libMods.size}; constants in them: {n} ({nThm} theorems)"
  IO.println s!"of these outside the SignedDifferenceSets namespace: {nOutsideNs}"
  IO.println s!"SignedDifferenceSets-namespace constants from other modules: {nNsOutsideLib}"
  IO.println s!"axioms in their union: {union.toList}"
  IO.println s!"constants with axioms outside propext, Classical.choice, Quot.sound (incl. sorryAx): {bad.size}"
  IO.println s!"axiom declarations / unsafe / opaque / extern / implemented_by constants: {flags.size}"
  for l in bad.toList.take 20 do IO.println s!"OFFENDER {l}"
  for l in flags.toList.take 20 do IO.println s!"FLAG {l}"

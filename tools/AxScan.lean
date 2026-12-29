import Lean
/-
  AxScan: axiom scan of every declaration of the package.
  usage (from the package root, after `python build.py`):
    LEAN_PATH=build lean --run tools/AxScan.lean TruncPolyF2Lower.PublicAPI build/axscan.json
  Loads the root module with all imports and takes every constant whose module starts with
  `TruncPolyF2Lower` ("own"). For each safe own constant it
  * runs Lean's axiom collector `collectAxioms` (the function behind `#print axioms`), and
  * walks types, values, constructors, recursor rules and parent inductives through Init (DFS) without
    using the axiom lists stored in .olean files.
  It reports reached axioms, `sorryAx`, unsafe and partial constants, and writes
    <out>             JSON summary
    <out>.leaves.txt  safe own constants used by no other own constant (their closure covers all)
    <out>.names.txt   safe own constants with a printable name (input for `#print axioms`)
  Exit code 0 iff no axiom, no sorryAx and no unsafe/partial constant is reachable from a safe own constant.
  This tool is outside the proof; it imports the Lean meta library.
-/
open Lean

def isOwn (m : Name) : Bool := m.toString.startsWith "TruncPolyF2Lower"

def refs (ci : ConstantInfo) : Array Name := Id.run do
  let mut out : Array Name := ci.type.getUsedConstants
  match ci with
  | .defnInfo v => out := out ++ v.value.getUsedConstants
  | .thmInfo v => out := out ++ v.value.getUsedConstants
  | .opaqueInfo v => out := out ++ v.value.getUsedConstants
  | .inductInfo v => out := out ++ v.ctors.toArray ++ v.all.toArray
  | .ctorInfo v => out := out.push v.induct
  | .recInfo v =>
      out := out ++ v.all.toArray
      for r in v.rules do out := out ++ r.rhs.getUsedConstants
  | _ => pure ()
  return out

structure Walk where
  seen : NameSet := {}
  axioms : NameSet := {}
  unsafeR : NameSet := {}
  partialR : NameSet := {}
  missing : NameSet := {}

def walk (env : Environment) (roots : Array Name) : Walk := Id.run do
  let mut w : Walk := {}
  let mut stack := roots
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if w.seen.contains n then continue
    w := { w with seen := w.seen.insert n }
    match env.find? n with
    | none => w := { w with missing := w.missing.insert n }
    | some ci =>
      if ci.isAxiom then w := { w with axioms := w.axioms.insert n }
      if ci.isUnsafe then w := { w with unsafeR := w.unsafeR.insert n }
      if ci.isPartial then w := { w with partialR := w.partialR.insert n }
      for m in refs ci do
        if !w.seen.contains m then stack := stack.push m
  return w

def jarr (s : NameSet) : Json := Json.arr (s.toList.map (fun n => Json.str n.toString)).toArray

def printable (n : Name) : Bool :=
  !n.isInternal && n.components.all (fun c => match c with | .str _ _ => true | _ => false)

def main (args : List String) : IO UInt32 := do
  match args with
  | [rootMod, out] =>
    initSearchPath (← findSysroot)
    let env ← importModules #[{ module := rootMod.toName }] {} (trustLevel := 0)
    let mods := env.header.moduleNames
    let mut own : Array Name := #[]
    let mut thms : Nat := 0
    let mut ownMods : Nat := 0
    let mut ownUnsafe : Array Name := #[]
    let mut idx : Nat := 0
    for md in env.header.moduleData do
      if isOwn mods[idx]! then
        ownMods := ownMods + 1
        for ci in md.constants do
          own := own.push ci.name
          if ci matches .thmInfo _ then thms := thms + 1
          if ci.isUnsafe || ci.isPartial then ownUnsafe := ownUnsafe.push ci.name
      idx := idx + 1
    let safeOwn := own.filter (fun n => !(ownUnsafe.contains n))
    let w := walk env safeOwn
    -- Lean's own collector (the one behind `#print axioms`), for every safe own constant
    let ctx : Core.Context := { fileName := "<AxScan>", fileMap := default }
    let st : Core.State := { env := env }
    let mut collected : NameSet := {}
    let mut withAxioms : Nat := 0
    for n in safeOwn do
      let (axs, _) ← (collectAxioms n : CoreM (Array Name)).toIO ctx st
      if !axs.isEmpty then withAxioms := withAxioms + 1
      for a in axs do collected := collected.insert a
    let mut used : NameSet := {}
    for n in safeOwn do
      match env.find? n with
      | some ci => for m in refs ci do if m != n then used := used.insert m
      | none => pure ()
    let leaves := safeOwn.filter (fun n => !used.contains n)
    let names := safeOwn.filter printable
    IO.FS.writeFile (out ++ ".leaves.txt") (String.intercalate "\n" (leaves.toList.map toString) ++ "\n")
    IO.FS.writeFile (out ++ ".names.txt") (String.intercalate "\n" (names.toList.map toString) ++ "\n")
    let sorryR := w.seen.contains ``sorryAx
    let unsafeReached := ownUnsafe.filter (fun n => w.seen.contains n)
    let j := Json.mkObj [
      ("own_modules", Json.num ownMods), ("own_decls", Json.num own.size), ("own_theorems", Json.num thms),
      ("own_unsafe_or_partial_compiler_helpers", Json.num ownUnsafe.size),
      ("own_unsafe_reached_from_safe", Json.num unsafeReached.size),
      ("safe_own", Json.num safeOwn.size), ("leaves", Json.num leaves.size), ("printable", Json.num names.size),
      ("closure", Json.num w.seen.size), ("axioms_dfs", jarr w.axioms), ("axioms_collector", jarr collected),
      ("decls_with_axioms", Json.num withAxioms), ("unsafe", jarr w.unsafeR), ("partial", jarr w.partialR),
      ("missing", jarr w.missing), ("sorry_reached", Json.bool sorryR)]
    IO.FS.writeFile out (j.pretty ++ "\n")
    IO.println j.compress
    let ok := w.axioms.isEmpty && collected.isEmpty && !sorryR && w.unsafeR.isEmpty && w.partialR.isEmpty
      && w.missing.isEmpty && unsafeReached.isEmpty && ownMods == 21
    IO.println (if ok then s!"AXSCAN_OK modules={ownMods} decls={safeOwn.size} axioms=[]" else "AXSCAN_BAD")
    return (if ok then 0 else 1)
  | _ => IO.eprintln "usage: AxScan <RootModule> <out.json>"; return 2

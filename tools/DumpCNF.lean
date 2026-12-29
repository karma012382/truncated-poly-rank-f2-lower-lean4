import TruncPolyF2Lower.CNF
import Std.Data.HashMap
import Std.Data.HashSet
/-
  DumpCNF: writes the three tight CNFs f9_21_tight.cnf, f10_24_tight.cnf, f11_27_tight.cnf in DIMACS form.
  usage (from the package root, after `python build.py`):
    LEAN_PATH=build lean --run tools/DumpCNF.lean <output folder>
  Free variables are numbered first (column order, then increasing row), auxiliary variables at their
  first occurrence; repeated XOR clauses are written once. This program is outside the proof: the
  theorem `TruncPolyF2.printed_unsat` states what a numbered CNF must satisfy.
-/
open TruncPolyF2
deriving instance BEq, Hashable for TruncPolyF2.Var
def serialize (n : Nat) (path : String) : IO Unit := do
  let mut ids : Std.HashMap Var Nat := {}
  for slot in slots n 0 do
    for i in [1:slot.1] do
      ids := ids.insert (.wire [(slot,i)]) (ids.size+1)
  let mut used : Std.HashSet Clause := {}
  let mut lines := 0
  let mut body := ""
  let mut chunks : Array String := #[]
  let mut duplicates := 0
  for clause in emitTightCNF n do
    if let (_, .wire (_::_::_))::_ := clause then
      if used.contains clause then
        duplicates := duplicates+1
        continue
      used := used.insert clause
    for (negative,v) in clause do
      if !ids.contains v then ids := ids.insert v (ids.size + 1)
      if negative then body := body.push '-'
      body := (body ++ toString (ids.getD v 0)).push ' '
    body := body ++ "0\n"
    lines := lines + 1
    if lines % 128 == 0 then
      chunks := chunks.push body
      body := ""
  IO.FS.writeFile path (s!"p cnf {ids.size} {lines}\n" ++ String.join (chunks.push body).toList)
  IO.println s!"n={n} vars={ids.size} clauses={lines} repeated_xor_clauses={duplicates}"
def main (args : List String) : IO Unit := do
  for n in [9,10,11] do
    serialize n ((args.headD ".") ++ s!"/f{n}_{FG n}_tight.cnf")

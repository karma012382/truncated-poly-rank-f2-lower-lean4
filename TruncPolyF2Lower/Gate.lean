import TruncPolyF2Lower.Blocks
/-!
# CNF syntax, XOR gates and column comparators

Slots, variables, literals, clauses and their evaluation; the four clauses of an XOR gate (`gates_ok`)
and the non-strict lexicographic column comparator (`compare_ok`).
-/
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 3000000
namespace TruncPolyF2
abbrev Slot := Nat × Nat
abbrev Input := Slot × Nat
abbrev Matrix := Input → Bool
abbrev Sig := Bool × List Input
abbrev Mask := List Nat
abbrev Pair := Input × Input
inductive Var where
  | wire (xs : List Input)
  | cmp (ps : List Pair)
  | cnt (mask : Mask) (seen : List Sig) (j : Nat)
abbrev Lit := Bool × Var
abbrev Clause := List Lit
abbrev CNF := List Clause
abbrev Assign := Var → Bool
def pos (v : Var) : Lit := (false,v)
def neg (v : Var) : Lit := (true,v)
def val (a : Assign) (x : Lit) := x.1 ^^ a x.2
def evalClause (a : Assign) : Clause → Bool
  | [] => false
  | x::l => val a x || evalClause a l
def evalCNF : CNF → Assign → Bool
  | [], _ => true
  | c::f, a => evalClause a c && evalCNF f a
theorem combine {a : Assign} {f g : CNF} (h : evalCNF f a = true) (u : evalCNF g a = true) :
    evalCNF (f++g) a = true := by
  induction f with
  | nil => exact u
  | cons c f ih =>
    rw [evalCNF] at h
    obtain ⟨p,q⟩ := NatKit.and_true_split h
    rw [List.cons_append,evalCNF,p,ih q]; rfl
def parityE (M : Matrix) : List Input → Bool
  | [] => false
  | x::r => parityE M r ^^ M x
def readSig (M : Matrix) (x : Sig) := x.1 ^^ parityE M x.2
def tied (M : Matrix) : List Pair → Bool
  | [] => true
  | (x,y)::l => (M x == M y) && tied M l
def extendAssign (M : Matrix) : Assign
  | .wire xs => parityE M xs
  | .cmp ps => tied M ps
  | .cnt _ seen j => Nat.ble j (wt (readSig M) seen)
def gates : List Input → CNF
  | [] => []
  | [_] => []
  | x::y::l =>
    let t := Var.wire (y::l)
    let u := Var.wire [x]
    let z := Var.wire (x::y::l)
    gates (y::l) ++ [[neg z,pos t,pos u],[neg z,neg t,neg u],[pos z,neg t,pos u],[pos z,pos t,neg u]]
theorem gates_ok (M : Matrix) (xs : List Input) : evalCNF (gates xs) (extendAssign M) = true := by
  induction xs with
  | nil => rfl
  | cons x l ih =>
    cases l with
    | nil => rfl
    | cons y l =>
      rw [gates]
      apply combine ih
      dsimp only [evalCNF,evalClause,val,pos,neg,extendAssign,parityE]
      cases M x <;> cases M y <;> cases parityE M l <;> rfl

def guardLit : List Pair → Clause
  | [] => []
  | p::l => [neg (.cmp (p::l))]
def compareCols : List Pair → List Pair → CNF
  | [], _ => []
  | (x,y)::ps, prev =>
    let a := Var.wire [x]
    let b := Var.wire [y]
    let q := pos (.cmp ((x,y)::prev))
    let g := guardLit prev
    (g ++ [neg a,pos b]) :: (g ++ [neg a,neg b,q]) :: (g ++ [pos a,pos b,q]) ::
      compareCols ps ((x,y)::prev)
def Ordered (M : Matrix) : List Pair → Prop
  | [] => True
  | (x,y)::ps => (M x = false ∧ M y = true) ∨ (M x = M y ∧ Ordered M ps)
theorem compare_ok (M : Matrix) (ps prev : List Pair) (h : tied M prev = true → Ordered M ps) :
    evalCNF (compareCols ps prev) (extendAssign M) = true := by
  induction ps generalizing prev with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨x,y⟩ := p
    have u : tied M ((x,y)::prev) = true → Ordered M ps := by
      intro e
      rw [tied] at e
      obtain ⟨a,b⟩ := NatKit.and_true_split e
      cases h b with
      | inr t => exact t.2
      | inl t => rw [t.1,t.2] at a; cases a
    rw [compareCols,evalCNF,evalCNF,evalCNF,ih _ u]
    have le (t : tied M prev = true) : M x = true → M y = true := by
      intro e
      cases h t with
      | inr w => exact w.1.symm.trans e
      | inl w => exact False.elim (Bool.noConfusion (w.1.symm.trans e))
    cases prev with
    | nil =>
      have b := le rfl
      dsimp only [guardLit,List.nil_append,evalClause,val,pos,neg,extendAssign,parityE,tied]
      revert b; cases M x <;> cases M y <;> intro bad <;> first | rfl | cases bad rfl
    | cons p l =>
      obtain ⟨i,j⟩ := p
      dsimp only [guardLit,List.cons_append,List.nil_append,evalClause,val,pos,neg,extendAssign,parityE,tied]
      rw [tied] at le
      revert le; cases M x <;> cases M y <;> cases M i <;> cases M j <;> cases tied M l <;> intro bad <;> first | rfl | cases bad rfl rfl
end TruncPolyF2
#print axioms TruncPolyF2.compare_ok
#print axioms TruncPolyF2.gates_ok

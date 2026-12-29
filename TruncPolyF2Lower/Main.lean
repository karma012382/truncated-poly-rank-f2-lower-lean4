import TruncPolyF2Lower.CNF
import TruncPolyF2Lower.Witness
/-!
# End statements for n = 9, 10, 11 and numbered CNFs

`flag9`, `flag10`, `flag11`: UNSAT of the tight CNF gives the exact flag length and the rank bound.
`Printed` and `printed_unsat` connect a numbered (DIMACS) clause list with the symbolic CNF.
-/
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 3000000
namespace TruncPolyF2
variable {C : Type}

/- A length-i basis in the coordinates l. The first nonzero coefficient
   must not give the zero tuple. Span is pointwise, so no funext is used. -/
def Independent (l : List C) : List (Row C) → Prop
  | [] => True
  | x::r => (∀ z, Span r z → 0 < wt (plus x z) l) ∧ Independent l r
def bottom (i : Nat) : List (Row C) → List (Row C)
  | [] => []
  | x::r => if i = r.length+1 then x::r else bottom i r
def V (r : List (Row C)) (i : Nat) := Span (bottom i r)
def Layer (v : Row C) : List (Row C) → Prop
  | [] => False
  | x::r => ∃ z, Span r z ∧ ∀ c, v c = plus x z c
theorem independent {l : List C} {r} (g : Good 0 l r) : Independent l r := by
  induction r with
  | nil => exact trivial
  | cons x r ih =>
    refine ⟨fun z u => ?_,ih g.2⟩
    have t := g.1 z u
    rw [Nat.pow_zero,Nat.one_mul] at t
    exact Nat.lt_of_lt_of_le (Nat.succ_pos _) t
theorem bottom_good {l : List C} {r} (g : Good 0 l r) (i) (h : i ≤ r.length) :
    (bottom i r).length = i ∧ Good 0 l (bottom i r) := by
  induction r with
  | nil => exact ⟨(Nat.eq_zero_of_le_zero h).symm,trivial⟩
  | cons x r ih =>
    rw [bottom]
    by_cases e : i = r.length+1
    · rw [ite_eq_left e]; exact ⟨e.symm,g⟩
    · rw [ite_eq_right e]
      exact ih g.2 (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h e))
theorem dimension_and_weight {l : List C} {r} (g : Good 0 l r) (i) (h : i ≤ r.length) :
    (bottom i r).length = i ∧ Independent l (bottom i r) ∧
    ∀ v, Layer v (bottom i r) → i ≤ wt v l := by
  obtain ⟨d,u⟩ := bottom_good g i h
  refine ⟨d,independent u,fun v p => ?_⟩
  generalize bottom i r = b at d u p
  cases b with
  | nil => cases p
  | cons x q =>
    obtain ⟨z,w,e⟩ := p
    have t := u.1 z w
    rw [Nat.pow_zero,Nat.one_mul] at t
    rw [← d,wt_eq l e]; exact t
theorem layer_diff {l : List C} {x : Row C} {r} (g : Good 0 l (x::r)) (v : Row C) :
    Layer v (x::r) ↔ Span (x::r) v ∧ ¬Span r v := by
  constructor
  · intro h
    obtain ⟨z,u,e⟩ := h
    refine ⟨⟨true,z,u,e⟩,fun t => ?_⟩
    have k := (independent g).1 _ (span_add t u)
    have a := wt_eq l (x:=plus x (plus v z)) (y:=fun _ => false) (fun c => by
      rw [show plus x (plus v z) c = (x c ^^ (v c ^^ z c)) from rfl,e]
      unfold plus
      cases x c <;> cases z c <;> rfl)
    have b : wt (fun _ => false) l = 0 := by
      clear k a g
      induction l with
      | nil => rfl
      | cons c l ih => exact ih
    rw [a,b] at k
    exact Nat.lt_irrefl 0 k
  · intro h
    obtain ⟨b,z,u,e⟩ := h.1
    cases b
    · have aux {q : List (Row C)} {x y : Row C} (t : Span q x) (p : ∀ c, y c = x c) :
          Span q y := by
        cases q with
        | nil => exact fun c => (p c).trans (t c)
        | cons _ _ => obtain ⟨b,w,j,f⟩ := t; exact ⟨b,w,j,fun c => (p c).trans (f c)⟩
      exact False.elim (h.2 (aux u (fun c => (e c).trans (Bool.false_xor _))))
    · exact ⟨z,u,e⟩

theorem full_span {r q : List (Row C)} (h : Adapt r q) (v) : Span r v ↔ Span q v := by
  refine ⟨?_,(adapted h).2.1 _⟩
  induction r generalizing q v with
  | nil => cases q with
    | nil => exact fun t => t
    | cons => cases h
  | cons x r ih =>
    cases q with
    | nil => cases h
    | cons y q =>
      obtain ⟨w,u,rfl⟩ := h.1
      intro t
      obtain ⟨b,z,hz,e⟩ := t
      cases b
      · exact ⟨false,z,ih h.2 _ hz,e⟩
      · refine ⟨true,_,ih h.2 _ (span_add u hz),fun c => ?_⟩
        rw [e]; unfold plus
        cases x c <;> cases w c <;> cases z c <;> rfl

theorem ceil_literal (m k : Nat) :
    ((m + 2^k - 1) / 2^k + 1) / 2 = (m + 2^(k+1) - 1) / 2^(k+1) := by
  have t := ceil_div2_succ m k
  unfold half at t
  change ((ceil m k + 1 + 1 - 1) / 2) = _ at t
  rw [ArithKit.nadd_sub_cancel] at t
  exact t

theorem flag9 (u : UNSAT (emitTightCNF 9)) : FlagExact 9 22 ∧ RankGE 9 22 :=
  ⟨⟨lower u,flag9_22_exists⟩,rank_lower u⟩
theorem flag10 (u : UNSAT (emitTightCNF 10)) : FlagExact 10 25 ∧ RankGE 10 25 :=
  ⟨⟨lower u,flag10_25_exists⟩,rank_lower u⟩
theorem flag11 (u : UNSAT (emitTightCNF 11)) : FlagExact 11 28 ∧ RankGE 11 28 :=
  ⟨⟨lower u,flag11_28_exists⟩,rank_lower u⟩
theorem no_tight {n} (u : UNSAT (emitTightCNF n)) (d : BilinearDecomp n (FG n)) : False :=
  Nat.lt_irrefl _ (rank_lower u _ d)
theorem lex_ties : Lex false true [fun _ => false] := .inr ⟨rfl,trivial⟩
/- Numbering may omit repeated clauses. Only the direction needed for
   UNSAT is required: every decoded output clause occurs in the input. -/
abbrev Dimacs := List (List (Bool × Nat))
def decode (key : Nat → Var) (c : List (Bool × Nat)) : Clause :=
  c.map (fun x => (x.1,key x.2))
def Printed (key : Nat → Var) (f : CNF) (d : Dimacs) :=
  ∀ c, List.Mem c d → List.Mem (decode key c) f
def numberClause (b : Nat → Bool) : List (Bool × Nat) → Bool
  | [] => false
  | x::l => (x.1 ^^ b x.2) || numberClause b l
def NumberUNSAT (d : Dimacs) := ∀ b : Nat → Bool, (∀ c, List.Mem c d → numberClause b c = true) → False
theorem mem_eval {f : CNF} {a : Assign} (h : evalCNF f a = true) {c} (t : List.Mem c f) :
    evalClause a c = true := by
  induction t with
  | head => exact (NatKit.and_true_split h).1
  | tail _ _ ih => exact ih (NatKit.and_true_split h).2
theorem decode_eval (a : Assign) (key : Nat → Var) (c : List (Bool × Nat)) :
    numberClause (fun i => a (key i)) c = evalClause a (decode key c) := by
  induction c with
  | nil => rfl
  | cons x l ih =>
    change ((x.1 ^^ a (key x.2)) || numberClause _ l) = ((x.1 ^^ a (key x.2)) || evalClause a (decode key l))
    rw [ih]
theorem printed_unsat {key f d} (p : Printed key f d) (u : NumberUNSAT d) : UNSAT f := by
  intro a h
  apply u (fun i => a (key i))
  intro c t
  rw [decode_eval]
  exact mem_eval h (p _ t)
theorem printed_11 {key d} (p : Printed key (emitTightCNF 11) d) (u : NumberUNSAT d) :
    FlagExact 11 28 ∧ RankGE 11 28 := flag11 (printed_unsat p u)
end TruncPolyF2
#print axioms TruncPolyF2.flag11
#print axioms TruncPolyF2.layer_diff
#print axioms TruncPolyF2.full_span

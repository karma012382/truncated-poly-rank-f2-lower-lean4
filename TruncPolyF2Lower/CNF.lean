import TruncPolyF2Lower.Layout
import TruncPolyF2Lower.Rank
/-!
# The tight CNF and the reduction

`emitTightCNF n` is the symbolic CNF. `tight_flag_satisfies_cnf`: a flag of length `FG n` in exact
normal form gives a satisfying assignment. Hence `rank_lower`: UNSAT of `emitTightCNF n` implies
`RankGE n (FG n + 1)`.
-/
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 3000000
namespace TruncPolyF2
variable {C D : Type}
def masks : Nat → List Mask
  | 0 => [[]]
  | n+1 => masks n ++ (masks n).map (fun m => (n+1)::m)
def level : Mask → Nat
  | [] => 0
  | i::_ => i
def Valid : Nat → Mask → Prop
  | 0 => fun m => m = []
  | n+1 => fun m => Valid n m ∨ ∃ t, Valid n t ∧ m = (n+1)::t
theorem all_append (P : C → Prop) {l r : List C} (a : All P l) (b : All P r) : All P (l++r) := by
  induction l with
  | nil => exact b
  | cons c l ih => exact ⟨a.1,ih a.2⟩
theorem all_map {P : C → Prop} {Q : D → Prop} (f : C → D) (l : List C) (a : All P l)
    (b : ∀ c, P c → Q (f c)) : All Q (l.map f) := by
  induction l with
  | nil => exact trivial
  | cons c l ih => exact ⟨b c a.1,ih a.2⟩
theorem valid_masks (n : Nat) : All (Valid n) (masks n) := by
  induction n with
  | zero => exact ⟨rfl,trivial⟩
  | succ n ih =>
    rw [masks]
    apply all_append
    · generalize masks n = l at *
      induction l with
      | nil => exact trivial
      | cons c l h => exact ⟨.inl ih.1,h ih.2⟩
    · exact all_map _ _ ih (fun _ h => .inr ⟨_,h,rfl⟩)

def form (a : Slot) : Mask → Sig
  | [] => (false,[])
  | i::m =>
    let t := form a m
    let u := cell i a
    (u.1 ^^ t.1,u.2 ++ t.2)
theorem form_step (M : Matrix) (a : Slot) (i : Nat) (m : Mask) :
    readSig M (form a (i::m)) = (readSig M (cell i a) ^^ readSig M (form a m)) := by
  rw [form]
  unfold cell
  by_cases t : i < a.1
  · rw [ite_eq_left t]
    dsimp only [readSig,List.cons_append,List.nil_append,parityE]
    cases (form a m).1 <;> cases M (a,i) <;> cases parityE M (form a m).2 <;> rfl
  · rw [ite_eq_right t]
    dsimp only [readSig,List.nil_append,parityE]
    cases (form a m).1 <;> cases decide (i = a.1) <;> cases parityE M (form a m).2 <;> rfl

theorem drop_col {M : Matrix} {a : Slot} {c : C} {x : Row C} {r : List (Row C)}
    (h : MatchCol M (x::r) a c) (i : Nat) (t : i ≤ r.length) :
    readSig M (cell i a) = field c i r := by
  rw [h.2 i (Nat.le_succ_of_le t),field,ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_of_le t))]

def Represents (r : List (Row C)) (m : Mask) (v : Row C) :=
  ∀ (M : Matrix) (a : Slot) (c : C),
    (∀ i, i ≤ r.length → readSig M (cell i a) = field c i r) → readSig M (form a m) = v c
theorem realize (l : List C) (r : List (Row C)) (m : Mask) (h : Valid r.length m) (g : Good 0 l r) :
    ∃ v, Span r v ∧ Represents r m v ∧ level m ≤ wt v l := by
  induction r generalizing m with
  | nil =>
    change m = [] at h
    cases h
    exact ⟨_,zerospan [],fun _ _ _ _ => rfl,Nat.zero_le _⟩
  | cons x r ih =>
    have tail (M : Matrix) (a : Slot) (c : C)
        (p : ∀ i, i ≤ (x::r).length → readSig M (cell i a) = field c i (x::r)) :
        ∀ i, i ≤ r.length → readSig M (cell i a) = field c i r := by
      intro i hi
      rw [p _ (Nat.le_succ_of_le hi),field,ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_of_le hi))]
    change Valid (Nat.succ r.length) m at h
    cases h with
    | inl t =>
      obtain ⟨v,u,e,b⟩ := ih _ t g.2
      exact ⟨_,span_step u x,fun M a c p => e _ _ _ (tail M a c p),b⟩
    | inr ex =>
      obtain ⟨m,t,rfl⟩ := ex
      obtain ⟨v,u,e,_⟩ := ih _ t g.2
      refine ⟨plus x v,⟨true,v,u,fun _ => rfl⟩,fun M a c p => ?_,?_⟩
      · rw [form_step,e M a c (tail M a c p),p _ (Nat.le_refl (r.length+1)),field,ite_eq_left rfl]
        rfl
      · have t := g.1 _ u
        rw [Nat.pow_zero,Nat.one_mul] at t
        exact t

def signals (m : Mask) (k : List Slot) := k.map (fun a => form a m)
theorem read_weight {M : Matrix} {r : List (Row C)} {k l} (a : Aligned M r k l)
    {m v} (p : Represents r m v) :
    wt (readSig M) (signals m k) = wt v l := by
  induction a with
  | nil => rfl
  | @step z c k l h _ ih =>
    change wt (readSig M) (form z m :: signals m k) = _
    rw [wt,wt,ih,p M z c h.2]

def emitEach (f : C → CNF) : List C → CNF
  | [] => []
  | a::l => f a ++ emitEach f l
theorem each_ok (a : Assign) (f : C → CNF) (P : C → Prop) (l : List C) (h : All P l)
    (t : ∀ c, P c → evalCNF (f c) a = true) : evalCNF (emitEach f l) a = true := by
  induction l with
  | nil => rfl
  | cons c l ih => exact combine (t _ h.1) (ih h.2)
def maskCNF (k : List Slot) (m : Mask) : CNF :=
  let l := signals m k
  let p := reduceFixed l (level m)
  emitEach (fun x => gates x.2) l ++ atLeast m p.1 p.2
def emitTightCNF (n : Nat) : CNF :=
  comparators n 0 ++ emitEach (maskCNF (slots n 0)) (masks n)
theorem mask_ok (M : Matrix) (m : Mask) (k : List Slot)
    (h : level m ≤ wt (readSig M) (signals m k)) :
    evalCNF (maskCNF k m) (extendAssign M) = true := by
  unfold maskCNF
  apply combine
  · generalize signals m k = l
    induction l with
    | nil => rfl
    | cons x l ih => exact combine (gates_ok M x.2) ih
  · exact atLeast_ok _ _ _ _ (reduce_ok M _ _ 0 h)
theorem tight_flag_satisfies_cnf {r : List (Row C)} {l : List C} (g : Good 0 l r) (t : Tight 0 r l) :
    ∃ M : Matrix, Aligned M r (slots r.length 0) l ∧ evalCNF (emitTightCNF r.length) (extendAssign M) = true := by
  obtain ⟨M,h⟩ := layout t
  obtain ⟨a,b⟩ := h M (fun _ _ _ _ => rfl)
  refine ⟨M,a,combine b (each_ok _ _ _ _ (valid_masks _) ?_)⟩
  intro m u
  obtain ⟨v,_,p,d⟩ := realize l r m u g
  apply mask_ok
  rw [read_weight a p]
  exact d
def UNSAT (f : CNF) := ∀ a, evalCNF f a = true → False
def RankGE (n N : Nat) := ∀ r, BilinearDecomp n r → N ≤ r
def FlagGE (n N : Nat) := ∀ r, Flag n r → N ≤ r
def FlagExact (n N : Nat) := FlagGE n N ∧ Flag n N
theorem rank_ge_flag {n N} (h : FlagGE n N) : RankGE n N := fun _ d => h _ (rank_to_flag d)
theorem lower {n : Nat} (h : UNSAT (emitTightCNF n)) : FlagGE n (FG n + 1) := by
  intro N f
  cases Nat.lt_or_ge (FG n) N with
  | inl e => exact e
  | inr e =>
    obtain ⟨C,l,r,rfl,g,t⟩ := (normalize f).2 e
    obtain ⟨M,_,z⟩ := tight_flag_satisfies_cnf g t
    exact False.elim (h _ z)
theorem rank_lower {n : Nat} (h : UNSAT (emitTightCNF n)) : RankGE n (FG n + 1) :=
  rank_ge_flag (lower h)
end TruncPolyF2
#print axioms TruncPolyF2.rank_lower

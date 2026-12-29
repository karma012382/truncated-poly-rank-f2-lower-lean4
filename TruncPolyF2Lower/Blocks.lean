import TruncPolyF2Lower.Base
/-!
# Exact block normal form

Puncturing a minimum-weight representative (`min_wt_puncture_step`, `puncture`), the iterated block
decomposition (`iterated_puncture_blocks`), sorting inside blocks (`within_block_lex_equiv`) and the
tight case (`tight_fg_exact_partition`). `normalize`: every flag of length N gives `FG n ≤ N`, and a flag
of length exactly `FG n` has the exact block normal form used by the CNF.
-/
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 3000000
namespace TruncPolyF2
variable {C : Type}

inductive Move : List C → List C → Prop where
 | refl (l) : Move l l
 | cons (a) {l k} : Move l k → Move (a::l) (a::k)
 | swap (a b l) : Move (a::b::l) (b::a::l)
 | trans {l m k} : Move l m → Move m k → Move l k

theorem moved {l k : List C} (h : Move l k) : l.length = k.length ∧
    (∀ x, wt x l = wt x k) ∧ (∀ P, All P l → All P k) := by
  induction h with
  | refl => exact ⟨rfl,fun _ => rfl,fun _ t => t⟩
  | cons a _ ih =>
    exact ⟨congrArg Nat.succ ih.1, fun x => congrArg (· + bit (x a)) (ih.2.1 x),
      fun P t => ⟨t.1,ih.2.2 P t.2⟩⟩
  | swap => exact ⟨rfl,fun _ => Nat.add_right_comm _ _ _,fun _ t => ⟨t.2.1,t.1,t.2.2⟩⟩
  | trans _ _ h k => exact ⟨h.1.trans k.1,fun x => (h.2.1 x).trans (k.2.1 x),
      fun P t => k.2.2 P (h.2.2 P t)⟩

theorem move_append {l k m n : List C} (a : Move l k) (b : Move m n) :
    Move (l++m) (k++n) := by
  have aux (u : List C) : Move (u++m) (u++n) := by
    induction u with
    | nil => exact b
    | cons x _ ih => exact .cons x ih
  apply Move.trans _ (aux k)
  induction a with
  | refl => exact .refl _
  | cons x _ h => exact .cons x h
  | swap => exact .swap _ _ _
  | trans _ _ h k => exact .trans h k
theorem slide (c : C) (a b : List C) : Move (c::(a++b)) (a++c::b) := by
  induction a with
  | nil => exact .refl _
  | cons x l ih => exact .trans (.swap _ _ _) (.cons x ih)
theorem partition (g : Row C) (l : List C) :
    Move l (keep g true l ++ keep g false l) ∧
    All (fun c => g c = true) (keep g true l) ∧ All (fun c => g c = false) (keep g false l) ∧
    (keep g true l).length = wt g l ∧ wt g l + (keep g false l).length = l.length := by
  induction l with
  | nil => exact ⟨.refl _,trivial,trivial,rfl,rfl⟩
  | cons a l h =>
    rw [keep,keep,wt]
    cases t : g a
    · exact ⟨.trans (.cons a h.1) (slide _ _ _),h.2.1,⟨t,h.2.2.1⟩,h.2.2.2.1,congrArg Nat.succ h.2.2.2.2⟩
    · refine ⟨.cons a h.1,⟨t,h.2.1⟩,h.2.2.1,congrArg Nat.succ h.2.2.2.1,?_⟩
      exact (Nat.succ_add _ _).trans (congrArg Nat.succ h.2.2.2.2)

def Lex (a b : C) : List (Row C) → Prop
  | [] => True
  | x::r => (x a = false ∧ x b = true) ∨ (x a = x b ∧ Lex a b r)
def Sorted (r : List (Row C)) : List C → Prop
  | [] => True
  | [_] => True
  | a::b::l => Lex a b r ∧ Sorted r (b::l)
theorem comparable (r : List (Row C)) (a b : C) : Lex a b r ∨ Lex b a r := by
  induction r with
  | nil => exact .inl trivial
  | cons x r ih =>
    have same (e : x a = x b) : Lex a b (x::r) ∨ Lex b a (x::r) :=
      ih.elim (fun h => .inl (.inr ⟨e,h⟩)) (fun h => .inr (.inr ⟨e.symm,h⟩))
    cases f : x a <;> cases g : x b
    · exact same (f.trans g.symm)
    · exact .inl (.inl ⟨f,g⟩)
    · exact .inr (.inl ⟨g,f⟩)
    · exact same (f.trans g.symm)

theorem insert (r : List (Row C)) (a : C) (l : List C) (h : Sorted r l) :
    ∃ b m, Move (a::l) (b::m) ∧ Sorted r (b::m) ∧
    (b = a ∨ ∃ k, l = b::k) := by
  induction l with
  | nil => exact ⟨a,[],.refl _,trivial,.inl rfl⟩
  | cons x l ih =>
    cases comparable r a x with
    | inl u => exact ⟨a,_,.refl _,⟨u,h⟩,.inl rfl⟩
    | inr u =>
      have h' : Sorted r l := by cases l with
        | nil => exact trivial
        | cons => exact h.2
      obtain ⟨b,m,p,q,d⟩ := ih h'
      refine ⟨x,b::m,.trans (.swap _ _ _) (.cons x p),⟨?_,q⟩,.inr ⟨_,rfl⟩⟩
      cases d with
      | inl e => rw [e]; exact u
      | inr e => obtain ⟨k,rfl⟩ := e; exact h.1
theorem within_block_lex_equiv (r : List (Row C)) (l : List C) :
    ∃ k, Move l k ∧ Sorted r k := by
  induction l with
  | nil => exact ⟨[],.refl _,trivial⟩
  | cons x l ih =>
    obtain ⟨m,p,q⟩ := ih
    obtain ⟨b,k,t,u,_⟩ := insert r x m q
    exact ⟨_,.trans (.cons x p) t,u⟩

theorem min_wt_puncture_step (g v : Row C) (l : List C)
    (h : wt g l ≤ wt (plus g v) l) : wt v l ≤ 2 * wt v (keep g false l) := by
  have t := Nat.add_le_add_right h (wt v l)
  rw [balance, Nat.add_comm (wt g l),Nat.add_comm (wt g l)] at t
  exact NatKit.le_of_add_le_add_right _ t

theorem puncture {l : List C} {s : Nat} {r : List (Row C)} (g : Row C)
    (h : Good s l r) (t : ∀ v, Span r v → wt v l ≤ 2 * wt v (keep g false l)) :
    Good (s+1) (keep g false l) r := by
  induction r with
  | nil => exact trivial
  | cons a r ih =>
    refine ⟨fun z hz => ?_,ih h.2 (fun v hv => t v (span_step hv _))⟩
    have u := t (plus a z) ⟨true,z,hz,fun _ => rfl⟩
    have k := Nat.le_trans (h.1 z hz) (Nat.mul_le_mul_left (2^s) u)
    rw [← ArithKit.nmul_assoc] at k
    exact k

def Adapt : List (Row C) → List (Row C) → Prop
  | [] => fun q => match q with | [] => True | _::_ => False
  | a::r => fun q => match q with
    | [] => False
    | g::t => (∃ z, Span r z ∧ g = plus a z) ∧ Adapt r t
theorem adapted {r q : List (Row C)} (h : Adapt r q) :
    q.length = r.length ∧ (∀ v, Span q v → Span r v) ∧
      (∀ s l, Good s l r → Good s l q) := by
  induction r generalizing q with
  | nil => cases q with
    | nil => exact ⟨rfl,fun _ t => t,fun _ _ t => t⟩
    | cons => cases h
  | cons a r ih =>
    cases q with
    | nil => cases h
    | cons g q =>
      obtain ⟨t,f,j⟩ := ih h.2
      obtain ⟨w,hw,rfl⟩ := h.1
      refine ⟨congrArg Nat.succ t,?_,fun s l u => ⟨?_,j s l u.2⟩⟩
      · intro v hv
        obtain ⟨b,z,hz,e⟩ := hv
        cases b
        · exact ⟨false,z,f _ hz,e⟩
        · refine ⟨true,_,span_add hw (f _ hz),fun c => ?_⟩
          rw [e]; exact Bool.xor_assoc _ _ _
      · intro z hz
        rw [t,wt_eq l (x:=plus (plus a w) z) (y:=plus a (plus w z)) (fun _ => Bool.xor_assoc _ _ _)]
        exact u.1 _ (span_add hw (f _ hz))

inductive Blocks : Nat → List (Row C) → List C → Prop where
 | nil (s l) : Blocks s [] l
 | step {s g r a b} : ceil (List.length r + 1) s ≤ List.length a →
     All (fun c => g c = true) a → All (fun c => g c = false) b →
     Sorted r a → Blocks (s+1) r b → Blocks s (g::r) (a++b)
inductive Tight : Nat → List (Row C) → List C → Prop where
 | nil (s) : Tight s [] []
 | step {s g r a b} : List.length a = ceil (List.length r + 1) s →
     All (fun c => g c = true) a → All (fun c => g c = false) b →
     Sorted r a → Tight (s+1) r b → Tight s (g::r) (a++b)

theorem iterated_puncture_blocks {r : List (Row C)} {l s} (h : Good s l r) :
    ∃ q k, Adapt r q ∧ Move l k ∧ Blocks s q k := by
  induction r generalizing l s with
  | nil => exact ⟨[],l,trivial,.refl _,.nil _ _⟩
  | cons a r ih =>
    obtain ⟨w,hw,u⟩ := minimum l r a
    let g := plus a w
    have drop (v) (hv : Span r v) : wt v l ≤ 2 * wt v (keep g false l) := by
      apply min_wt_puncture_step
      rw [wt_eq l (x:=plus g v) (y:=plus a (plus w v)) (fun _ => Bool.xor_assoc _ _ _)]
      exact u _ (span_add hw hv)
    obtain ⟨q,k,d,m,b⟩ := ih (puncture g h.2 drop)
    obtain ⟨z,p,y⟩ := within_block_lex_equiv q (keep g true l)
    obtain ⟨v,o,f,e,_⟩ := partition g l
    refine ⟨g::q,z++k,⟨⟨_,hw,rfl⟩,d⟩,.trans v (move_append p m),
      .step ?_ ((moved p).2.2 _ o) ((moved m).2.2 _ f) y b⟩
    rw [← (moved p).1,e,(adapted d).1]
    exact (ceil_spec _ _ _).mpr (h.1 _ hw)

theorem len_app (a b : List C) : (a++b).length = a.length+b.length := by
  induction a with
  | nil => exact (Nat.zero_add _).symm
  | cons _ _ ih => exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm
theorem tight_fg_exact_partition {r : List (Row C)} {l s} (h : Blocks s r l) :
    budget r.length s ≤ l.length ∧ (l.length ≤ budget r.length s → Tight s r l) := by
  induction h with
  | nil s l =>
    refine ⟨Nat.zero_le _,fun h => ?_⟩
    cases l with
    | nil => exact .nil _
    | cons => exact False.elim (Nat.not_succ_le_zero _ h)
  | @step s g r a b d v u y _ ih =>
    rw [len_app,List.length_cons,budget]
    refine ⟨Nat.add_le_add d ih.1,fun h => .step (Nat.le_antisymm ?_ d) v u y (ih.2 ?_)⟩
    · exact NatKit.le_of_add_le_add_right _ (Nat.le_trans (Nat.add_le_add_left ih.1 _) h)
    · have t := Nat.le_trans (Nat.add_le_add_right d _) h
      rw [Nat.add_comm, Nat.add_comm _ (budget _ _)] at t
      exact NatKit.le_of_add_le_add_right _ t

theorem good_move {l k : List C} (p : Move l k) {r s} (h : Good s l r) : Good s k r := by
  induction r with
  | nil => exact trivial
  | cons a r ih =>
    refine ⟨fun z hz => ?_,ih h.2⟩
    rw [← (moved p).2.1]; exact h.1 z hz
theorem normalize {n N} (h : Flag n N) : FG n ≤ N ∧ (N ≤ FG n →
    ∃ (C : Type) (l : List C) (r : List (Row C)), r.length = n ∧ Good 0 l r ∧ Tight 0 r l) := by
  obtain ⟨C,l,r,rfl,rfl,g⟩ := h
  obtain ⟨q,k,d,m,b⟩ := iterated_puncture_blocks g
  obtain ⟨e,_,f⟩ := adapted d
  have t := tight_fg_exact_partition b
  unfold FG
  rw [← e,(moved m).1]
  exact ⟨t.1,fun u => ⟨C,k,q,rfl,good_move m (f _ _ g),t.2 u⟩⟩
end TruncPolyF2
#print axioms TruncPolyF2.normalize

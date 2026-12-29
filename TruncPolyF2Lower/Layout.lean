import TruncPolyF2Lower.Counter
/-!
# Layout of the tight normal form

Pairs every slot of the block normal form with a column of the sorted basis (`layout`) and checks the
comparator chain (`sorted_ok`).
-/
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 3000000
namespace TruncPolyF2
variable {C : Type}
def cells (p : Nat) : Nat → List Slot
  | 0 => []
  | j+1 => (p,j)::cells p j
def slots : Nat → Nat → List Slot
  | 0, _ => []
  | n+1, s => cells (n+1) (ceil (n+1) s) ++ slots n (s+1)
def cell (i : Nat) (a : Slot) : Sig :=
  if i < a.1 then (false,[(a,i)]) else (decide (i = a.1),[])
def pairs (a b : Slot) : Nat → List Pair
  | 0 => []
  | i+1 => ((a,i+1),(b,i+1))::pairs a b i
def adjacent (n : Nat) : List Slot → CNF
  | [] => []
  | [_] => []
  | a::b::l => compareCols (pairs a b n) [] ++ adjacent n (b::l)
def comparators : Nat → Nat → CNF
  | 0, _ => []
  | n+1, s => adjacent n (cells (n+1) (ceil (n+1) s)) ++ comparators n (s+1)

def field (c : C) (i : Nat) : List (Row C) → Bool
  | [] => false
  | x::r => if i = r.length+1 then x c else field c i r
def lookup (r : List (Row C)) (i j : Nat) : List C → Bool
  | [] => false
  | c::l => if j = l.length then field c i r else lookup r i j l
theorem lookup_tail (r : List (Row C)) (i j : Nat) (c : C) (l : List C) (h : j < l.length) :
    lookup r i j (c::l) = lookup r i j l := by
  rw [lookup,ite_eq_right (Nat.ne_of_lt h)]
def MatchCol (M : Matrix) (r : List (Row C)) (a : Slot) (c : C) :=
  a.1 ≤ r.length ∧ ∀ i, i ≤ r.length → readSig M (cell i a) = field c i r
inductive Aligned (M : Matrix) (r : List (Row C)) : List Slot → List C → Prop where
  | nil : Aligned M r [] []
  | step {a c k l} : MatchCol M r a c → Aligned M r k l → Aligned M r (a::k) (c::l)
theorem joinAligned {M : Matrix} {r : List (Row C)} {k l u v}
    (h : Aligned M r k l) (t : Aligned M r u v) : Aligned M r (k++u) (l++v) := by
  induction h with
  | nil => exact t
  | step h _ ih => exact .step h ih
theorem liftAligned {M : Matrix} {r : List (Row C)} {k l} {x : Row C}
    (h : Aligned M r k l) (t : All (fun c => x c = false) l) : Aligned M (x::r) k l := by
  induction h with
  | nil => exact .nil
  | @step a c k l p _ ih =>
    refine .step ⟨Nat.le_succ_of_le p.1,fun i hi => ?_⟩ (ih t.2)
    rw [field]
    by_cases e : i = r.length+1
    · rw [ite_eq_left e,t.1,e,cell,ite_eq_right (Nat.not_lt_of_ge (Nat.le_succ_of_le p.1)),
          decide_eq_false (Nat.ne_of_gt (Nat.lt_succ_of_le p.1))]
      rfl
    · rw [ite_eq_right e]
      exact p.2 i (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hi e))

def Loaded (M : Matrix) (r : List (Row C)) (l : List C) :=
  ∀ j, j < l.length → ∀ i, i ≤ r.length → M ((r.length+1,j),i) = lookup r i j l
theorem loadedHead {M : Matrix} {r : List (Row C)} {c l} (h : Loaded M r (c::l)) (i) (t : i ≤ r.length) :
    M ((r.length+1,l.length),i) = field c i r := by
  rw [h _ (Nat.lt_succ_self _) _ t,lookup,ite_eq_left rfl]
theorem loadedTail {M : Matrix} {r : List (Row C)} {c l} (h : Loaded M r (c::l)) :
    Loaded M r l := by
  intro j hj i hi
  rw [h _ (Nat.lt_succ_of_lt hj) _ hi,lookup_tail _ _ _ _ _ hj]
theorem headAligned {M : Matrix} {r : List (Row C)} {l} {x : Row C}
    (h : Loaded M r l) (t : All (fun c => x c = true) l) :
    Aligned M (x::r) (cells (r.length+1) l.length) l := by
  induction l with
  | nil => exact .nil
  | cons c l ih =>
    refine .step ⟨Nat.le_refl _,fun i hi => ?_⟩ (ih (loadedTail h) t.2)
    rw [field,cell]
    change (readSig M (if i < r.length+1 then _ else (decide (i = r.length+1),[]))) = _
    rw [List.length_cons] at hi
    cases Nat.lt_or_eq_of_le hi with
    | inl e =>
      rw [ite_eq_left e,ite_eq_right (Nat.ne_of_lt e)]
      change (false ^^ (false ^^ M ((r.length+1,l.length),i))) = _
      rw [Bool.false_xor,Bool.false_xor,loadedHead h i (Nat.le_of_lt_succ e)]
    | inr e =>
      rw [ite_eq_right (Nat.not_lt_of_ge (Nat.le_of_eq e.symm)),ite_eq_left e,decide_eq_true e,t.1]
      rfl

theorem lex_to_pairs (M : Matrix) (r : List (Row C)) (a b : Slot) (c d : C)
    (x : ∀ i, i ≤ r.length → M (a,i) = field c i r)
    (y : ∀ i, i ≤ r.length → M (b,i) = field d i r)
    (h : Lex c d r) : Ordered M (pairs a b r.length) := by
  induction r with
  | nil => exact trivial
  | cons g r ih =>
    have f := x (r.length+1) (Nat.le_refl _)
    have t := y (r.length+1) (Nat.le_refl _)
    rw [field,ite_eq_left rfl] at f t
    rw [List.length_cons,pairs,Ordered,f,t]
    cases h with
    | inl u => exact .inl u
    | inr u =>
      right
      refine ⟨u.1,ih ?_ ?_ u.2⟩
      · intro i hi
        rw [x _ (Nat.le_succ_of_le hi),field,ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_of_le hi))]
      · intro i hi
        rw [y _ (Nat.le_succ_of_le hi),field,ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_of_le hi))]

theorem sorted_ok {M : Matrix} {r : List (Row C)} {l} (h : Loaded M r l) (t : Sorted r l) :
    evalCNF (adjacent r.length (cells (r.length+1) l.length)) (extendAssign M) = true := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    cases l with
    | nil => rfl
    | cons d l =>
      exact combine (compare_ok _ _ [] (fun _ =>
        lex_to_pairs _ _ _ _ _ _ (loadedHead h) (loadedHead (loadedTail h)) t.1)) (ih (loadedTail h) t.2)

def Agrees (M N : Matrix) (n : Nat) := ∀ p, p ≤ n → ∀ j i, N ((p,j),i) = M ((p,j),i)
theorem layout {r : List (Row C)} {l s} (h : Tight s r l) :
    ∃ M : Matrix, ∀ N, Agrees M N r.length →
    Aligned N r (slots r.length s) l ∧ evalCNF (comparators r.length s) (extendAssign N) = true := by
  induction h with
  | nil => exact ⟨fun _ => false,fun _ _ => ⟨.nil,rfl⟩⟩
  | @step s g r a b e u v y _ ih =>
    obtain ⟨M,t⟩ := ih
    let F : Matrix := fun z => if z.1.1 = r.length+1 then lookup r z.2 z.1.2 a else M z
    refine ⟨F,fun N h => ?_⟩
    have lower : Agrees M N r.length := by
      intro p hp j i
      rw [h p (Nat.le_succ_of_le hp)]
      unfold F
      exact ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_of_le hp))
    have upper : Loaded N r a := by
      intro j _ i _
      rw [h (r.length+1) (Nat.le_refl _)]
      unfold F
      exact ite_eq_left rfl
    obtain ⟨w,k⟩ := t N lower
    rw [List.length_cons,slots,comparators,← e]
    exact ⟨joinAligned (headAligned upper u) (liftAligned w v),combine (sorted_ok upper y) k⟩
end TruncPolyF2
#print axioms TruncPolyF2.layout

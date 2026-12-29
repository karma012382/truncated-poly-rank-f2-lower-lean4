import TruncPolyF2Lower.Gate
/-!
# Sequential counters

At-least-k constraints by sequential counters (`counter_ok`) and removal of constant literals (`reduce_ok`).
-/
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 3000000
namespace TruncPolyF2
def prevLit (m : Mask) (l : List Sig) (k : Nat) : Clause :=
  if k ≤ l.length then [pos (.cnt m l k)] else []
def stepCNF (m : Mask) (l : List Sig) (x : Sig) (j : Nat) : CNF :=
  let head := neg (.cnt m (x::l) (j+1))
  let same := prevLit m l (j+1)
  (head :: (same ++ [(x.1,.wire x.2)])) ::
    (match j with
      | 0 => []
      | t+1 => [head :: (same ++ [pos (.cnt m l (t+1))])])
def line (m : Mask) (l : List Sig) (x : Sig) : Nat → CNF
  | 0 => []
  | j+1 => line m l x j ++ stepCNF m l x j
def counter (m : Mask) (k : Nat) : List Sig → List Sig → CNF
  | [], seen => [prevLit m seen k]
  | x::r, seen => line m seen x (min k (seen.length+1)) ++ counter m k r (x::seen)
def atLeast (m : Mask) (xs : List Sig) : Nat → CNF
  | 0 => []
  | k+1 => counter m (k+1) xs []

theorem wt_bound {C : Type} (x : Row C) (l : List C) : wt x l ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons c l ih =>
    rw [wt]
    cases x c
    · exact Nat.le_succ_of_le ih
    · exact Nat.succ_le_succ ih
theorem prev_ok (M : Matrix) (m : Mask) (l : List Sig) (k : Nat) (tail : Clause)
    (h : k ≤ wt (readSig M) l ∨ evalClause (extendAssign M) tail = true) :
    evalClause (extendAssign M) (prevLit m l k ++ tail) = true := by
  unfold prevLit
  by_cases u : k ≤ l.length
  · rw [ite_eq_left u,List.cons_append,List.nil_append,evalClause]
    cases h with
    | inr z => rw [z,Bool.or_true]
    | inl z =>
      change (false ^^ Nat.ble k (wt (readSig M) l) || _) = true
      rw [Nat.ble_eq_true_of_le z]; rfl
  · rw [ite_eq_right u]
    exact h.elim (fun z => False.elim (u (Nat.le_trans z (wt_bound _ _)))) (fun z => z)
theorem implies_clause (M : Matrix) (m : Mask) (l : List Sig) (k : Nat) (t : Clause)
    (h : k ≤ wt (readSig M) l → evalClause (extendAssign M) t = true) :
    evalClause (extendAssign M) (neg (.cnt m l k)::t) = true := by
  change (true ^^ Nat.ble k (wt (readSig M) l) || _) = true
  cases e : Nat.ble k (wt (readSig M) l)
  · rfl
  · rw [h (Nat.le_of_ble_eq_true e)]; rfl

theorem step_ok (M : Matrix) (m : Mask) (l : List Sig) (x : Sig) (j : Nat) :
    evalCNF (stepCNF m l x j) (extendAssign M) = true := by
  unfold stepCNF
  rw [evalCNF]
  have a : evalClause (extendAssign M)
      (neg (.cnt m (x::l) (j+1))::(prevLit m l (j+1) ++ [(x.1,.wire x.2)])) = true := by
    apply implies_clause
    intro h
    apply prev_ok
    rw [wt] at h
    cases e : readSig M x with
    | false => rw [e] at h; exact .inl h
    | true =>
      right
      change (readSig M x || false) = true
      rw [e]; rfl
  rw [a]
  cases j with
  | zero => rfl
  | succ j =>
    change (true && (evalClause _ _ && true)) = true
    have b : evalClause (extendAssign M)
        (neg (.cnt m (x::l) (j+2))::(prevLit m l (j+2) ++ [pos (.cnt m l (j+1))])) = true := by
      apply implies_clause
      intro h
      apply prev_ok
      right
      have t : j+1 ≤ wt (readSig M) l := by
        rw [wt] at h
        cases e : readSig M x <;> rw [e] at h
        · exact Nat.le_of_succ_le h
        · exact Nat.le_of_succ_le_succ h
      change (false ^^ Nat.ble (j+1) (wt (readSig M) l) || false) = true
      rw [Nat.ble_eq_true_of_le t]; rfl
    rw [b]; rfl
theorem line_ok (M : Matrix) (m : Mask) (l : List Sig) (x : Sig) (k : Nat) :
    evalCNF (line m l x k) (extendAssign M) = true := by
  induction k with
  | zero => rfl
  | succ k ih => exact combine ih (step_ok M m l x k)

theorem counter_ok (M : Matrix) (m : Mask) (k : Nat) (r seen : List Sig)
    (h : k ≤ wt (readSig M) seen + wt (readSig M) r) :
    evalCNF (counter m k r seen) (extendAssign M) = true := by
  induction r generalizing seen with
  | nil =>
    have u : k ≤ wt (readSig M) seen := h
    rw [counter,prevLit,ite_eq_left (Nat.le_trans u (wt_bound _ _))]
    change ((false ^^ Nat.ble k (wt (readSig M) seen) || false) && true) = true
    rw [Nat.ble_eq_true_of_le u]; rfl
  | cons x r ih =>
    rw [counter]
    apply combine (line_ok _ _ _ _ _)
    apply ih
    rw [wt,Nat.add_right_comm,Nat.add_assoc]
    exact h
theorem atLeast_ok (M : Matrix) (m : Mask) (k : Nat) (xs : List Sig) (h : k ≤ wt (readSig M) xs) :
    evalCNF (atLeast m xs k) (extendAssign M) = true := by
  cases k with
  | zero => rfl
  | succ k => exact counter_ok _ _ _ _ [] (by rw [wt,Nat.zero_add]; exact h)

def reduceFixed : List Sig → Nat → List Sig × Nat
  | [], k => ([],k)
  | (b,[])::l, k => reduceFixed l (k - bit b)
  | (b,x::xs)::l, k =>
    let p := reduceFixed l k
    ((b,x::xs)::p.1,p.2)
theorem reduce_ok (M : Matrix) (l : List Sig) (k u : Nat) (h : k ≤ wt (readSig M) l + u) :
    (reduceFixed l k).2 ≤ wt (readSig M) (reduceFixed l k).1 + u := by
  induction l generalizing k u with
  | nil => exact h
  | cons x l ih =>
    obtain ⟨b,t⟩ := x
    cases t with
    | nil =>
      rw [reduceFixed]
      apply ih
      rw [wt] at h
      rw [Nat.add_right_comm] at h
      cases b
      · exact h
      · cases k with
        | zero => exact Nat.zero_le _
        | succ k => exact Nat.le_of_succ_le_succ h
    | cons a t =>
      rw [reduceFixed]
      rw [wt,Nat.add_assoc] at h
      change (reduceFixed l k).2 ≤ wt (readSig M) ((b,a::t)::(reduceFixed l k).1) + u
      rw [wt,Nat.add_assoc]
      exact ih _ _ h
end TruncPolyF2
#print axioms TruncPolyF2.step_ok
#print axioms TruncPolyF2.atLeast_ok

import TruncPolyF2Lower.Count
/-!
# Truncated product and bilinear decompositions

`T n a b` is the product of two binary polynomials modulo `X^n`. `BilinearDecomp n r` is a bilinear
F₂ algorithm with `r` products. `rank_slice` and `upward` give the ascending weight flag of a
decomposition, `rank_to_flag` turns every decomposition of length `r` into `Flag n r`.
-/
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 3000000
namespace TruncPolyF2
abbrev Vec (n : Nat) := Fin n → Bool
def restrictV (n : Nat) (a : Stream) : Vec n := fun i => a i.val
def pad {n : Nat} (a : Vec n) (j : Nat) : Bool := if h : j < n then a ⟨j,h⟩ else false
def sh (a : Stream) : Stream := fun j => a (j+1)
def conv (a b : Stream) : Nat → Bool
  | 0 => a 0 && b 0
  | j+1 => (a 0 && b (j+1)) ^^ conv (sh a) b j
def T (n : Nat) (a b : Vec n) : Vec n := restrictV n (conv (pad a) (pad b))
def Lead (a : Stream) (k : Nat) := a k = true ∧ ∀ j, j < k → a j = false

theorem shift_lead {a : Stream} {k : Nat} (h : Lead a (k+1)) : Lead (sh a) k :=
  ⟨h.1,fun _ u => h.2 _ (Nat.succ_lt_succ u)⟩
theorem below_diag {a : Stream} {k : Nat} (h : Lead a k) (b : Stream) (j : Nat) (t : j < k) :
    conv a b j = false := by
  induction k generalizing a j with
  | zero => exact False.elim (Nat.not_lt_zero _ t)
  | succ k ih =>
    have e := h.2 0 (Nat.succ_pos _)
    cases j with
    | zero => rw [conv,e]; rfl
    | succ j => rw [conv,e,ih (shift_lead h) _ (Nat.lt_of_succ_lt_succ t)]; rfl

theorem diag {a : Stream} {k : Nat} (h : Lead a k) (b : Stream) (j : Nat) :
    conv a b (k+j) = conv (fun u => a (k+u)) b j := by
  have aux (a d : Stream) (i) (e : ∀ u, a u = d u) : conv a b i = conv d b i := by
    induction i generalizing a d with
    | zero => rw [conv,conv,e]
    | succ i ih => rw [conv,conv,e,ih (sh a) (sh d) (fun u => e (u+1))]
  induction k generalizing a with
  | zero =>
    rw [Nat.zero_add]
    exact aux _ _ _ (fun u => congrArg a (Nat.zero_add u).symm)
  | succ k ih =>
    rw [Nat.succ_add,conv,h.2 0 (Nat.succ_pos _),Bool.false_and,Bool.false_xor,ih (shift_lead h)]
    exact aux _ _ _ (fun u => congrArg a (Nat.succ_add k u).symm)

theorem conv_congr (a b d : Stream) (j) (h : ∀ i, i ≤ j → b i = d i) : conv a b j = conv a d j := by
  induction j generalizing a with
  | zero => rw [conv,conv,h 0 (Nat.le_refl _)]
  | succ j ih =>
    rw [conv,conv,h _ (Nat.le_refl _),ih (sh a) (fun i t => h i (Nat.le_succ_of_le t))]

theorem triangular {a : Stream} {k : Nat} (h : Lead a k) (b d : Stream) (m : Nat)
    (e : ∀ j, j < m → conv a b (k+j) = conv a d (k+j)) :
    ∀ j, j < m → b j = d j := by
  let u := fun i => a (k+i)
  have z : u 0 = true := h.1
  have eq (j) (hj : j < m) : conv u b j = conv u d j :=
    (diag h b j).symm.trans ((e j hj).trans (diag h d j))
  clear e
  induction m with
  | zero => exact fun _ t => False.elim (Nat.not_lt_zero _ t)
  | succ m ih =>
    have f := ih (fun j t => eq j (Nat.lt_succ_of_lt t))
    intro j t
    cases Nat.lt_or_ge j m with
    | inl v => exact f _ v
    | inr v =>
      have p := eq m (Nat.lt_succ_self _)
      rw [Nat.le_antisymm (Nat.le_of_lt_succ t) v]
      cases m with
      | zero => rw [conv,conv,z] at p; exact p
      | succ m =>
        rw [conv,conv,z,conv_congr (sh u) b d m (fun i q => f i (Nat.lt_succ_of_le q))] at p
        revert p; cases b (m+1) <;> cases d (m+1) <;>
          cases conv (sh u) d m <;> decide

def indices : (n : Nat) → List (Fin n)
  | 0 => []
  | n+1 => ⟨0,Nat.succ_pos _⟩ :: (indices n).map Fin.succ
theorem length_indices (n : Nat) : (indices n).length = n := by
  have ml {A B : Type} (f : A → B) (l : List A) : (l.map f).length = l.length := by
    induction l with
    | nil => rfl
    | cons a l ih => exact congrArg Nat.succ ih
  induction n with
  | zero => rfl
  | succ n ih => rw [indices,List.length_cons,ml,ih]

def parity {C : Type} (f : Row C) : List C → Bool
  | [] => false
  | c::l => f c ^^ parity f l
def dot {n : Nat} (x y : Vec n) := parity (fun c => x c && y c) (indices n)
theorem dot_add {n : Nat} (x a b : Vec n) :
    dot x (plus a b) = (dot x a ^^ dot x b) := by
  unfold dot
  induction indices n with
  | nil => rfl
  | cons c l ih =>
    rw [parity,parity,parity,ih]
    unfold plus
    cases x c <;> cases a c <;> cases b c <;>
      cases parity (fun i => x i && a i) l <;> cases parity (fun i => x i && b i) l <;> rfl
theorem dot_zero {n : Nat} (x : Vec n) : dot x (fun _ => false) = false := by
  unfold dot
  induction indices n with
  | nil => rfl
  | cons c l ih => rw [parity,ih]; cases x c <;> rfl

structure BilinearDecomp (n r : Nat) where
  u : Fin r → Vec n
  v : Fin r → Vec n
  w : Fin r → Vec n
  spec : ∀ a b i, T n a b i =
    parity (fun c => dot (u c) a && dot (v c) b && w c i) (indices r)

variable {n r : Nat}
def U (d : BilinearDecomp n r) (a : Vec n) : Vec r := fun c => dot (d.u c) a
theorem parity_active {C : Type} (x v w z : Row C) (l : List C)
    (h : All (fun c => x c = true → v c = w c) l) :
    parity (fun c => x c && v c && z c) l = parity (fun c => x c && w c && z c) l := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [parity,parity,ih h.2]
    cases e : x c
    · rfl
    · rw [h.1 e]

theorem rank_slice (d : BilinearDecomp n r) (a : Vec n) (k m : Nat)
    (h : Lead (pad a) k) (e : k+m ≤ n) : m ≤ wt (U d a) (indices r) := by
  apply active_rank m _ _ (fun b c => dot (d.v c) (restrictV n b))
  intro b f eq j t
  have hj : j < n := Nat.lt_of_lt_of_le t (Nat.le_trans (Nat.le_add_left _ _) e)
  have p := triangular h (pad (restrictV n b)) (pad (restrictV n f)) m (fun i hi => by
    let z : Fin n := ⟨k+i,Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi k) e⟩
    change T n a (restrictV n b) z = T n a (restrictV n f) z
    rw [d.spec,d.spec]
    exact parity_active (U d a) _ _ (fun c => d.w c z) _ eq) j t
  unfold pad at p
  rw [dite_eq_left hj,dite_eq_left hj] at p
  exact p

def delta (n k : Nat) : Vec n := fun i => Nat.beq i.val k
def rows (d : BilinearDecomp n r) : Nat → Nat → List (Vec r)
  | 0, _ => []
  | m+1, k => U d (delta n k) :: rows d m (k+1)
theorem rows_len (d : BilinearDecomp n r) (m k : Nat) : (rows d m k).length = m := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih => exact congrArg Nat.succ (ih (k+1))
theorem low_zero (k : Nat) (i : Fin n) (hi : i.val < k) : delta n k i = false := by
  unfold delta
  cases e : Nat.beq i.val k
  · rfl
  · exact False.elim (Nat.ne_of_lt hi (Nat.eq_of_beq_eq_true e))

theorem lift_span (d : BilinearDecomp n r) (m k : Nat) (v : Vec r) (h : Span (rows d m k) v) :
    ∃ a : Vec n, (∀ i : Fin n, i.val < k → a i = false) ∧ (∀ c, v c = U d a c) := by
  induction m generalizing k v with
  | zero => exact ⟨fun _ => false,fun _ _ => rfl,fun c => (h c).trans (dot_zero _).symm⟩
  | succ m ih =>
    obtain ⟨b,z,hz,e⟩ := h
    obtain ⟨a,u,p⟩ := ih _ _ hz
    cases b
    · refine ⟨a,fun i t => u i (Nat.lt_succ_of_lt t),fun c => ?_⟩
      rw [e,p,Bool.false_and,Bool.false_xor]
    · refine ⟨plus (delta n k) a,fun i t => ?_,fun c => ?_⟩
      · unfold plus; rw [low_zero _ _ t,u i (Nat.lt_succ_of_lt t)]; rfl
      · rw [e,p]; exact (dot_add _ _ _).symm

theorem upward (d : BilinearDecomp n r) (m k : Nat) (h : k+m ≤ n) :
    Good 0 (indices r) (rows d m k) := by
  induction m generalizing k with
  | zero => exact trivial
  | succ m ih =>
    have t : k+1+m ≤ n := by rw [Nat.succ_add]; exact h
    refine ⟨fun z hz => ?_,ih _ t⟩
    obtain ⟨a,u,p⟩ := lift_span d m (k+1) z hz
    have hk : k < n := Nat.le_trans (Nat.le_add_right _ _) t
    have e : Lead (pad (plus (delta n k) a)) k := by
      constructor
      · unfold pad plus
        rw [dite_eq_left hk,u _ (Nat.lt_succ_self k)]
        exact (congrArg (· ^^ false) (ArithKit.nbeq_refl k))
      · intro j hj
        unfold pad plus
        rw [dite_eq_left (Nat.lt_trans hj hk),low_zero _ _ hj,u _ (Nat.lt_succ_of_lt hj)]; rfl
    rw [rows_len,Nat.pow_zero,Nat.one_mul,wt_eq _ (x:=plus (U d (delta n k)) z)
      (y:=U d (plus (delta n k) a)) (fun c => by unfold plus; rw [p]; exact (dot_add _ _ _).symm)]
    exact rank_slice d _ k (m+1) e h

theorem rank_to_flag (d : BilinearDecomp n r) : Flag n r :=
  ⟨Fin r,indices r,rows d n 0,length_indices _,rows_len _ _ _,upward _ _ _ (Nat.le_of_eq (Nat.zero_add _))⟩
end TruncPolyF2
#print axioms TruncPolyF2.rank_to_flag

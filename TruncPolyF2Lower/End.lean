import TruncPolyF2Lower.Main
/-!
# The standard flag of a decomposition

`image_exact` identifies the image of multiplication by `a` with first nonzero coefficient `k`;
`standard_flag` gives inclusion, dimension and weight of the spaces V_i of a decomposition.
-/
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 3000000
namespace TruncPolyF2

/- Back substitution, with a finite prefix of an infinite zero-extended
   input. Every output coefficient from k through n-1 is freely specifiable. -/
theorem solve_unit (a y : Stream) (h : a 0 = true) (m : Nat) :
    ∃ b : Stream, ∀ j, j < m → conv a b j = y j := by
  induction m with
  | zero => exact ⟨fun _ => false,fun j t => False.elim (Nat.not_lt_zero _ t)⟩
  | succ m ih =>
    obtain ⟨b,p⟩ := ih
    let c := fun i => if i = m then (b m ^^ conv a b m) ^^ y m else b i
    have lo (i) (t : i < m) : c i = b i := ite_eq_right (Nat.ne_of_lt t)
    have hi : c m = ((b m ^^ conv a b m) ^^ y m) := ite_eq_left rfl
    refine ⟨c,fun j hj => ?_⟩
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
    | inl t => exact (conv_congr _ _ _ _ (fun i u => lo i (Nat.lt_of_le_of_lt u t))).trans (p j t)
    | inr t =>
      rw [t]
      cases m with
      | zero =>
        rw [conv,h,hi,conv,h]
        cases b 0 <;> cases y 0 <;> rfl
      | succ m =>
        rw [conv,h,hi,conv,h,conv_congr (sh a) c b m (fun i u => lo i (Nat.lt_succ_of_le u))]
        cases b (m+1) <;> cases conv (sh a) b m <;> cases y (m+1) <;> rfl

theorem image_exact {n k : Nat} (a y : Vec n) (h : Lead (pad a) k) :
    (∃ b : Vec n, ∀ i, T n a b i = y i) ↔ (∀ i : Fin n, i.val < k → y i = false) := by
  constructor
  · intro t
    obtain ⟨b,e⟩ := t
    exact fun i p => (e i).symm.trans (below_diag h _ _ p)
  · intro t
    let u := fun i => pad a (k+i)
    obtain ⟨b,f⟩ := solve_unit u (fun j => pad y (k+j)) h.1 n
    refine ⟨restrictV n b,fun i => ?_⟩
    have p : pad y i.val = y i := dite_eq_left i.isLt
    change conv (pad a) (pad (restrictV n b)) i.val = _
    cases Nat.lt_or_ge i.val k with
    | inl e => exact (below_diag h _ _ e).trans (t i e).symm
    | inr e =>
      obtain ⟨j,hj⟩ := Nat.le.dest e
      have l := Nat.lt_of_le_of_lt (Nat.le_add_left j k) (Nat.lt_of_le_of_lt (Nat.le_of_eq hj) i.isLt)
      rw [← p,← hj,diag h]
      apply Eq.trans _ (f j l)
      exact conv_congr u _ _ _ (fun d hd => by
        unfold pad
        rw [dite_eq_left (Nat.lt_of_le_of_lt hd l)]
        rfl)

variable {C : Type}
theorem bottom_self (r : List (Row C)) : bottom r.length r = r := by
  cases r with
  | nil => rfl
  | cons a r => rw [List.length_cons,bottom,ite_eq_left rfl]
theorem bottom_step (r : List (Row C)) (i : Nat) (h : i < r.length) :
    ∃ a, bottom (i+1) r = a :: bottom i r := by
  induction r with
  | nil => exact False.elim (Nat.not_lt_zero _ h)
  | cons x r ih =>
    have p := Nat.le_of_lt_succ h
    rw [bottom,bottom,ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_of_le p))]
    cases Nat.lt_or_eq_of_le p with
    | inl e =>
      rw [ite_eq_right (Nat.ne_of_lt (Nat.succ_lt_succ e))]
      exact ih e
    | inr e =>
      rw [e,ite_eq_left rfl,bottom_self]
      exact ⟨x,rfl⟩

theorem filtration {r : List (Row C)} {l} (g : Good 0 l r) (i : Nat) (h : i < r.length) :
    (∀ v, V r i v → V r (i+1) v) ∧
    (∀ v, V r (i+1) v → ¬ V r i v → i+1 ≤ wt v l) ∧
    (bottom (i+1) r).length = i+1 ∧ Independent l (bottom (i+1) r) := by
  obtain ⟨x,e⟩ := bottom_step r i h
  obtain ⟨d,u,p⟩ := dimension_and_weight g (i+1) h
  have w := (bottom_good g (i+1) h).2
  unfold V
  rw [e] at p w
  refine ⟨?_,?_,d,u⟩
  · rw [e]; exact fun _ k => span_step k x
  · rw [e]; exact fun v t k => p v ((layer_diff w v).mpr ⟨t,k⟩)
theorem standard_flag {n N} (d : BilinearDecomp n N) (i : Nat) (h : i < n) :
    let r := rows d n 0
    (∀ v, V r i v → V r (i+1) v) ∧
    (∀ v, V r (i+1) v → ¬ V r i v → i+1 ≤ wt v (indices N)) ∧
    (bottom (i+1) r).length = i+1 ∧ Independent (indices N) (bottom (i+1) r) :=
  filtration (upward d n 0 (Nat.le_of_eq (Nat.zero_add _))) i (by rw [rows_len]; exact h)
end TruncPolyF2
#print axioms TruncPolyF2.image_exact
#print axioms TruncPolyF2.standard_flag

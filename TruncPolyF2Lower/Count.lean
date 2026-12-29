import TruncPolyF2Lower.Base
/-!
# Counting lemmas

Pigeonhole principle for Boolean codes and the active-rank bound used by `rank_slice`.
-/
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 3000000
namespace TruncPolyF2
theorem pigeon (m n : Nat) (f : Nat → Nat) (b : ∀ i, i < m → f i < n)
    (inj : ∀ i j, i < m → j < m → f i = f j → i = j) : m ≤ n := by
  induction n generalizing m f with
  | zero =>
    cases m with
    | zero => exact .refl
    | succ k => exact False.elim (Nat.not_lt_zero _ (b 0 (Nat.succ_pos k)))
  | succ n ih =>
    cases m with
    | zero => exact Nat.zero_le _
    | succ m =>
      let g := fun i => if f i = n then f m else f i
      have ne (i) (hi : i < m) : f i ≠ f m :=
        fun e => Nat.ne_of_lt hi (inj _ _ (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self _) e)
      apply Nat.succ_le_succ
      apply ih m g
      · intro i hi
        unfold g
        by_cases t : f i = n
        · rw [ite_eq_left t]
          exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (b m (Nat.lt_succ_self _)))
            (fun e => ne i hi (t.trans e.symm))
        · rw [ite_eq_right t]
          exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (b i (Nat.lt_succ_of_lt hi))) t
      · intro i j hi hj e
        apply inj i j (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj)
        unfold g at e
        by_cases s : f i = n
        · rw [ite_eq_left s] at e
          by_cases t : f j = n
          · exact s.trans t.symm
          · rw [ite_eq_right t] at e; exact False.elim (ne j hj e.symm)
        · rw [ite_eq_right s] at e
          by_cases t : f j = n
          · rw [ite_eq_left t] at e; exact False.elim (ne i hi e)
          · rw [ite_eq_right t] at e; exact e

abbrev Stream := Nat → Bool
def code : Nat → Nat → Stream
  | 0, _ => fun _ => false
  | m+1, x => fun j => match j with
    | 0 => decide (x < 2^m)
    | i+1 => code m (if x < 2^m then x else x-2^m) i

theorem code_inj (m x y : Nat) (hx : x < 2^m) (hy : y < 2^m)
    (h : ∀ j, j < m → code m x j = code m y j) : x = y := by
  induction m generalizing x y with
  | zero => exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hx)).trans (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hy)).symm
  | succ m ih =>
    have u := h 0 (Nat.succ_pos _)
    change decide (x < 2^m) = decide (y < 2^m) at u
    have t (j) (hj : j < m) : code m (if x < 2^m then x else x-2^m) j =
        code m (if y < 2^m then y else y-2^m) j := h _ (Nat.succ_lt_succ hj)
    by_cases a : x < 2^m
    · have b := of_decide_eq_true (u.symm.trans (decide_eq_true a))
      apply ih x y a b
      intro j hj; have e := t j hj; rw [ite_eq_left a,ite_eq_left b] at e; exact e
    · have b : ¬ y < 2^m := fun b => a (of_decide_eq_true (u.trans (decide_eq_true b)))
      have ex := ArithKit.nsub_add_cancel (Nat.le_of_not_lt a)
      have ey := ArithKit.nsub_add_cancel (Nat.le_of_not_lt b)
      have r (z : Nat) (hz : z < 2^(m+1)) (e : z-2^m + 2^m = z) : z-2^m < 2^m := by
        rw [Nat.pow_succ,Nat.mul_two,← e] at hz
        exact Nat.lt_of_add_lt_add_right hz
      have eq := ih _ _ (r x hx ex) (r y hy ey) (fun j hj => by
        have e := t j hj; rw [ite_eq_right a,ite_eq_right b] at e; exact e)
      exact ex.symm.trans ((congrArg (· + 2^m) eq).trans ey)

variable {C : Type}
def pack (x v : Row C) : List C → Nat
  | [] => 0
  | c::l => bif x c then (bif v c then pack x v l + 2^wt x l else pack x v l) else pack x v l
theorem pack_lt (x v : Row C) (l : List C) : pack x v l < 2^wt x l := by
  induction l with
  | nil => exact Nat.succ_pos _
  | cons c l ih =>
    rw [pack,wt]
    cases x c
    · exact ih
    · change _ < 2^(wt x l+1)
      rw [Nat.pow_succ,Nat.mul_two]
      cases v c
      · exact Nat.lt_of_lt_of_le ih (Nat.le_add_right _ _)
      · exact Nat.add_lt_add_right ih _

theorem unpack (x v w : Row C) (l : List C) (e : pack x v l = pack x w l) :
    All (fun c => x c = true → v c = w c) l := by
  induction l with
  | nil => exact trivial
  | cons c l ih =>
    rw [pack,pack] at e
    cases a : x c with
    | false =>
      rw [a] at e
      exact ⟨fun u => False.elim (Bool.noConfusion (a.symm.trans u)),ih e⟩
    | true =>
      rw [a] at e
      cases b : v c <;> cases d : w c <;> rw [b,d] at e
      · exact ⟨fun _ => b.trans d.symm,ih e⟩
      · exact False.elim (Nat.not_le_of_lt (pack_lt x v l) (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq e.symm)))
      · exact False.elim (Nat.not_le_of_lt (pack_lt x w l) (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq e)))
      · exact ⟨fun _ => b.trans d.symm,ih (ArithKit.nadd_right_cancel e)⟩
theorem active_rank (m : Nat) (x : Row C) (l : List C) (f : Stream → Row C)
    (h : ∀ b d, All (fun c => x c = true → f b c = f d c) l →
      ∀ j, j < m → b j = d j) : m ≤ wt x l := by
  apply ListKit.le_of_two_pow_le
  apply pigeon _ _ (fun i => pack x (f (code m i)) l) (fun _ _ => pack_lt _ _ _)
  exact fun i j hi hj e => code_inj m i j hi hj (h _ _ (unpack _ _ _ _ e))

end TruncPolyF2
#print axioms TruncPolyF2.active_rank

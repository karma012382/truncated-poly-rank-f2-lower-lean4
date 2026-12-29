/-
  ChainBasic: (+,×)-chains over the positive integers (support library).

  * A chain starts at 1. Each operation appends the sum or the product of two existing terms
    (the same term may be used twice). Index 0 is the initial 1; index k ≥ 1 is the result of the
    k-th operation. The last term is the output.
  * Costs: number of additions `adds`, of multiplications `mults`, total `c.length`, `adds + mults = length`.
  * Positivity: every term is ≥ 1, and an operation result is at least each of its inputs.
  * Pruning: if every term except the output is used by a later operation (`usedAll`), every term is
    ≤ the output. Every chain can be changed, by deleting unused operations one at a time (`prune`), into a
    chain with the same output, no more additions, no greater length, and `usedAll`.
  Axiom-free (no omega or simp; only `lin`/`nring` of NatArith and the natural-number laws of ArithKit).
-/
import TruncPolyF2Lower.Support.NatArith
import TruncPolyF2Lower.Support.FinSum
set_option genInjectivity false
set_option genCtorIdx false

namespace PositiveChain

open ArithKit (nbeq_refl nbeq_eq band_left band_right band_intro nsub_add_cancel nadd_sub_cancel)

/-! ## 0. Small natural-number and Boolean lemmas -/

theorem beq_false_ne {a b : Nat} (h : Nat.beq a b = false) : a ≠ b := by
  intro e; rw [e, nbeq_refl] at h; exact Bool.noConfusion h

theorem blt_lt {a b : Nat} (h : Nat.blt a b = true) : a < b := Nat.le_of_ble_eq_true h

theorem lt_blt {a b : Nat} (h : a < b) : Nat.blt a b = true := Nat.ble_eq_true_of_le h

theorem blt_false_ge {a b : Nat} (h : Nat.blt a b = false) : b ≤ a := by
  cases Nat.lt_or_ge a b with
  | inl hl => rw [lt_blt hl] at h; exact Bool.noConfusion h
  | inr hg => exact hg

theorem bor_cases {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a with
  | true => exact Or.inl rfl
  | false => exact Or.inr h

theorem bor_false_left {a b : Bool} (h : (a || b) = false) : a = false := by
  cases a with
  | true => exact Bool.noConfusion h
  | false => rfl

theorem bor_false_right {a b : Bool} (h : (a || b) = false) : b = false := by
  cases a with
  | true => exact Bool.noConfusion h
  | false => exact h

theorem le_mul_of_pos_right (a : Nat) {b : Nat} (hb : 1 ≤ b) : a ≤ a * b := by
  have h := Nat.mul_le_mul_left a hb
  rw [Nat.mul_one] at h; exact h

theorem le_mul_of_pos_left {a : Nat} (b : Nat) (ha : 1 ≤ a) : b ≤ a * b := by
  rw [Nat.mul_comm]; exact le_mul_of_pos_right b ha

theorem one_le_mul {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ a * b :=
  Nat.le_trans ha (le_mul_of_pos_right a hb)

theorem lt_or_eq_of_le' {a b : Nat} (h : a ≤ b) : a < b ∨ a = b := Nat.lt_or_eq_of_le h

/-! ## 1. Operations, chains, values -/

/-- One operation: `add = true` is an addition, `false` a multiplication. `i`, `j` index earlier terms -/
structure Op where
  add : Bool
  i : Nat
  j : Nat

/-- The value at index `k` of a term list (out of range reads as 1; a valid chain never reads out of range) -/
def getv : List Nat → Nat → Nat
  | [], _ => 1
  | a :: _, 0 => a
  | _ :: l, k + 1 => getv l k

/-- Append one term -/
def snoc : List Nat → Nat → List Nat
  | [], x => [x]
  | a :: l, x => a :: snoc l x

/-- Value of an operation -/
def opVal (o : Op) (vs : List Nat) : Nat :=
  bif o.add then getv vs o.i + getv vs o.j else getv vs o.i * getv vs o.j

/-- Appends the operations in order -/
def run : List Op → List Nat → List Nat
  | [], vs => vs
  | o :: c, vs => run c (snoc vs (opVal o vs))

/-- Term list of a chain (index 0 is 1) -/
def vals (c : List Op) : List Nat := run c [1]

/-- Output = last term -/
def out (c : List Op) : Nat := getv (vals c) c.length

/-- Do all operations starting at index `n` read only earlier terms? -/
def wfFrom : List Op → Nat → Bool
  | [], _ => true
  | o :: c, n => Nat.blt o.i n && (Nat.blt o.j n && wfFrom c (n + 1))

/-- Valid chain: the `k`-th operation (`k ≥ 1`) reads only terms with index `< k` -/
def WF (c : List Op) : Prop := wfFrom c 1 = true

/-- Number of additions -/
def adds : List Op → Nat
  | [] => 0
  | o :: c => bif o.add then adds c + 1 else adds c

/-- Number of multiplications -/
def mults : List Op → Nat
  | [] => 0
  | o :: c => bif o.add then mults c else mults c + 1

theorem adds_add_mults : ∀ c : List Op, adds c + mults c = c.length
  | [] => rfl
  | o :: c => by
    have ih := adds_add_mults c
    show (bif o.add then adds c + 1 else adds c) + (bif o.add then mults c else mults c + 1)
      = c.length + 1
    cases o.add with
    | true => show adds c + 1 + mults c = c.length + 1; rw [← ih]; nring [adds c, mults c]
    | false => show adds c + (mults c + 1) = c.length + 1; rw [← ih]; nring [adds c, mults c]

theorem adds_le_length (c : List Op) : adds c ≤ c.length := by
  rw [← adds_add_mults c]; exact Nat.le_add_right _ _

/-! ## 2. List lemmas -/

theorem snoc_length : ∀ (l : List Nat) (x : Nat), (snoc l x).length = l.length + 1
  | [], _ => rfl
  | _ :: l, x => by show (snoc l x).length + 1 = l.length + 1 + 1; rw [snoc_length l x]

theorem getv_snoc_lt : ∀ (l : List Nat) (x k : Nat), k < l.length → getv (snoc l x) k = getv l k
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: l, x, k + 1, h => getv_snoc_lt l x k (Nat.lt_of_succ_lt_succ h)

theorem getv_snoc_eq : ∀ (l : List Nat) (x : Nat), getv (snoc l x) l.length = x
  | [], _ => rfl
  | _ :: l, x => getv_snoc_eq l x

theorem run_length : ∀ (c : List Op) (vs : List Nat), (run c vs).length = vs.length + c.length
  | [], vs => rfl
  | o :: c, vs => by
    show (run c (snoc vs (opVal o vs))).length = vs.length + (c.length + 1)
    rw [run_length c, snoc_length]; nring [vs.length, c.length]

theorem run_prefix : ∀ (c : List Op) (vs : List Nat) (k : Nat), k < vs.length →
    getv (run c vs) k = getv vs k
  | [], _, _, _ => rfl
  | o :: c, vs, k, h => by
    show getv (run c (snoc vs (opVal o vs))) k = getv vs k
    rw [run_prefix c _ k (by rw [snoc_length]; exact Nat.lt_succ_of_lt h), getv_snoc_lt vs _ k h]

theorem vals_length (c : List Op) : (vals c).length = c.length + 1 := by
  show (run c [1]).length = c.length + 1
  rw [run_length]; exact Nat.add_comm 1 c.length

/-- Terms appended after the first operation -/
theorem run_first (o : Op) (c : List Op) (vs : List Nat) :
    getv (run (o :: c) vs) vs.length = opVal o vs := by
  show getv (run c (snoc vs (opVal o vs))) vs.length = opVal o vs
  rw [run_prefix c _ _ (by rw [snoc_length]; exact Nat.lt_succ_self _), getv_snoc_eq]

/-! ## 3. Positivity -/

/-- Every entry of the list (including out-of-range reads) is at least 1 -/
def Pos (vs : List Nat) : Prop := ∀ k, 1 ≤ getv vs k

theorem pos_one : Pos [1] := by
  intro k; cases k with
  | zero => exact Nat.le_refl 1
  | succ k => exact Nat.le_refl 1

theorem pos_snoc : ∀ {l : List Nat} {x : Nat}, Pos l → 1 ≤ x → Pos (snoc l x)
  | [], _, _, hx, k => by
    cases k with
    | zero => exact hx
    | succ k => exact Nat.le_refl 1
  | a :: l, x, hl, hx, k => by
    cases k with
    | zero => exact hl 0
    | succ k => exact pos_snoc (l := l) (fun k => hl (k + 1)) hx k

theorem opVal_ge_i {o : Op} {vs : List Nat} (hp : Pos vs) : getv vs o.i ≤ opVal o vs := by
  unfold opVal
  cases o.add with
  | true => exact Nat.le_add_right _ _
  | false => exact le_mul_of_pos_right _ (hp o.j)

theorem opVal_ge_j {o : Op} {vs : List Nat} (hp : Pos vs) : getv vs o.j ≤ opVal o vs := by
  unfold opVal
  cases o.add with
  | true => exact Nat.le_add_left _ _
  | false => exact le_mul_of_pos_left _ (hp o.i)

theorem opVal_pos {o : Op} {vs : List Nat} (hp : Pos vs) : 1 ≤ opVal o vs :=
  Nat.le_trans (hp o.i) (opVal_ge_i hp)

theorem pos_run : ∀ (c : List Op) {vs : List Nat}, Pos vs → Pos (run c vs)
  | [], _, h => h
  | o :: c, _, h => pos_run c (pos_snoc h (opVal_pos (o := o) h))

/-- Every term is at least 1 -/
theorem vals_pos (c : List Op) (k : Nat) : 1 ≤ getv (vals c) k := pos_run c pos_one k

theorem out_pos (c : List Op) : 1 ≤ out c := vals_pos c _

/-! ## 4. Earlier references and the pruning bound -/

/-- Does some operation starting at index `n` read term `k`? -/
def refFrom : List Op → Nat → Nat → Bool
  | [], _, _ => false
  | o :: c, n, k => (Nat.beq o.i k || Nat.beq o.j k) || refFrom c (n + 1) k

/-- `p k` for every `k < n` -/
def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, p => allBelow n p && p n

theorem allBelow_spec : ∀ {n : Nat} {p : Nat → Bool}, allBelow n p = true → ∀ k, k < n → p k = true
  | 0, _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | n + 1, p, h, k, hk => by
    have h1 := band_left h
    have h2 := band_right h
    cases lt_or_eq_of_le' (Nat.le_of_lt_succ hk) with
    | inl hl => exact allBelow_spec h1 k hl
    | inr he => rw [he]; exact h2

theorem allBelow_intro : ∀ {n : Nat} {p : Nat → Bool}, (∀ k, k < n → p k = true) → allBelow n p = true
  | 0, _, _ => rfl
  | n + 1, _, h => band_intro (allBelow_intro (fun k hk => h k (Nat.lt_succ_of_lt hk)))
      (h n (Nat.lt_succ_self n))

/-- Every term except the output (including the initial 1) is used by a later operation -/
def usedAll (c : List Op) : Bool := allBelow c.length (fun k => refFrom c 1 k)

/-- One reference: the result `m` of an operation reading term `k` comes after `k` and is at least as large -/
theorem ref_le : ∀ (c : List Op) (vs : List Nat) (k : Nat), wfFrom c vs.length = true → Pos vs →
    refFrom c vs.length k = true →
    ∃ m, k < m ∧ m < vs.length + c.length ∧ getv (run c vs) k ≤ getv (run c vs) m
  | [], _, _, _, _, h => Bool.noConfusion h
  | o :: c, vs, k, hw, hp, hr => by
    have hwi := blt_lt (band_left hw)
    have hwj := blt_lt (band_left (band_right hw))
    have hwc := band_right (band_right hw)
    have hlen : (snoc vs (opVal o vs)).length = vs.length + 1 := snoc_length _ _
    cases bor_cases hr with
    | inl here =>
      -- this operation (result index `vs.length`) reads `k`
      have hk : k < vs.length ∧ getv vs k ≤ opVal o vs := by
        cases bor_cases here with
        | inl e => have e' := nbeq_eq e; rw [← e']; exact ⟨hwi, opVal_ge_i hp⟩
        | inr e => have e' := nbeq_eq e; rw [← e']; exact ⟨hwj, opVal_ge_j hp⟩
      refine ⟨vs.length, hk.1, ?_, ?_⟩
      · show vs.length < vs.length + (c.length + 1)
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.add_le_add_left (Nat.le_add_left 1 _) _)
      · rw [run_prefix (o :: c) vs k hk.1, run_first]; exact hk.2
    | inr later =>
      have hw' : wfFrom c (snoc vs (opVal o vs)).length = true := by rw [hlen]; exact hwc
      have hr' : refFrom c (snoc vs (opVal o vs)).length k = true := by rw [hlen]; exact later
      obtain ⟨m, h1, h2, h3⟩ := ref_le c _ k hw' (pos_snoc hp (opVal_pos hp)) hr'
      refine ⟨m, h1, ?_, h3⟩
      rw [hlen] at h2
      show m < vs.length + (c.length + 1)
      rw [← Nat.add_assoc, Nat.add_right_comm]; exact h2

/-- Pruning bound: if every term except the output is used, every term is at most the output (hence at most `Y`) -/
theorem le_out_of_usedAll {c : List Op} (hw : WF c) (hu : usedAll c = true) :
    ∀ k, k ≤ c.length → getv (vals c) k ≤ out c := by
  have key : ∀ B k, c.length ≤ k + B → k ≤ c.length → getv (vals c) k ≤ out c := by
    intro B
    induction B with
    | zero =>
      intro k h1 h2
      rw [Nat.add_zero] at h1
      rw [Nat.le_antisymm h2 h1]; exact Nat.le_refl _
    | succ B ih =>
      intro k h1 h2
      cases lt_or_eq_of_le' h2 with
      | inr he => rw [he]; exact Nat.le_refl _
      | inl hl =>
        have hr : refFrom c 1 k = true := allBelow_spec hu k hl
        obtain ⟨m, hkm, hm, hle⟩ := ref_le c [1] k hw pos_one hr
        have hm' : m ≤ c.length := by
          have : m < 1 + c.length := hm
          rw [Nat.add_comm] at this; exact Nat.le_of_lt_succ this
        have hB : c.length ≤ m + B := by
          have : c.length ≤ k + 1 + B := by rw [Nat.add_assoc, Nat.add_comm 1 B]; exact h1
          exact Nat.le_trans this (Nat.add_le_add_right hkm B)
        exact Nat.le_trans hle (ih m hB hm')
  intro k hk
  exact key c.length k (Nat.le_add_left _ _) hk

/-! ## 5. Deleting one unused operation -/

/-- Shifts the indices after the deleted index `m` down by one -/
def dec (m i : Nat) : Nat := bif Nat.blt i m then i else i - 1

/-- Converse: from new indices to old indices -/
def inc (m k : Nat) : Nat := bif Nat.blt k m then k else k + 1

def shiftOp (m : Nat) (o : Op) : Op := ⟨o.add, dec m o.i, dec m o.j⟩

/-- Deletes the operation with result index `m` from the operation list starting at `n` and shifts the indices -/
def delOp : List Op → Nat → Nat → List Op
  | [], _, _ => []
  | o :: c, n, m => bif Nat.beq n m then delOp c (n + 1) m else shiftOp m o :: delOp c (n + 1) m

/-- Removes the entry at position `m` of a list -/
def delAt : List Nat → Nat → List Nat
  | [], _ => []
  | _ :: l, 0 => l
  | a :: l, m + 1 => a :: delAt l m

theorem delAt_length : ∀ (l : List Nat) (m : Nat), m < l.length → (delAt l m).length + 1 = l.length
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: l, m + 1, h => by
    show (delAt l m).length + 1 + 1 = l.length + 1
    rw [delAt_length l m (Nat.lt_of_succ_lt_succ h)]

theorem getv_delAt_lt : ∀ (l : List Nat) (m k : Nat), k < m → getv (delAt l m) k = getv l k
  | [], _, _, _ => rfl
  | _ :: _, 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _ + 1, 0, _ => rfl
  | _ :: l, m + 1, k + 1, h => getv_delAt_lt l m k (Nat.lt_of_succ_lt_succ h)

theorem getv_delAt_ge : ∀ (l : List Nat) (m k : Nat), m ≤ k → getv (delAt l m) k = getv l (k + 1)
  | [], _, _, _ => rfl
  | _ :: _, 0, _, _ => rfl
  | _ :: _, _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: l, m + 1, k + 1, h => getv_delAt_ge l m k (Nat.le_of_succ_le_succ h)

theorem delAt_snoc : ∀ (l : List Nat) (m x : Nat), m < l.length → delAt (snoc l x) m = snoc (delAt l m) x
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: [], 0, _, _ => rfl
  | _ :: _ :: _, 0, _, _ => rfl
  | a :: l, m + 1, x, h => by
    show a :: delAt (snoc l x) m = a :: snoc (delAt l m) x
    rw [delAt_snoc l m x (Nat.lt_of_succ_lt_succ h)]

theorem delAt_snoc_last : ∀ (l : List Nat) (x : Nat), delAt (snoc l x) l.length = l
  | [], _ => rfl
  | a :: l, x => by
    show a :: delAt (snoc l x) l.length = a :: l
    rw [delAt_snoc_last l x]

/-- If `i ≠ m`, reading the shortened list at the shifted index gives the same value -/
theorem getv_delAt_dec (l : List Nat) {m i : Nat} (h : i ≠ m) : getv (delAt l m) (dec m i) = getv l i := by
  unfold dec
  cases hb : Nat.blt i m with
  | true => exact getv_delAt_lt l m i (blt_lt hb)
  | false =>
    have hge : m ≤ i := blt_false_ge hb
    have hgt : m < i := Nat.lt_of_le_of_ne hge (fun e => h e.symm)
    obtain ⟨d, hd0⟩ := Nat.le.dest hgt
    have hd : m + 1 + d = i := hd0
    have e1 : i - 1 = m + d := by rw [← hd]; exact nsub_eq_succ m d
    show getv (delAt l m) (i - 1) = getv l i
    rw [e1, getv_delAt_ge l m (m + d) (Nat.le_add_right m d)]
    rw [← hd, Nat.add_right_comm]
where
  nsub_eq_succ (m d : Nat) : m + 1 + d - 1 = m + d := by
    rw [Nat.add_right_comm]; exact nadd_sub_cancel (m + d) 1

theorem opVal_shift {o : Op} {vs : List Nat} {m : Nat} (hi : o.i ≠ m) (hj : o.j ≠ m) :
    opVal (shiftOp m o) (delAt vs m) = opVal o vs := by
  unfold opVal shiftOp
  show (bif o.add then getv (delAt vs m) (dec m o.i) + getv (delAt vs m) (dec m o.j)
      else getv (delAt vs m) (dec m o.i) * getv (delAt vs m) (dec m o.j)) = _
  rw [getv_delAt_dec vs hi, getv_delAt_dec vs hj]

theorem dec_of_lt {m i : Nat} (h : i < m) : dec m i = i := by
  unfold dec; rw [lt_blt h]; rfl

theorem opVal_shift_low {o : Op} {m : Nat} (hi : o.i < m) (hj : o.j < m) :
    shiftOp m o = o := by
  unfold shiftOp; rw [dec_of_lt hi, dec_of_lt hj]

/-- Operations with result index `> m` do not read `m` -/
def noRefAfter : List Op → Nat → Nat → Bool
  | [], _, _ => true
  | o :: c, n, m => (bif Nat.blt m n then !(Nat.beq o.i m || Nat.beq o.j m) else true) && noRefAfter c (n + 1) m

/-- Simulation relation: the same list before the deleted position `m`, `delAt` after it -/
def Sim (m : Nat) (vs vs' : List Nat) : Prop :=
  (vs.length ≤ m ∧ vs' = vs) ∨ (m < vs.length ∧ vs' = delAt vs m)

theorem sim_step {m : Nat} {vs vs' : List Nat} (o : Op) (hs : Sim m vs vs')
    (hw : Nat.blt o.i vs.length = true) (hw2 : Nat.blt o.j vs.length = true)
    (hn : (bif Nat.blt m vs.length then !(Nat.beq o.i m || Nat.beq o.j m) else true) = true) :
    (Nat.beq vs.length m = true → Sim m (snoc vs (opVal o vs)) vs') ∧
    (Nat.beq vs.length m = false →
      Sim m (snoc vs (opVal o vs)) (snoc vs' (opVal (shiftOp m o) vs'))) := by
  have hi := blt_lt hw
  have hj := blt_lt hw2
  constructor
  · intro he
    have e := nbeq_eq he
    cases hs with
    | inl h =>
      right
      refine ⟨by rw [snoc_length, e]; exact Nat.lt_succ_self m, ?_⟩
      rw [h.2, ← e, delAt_snoc_last]
    | inr h => rw [e] at h; exact absurd h.1 (Nat.lt_irrefl m)
  · intro hne
    have ne := beq_false_ne hne
    cases hs with
    | inl h =>
      have hlt : vs.length < m := Nat.lt_of_le_of_ne h.1 ne
      left
      refine ⟨by rw [snoc_length]; exact hlt, ?_⟩
      rw [h.2, opVal_shift_low (Nat.lt_trans hi hlt) (Nat.lt_trans hj hlt)]
    | inr h =>
      right
      refine ⟨by rw [snoc_length]; exact Nat.lt_succ_of_lt h.1, ?_⟩
      rw [lt_blt h.1] at hn
      have hn' : (Nat.beq o.i m || Nat.beq o.j m) = false := by
        revert hn; cases (Nat.beq o.i m || Nat.beq o.j m) with
        | true => intro x; exact Bool.noConfusion x
        | false => intro _; rfl
      have hi' := beq_false_ne (bor_false_left hn')
      have hj' := beq_false_ne (bor_false_right hn')
      rw [h.2, opVal_shift hi' hj', delAt_snoc vs m _ h.1]

theorem sim_run : ∀ (c : List Op) (m : Nat) (vs vs' : List Nat), Sim m vs vs' →
    wfFrom c vs.length = true → noRefAfter c vs.length m = true →
    Sim m (run c vs) (run (delOp c vs.length m) vs')
  | [], _, _, _, hs, _, _ => hs
  | o :: c, m, vs, vs', hs, hw, hn => by
    have hw1 := band_left hw
    have hw2 := band_left (band_right hw)
    have hwc := band_right (band_right hw)
    have hn1 := band_left hn
    have hnc := band_right hn
    have hlen : (snoc vs (opVal o vs)).length = vs.length + 1 := snoc_length _ _
    have st := sim_step o hs hw1 hw2 hn1
    show Sim m (run c (snoc vs (opVal o vs)))
      (run (bif Nat.beq vs.length m then delOp c (vs.length + 1) m
        else shiftOp m o :: delOp c (vs.length + 1) m) vs')
    cases hb : Nat.beq vs.length m with
    | true =>
      have r := sim_run c m _ vs' (st.1 hb) (by rw [hlen]; exact hwc) (by rw [hlen]; exact hnc)
      rw [hlen] at r; exact r
    | false =>
      have r := sim_run c m _ _ (st.2 hb) (by rw [hlen]; exact hwc) (by rw [hlen]; exact hnc)
      rw [hlen] at r; exact r

theorem delOp_length : ∀ (c : List Op) (n m : Nat), n ≤ m → m < n + c.length →
    (delOp c n m).length + 1 = c.length
  | [], n, m, h1, h2 => by
    have h2' : m < n := h2
    exact absurd (Nat.lt_of_le_of_lt h1 h2') (Nat.lt_irrefl n)
  | o :: c, n, m, h1, h2 => by
    show (bif Nat.beq n m then delOp c (n + 1) m else shiftOp m o :: delOp c (n + 1) m).length + 1
      = c.length + 1
    cases hb : Nat.beq n m with
    | true =>
      have e := nbeq_eq hb
      show (delOp c (n + 1) m).length + 1 = c.length + 1
      rw [delOp_none c (n + 1) m (by rw [e]; exact Nat.lt_succ_self m)]
    | false =>
      have ne := beq_false_ne hb
      show (delOp c (n + 1) m).length + 1 + 1 = c.length + 1
      have e : n + (c.length + 1) = n + 1 + c.length := by nring [n, c.length]
      have h2' : m < n + 1 + c.length := by rw [← e]; exact h2
      rw [delOp_length c (n + 1) m (Nat.lt_of_le_of_ne h1 ne) h2']
where
  delOp_none : ∀ (c : List Op) (n m : Nat), m < n → (delOp c n m).length = c.length
    | [], _, _, _ => rfl
    | o :: c, n, m, h => by
      show (bif Nat.beq n m then delOp c (n + 1) m else shiftOp m o :: delOp c (n + 1) m).length
        = c.length + 1
      have ne : Nat.beq n m = false := by
        cases hb : Nat.beq n m with
        | true => exact absurd (nbeq_eq hb) (fun e => Nat.lt_irrefl m (e ▸ h))
        | false => rfl
      rw [ne]
      show (delOp c (n + 1) m).length + 1 = c.length + 1
      rw [delOp_none c (n + 1) m (Nat.lt_succ_of_lt h)]

theorem adds_delOp : ∀ (c : List Op) (n m : Nat), adds (delOp c n m) ≤ adds c
  | [], _, _ => Nat.le_refl 0
  | o :: c, n, m => by
    show adds (bif Nat.beq n m then delOp c (n + 1) m else shiftOp m o :: delOp c (n + 1) m)
      ≤ (bif o.add then adds c + 1 else adds c)
    have ih := adds_delOp c (n + 1) m
    cases Nat.beq n m with
    | true =>
      show adds (delOp c (n + 1) m) ≤ (bif o.add then adds c + 1 else adds c)
      cases o.add with
      | true => exact Nat.le_trans ih (Nat.le_succ _)
      | false => exact ih
    | false =>
      show (bif o.add then adds (delOp c (n + 1) m) + 1 else adds (delOp c (n + 1) m))
        ≤ (bif o.add then adds c + 1 else adds c)
      cases o.add with
      | true => exact Nat.succ_le_succ ih
      | false => exact ih

/-- The chain stays valid after the deletion -/
theorem wf_delOp : ∀ (c : List Op) (n m : Nat), wfFrom c n = true → noRefAfter c n m = true →
    wfFrom (delOp c n m) (bif Nat.blt m n then n - 1 else n) = true
  | [], _, _, _, _ => rfl
  | o :: c, n, m, hw, hn => by
    have hwi := blt_lt (band_left hw)
    have hwj := blt_lt (band_left (band_right hw))
    have hwc := band_right (band_right hw)
    have hn1 := band_left hn
    have hnc := band_right hn
    show wfFrom (bif Nat.beq n m then delOp c (n + 1) m else shiftOp m o :: delOp c (n + 1) m)
      (bif Nat.blt m n then n - 1 else n) = true
    have ih := wf_delOp c (n + 1) m hwc hnc
    cases hb : Nat.beq n m with
    | true =>
      have e := nbeq_eq hb
      have h1 : Nat.blt m n = false := by rw [e]; exact blt_self m
      have h2 : Nat.blt m (n + 1) = true := by rw [e]; exact lt_blt (Nat.lt_succ_self m)
      rw [h2] at ih; rw [h1]
      show wfFrom (delOp c (n + 1) m) n = true
      rw [nadd_sub_cancel] at ih; exact ih
    | false =>
      have ne := beq_false_ne hb
      show (Nat.blt (dec m o.i) (bif Nat.blt m n then n - 1 else n)
        && (Nat.blt (dec m o.j) (bif Nat.blt m n then n - 1 else n)
        && wfFrom (delOp c (n + 1) m) ((bif Nat.blt m n then n - 1 else n) + 1))) = true
      cases hmn : Nat.blt m n with
      | true =>
        have hlt := blt_lt hmn
        rw [hmn] at hn1
        have hn' : (Nat.beq o.i m || Nat.beq o.j m) = false := by
          revert hn1; cases (Nat.beq o.i m || Nat.beq o.j m) with
          | true => intro x; exact Bool.noConfusion x
          | false => intro _; rfl
        have hi' := beq_false_ne (bor_false_left hn')
        have hj' := beq_false_ne (bor_false_right hn')
        have h2 : Nat.blt m (n + 1) = true := lt_blt (Nat.lt_succ_of_lt hlt)
        rw [h2] at ih
        obtain ⟨d, hd0⟩ := Nat.le.dest hlt
        have hd : m + 1 + d = n := hd0
        have en : n - 1 + 1 = n := by rw [← hd]; rw [Nat.add_right_comm, nadd_sub_cancel]
        have en' : n + 1 - 1 = n := nadd_sub_cancel n 1
        rw [en'] at ih
        refine band_intro (lt_blt (dec_lt hwi hi' hlt)) (band_intro (lt_blt (dec_lt hwj hj' hlt)) ?_)
        show wfFrom (delOp c (n + 1) m) (n - 1 + 1) = true
        rw [en]; exact ih
      | false =>
        have hge := blt_false_ge hmn
        have hlt : n < m := Nat.lt_of_le_of_ne hge ne
        have h2 : Nat.blt m (n + 1) = false := by
          cases hh : Nat.blt m (n + 1) with
          | true => exact absurd (blt_lt hh) (Nat.not_lt_of_le hlt)
          | false => rfl
        rw [h2] at ih
        rw [dec_of_lt (Nat.lt_trans hwi hlt), dec_of_lt (Nat.lt_trans hwj hlt)]
        exact band_intro (lt_blt hwi) (band_intro (lt_blt hwj) ih)
where
  blt_self (m : Nat) : Nat.blt m m = false := by
    cases h : Nat.blt m m with
    | true => exact absurd (blt_lt h) (Nat.lt_irrefl m)
    | false => rfl
  dec_lt {i n m : Nat} (hi : i < n) (him : i ≠ m) (hmn : m < n) : dec m i < n - 1 := by
    obtain ⟨d, hd0⟩ := Nat.le.dest hmn
    have hd : m + 1 + d = n := hd0
    unfold dec
    cases hb : Nat.blt i m with
    | true =>
      have h1 := blt_lt hb
      show i < n - 1
      rw [← hd, Nat.add_right_comm, nadd_sub_cancel]
      exact Nat.lt_of_lt_of_le h1 (Nat.le_add_right m d)
    | false =>
      have h1 : m < i := Nat.lt_of_le_of_ne (blt_false_ge hb) (fun e => him e.symm)
      obtain ⟨e, he0⟩ := Nat.le.dest h1
      have he : m + 1 + e = i := he0
      show i - 1 < n - 1
      rw [← hd, ← he, Nat.add_right_comm m 1 e, nadd_sub_cancel, Nat.add_right_comm m 1 d, nadd_sub_cancel]
      rw [← hd, ← he] at hi
      have : m + e + 1 < m + d + 1 := by
        rw [Nat.add_right_comm m e 1, Nat.add_right_comm m d 1]; exact hi
      exact Nat.lt_of_succ_lt_succ this

/-- Deleting one unused operation keeps the output -/
theorem out_delOp {c : List Op} {m : Nat} (hw : WF c) (h1 : 1 ≤ m) (h2 : m < c.length)
    (hn : noRefAfter c 1 m = true) :
    out (delOp c 1 m) = out c ∧ (delOp c 1 m).length + 1 = c.length := by
  have hlen := delOp_length c 1 m h1 (by rw [Nat.add_comm]; exact Nat.lt_succ_of_lt h2)
  have hs := sim_run c m [1] [1] (Or.inl ⟨h1, rfl⟩) hw hn
  refine ⟨?_, hlen⟩
  cases hs with
  | inl h =>
    have : (run c [1]).length = 1 + c.length := run_length c [1]
    rw [this] at h
    exact absurd (Nat.lt_of_lt_of_le h2 (Nat.le_trans (Nat.le_add_left c.length 1) h.1))
      (Nat.lt_irrefl m)
  | inr h =>
    show getv (run (delOp c 1 m) [1]) (delOp c 1 m).length = getv (run c [1]) c.length
    have hh : run (delOp c 1 m) [1] = delAt (run c [1]) m := h.2
    rw [hh]
    obtain ⟨d, hd0⟩ := Nat.le.dest h2
    have hd : m + 1 + d = c.length := hd0
    have e : (delOp c 1 m).length = m + d := by
      apply ArithKit.nadd_right_cancel (c := 1)
      rw [hlen, ← hd]; exact Nat.add_right_comm m d 1 ▸ rfl
    rw [e, getv_delAt_ge _ m (m + d) (Nat.le_add_right m d), ← hd, Nat.add_right_comm]

/-! ## 6. Iterated pruning -/

/-- The first `k` in `[lo, lo + n)` with `p k = false` -/
def findFalse (p : Nat → Bool) : Nat → Nat → Option Nat
  | _, 0 => none
  | lo, n + 1 => bif p lo then findFalse p (lo + 1) n else some lo

theorem findFalse_some : ∀ {p : Nat → Bool} {lo n m : Nat}, findFalse p lo n = some m →
    lo ≤ m ∧ m < lo + n ∧ p m = false
  | _, _, 0, m, h => by
    have h' : (none : Option Nat) = some m := h
    exact nomatch h'
  | p, lo, n + 1, m, h => by
    revert h
    show (bif p lo then findFalse p (lo + 1) n else some lo) = some m → _
    cases hp : p lo with
    | true =>
      intro h
      obtain ⟨a, b, c⟩ := findFalse_some h
      refine ⟨Nat.le_trans (Nat.le_succ lo) a, ?_, c⟩
      rw [Nat.add_right_comm] at b; rw [← Nat.add_assoc]; exact b
    | false =>
      intro h
      have e : lo = m := Option.some.inj h
      rw [← e]
      exact ⟨Nat.le_refl lo, Nat.lt_of_lt_of_le (Nat.lt_succ_self lo) (Nat.add_le_add_left
        (Nat.succ_le_succ (Nat.zero_le n)) lo), hp⟩

theorem findFalse_none : ∀ {p : Nat → Bool} {lo n : Nat}, findFalse p lo n = none →
    ∀ k, lo ≤ k → k < lo + n → p k = true
  | _, lo, 0, _, k, h1, h2 => absurd (Nat.lt_of_le_of_lt h1 h2) (by rw [Nat.add_zero]; exact Nat.lt_irrefl lo)
  | p, lo, n + 1, h, k, h1, h2 => by
    revert h
    show (bif p lo then findFalse p (lo + 1) n else some lo) = none → _
    cases hp : p lo with
    | true =>
      intro h
      cases lt_or_eq_of_le' h1 with
      | inr e => rw [← e]; exact hp
      | inl hl =>
        apply findFalse_none h k hl
        rw [Nat.add_right_comm]; rw [← Nat.add_assoc] at h2; exact h2
    | false =>
      intro h
      have h' : some lo = (none : Option Nat) := h
      exact nomatch h'

theorem noRef_of_ref_false : ∀ (c : List Op) (n m : Nat), refFrom c n m = false → noRefAfter c n m = true
  | [], _, _, _ => rfl
  | o :: c, n, m, h => by
    have h1 := bor_false_left h
    have h2 := bor_false_right h
    show ((bif Nat.blt m n then !(Nat.beq o.i m || Nat.beq o.j m) else true) && noRefAfter c (n + 1) m) = true
    rw [h1]
    refine band_intro ?_ (noRef_of_ref_false c (n + 1) m h2)
    cases Nat.blt m n <;> rfl

/-- Deletes unused operations one at a time (up to `f` times) -/
def pruneF : Nat → List Op → List Op
  | 0, c => c
  | f + 1, c => match findFalse (fun k => refFrom c 1 k) 1 (c.length - 1) with
    | none => c
    | some m => pruneF f (delOp c 1 m)

theorem pruneF_none {f : Nat} {c : List Op}
    (h : findFalse (fun k => refFrom c 1 k) 1 (c.length - 1) = none) : pruneF (f + 1) c = c := by
  show (match findFalse (fun k => refFrom c 1 k) 1 (c.length - 1) with
    | none => c | some m => pruneF f (delOp c 1 m)) = c
  rw [h]

theorem pruneF_some {f m : Nat} {c : List Op}
    (h : findFalse (fun k => refFrom c 1 k) 1 (c.length - 1) = some m) :
    pruneF (f + 1) c = pruneF f (delOp c 1 m) := by
  show (match findFalse (fun k => refFrom c 1 k) 1 (c.length - 1) with
    | none => c | some m => pruneF f (delOp c 1 m)) = _
  rw [h]

/-- The first operation reads the initial 1 -/
theorem ref_zero {c : List Op} (hw : WF c) (h : 1 ≤ c.length) : refFrom c 1 0 = true := by
  cases c with
  | nil => exact absurd h (Nat.not_succ_le_zero 0)
  | cons o c =>
    have hi : o.i < 1 := blt_lt (band_left hw)
    have e : o.i = 0 := Nat.le_antisymm (Nat.le_of_lt_succ hi) (Nat.zero_le _)
    show ((Nat.beq o.i 0 || Nat.beq o.j 0) || refFrom c 2 0) = true
    rw [e]; rfl

theorem pruneF_spec : ∀ (f : Nat) (c : List Op), WF c →
    WF (pruneF f c) ∧ out (pruneF f c) = out c ∧ adds (pruneF f c) ≤ adds c ∧
    (pruneF f c).length ≤ c.length ∧ (c.length ≤ f → usedAll (pruneF f c) = true)
  | 0, c, hw => by
    refine ⟨hw, rfl, Nat.le_refl _, Nat.le_refl _, ?_⟩
    intro h
    have e : c.length = 0 := Nat.le_antisymm h (Nat.zero_le _)
    show allBelow c.length _ = true
    rw [e]; rfl
  | f + 1, c, hw => by
    cases hf : findFalse (fun k => refFrom c 1 k) 1 (c.length - 1) with
    | none =>
      rw [pruneF_none hf]
      refine ⟨hw, rfl, Nat.le_refl _, Nat.le_refl _, ?_⟩
      intro _
      apply allBelow_intro
      intro k hk
      cases k with
      | zero => exact ref_zero hw (Nat.lt_of_le_of_lt (Nat.zero_le _) hk)
      | succ k =>
        apply findFalse_none hf (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
        have hl : 1 ≤ c.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hk
        rw [Nat.add_comm 1, nsub_add_cancel hl]; exact hk
    | some m =>
      rw [pruneF_some hf]
      obtain ⟨h1, h2, h3⟩ := findFalse_some hf
      have hl : 1 ≤ c.length := by
        cases hc : c.length with
        | zero => rw [hc] at h2; exact absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl 1)
        | succ n => exact Nat.succ_le_succ (Nat.zero_le n)
      have h2' : m < c.length := by
        rw [Nat.add_comm 1, nsub_add_cancel hl] at h2; exact h2
      have hn := noRef_of_ref_false c 1 m h3
      obtain ⟨ho, hlen⟩ := out_delOp hw h1 h2' hn
      have hw' : WF (delOp c 1 m) := by
        have := wf_delOp c 1 m hw hn
        have hb : Nat.blt m 1 = false := by
          cases hh : Nat.blt m 1 with
          | true => exact absurd (blt_lt hh) (Nat.not_lt_of_le h1)
          | false => rfl
        rw [hb] at this; exact this
      obtain ⟨a, b, c', d, e⟩ := pruneF_spec f (delOp c 1 m) hw'
      refine ⟨a, b.trans ho, Nat.le_trans c' (adds_delOp c 1 m),
        Nat.le_trans d (by rw [← hlen]; exact Nat.le_succ _), ?_⟩
      intro hc
      apply e
      rw [← hlen] at hc; exact Nat.le_of_succ_le_succ hc

/-- Pruning: every valid chain can be turned, keeping output and validity and without increasing the number of
   additions or the length, into a chain in which every term is used and every term is at most the output -/
def prune (c : List Op) : List Op := pruneF c.length c

theorem prune_spec {c : List Op} (hw : WF c) :
    WF (prune c) ∧ usedAll (prune c) = true ∧ out (prune c) = out c ∧ adds (prune c) ≤ adds c ∧
    (prune c).length ≤ c.length ∧ ∀ k, k ≤ (prune c).length → getv (vals (prune c)) k ≤ out c := by
  obtain ⟨a, b, c', d, e⟩ := pruneF_spec c.length c hw
  have hu := e (Nat.le_refl _)
  refine ⟨a, hu, b, c', d, ?_⟩
  intro k hk
  rw [← b]; exact le_out_of_usedAll a hu k hk

end PositiveChain

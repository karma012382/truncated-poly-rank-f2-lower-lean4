/-
  ChainRows: exponent-vector representation with a new generator for every addition (support library;
  the representation called Fact 7 below).

  Along the chain every term is written as a monomial `∏_{j<ng} g_j^{e_j}` in generators.
  * Multiplication: exponent vectors are added.
  * Addition: the coordinate-wise minimum `min(x,y)` of the two exponent vectors `x, y` is split off as a
    common factor, and the positive and negative parts `v⁺ = x ∸ y`, `v⁻ = y ∸ x` of `v = x − y` define the new
    generator `g = ∏ g_j^{v⁺_j} + ∏ g_j^{v⁻_j}`. The new term is `∏ g^{min} · g`.
  Theorems (every chain, natural-number proofs):
  * `fact7_repr` : every term equals its representation (splitting off and restoring the minimum).
  * `fact7_gen_ge2` : generators are at least 2.  `fact7_row_bound` : `4 · ∏_{j<i} g_j^{|v_ij|} ≤ g_i²`
    (product form of `∑ |v_ij| log g_j ≤ 2 log g_i`).  `fact7_row_support` : `v⁺_j · v⁻_j = 0`, and 0 for `j ≥ i`.
  * `fact7_decode` : the output is recomputed from the row list `(v⁺_i, v⁻_i)` and the last exponent vector alone.
  * `fact7_gen_le_out` : in a pruned chain (`usedAll`) every generator is at most the output.
  Axiom-free.
-/
import TruncPolyF2Lower.Support.ChainBasic
set_option genInjectivity false
set_option genCtorIdx false

namespace PositiveChain

open ArithKit (nbeq_refl nbeq_eq band_left band_right band_intro nsub_add_cancel nadd_sub_cancel)

/-! ## 1. Powers and monomials -/

theorem pw_add (a m : Nat) : ∀ n : Nat, a ^ (m + n) = a ^ m * a ^ n
  | 0 => by rw [Nat.add_zero, Nat.pow_zero, Nat.mul_one]
  | n + 1 => by
    show a ^ (m + n) * a = a ^ m * (a ^ n * a)
    rw [pw_add a m n, NatKit.mul_assoc]

theorem pw_pos {a : Nat} (ha : 1 ≤ a) : ∀ n : Nat, 1 ≤ a ^ n
  | 0 => Nat.le_refl 1
  | n + 1 => one_le_mul (pw_pos ha n) ha

theorem pw_one (a : Nat) : a ^ 1 = a := by show 1 * a = a; exact Nat.one_mul a

/-- `mono n g e = ∏_{j<n} g j ^ e j` -/
def mono : Nat → (Nat → Nat) → (Nat → Nat) → Nat
  | 0, _, _ => 1
  | n + 1, g, e => mono n g e * g n ^ e n

theorem mono_add (g a b : Nat → Nat) : ∀ n : Nat,
    mono n g (fun j => a j + b j) = mono n g a * mono n g b
  | 0 => rfl
  | n + 1 => by
    show mono n g (fun j => a j + b j) * g n ^ (a n + b n) = mono n g a * g n ^ a n * (mono n g b * g n ^ b n)
    rw [mono_add g a b n, pw_add]
    nring [mono n g a, mono n g b, g n ^ a n, g n ^ b n]

theorem mono_congr {g g' e e' : Nat → Nat} : ∀ {n : Nat}, (∀ j, j < n → g j = g' j) →
    (∀ j, j < n → e j = e' j) → mono n g e = mono n g' e'
  | 0, _, _ => rfl
  | n + 1, hg, he => by
    show mono n g e * g n ^ e n = mono n g' e' * g' n ^ e' n
    rw [mono_congr (fun j hj => hg j (Nat.lt_succ_of_lt hj)) (fun j hj => he j (Nat.lt_succ_of_lt hj)),
      hg n (Nat.lt_succ_self n), he n (Nat.lt_succ_self n)]

theorem mono_zeros {g e : Nat → Nat} : ∀ {n : Nat}, (∀ j, j < n → e j = 0) → mono n g e = 1
  | 0, _ => rfl
  | n + 1, he => by
    show mono n g e * g n ^ e n = 1
    rw [mono_zeros (fun j hj => he j (Nat.lt_succ_of_lt hj)), he n (Nat.lt_succ_self n)]; rfl

theorem mono_pos {g e : Nat → Nat} (hg : ∀ j, 1 ≤ g j) : ∀ n : Nat, 1 ≤ mono n g e
  | 0 => Nat.le_refl 1
  | n + 1 => one_le_mul (mono_pos hg n) (pw_pos (hg n) (e n))

theorem mono_succ_of_zero {g e : Nat → Nat} {n : Nat} (h : e n = 0) : mono (n + 1) g e = mono n g e := by
  show mono n g e * g n ^ e n = mono n g e
  rw [h, Nat.pow_zero, Nat.mul_one]

theorem mono_succ_of_one {g e : Nat → Nat} {n : Nat} (h : e n = 1) : mono (n + 1) g e = mono n g e * g n := by
  show mono n g e * g n ^ e n = mono n g e * g n
  rw [h, pw_one]

/-! ## 2. Splitting off the minimum -/

def mn (a b : Nat) : Nat := bif Nat.ble a b then a else b

theorem sub_zero_of_le : ∀ {a b : Nat}, a ≤ b → a - b = 0
  | 0, b, _ => Nat.zero_sub b
  | a + 1, 0, h => absurd h (Nat.not_succ_le_zero a)
  | a + 1, b + 1, h => by rw [Nat.succ_sub_succ]; exact sub_zero_of_le (Nat.le_of_succ_le_succ h)

theorem mn_add_left (a b : Nat) : mn a b + (a - b) = a := by
  unfold mn
  cases h : Nat.ble a b with
  | true => show a + (a - b) = a; rw [sub_zero_of_le (Nat.le_of_ble_eq_true h)]; exact Nat.add_zero a
  | false =>
    have hba : b ≤ a := Nat.le_of_lt (Nat.lt_of_not_le (fun hh => by rw [Nat.ble_eq_true_of_le hh] at h; exact Bool.noConfusion h))
    show b + (a - b) = a
    rw [Nat.add_comm]; exact nsub_add_cancel hba

theorem mn_add_right (a b : Nat) : mn a b + (b - a) = b := by
  unfold mn
  cases h : Nat.ble a b with
  | true => show a + (b - a) = b; rw [Nat.add_comm]; exact nsub_add_cancel (Nat.le_of_ble_eq_true h)
  | false =>
    have hba : b ≤ a := Nat.le_of_lt (Nat.lt_of_not_le (fun hh => by rw [Nat.ble_eq_true_of_le hh] at h; exact Bool.noConfusion h))
    show b + (b - a) = b
    rw [sub_zero_of_le hba]; exact Nat.add_zero b

theorem sub_mul_sub_zero (a b : Nat) : (a - b) * (b - a) = 0 := by
  cases Nat.lt_or_ge a b with
  | inl h => rw [sub_zero_of_le (Nat.le_of_lt h), Nat.zero_mul]
  | inr h => rw [sub_zero_of_le h, Nat.mul_zero]

theorem mn_zero : mn 0 0 = 0 := rfl

/-- Arithmetic-geometric mean: `4ab ≤ (a+b)²` -/
theorem amgm (a b : Nat) : 4 * (a * b) ≤ (a + b) * (a + b) := by
  cases Nat.lt_or_ge a b with
  | inl h =>
    obtain ⟨d, hd⟩ := Nat.le.dest (Nat.le_of_lt h)
    rw [← hd]
    lin [a, d] using Nat.zero_le (d * d)
  | inr h =>
    obtain ⟨d, hd⟩ := Nat.le.dest h
    rw [← hd]
    lin [b, d] using Nat.zero_le (d * d)

/-! ## 3. Updating a function -/

def updF (f : Nat → Nat) (n x : Nat) : Nat → Nat := fun k => bif Nat.beq k n then x else f k

def updF2 (f : Nat → Nat → Nat) (n : Nat) (x : Nat → Nat) : Nat → Nat → Nat :=
  fun k => bif Nat.beq k n then x else f k

theorem beq_false_of_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b with
  | true => exact absurd (nbeq_eq hb) h
  | false => rfl

theorem updF_eq (f : Nat → Nat) (n x : Nat) : updF f n x n = x := by
  unfold updF; rw [nbeq_refl]; rfl

theorem updF_ne (f : Nat → Nat) {n k : Nat} (x : Nat) (h : k ≠ n) : updF f n x k = f k := by
  unfold updF; rw [beq_false_of_ne h]; rfl

theorem updF2_eq (f : Nat → Nat → Nat) (n : Nat) (x : Nat → Nat) : updF2 f n x n = x := by
  unfold updF2; rw [nbeq_refl]; rfl

theorem updF2_ne (f : Nat → Nat → Nat) {n k : Nat} (x : Nat → Nat) (h : k ≠ n) : updF2 f n x k = f k := by
  unfold updF2; rw [beq_false_of_ne h]; rfl

theorem ne_of_lt' {a b : Nat} (h : a < b) : a ≠ b := fun e => Nat.lt_irrefl b (e ▸ h)

theorem ne_of_gt' {a b : Nat} (h : b < a) : a ≠ b := fun e => Nat.lt_irrefl a (e ▸ h)

/-! ## 4. Following the chain with a representation -/

/-- Representation state: number of generators, generators, exponent vector per term, rows `(v⁺, v⁻)`, term index where each generator appeared -/
structure RS where
  ng : Nat
  g : Nat → Nat
  ex : Nat → Nat → Nat
  rp : Nat → Nat → Nat
  rn : Nat → Nat → Nat
  gi : Nat → Nat

def subV (x y : Nat → Nat) : Nat → Nat := fun j => x j - y j

def newEx (x y : Nat → Nat) (ng : Nat) : Nat → Nat := fun j => mn (x j) (y j) + (bif Nat.beq j ng then 1 else 0)

def newGen (s : RS) (x y : Nat → Nat) : Nat := mono s.ng s.g (subV x y) + mono s.ng s.g (subV y x)

/-- One step: the operation `o` that produces term index `n` -/
def rsStep (n : Nat) (o : Op) (s : RS) : RS :=
  bif o.add then
    ⟨s.ng + 1, updF s.g s.ng (newGen s (s.ex o.i) (s.ex o.j)),
      updF2 s.ex n (newEx (s.ex o.i) (s.ex o.j) s.ng),
      updF2 s.rp s.ng (subV (s.ex o.i) (s.ex o.j)), updF2 s.rn s.ng (subV (s.ex o.j) (s.ex o.i)),
      updF s.gi s.ng n⟩
  else ⟨s.ng, s.g, updF2 s.ex n (fun j => s.ex o.i j + s.ex o.j j), s.rp, s.rn, s.gi⟩

def rsRun : List Op → Nat → RS → RS
  | [], _, s => s
  | o :: c, n, s => rsRun c (n + 1) (rsStep n o s)

def rs0 : RS := ⟨0, fun _ => 1, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ => 0⟩

/-- Representation of a chain -/
def rsOf (c : List Op) : RS := rsRun c 1 rs0

/-- Invariant -/
structure Inv (vs : List Nat) (s : RS) : Prop where
  repr : ∀ k, getv vs k = mono s.ng s.g (s.ex k)
  exHigh : ∀ k j, s.ng ≤ j → s.ex k j = 0
  exOut : ∀ k, vs.length ≤ k → ∀ j, s.ex k j = 0
  gPos : ∀ j, 1 ≤ s.g j
  gTwo : ∀ i, i < s.ng → 2 ≤ s.g i
  gRow : ∀ i, i < s.ng → s.g i = mono i s.g (s.rp i) + mono i s.g (s.rn i)
  rowSupp : ∀ i, i < s.ng → ∀ j, s.rp i j * s.rn i j = 0 ∧ (i ≤ j → s.rp i j = 0 ∧ s.rn i j = 0)
  gIdx : ∀ i, i < s.ng → s.gi i < vs.length ∧ s.g i ≤ getv vs (s.gi i)

theorem inv0 : Inv [1] rs0 where
  repr := by
    intro k; cases k with
    | zero => rfl
    | succ k => rfl
  exHigh := fun _ _ _ => rfl
  exOut := fun _ _ _ => rfl
  gPos := fun _ => Nat.le_refl 1
  gTwo := fun _ h => absurd h (Nat.not_lt_zero _)
  gRow := fun _ h => absurd h (Nat.not_lt_zero _)
  rowSupp := fun _ h => absurd h (Nat.not_lt_zero _)
  gIdx := fun _ h => absurd h (Nat.not_lt_zero _)

/-- Multiplication step -/
theorem inv_mul {vs : List Nat} {s : RS} (o : Op) (h : Inv vs s) (hadd : o.add = false) :
    Inv (snoc vs (opVal o vs)) (rsStep vs.length o s) := by
  have e : rsStep vs.length o s = ⟨s.ng, s.g, updF2 s.ex vs.length (fun j => s.ex o.i j + s.ex o.j j), s.rp, s.rn, s.gi⟩ := by
    unfold rsStep; rw [hadd]; rfl
  have ev : opVal o vs = getv vs o.i * getv vs o.j := by unfold opVal; rw [hadd]; rfl
  rw [e, ev]
  have hlen := snoc_length vs (getv vs o.i * getv vs o.j)
  exact {
    repr := by
      intro k
      show getv (snoc vs _) k = mono s.ng s.g (updF2 s.ex vs.length _ k)
      cases Nat.lt_or_ge k vs.length with
      | inl hk => rw [getv_snoc_lt vs _ k hk, updF2_ne _ _ (ne_of_lt' hk)]; exact h.repr k
      | inr hk =>
        cases lt_or_eq_of_le' hk with
        | inr he =>
          rw [← he, getv_snoc_eq, updF2_eq, mono_add, ← h.repr, ← h.repr]
        | inl hgt =>
          rw [updF2_ne _ _ (ne_of_gt' hgt)]
          have h1 : getv (snoc vs (getv vs o.i * getv vs o.j)) k = 1 := getv_out _ k (by rw [hlen]; exact hgt)
          rw [h1, mono_zeros (fun j _ => h.exOut k hk j)]
    exHigh := by
      intro k j hj
      show updF2 s.ex vs.length _ k j = 0
      cases Nat.lt_or_ge k vs.length with
      | inl hk => rw [updF2_ne _ _ (ne_of_lt' hk)]; exact h.exHigh k j hj
      | inr hk =>
        cases lt_or_eq_of_le' hk with
        | inr he =>
          rw [← he, updF2_eq]
          show s.ex o.i j + s.ex o.j j = 0
          rw [h.exHigh o.i j hj, h.exHigh o.j j hj]
        | inl hgt => rw [updF2_ne _ _ (ne_of_gt' hgt)]; exact h.exHigh k j hj
    exOut := by
      intro k hk j
      rw [hlen] at hk
      show updF2 s.ex vs.length _ k j = 0
      rw [updF2_ne _ _ (ne_of_gt' hk)]; exact h.exOut k (Nat.le_of_lt hk) j
    gPos := h.gPos
    gTwo := h.gTwo
    gRow := h.gRow
    rowSupp := h.rowSupp
    gIdx := by
      intro i hi
      have a := h.gIdx i hi
      refine ⟨by rw [hlen]; exact Nat.lt_succ_of_lt a.1, ?_⟩
      rw [getv_snoc_lt vs _ _ a.1]; exact a.2 }
where
  getv_out : ∀ (l : List Nat) (k : Nat), l.length ≤ k → getv l k = 1
    | [], _, _ => rfl
    | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
    | _ :: l, k + 1, h => getv_out l k (Nat.le_of_succ_le_succ h)

/-- Addition step -/
theorem inv_add {vs : List Nat} {s : RS} (o : Op) (h : Inv vs s) (hadd : o.add = true) :
    Inv (snoc vs (opVal o vs)) (rsStep vs.length o s) := by
  have e : rsStep vs.length o s = ⟨s.ng + 1, updF s.g s.ng (newGen s (s.ex o.i) (s.ex o.j)),
      updF2 s.ex vs.length (newEx (s.ex o.i) (s.ex o.j) s.ng),
      updF2 s.rp s.ng (subV (s.ex o.i) (s.ex o.j)), updF2 s.rn s.ng (subV (s.ex o.j) (s.ex o.i)),
      updF s.gi s.ng vs.length⟩ := by
    unfold rsStep; rw [hadd]; rfl
  have ev : opVal o vs = getv vs o.i + getv vs o.j := by unfold opVal; rw [hadd]; rfl
  rw [e, ev]
  -- naming
  generalize hx : s.ex o.i = x
  generalize hy : s.ex o.j = y
  have hvx : getv vs o.i = mono s.ng s.g x := by rw [← hx]; exact h.repr o.i
  have hvy : getv vs o.j = mono s.ng s.g y := by rw [← hy]; exact h.repr o.j
  have hxh : ∀ j, s.ng ≤ j → x j = 0 := fun j hj => by rw [← hx]; exact h.exHigh o.i j hj
  have hyh : ∀ j, s.ng ≤ j → y j = 0 := fun j hj => by rw [← hy]; exact h.exHigh o.j j hj
  rw [hvx, hvy]
  have hlen := snoc_length vs (mono s.ng s.g x + mono s.ng s.g y)
  -- the new and old generators agree for `j < ng`
  have gAgree : ∀ j, j < s.ng → updF s.g s.ng (newGen s x y) j = s.g j :=
    fun j hj => updF_ne _ _ (ne_of_lt' hj)
  have gNew : updF s.g s.ng (newGen s x y) s.ng = newGen s x y := updF_eq _ _ _
  -- old exponent vectors are 0 at the new position `ng`, so the monomial is unchanged
  have monoOld : ∀ e : Nat → Nat, (∀ j, s.ng ≤ j → e j = 0) →
      mono (s.ng + 1) (updF s.g s.ng (newGen s x y)) e = mono s.ng s.g e := by
    intro e he
    rw [mono_succ_of_zero (he s.ng (Nat.le_refl _))]
    exact mono_congr gAgree (fun _ _ => rfl)
  have hp1 : 1 ≤ mono s.ng s.g (subV x y) := mono_pos h.gPos _
  have hq1 : 1 ≤ mono s.ng s.g (subV y x) := mono_pos h.gPos _
  have hmn1 : 1 ≤ mono s.ng s.g (fun j => mn (x j) (y j)) := mono_pos h.gPos _
  -- value of the new term = common factor × new generator
  have newVal : mono s.ng s.g x + mono s.ng s.g y
      = mono s.ng s.g (fun j => mn (x j) (y j)) * newGen s x y := by
    unfold newGen
    have ex1 : mono s.ng s.g x = mono s.ng s.g (fun j => mn (x j) (y j) + subV x y j) :=
      mono_congr (fun _ _ => rfl) (fun j _ => (mn_add_left (x j) (y j)).symm)
    have ex2 : mono s.ng s.g y = mono s.ng s.g (fun j => mn (x j) (y j) + subV y x j) :=
      mono_congr (fun _ _ => rfl) (fun j _ => by
        show y j = mn (x j) (y j) + (y j - x j); exact (mn_add_right (x j) (y j)).symm)
    rw [ex1, ex2, mono_add, mono_add, Nat.mul_add]
  have newMono : mono (s.ng + 1) (updF s.g s.ng (newGen s x y)) (newEx x y s.ng)
      = mono s.ng s.g (fun j => mn (x j) (y j)) * newGen s x y := by
    have h1 : newEx x y s.ng s.ng = 1 := by
      unfold newEx; rw [nbeq_refl, hxh s.ng (Nat.le_refl _), hyh s.ng (Nat.le_refl _)]; rfl
    rw [mono_succ_of_one h1, gNew]
    congr 1
    apply mono_congr gAgree
    intro j hj
    unfold newEx; rw [beq_false_of_ne (ne_of_lt' hj)]; rfl
  exact {
    repr := by
      intro k
      show getv (snoc vs _) k = mono (s.ng + 1) _ (updF2 s.ex vs.length _ k)
      cases Nat.lt_or_ge k vs.length with
      | inl hk =>
        rw [getv_snoc_lt vs _ k hk, updF2_ne _ _ (ne_of_lt' hk), monoOld _ (h.exHigh k)]
        exact h.repr k
      | inr hk =>
        cases lt_or_eq_of_le' hk with
        | inr he => rw [← he, getv_snoc_eq, updF2_eq, newMono, newVal]
        | inl hgt =>
          rw [updF2_ne _ _ (ne_of_gt' hgt)]
          rw [inv_mul.getv_out _ k (by rw [hlen]; exact hgt)]
          rw [mono_zeros (fun j _ => h.exOut k hk j)]
    exHigh := by
      intro k j hj
      show updF2 s.ex vs.length _ k j = 0
      have hj' : s.ng ≤ j := Nat.le_of_succ_le hj
      cases Nat.lt_or_ge k vs.length with
      | inl hk => rw [updF2_ne _ _ (ne_of_lt' hk)]; exact h.exHigh k j hj'
      | inr hk =>
        cases lt_or_eq_of_le' hk with
        | inr he =>
          rw [← he, updF2_eq]
          unfold newEx
          rw [hxh j hj', hyh j hj', beq_false_of_ne (ne_of_gt' hj)]; rfl
        | inl hgt => rw [updF2_ne _ _ (ne_of_gt' hgt)]; exact h.exHigh k j hj'
    exOut := by
      intro k hk j
      rw [hlen] at hk
      show updF2 s.ex vs.length _ k j = 0
      rw [updF2_ne _ _ (ne_of_gt' hk)]; exact h.exOut k (Nat.le_of_lt hk) j
    gPos := by
      intro j
      show 1 ≤ updF s.g s.ng (newGen s x y) j
      cases Nat.lt_or_ge j s.ng with
      | inl hj => rw [gAgree j hj]; exact h.gPos j
      | inr hj =>
        cases lt_or_eq_of_le' hj with
        | inr he => rw [← he, gNew]; exact Nat.le_trans hp1 (Nat.le_add_right _ _)
        | inl hgt => rw [updF_ne _ _ (ne_of_gt' hgt)]; exact h.gPos j
    gTwo := by
      intro i hi
      show 2 ≤ updF s.g s.ng (newGen s x y) i
      cases lt_or_eq_of_le' (Nat.le_of_lt_succ hi) with
      | inl hl => rw [gAgree i hl]; exact h.gTwo i hl
      | inr he => rw [he, gNew]; exact Nat.add_le_add hp1 hq1
    gRow := by
      intro i hi
      show updF s.g s.ng (newGen s x y) i = mono i (updF s.g s.ng (newGen s x y)) (updF2 s.rp s.ng _ i)
        + mono i (updF s.g s.ng (newGen s x y)) (updF2 s.rn s.ng _ i)
      cases lt_or_eq_of_le' (Nat.le_of_lt_succ hi) with
      | inl hl =>
        rw [gAgree i hl, updF2_ne _ _ (ne_of_lt' hl), updF2_ne _ _ (ne_of_lt' hl)]
        have ag : ∀ j, j < i → updF s.g s.ng (newGen s x y) j = s.g j :=
          fun j hj => gAgree j (Nat.lt_trans hj hl)
        rw [mono_congr ag (fun _ _ => rfl), mono_congr ag (fun _ _ => rfl)]
        exact h.gRow i hl
      | inr he =>
        rw [he, gNew, updF2_eq, updF2_eq]
        rw [mono_congr gAgree (fun _ _ => rfl), mono_congr gAgree (fun _ _ => rfl)]
        rfl
    rowSupp := by
      intro i hi j
      show updF2 s.rp s.ng _ i j * updF2 s.rn s.ng _ i j = 0 ∧
        (i ≤ j → updF2 s.rp s.ng _ i j = 0 ∧ updF2 s.rn s.ng _ i j = 0)
      cases lt_or_eq_of_le' (Nat.le_of_lt_succ hi) with
      | inl hl =>
        rw [updF2_ne _ _ (ne_of_lt' hl), updF2_ne _ _ (ne_of_lt' hl)]
        exact h.rowSupp i hl j
      | inr he =>
        rw [he, updF2_eq, updF2_eq]
        refine ⟨sub_mul_sub_zero (x j) (y j), ?_⟩
        intro hj
        show x j - y j = 0 ∧ y j - x j = 0
        rw [hxh j hj, hyh j hj]; exact ⟨rfl, rfl⟩
    gIdx := by
      intro i hi
      show updF s.gi s.ng vs.length i < (snoc vs _).length ∧
        updF s.g s.ng (newGen s x y) i ≤ getv (snoc vs _) (updF s.gi s.ng vs.length i)
      cases lt_or_eq_of_le' (Nat.le_of_lt_succ hi) with
      | inl hl =>
        rw [updF_ne _ _ (ne_of_lt' hl), gAgree i hl]
        have a := h.gIdx i hl
        refine ⟨by rw [hlen]; exact Nat.lt_succ_of_lt a.1, ?_⟩
        rw [getv_snoc_lt vs _ _ a.1]; exact a.2
      | inr he =>
        rw [he, updF_eq, gNew, getv_snoc_eq, hlen]
        refine ⟨Nat.lt_succ_self _, ?_⟩
        rw [newVal]; exact le_mul_of_pos_left _ hmn1 }

theorem inv_step {vs : List Nat} {s : RS} (o : Op) (h : Inv vs s) :
    Inv (snoc vs (opVal o vs)) (rsStep vs.length o s) := by
  cases hadd : o.add with
  | true => exact inv_add o h hadd
  | false => exact inv_mul o h hadd

theorem inv_run : ∀ (c : List Op) {vs : List Nat} {s : RS}, Inv vs s → Inv (run c vs) (rsRun c vs.length s)
  | [], _, _, h => h
  | o :: c, vs, s, h => by
    show Inv (run c (snoc vs (opVal o vs))) (rsRun c (vs.length + 1) (rsStep vs.length o s))
    have r := inv_run c (inv_step o h)
    rw [snoc_length] at r; exact r

theorem ng_run : ∀ (c : List Op) (n : Nat) (s : RS), (rsRun c n s).ng = s.ng + adds c
  | [], _, _ => rfl
  | o :: c, n, s => by
    show (rsRun c (n + 1) (rsStep n o s)).ng = s.ng + (bif o.add then adds c + 1 else adds c)
    rw [ng_run c (n + 1)]
    unfold rsStep
    cases o.add with
    | true => show s.ng + 1 + adds c = s.ng + (adds c + 1); nring [s.ng, adds c]
    | false => rfl

theorem inv_of (c : List Op) : Inv (vals c) (rsOf c) := inv_run c inv0

theorem ng_of (c : List Op) : (rsOf c).ng = adds c := by
  show (rsRun c 1 rs0).ng = adds c
  rw [ng_run]; exact Nat.zero_add _

/-! ## 5. Main theorems -/

/-- Fact 7 representation: every term = `∏_{j < adds c} g_j ^ e_{k,j}` -/
theorem fact7_repr (c : List Op) (k : Nat) :
    getv (vals c) k = mono (adds c) (rsOf c).g ((rsOf c).ex k) := by
  rw [← ng_of c]; exact (inv_of c).repr k

/-- Generators are at least 2 -/
theorem fact7_gen_ge2 (c : List Op) : ∀ i, i < adds c → 2 ≤ (rsOf c).g i := by
  rw [← ng_of c]; exact (inv_of c).gTwo

/-- A generator is determined by its row: `g_i = ∏_{j<i} g_j^{v⁺_ij} + ∏_{j<i} g_j^{v⁻_ij}` -/
theorem fact7_gen_row (c : List Op) : ∀ i, i < adds c →
    (rsOf c).g i = mono i (rsOf c).g ((rsOf c).rp i) + mono i (rsOf c).g ((rsOf c).rn i) := by
  rw [← ng_of c]; exact (inv_of c).gRow

/-- The positive and negative parts of a row do not overlap and vanish for `j ≥ i` -/
theorem fact7_row_support (c : List Op) : ∀ i, i < adds c → ∀ j,
    (rsOf c).rp i j * (rsOf c).rn i j = 0 ∧ (i ≤ j → (rsOf c).rp i j = 0 ∧ (rsOf c).rn i j = 0) := by
  rw [← ng_of c]; exact (inv_of c).rowSupp

/-- Product bound for generators: `4 · ∏_{j<i} g_j^{|v_ij|} ≤ g_i²`, `|v_ij| = v⁺_ij + v⁻_ij` -/
theorem fact7_row_bound (c : List Op) : ∀ i, i < adds c →
    4 * mono i (rsOf c).g (fun j => (rsOf c).rp i j + (rsOf c).rn i j) ≤ (rsOf c).g i * (rsOf c).g i := by
  intro i hi
  rw [mono_add, fact7_gen_row c i hi]
  exact amgm _ _

/-- Rebuilds the generators from the row list -/
def regenG (rp rn : Nat → Nat → Nat) : Nat → Nat → Nat
  | 0 => fun _ => 1
  | n + 1 => updF (regenG rp rn n) n (mono n (regenG rp rn n) (rp n) + mono n (regenG rp rn n) (rn n))

theorem regenG_agree {s : RS} (hrow : ∀ i, i < s.ng → s.g i = mono i s.g (s.rp i) + mono i s.g (s.rn i)) :
    ∀ m, m ≤ s.ng → ∀ j, j < m → regenG s.rp s.rn m j = s.g j
  | 0, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | m + 1, hm, j, hj => by
    have ih := regenG_agree hrow m (Nat.le_of_succ_le hm)
    show updF (regenG s.rp s.rn m) m _ j = s.g j
    cases lt_or_eq_of_le' (Nat.le_of_lt_succ hj) with
    | inl hl => rw [updF_ne _ _ (ne_of_lt' hl)]; exact ih j hl
    | inr he =>
      rw [he, updF_eq, mono_congr ih (fun _ _ => rfl), mono_congr ih (fun _ _ => rfl)]
      exact (hrow m hm).symm

/-- Decoding: the output is determined by the row list `(v⁺, v⁻)` and the last exponent vector alone -/
theorem fact7_decode (c : List Op) :
    out c = mono (adds c) (regenG (rsOf c).rp (rsOf c).rn (adds c)) ((rsOf c).ex c.length) := by
  show getv (vals c) c.length = _
  rw [fact7_repr c c.length]
  apply mono_congr _ (fun _ _ => rfl)
  intro j hj
  have h := (inv_of c).gRow
  rw [ng_of c] at h
  have r := regenG_agree (s := rsOf c) (by rw [ng_of c]; exact h) (adds c) (by rw [ng_of c]; exact Nat.le_refl _) j hj
  exact r.symm

/-- In a pruned chain every generator is at most the output -/
theorem fact7_gen_le_out {c : List Op} (hw : WF c) (hu : usedAll c = true) :
    ∀ i, i < adds c → (rsOf c).g i ≤ out c := by
  intro i hi
  have a := (inv_of c).gIdx i (by rw [ng_of c]; exact hi)
  have hl : (rsOf c).gi i ≤ c.length := by
    have := a.1; rw [vals_length] at this; exact Nat.le_of_lt_succ this
  exact Nat.le_trans a.2 (le_out_of_usedAll hw hu _ hl)

/-- For every valid chain: the generators of the pruned chain lie between 2 and the output, and their number is at most the original number of additions -/
theorem fact7_pruned (c : List Op) (hw : WF c) :
    adds (prune c) ≤ adds c ∧ out (prune c) = out c ∧
    ∀ i, i < adds (prune c) → 2 ≤ (rsOf (prune c)).g i ∧ (rsOf (prune c)).g i ≤ out c := by
  obtain ⟨a, b, c', d, _, _⟩ := prune_spec hw
  refine ⟨d, c', ?_⟩
  intro i hi
  refine ⟨fact7_gen_ge2 _ i hi, ?_⟩
  rw [← c']; exact fact7_gen_le_out a b i hi

end PositiveChain

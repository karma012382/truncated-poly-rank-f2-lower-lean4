/-
  FinSum: finite sums `S`, counts `cnt`, exchange of summation order, change of index.
-/
import TruncPolyF2Lower.Support.IntArith
set_option genInjectivity false
set_option genCtorIdx false
namespace ArithKit

/-! ## 1. Finite integer sums -/

/-- `S n f = f 0 + f 1 + … + f (n-1)` -/
noncomputable def S : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, f => S n f + f n

theorem S_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) : S n f = S n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show S n f + f n = S n g + g n
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem S_eq_zero {n : Nat} {f : Nat → Int} (h : ∀ i, i < n → f i = 0) : S n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show S n f + f n = 0
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n), zadd_zero]

theorem S_add (n : Nat) (f g : Nat → Int) : S n (fun i => f i + g i) = S n f + S n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show S n (fun i => f i + g i) + (f n + g n) = S n f + f n + (S n g + g n)
    rw [ih, zadd_add_add_comm]

theorem S_mul (n : Nat) (c : Int) (f : Nat → Int) : S n (fun i => c * f i) = c * S n f := by
  induction n with
  | zero => exact (zmul_zero c).symm
  | succ n ih =>
    show S n (fun i => c * f i) + c * f n = c * (S n f + f n)
    rw [ih, zmul_add]

theorem S_mul_right (n : Nat) (c : Int) (f : Nat → Int) : S n (fun i => f i * c) = S n f * c := by
  rw [zmul_comm, ← S_mul]; exact S_congr (fun i _ => zmul_comm _ _)

theorem S_sub (n : Nat) (f g : Nat → Int) : S n (fun i => f i - g i) = S n f - S n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show S n (fun i => f i - g i) + (f n - g n) = S n f + f n - (S n g + g n)
    rw [ih]
    exact ring4 (S n f) (S n g) (f n) (g n) (fun a b c d => a - b + (c - d))
      (fun a b c d => a + c - (b + d)) rfl

theorem S_const (n : Nat) (c : Int) : S n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => exact (zzero_mul c).symm
  | succ n ih =>
    show S n (fun _ => c) + c = ((n+1 : Nat) : Int) * c
    rw [ih, Int.natCast_add_one, zadd_mul, Int.one_mul]

/-- Exchange of summation order (double counting) -/
theorem S_swap (m n : Nat) (f : Nat → Nat → Int) :
    S m (fun i => S n (fun j => f i j)) = S n (fun j => S m (fun i => f i j)) := by
  induction m with
  | zero => exact (S_eq_zero (fun _ _ => rfl)).symm
  | succ m ih =>
    show S m (fun i => S n (fun j => f i j)) + S n (fun j => f m j)
      = S n (fun j => S m (fun i => f i j) + f m j)
    rw [ih, S_add]

/-! ## 2. Kronecker delta -/

noncomputable def dl (p q : Nat) : Int := if p = q then 1 else 0

theorem dl_self (p : Nat) : dl p p = 1 := ite_eq_left rfl
theorem dl_ne {p q : Nat} (h : p ≠ q) : dl p q = 0 := ite_eq_right h
theorem dl_comm (p q : Nat) : dl p q = dl q p := by
  by_cases h : p = q
  · rw [h]
  · rw [dl_ne h, dl_ne (fun e => h e.symm)]

theorem S_dl {n p : Nat} (h : p < n) (f : Nat → Int) : S n (fun i => dl p i * f i) = f p := by
  induction n with
  | zero => exact absurd h (Nat.not_lt_zero p)
  | succ n ih =>
    show S n (fun i => dl p i * f i) + dl p n * f n = f p
    cases Nat.lt_succ_iff_lt_or_eq.1 h with
    | inl hlt =>
      rw [ih hlt, dl_ne (Nat.ne_of_lt hlt), zzero_mul, zadd_zero]
    | inr heq =>
      subst heq
      rw [dl_self, Int.one_mul, S_eq_zero, zzero_add]
      intro i hi
      rw [dl_ne (Nat.ne_of_gt hi), zzero_mul]

theorem S_dl_right {n p : Nat} (h : p < n) (f : Nat → Int) :
    S n (fun i => f i * dl i p) = f p := by
  rw [← S_dl h f]; exact S_congr (fun i _ => by rw [zmul_comm, dl_comm])

/-! ## 3. 0/1 indicators and counts -/

noncomputable def ind : Bool → Int
  | true => 1
  | false => 0

theorem ind_and (a b : Bool) : ind (a && b) = ind a * ind b := by cases a <;> cases b <;> rfl
theorem ind_mul_self (a : Bool) : ind a * ind a = ind a := by cases a <;> rfl
theorem ind_not (a : Bool) : ind (!a) = 1 - ind a := by cases a <;> rfl

/-- The number of `i < n` with `f i = true` -/
noncomputable def cnt : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n+1, f => cnt n f + (f n).toNat

theorem ind_toNat (a : Bool) : ((a.toNat : Nat) : Int) = ind a := by cases a <;> rfl

theorem cnt_S (n : Nat) (f : Nat → Bool) : ((cnt n f : Nat) : Int) = S n (fun i => ind (f i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show ((cnt n f + (f n).toNat : Nat) : Int) = S n (fun i => ind (f i)) + ind (f n)
    rw [Int.natCast_add, ih, ind_toNat]

theorem cnt_congr {n : Nat} {f g : Nat → Bool} (h : ∀ i, i < n → f i = g i) :
    cnt n f = cnt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show cnt n f + (f n).toNat = cnt n g + (g n).toNat
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem cnt_eq_zero {n : Nat} {f : Nat → Bool} (h : ∀ i, i < n → f i = false) : cnt n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show cnt n f + (f n).toNat = 0
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]; rfl

theorem cnt_all {n : Nat} {f : Nat → Bool} (h : ∀ i, i < n → f i = true) : cnt n f = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show cnt n f + (f n).toNat = n+1
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]; rfl

theorem cnt_mono {n : Nat} {f g : Nat → Bool} (h : ∀ i, i < n → f i = true → g i = true) :
    cnt n f ≤ cnt n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    show cnt n f + (f n).toNat ≤ cnt n g + (g n).toNat
    apply Nat.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi)))
    have hn := h n (Nat.lt_succ_self n)
    cases hf : f n with
    | false => exact Nat.zero_le _
    | true => rw [hn hf]; exact Nat.le_refl _

theorem cnt_le (n : Nat) (f : Nat → Bool) : cnt n f ≤ n := by
  have h := cnt_mono (n := n) (f := f) (g := fun _ => true) (fun _ _ _ => rfl)
  rw [cnt_all (fun _ _ => rfl)] at h; exact h

theorem cnt_not (n : Nat) (f : Nat → Bool) : cnt n (fun i => !f i) + cnt n f = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show cnt n (fun i => !f i) + (!f n).toNat + (cnt n f + (f n).toNat) = n+1
    rw [Nat.add_add_add_comm, ih]
    cases f n <;> rfl

theorem cnt_pos {n i : Nat} {f : Nat → Bool} (hi : i < n) (h : f i = true) : 0 < cnt n f := by
  induction n with
  | zero => exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    show 0 < cnt n f + (f n).toNat
    cases Nat.lt_succ_iff_lt_or_eq.1 hi with
    | inl hlt => exact Nat.add_pos_left (ih hlt) _
    | inr heq => rw [← heq, h]; exact Nat.succ_pos _

theorem exists_of_cnt_pos {n : Nat} {f : Nat → Bool} (h : 0 < cnt n f) :
    ∃ i, i < n ∧ f i = true := by
  induction n with
  | zero => exact absurd h (Nat.lt_irrefl 0)
  | succ n ih =>
    cases hf : f n with
    | true => exact ⟨n, Nat.lt_succ_self n, hf⟩
    | false =>
      have h' : 0 < cnt n f + (f n).toNat := h
      rw [hf] at h'
      obtain ⟨i, hi, hfi⟩ := ih h'
      exact ⟨i, Nat.lt_succ_of_lt hi, hfi⟩

theorem all_false_of_cnt_zero {n : Nat} {f : Nat → Bool} (h : cnt n f = 0) :
    ∀ i, i < n → f i = false := by
  intro i hi
  cases hf : f i with
  | false => rfl
  | true => have := cnt_pos hi hf; rw [h] at this; exact absurd this (Nat.lt_irrefl 0)

/-- On a finite range, existence is decidable without excluded middle. -/
theorem search (n : Nat) (f : Nat → Bool) :
    (∃ i, i < n ∧ f i = true) ∨ (∀ i, i < n → f i = false) := by
  cases Nat.eq_zero_or_pos (cnt n f) with
  | inl h => exact Or.inr (all_false_of_cnt_zero h)
  | inr h => exact Or.inl (exists_of_cnt_pos h)

/-- A count equal to 1 means that exactly one element exists. -/
theorem cnt_eq_one_iff {n : Nat} {f : Nat → Bool} :
    cnt n f = 1 ↔ ∃ i, i < n ∧ f i = true ∧ ∀ j, j < n → f j = true → j = i := by
  constructor
  · intro h
    induction n with
    | zero => exact nomatch h
    | succ n ih =>
      have h' : cnt n f + (f n).toNat = 1 := h
      cases hf : f n with
      | true =>
        rw [hf] at h'
        have h0 : cnt n f = 0 := Nat.succ.inj h'
        refine ⟨n, Nat.lt_succ_self n, hf, fun j hj hfj => ?_⟩
        cases Nat.lt_succ_iff_lt_or_eq.1 hj with
        | inl hlt =>
          rw [all_false_of_cnt_zero h0 j hlt] at hfj; exact nomatch hfj
        | inr heq => exact heq
      | false =>
        rw [hf] at h'
        obtain ⟨i, hi, hfi, huniq⟩ := ih h'
        refine ⟨i, Nat.lt_succ_of_lt hi, hfi, fun j hj hfj => ?_⟩
        cases Nat.lt_succ_iff_lt_or_eq.1 hj with
        | inl hlt => exact huniq j hlt hfj
        | inr heq => rw [heq, hf] at hfj; exact nomatch hfj
  · intro ⟨i, hi, hfi, huniq⟩
    apply zcast_inj
    rw [cnt_S]
    have e : S n (fun j => ind (f j)) = S n (fun j => dl i j * 1) := by
      apply S_congr
      intro j hj
      by_cases hij : i = j
      · rw [← hij, hfi, dl_self]; rfl
      · rw [dl_ne hij]
        cases hfj : f j with
        | false => rfl
        | true => exact absurd (huniq j hj hfj).symm hij
    rw [e, S_dl hi (fun _ => 1)]; rfl

/-- Removing one element lowers the count by at most 1. -/
theorem cnt_erase (n x : Nat) (f : Nat → Bool) :
    cnt n f ≤ cnt n (fun i => f i && !(Nat.beq i x)) + 1 := by
  induction n with
  | zero => exact Nat.zero_le 1
  | succ n ih =>
    show cnt n f + (f n).toNat
      ≤ cnt n (fun i => f i && !(Nat.beq i x)) + (f n && !(Nat.beq n x)).toNat + 1
    cases hb : Nat.beq n x with
    | false =>
      have e : (f n && !false) = f n := by cases f n <;> rfl
      rw [e, Nat.add_right_comm]
      exact Nat.add_le_add_right ih _
    | true =>
      have hnx : n = x := nbeq_eq hb
      have e : cnt n (fun i => f i && !(Nat.beq i x)) = cnt n f := by
        apply cnt_congr
        intro i hi
        cases hix : Nat.beq i x with
        | true => rw [nbeq_eq hix, ← hnx] at hi; exact absurd hi (Nat.lt_irrefl _)
        | false => show (f i && true) = f i; cases f i <;> rfl
      have e2 : (f n && !true) = false := by cases f n <;> rfl
      rw [e, e2]
      apply Nat.add_le_add_left
      cases f n <;> decide

theorem nbeq_refl : ∀ i : Nat, Nat.beq i i = true
  | 0 => rfl
  | i+1 => nbeq_refl i

theorem beq_ne {i x : Nat} (h : (!(Nat.beq i x)) = true) : i ≠ x := by
  intro e; rw [e, nbeq_refl] at h; exact nomatch h

theorem band_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | true => rfl
  | false => exact nomatch h

theorem band_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | true => exact h
  | false => exact nomatch h

theorem band_intro {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  rw [ha, hb]; rfl

/-- If the count exceeds the contribution of `x`, an element other than `x` exists. -/
theorem exists_avoid1 {n : Nat} {f : Nat → Bool} (h : 2 ≤ cnt n f) (x : Nat) :
    ∃ a, a < n ∧ f a = true ∧ a ≠ x := by
  have h1 := Nat.le_trans h (cnt_erase n x f)
  obtain ⟨a, ha, hfa⟩ := exists_of_cnt_pos (Nat.le_of_succ_le_succ h1)
  exact ⟨a, ha, band_left hfa, beq_ne (band_right hfa)⟩

theorem exists_avoid2 {n : Nat} {f : Nat → Bool} (h : 3 ≤ cnt n f) (x y : Nat) :
    ∃ a, a < n ∧ f a = true ∧ a ≠ x ∧ a ≠ y := by
  have h1 := Nat.le_trans h (cnt_erase n x f)
  obtain ⟨a, ha, hfa, hay⟩ := exists_avoid1 (Nat.le_of_succ_le_succ h1) y
  exact ⟨a, ha, band_left hfa, beq_ne (band_right hfa), hay⟩

/-! ## 4. Skipping one index -/

/-- The increasing index map that skips `p` -/
noncomputable def skip (p i : Nat) : Nat := if i < p then i else i+1
noncomputable def unskip (p q : Nat) : Nat := if q < p then q else q-1

theorem skip_of_lt {p i : Nat} (h : i < p) : skip p i = i := ite_eq_left h
theorem skip_of_ge {p i : Nat} (h : p ≤ i) : skip p i = i+1 := ite_eq_right (Nat.not_lt_of_le h)

theorem skip_ne (p i : Nat) : skip p i ≠ p := by
  by_cases h : i < p
  · rw [skip_of_lt h]; exact Nat.ne_of_lt h
  · rw [skip_of_ge (Nat.le_of_not_lt h)]
    exact Nat.ne_of_gt (Nat.lt_succ_of_le (Nat.le_of_not_lt h))

theorem skip_lt {p i n : Nat} (h : i < n) : skip p i < n+1 := by
  by_cases h' : i < p
  · rw [skip_of_lt h']; exact Nat.lt_succ_of_lt h
  · rw [skip_of_ge (Nat.le_of_not_lt h')]; exact Nat.succ_lt_succ h

theorem unskip_skip (p i : Nat) : unskip p (skip p i) = i := by
  by_cases h : i < p
  · rw [skip_of_lt h]; exact ite_eq_left h
  · have h' := Nat.le_of_not_lt h
    rw [skip_of_ge h']
    exact ite_eq_right (Nat.not_lt_of_le (Nat.le_succ_of_le h'))

theorem skip_unskip {p q : Nat} (h : q ≠ p) : skip p (unskip p q) = q := by
  by_cases hq : q < p
  · have : unskip p q = q := ite_eq_left hq
    rw [this, skip_of_lt hq]
  · have : unskip p q = q-1 := ite_eq_right hq
    have hlt : p < q := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hq) (fun e => h e.symm)
    rw [this, skip_of_ge (Nat.le_sub_one_of_lt hlt)]
    exact Nat.sub_one_add_one_eq_of_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt)

theorem unskip_lt {p q n : Nat} (hp : p < n+1) (hq : q < n+1) (h : q ≠ p) : unskip p q < n := by
  by_cases hq' : q < p
  · have : unskip p q = q := ite_eq_left hq'
    rw [this]; exact Nat.lt_of_lt_of_le hq' (Nat.le_of_lt_succ hp)
  · have : unskip p q = q-1 := ite_eq_right hq'
    have hlt : p < q := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hq') (fun e => h e.symm)
    rw [this]
    have h0 : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
    exact Nat.lt_of_succ_lt_succ (by rw [← Nat.add_one, Nat.sub_one_add_one_eq_of_pos h0]; exact hq)

theorem skip_inj {p i j : Nat} (h : skip p i = skip p j) : i = j := by
  rw [← unskip_skip p i, h, unskip_skip]

theorem S_skip {n p : Nat} (h : p < n+1) (f : Nat → Int) :
    S (n+1) f = S n (fun i => f (skip p i)) + f p := by
  induction n with
  | zero =>
    have : p = 0 := Nat.le_antisymm (Nat.le_of_lt_succ h) (Nat.zero_le p)
    rw [this]; rfl
  | succ n ih =>
    cases Nat.lt_succ_iff_lt_or_eq.1 h with
    | inr heq =>
      subst heq
      show S (n+1) f + f (n+1) = _
      rw [S_congr (fun i hi => congrArg f (skip_of_lt hi).symm)]
    | inl hlt =>
      show S (n+1) f + f (n+1) = S n (fun i => f (skip p i)) + f (skip p n) + f p
      rw [ih hlt, skip_of_ge (Nat.le_of_lt_succ hlt), zadd_assoc, zadd_assoc, zadd_comm (f p)]

theorem cnt_skip {n p : Nat} (h : p < n+1) (f : Nat → Bool) :
    cnt (n+1) f = cnt n (fun i => f (skip p i)) + (f p).toNat := by
  apply zcast_inj
  rw [Int.natCast_add, cnt_S, cnt_S, ind_toNat, S_skip h (fun i => ind (f i))]

/-! ## 5. Enumerating a subset -/

/-- The `i`-th element, in increasing order, of the `i < n` with `f i = true` -/
noncomputable def enum : Nat → (Nat → Bool) → Nat → Nat
  | 0, _, i => i
  | n+1, f, i => if i < cnt n f then enum n f i else n

theorem enum_succ_lt {n i : Nat} {f : Nat → Bool} (h : i < cnt n f) :
    enum (n+1) f i = enum n f i := ite_eq_left h
theorem enum_succ_ge {n i : Nat} {f : Nat → Bool} (h : cnt n f ≤ i) :
    enum (n+1) f i = n := ite_eq_right (Nat.not_lt_of_le h)

theorem enum_spec {n i : Nat} {f : Nat → Bool} (h : i < cnt n f) :
    enum n f i < n ∧ f (enum n f i) = true := by
  induction n with
  | zero => exact absurd h (Nat.not_lt_zero i)
  | succ n ih =>
    by_cases hi : i < cnt n f
    · rw [enum_succ_lt hi]
      exact ⟨Nat.lt_succ_of_lt (ih hi).1, (ih hi).2⟩
    · rw [enum_succ_ge (Nat.le_of_not_lt hi)]
      refine ⟨Nat.lt_succ_self n, ?_⟩
      cases hf : f n with
      | true => rfl
      | false =>
        have h' : i < cnt n f + (f n).toNat := h
        rw [hf] at h'; exact absurd h' hi

theorem enum_inj {n i j : Nat} {f : Nat → Bool} (hi : i < cnt n f) (hj : j < cnt n f)
    (h : enum n f i = enum n f j) : i = j := by
  induction n with
  | zero => exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    have last : ∀ {i : Nat}, i < cnt (n+1) f → ¬ i < cnt n f → i = cnt n f := by
      intro i hi hi'
      have h' : i < cnt n f + (f n).toNat := hi
      apply Nat.le_antisymm _ (Nat.le_of_not_lt hi')
      cases hf : f n with
      | true => rw [hf] at h'; exact Nat.le_of_lt_succ h'
      | false => rw [hf] at h'; exact absurd h' hi'
    by_cases hi' : i < cnt n f
    · by_cases hj' : j < cnt n f
      · rw [enum_succ_lt hi', enum_succ_lt hj'] at h; exact ih hi' hj' h
      · rw [enum_succ_lt hi', enum_succ_ge (Nat.le_of_not_lt hj')] at h
        exact absurd h (Nat.ne_of_lt (enum_spec hi').1)
    · by_cases hj' : j < cnt n f
      · rw [enum_succ_lt hj', enum_succ_ge (Nat.le_of_not_lt hi')] at h
        exact absurd h.symm (Nat.ne_of_lt (enum_spec hj').1)
      · rw [last hi hi', last hj hj']

/-- Sum over the enumeration = sum over the subset -/
theorem S_enum (n : Nat) (f : Nat → Bool) (g : Nat → Int) :
    S (cnt n f) (fun i => g (enum n f i)) = S n (fun i => ind (f i) * g i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show S (cnt n f + (f n).toNat) (fun i => g (enum (n+1) f i))
      = S n (fun i => ind (f i) * g i) + ind (f n) * g n
    have e : S (cnt n f) (fun i => g (enum (n+1) f i)) = S n (fun i => ind (f i) * g i) := by
      rw [← ih]; exact S_congr (fun i hi => by rw [enum_succ_lt hi])
    cases hf : f n with
    | true =>
      show S (cnt n f) (fun i => g (enum (n+1) f i)) + g (enum (n+1) f (cnt n f))
        = S n (fun i => ind (f i) * g i) + 1 * g n
      rw [e, enum_succ_ge (Nat.le_refl _), Int.one_mul]
    | false =>
      show S (cnt n f) (fun i => g (enum (n+1) f i)) = S n (fun i => ind (f i) * g i) + 0 * g n
      rw [e, zzero_mul, zadd_zero]

theorem cnt_enum (n : Nat) (f g : Nat → Bool) :
    cnt (cnt n f) (fun i => g (enum n f i)) = cnt n (fun i => f i && g i) := by
  apply zcast_inj
  rw [cnt_S, cnt_S, S_enum n f (fun i => ind (g i))]
  exact S_congr (fun i _ => (ind_and _ _).symm)

theorem enum_surj {n p : Nat} {f : Nat → Bool} (hp : p < n) (hf : f p = true) :
    ∃ i, i < cnt n f ∧ enum n f i = p := by
  have h : 0 < cnt (cnt n f) (fun i => Nat.beq (enum n f i) p) := by
    rw [cnt_enum n f (fun i => Nat.beq i p)]
    exact cnt_pos hp (band_intro hf (nbeq_refl p))
  obtain ⟨i, hi, hb⟩ := exists_of_cnt_pos h
  exact ⟨i, hi, nbeq_eq hb⟩

/-! ## 6. A vanishing sum of squares has vanishing terms -/

/-- If `Σ w_i x_i² + l X² = 0` and `w_i > 0`, then every `x_i = 0` -/
theorem S_pos_def {n : Nat} {w : Nat → Nat} {x : Nat → Int} (hw : ∀ i, i < n → 0 < w i)
    (l : Nat) (X : Int)
    (h : S n (fun i => (w i : Int) * (x i * x i)) + (l : Int) * (X * X) = 0) :
    ∀ i, i < n → x i = 0 := by
  have key : ∃ m : Nat, S n (fun i => (w i : Int) * (x i * x i)) = (m : Int) ∧
      (m = 0 → ∀ i, i < n → x i = 0) := by
    clear h
    induction n with
    | zero => exact ⟨0, rfl, fun _ i hi => absurd hi (Nat.not_lt_zero i)⟩
    | succ n ih =>
      obtain ⟨m, hm, hz⟩ := ih (fun i hi => hw i (Nat.lt_succ_of_lt hi))
      obtain ⟨s, hs, hsz⟩ := zsq_nat (x n)
      refine ⟨m + w n * s, ?_, ?_⟩
      · show S n (fun i => (w i : Int) * (x i * x i)) + (w n : Int) * (x n * x n) = _
        rw [hm, hs, Int.natCast_add, Int.natCast_mul]
      · intro h0 i hi
        have h1 := Nat.add_eq_zero_iff.1 h0
        cases Nat.lt_succ_iff_lt_or_eq.1 hi with
        | inl hlt => exact hz h1.1 i hlt
        | inr heq =>
          rw [heq]; apply hsz
          cases Nat.mul_eq_zero.1 h1.2 with
          | inl hwn =>
            have := hw n (Nat.lt_succ_self n); rw [hwn] at this
            exact absurd this (Nat.lt_irrefl 0)
          | inr hs0 => exact hs0
  obtain ⟨m, hm, hz⟩ := key
  obtain ⟨t, ht, _⟩ := zsq_nat X
  rw [hm, ht, ← Int.natCast_mul, ← Int.natCast_add] at h
  exact hz (Nat.add_eq_zero_iff.1 (zcast_inj h)).1

theorem S_sq_zero {n : Nat} {x : Nat → Int} (h : S n (fun i => x i * x i) = 0) :
    ∀ i, i < n → x i = 0 := by
  apply S_pos_def (w := fun _ => 1) (fun _ _ => Nat.succ_pos 0) 0 0
  show S n (fun i => 1 * (x i * x i)) + 0 * (0 * 0) = 0
  rw [zzero_mul, zadd_zero, ← h]
  exact S_congr (fun i _ => Int.one_mul _)

/-! ## 7. Splitting ranges, sums of point indicators -/

theorem S_split (m k : Nat) (f : Nat → Int) :
    S (m + k) f = S m f + S k (fun i => f (m + i)) := by
  induction k with
  | zero => exact (zadd_zero _).symm
  | succ k ih =>
    show S (m+k) f + f (m+k) = S m f + (S k (fun i => f (m+i)) + f (m+k))
    rw [ih, zadd_assoc]

theorem S_beq {n r : Nat} (hr : r < n) (g : Nat → Int) :
    S n (fun y => ind (Nat.beq r y) * g y) = g r := by
  rw [← S_dl hr g]
  apply S_congr
  intro y _
  by_cases e : r = y
  · rw [← e, nbeq_refl, dl_self]; rfl
  · cases h : Nat.beq r y with
    | true => exact absurd (nbeq_eq h) e
    | false => rw [dl_ne e]; rfl

theorem S_beq_one {n r : Nat} (hr : r < n) : S n (fun y => ind (Nat.beq r y)) = 1 := by
  rw [← S_beq hr (fun _ => 1)]; exact S_congr (fun y _ => (zmul_one _).symm)

/-- If `q` numbers in {0,1} sum to `q`, all of them are 1. -/
theorem all_one_of_sum {n : Nat} {f : Nat → Nat} (hf : ∀ i, i < n → f i ≤ 1)
    (h : S n (fun i => (f i : Int)) = n) : ∀ i, i < n → f i = 1 := by
  have h1 : S n (fun i => (1 - (f i : Int)) * (1 - (f i : Int))) = 0 := by
    have e : S n (fun i => (1 - (f i : Int)) * (1 - (f i : Int))) = S n (fun i => 1 - (f i : Int)) := by
      apply S_congr
      intro i hi
      cases Nat.lt_or_eq_of_le (hf i hi) with
      | inl e => rw [Nat.le_antisymm (Nat.le_of_lt_succ e) (Nat.zero_le _)]; rfl
      | inr e => rw [e]; rfl
    rw [e, S_sub, S_const, zmul_one, h, zsub_self]
  intro i hi
  exact (zcast_inj (zeq_of_sub (S_sq_zero h1 i hi))).symm

/-- Pigeonhole principle: an injective map from `{0..a-1}` to `{0..b-1}` forces `a ≤ b` -/
theorem pigeon {a b : Nat} (g : Nat → Nat) (hg : ∀ i, i < a → g i < b)
    (inj : ∀ i j, i < a → j < a → g i = g j → i = j) : a ≤ b := by
  have h1 : cnt b (fun j => Nat.beq (cnt a (fun i => Nat.beq (g i) j)) 1) = a := by
    apply zcast_inj
    have e : ∀ j, j < b → ind (Nat.beq (cnt a (fun i => Nat.beq (g i) j)) 1)
        = S a (fun i => ind (Nat.beq (g i) j)) := by
      intro j _
      rw [← cnt_S]
      cases Nat.lt_or_ge (cnt a (fun i => Nat.beq (g i) j)) 2 with
      | inl h =>
        cases Nat.lt_succ_iff_lt_or_eq.1 h with
        | inl h' => rw [Nat.le_antisymm (Nat.le_of_lt_succ h') (Nat.zero_le _)]; rfl
        | inr h' => rw [h']; rfl
      | inr h =>
        obtain ⟨i, hi, ei, _⟩ := exists_avoid1 h 0
        obtain ⟨i', hi', ei', hne⟩ := exists_avoid1 h i
        exact absurd (inj i' i hi' hi ((nbeq_eq ei').trans (nbeq_eq ei).symm)) hne
    rw [cnt_S, S_congr e, S_swap, S_congr (fun i hi => S_beq_one (hg i hi)), S_const, zmul_one]
  rw [← h1]; exact cnt_le _ _

end ArithKit

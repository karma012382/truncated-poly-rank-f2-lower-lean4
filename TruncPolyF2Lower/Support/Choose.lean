import TruncPolyF2Lower.Support.NatArith
/-!
# Choose: binomial coefficients, factorials, partial sums of binomial coefficients
-/

namespace NatKit

/-- Binomial coefficient `C(n, k)` (Pascal recursion) -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- Factorial `n!` -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- `f 0 + f 1 + ... + f d` -/
def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | d + 1 => sumTo f d + f (d + 1)

/-- `C(n,0) + C(n,1) + ... + C(n,d)` -/
def sumChoose (n d : Nat) : Nat := sumTo (choose n) d

theorem choose_zero (n : Nat) : choose n 0 = 1 := by cases n <;> rfl

theorem choose_zero_succ (k : Nat) : choose 0 (k + 1) = 0 := rfl

theorem choose_succ (n k : Nat) : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl

theorem choose_eq_zero : ∀ {n k : Nat}, n < k → choose n k = 0
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by
    have h' : n < k := Nat.lt_of_succ_lt_succ h
    rw [choose_succ, choose_eq_zero h', choose_eq_zero (Nat.lt_succ_of_lt h')]

theorem choose_self : ∀ n : Nat, choose n n = 1
  | 0 => rfl
  | n + 1 => by rw [choose_succ, choose_self n, choose_eq_zero (Nat.lt_succ_self n)]

theorem choose_pos : ∀ {n k : Nat}, k ≤ n → 0 < choose n k
  | n, 0, _ => by rw [choose_zero]; exact Nat.zero_lt_one
  | 0, k + 1, h => absurd h (Nat.not_succ_le_zero k)
  | n + 1, k + 1, h => by
    rw [choose_succ]
    exact Nat.add_pos_left (choose_pos (Nat.le_of_succ_le_succ h)) _

theorem choose_one : ∀ n : Nat, choose n 1 = n
  | 0 => rfl
  | n + 1 => by rw [choose_succ, choose_zero, choose_one n, Nat.add_comm]

theorem choose_le_succ (n k : Nat) : choose n k ≤ choose (n + 1) k := by
  cases k with
  | zero => rw [choose_zero, choose_zero]; exact Nat.le_refl 1
  | succ k => rw [choose_succ]; exact Nat.le_add_left _ _

theorem choose_mono_left {n m : Nat} (k : Nat) (h : n ≤ m) : choose n k ≤ choose m k := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (choose_le_succ _ k)

/-- `2·C(n+1, 2) = (n+1)·n` -/
theorem two_choose_two (n : Nat) : 2 * choose (n + 1) 2 = (n + 1) * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [choose_succ, choose_one, Nat.mul_add, ih]
    nring [n]

theorem fact_pos : ∀ n : Nat, 0 < fact n
  | 0 => Nat.zero_lt_one
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

theorem choose_mul_fact_step (n k : Nat)
    (h1 : choose (n + 1 + k) k * (fact k * fact (n + 1)) = fact (n + 1 + k))
    (h2 : choose (n + (k + 1)) (k + 1) * (fact (k + 1) * fact n) = fact (n + (k + 1))) :
    choose (n + 1 + (k + 1)) (k + 1) * (fact (k + 1) * fact (n + 1)) = fact (n + 1 + (k + 1)) := by
  have e : n + (k + 1) = n + 1 + k := by nring [n, k]
  rw [e] at h2
  show (choose (n + 1 + k) k + choose (n + 1 + k) (k + 1)) * (fact (k + 1) * fact (n + 1))
    = (n + 1 + k + 1) * fact (n + 1 + k)
  have f1 : fact (k + 1) = (k + 1) * fact k := rfl
  have f2 : fact (n + 1) = (n + 1) * fact n := rfl
  have a1 : choose (n + 1 + k) k * (fact (k + 1) * fact (n + 1))
      = (k + 1) * fact (n + 1 + k) := by
    rw [← h1, f1]
    nring [choose (n + 1 + k) k, fact k, fact (n + 1), k]
  have a2 : choose (n + 1 + k) (k + 1) * (fact (k + 1) * fact (n + 1))
      = (n + 1) * fact (n + 1 + k) := by
    rw [← h2, f2]
    nring [choose (n + 1 + k) (k + 1), fact (k + 1), fact n, n]
  rw [add_mul, a1, a2]
  nring [n, k, fact (n + 1 + k)]

/-- The recursively defined `choose` agrees with the factorial formula: `C(n+k,k)·k!·n! = (n+k)!` -/
theorem choose_mul_fact (n k : Nat) :
    choose (n + k) k * (fact k * fact n) = fact (n + k) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [Nat.zero_add, choose_self]
      show 1 * (fact (k + 1) * 1) = fact (k + 1)
      rw [Nat.one_mul, Nat.mul_one]
  | succ n ihn =>
    induction k with
    | zero =>
      show choose (n + 1) 0 * (1 * fact (n + 1)) = fact (n + 1)
      rw [choose_zero, Nat.one_mul, Nat.one_mul]
    | succ k ihk => exact choose_mul_fact_step n k ihk (ihn (k + 1))

theorem sumTo_succ (f : Nat → Nat) (d : Nat) : sumTo f (d + 1) = sumTo f d + f (d + 1) := rfl

theorem sumChoose_succ (n d : Nat) : sumChoose n (d + 1) = sumChoose n d + choose n (d + 1) := rfl

theorem sumChoose_zero (n : Nat) : sumChoose n 0 = 1 := choose_zero n

/-- Pascal recursion for the partial sums -/
theorem sumChoose_pascal (n d : Nat) :
    sumChoose (n + 1) (d + 1) = sumChoose n d + sumChoose n (d + 1) := by
  induction d with
  | zero =>
    show choose (n + 1) 0 + choose (n + 1) 1 = choose n 0 + (choose n 0 + choose n 1)
    rw [choose_zero, choose_zero, choose_succ, choose_zero]
  | succ d ih =>
    rw [sumChoose_succ, ih, choose_succ, sumChoose_succ n (d + 1), sumChoose_succ n d]
    nring [sumChoose n d, choose n (d + 1), choose n (d + 1 + 1)]

/-- If `d ≥ n`, the partial sum is `2^n` -/
theorem sumChoose_full (n : Nat) : ∀ e : Nat, sumChoose n (n + e) = 2 ^ n := by
  induction n with
  | zero =>
    intro e
    induction e with
    | zero => rfl
    | succ e ih =>
      show sumChoose 0 (0 + e) + choose 0 (0 + e + 1) = 1
      rw [ih]; rfl
  | succ n ih =>
    intro e
    have h : n + 1 + e = (n + e) + 1 := by nring [n, e]
    have h2 : n + e + 1 = n + (e + 1) := rfl
    rw [h, sumChoose_pascal, ih e, h2, ih (e + 1), Nat.pow_succ, Nat.mul_two]

theorem sumTo_le_succ (f : Nat → Nat) (d : Nat) : sumTo f d ≤ sumTo f (d + 1) :=
  Nat.le_add_right _ _

theorem sumTo_mono (f : Nat → Nat) {d e : Nat} (h : d ≤ e) : sumTo f d ≤ sumTo f e := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (sumTo_le_succ f _)

end NatKit

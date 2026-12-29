/-
  ChainCount: finite core inequalities of a counting argument (support library).

  * Small-column / big-row split: for a pattern (small column = true), `pairSum`, which adds for each big row
    the number of preceding small columns, is at most `s·(u−s)`, so `4·pairSum ≤ u²`.
  * ℓ¹ balls: the list `ballL d T` of integer vectors of dimension `d` and radius `T` contains all of them
    (`ballL_complete`), and its length is at most `2^d · C(T+d, d)` (`ball_le`; signs, weak compositions,
    hockey-stick identity).
  * Central binomial coefficients: `(n+1)·C(2n+2,n+1) = 2(2n+1)·C(2n,n)`, `4^n ≤ (2n+1)·C(2n,n)`, `C(2n,n) ≤ 4^n`.
  * Primes: Euclid's lemma; a prime `n < p ≤ 2n` divides `C(2n,n)`; `∏_{n<p≤2n} p ∣ C(2n,n)`, hence
    `∏_{n<p≤2n} p ≤ C(2n,n) ≤ 4^n`; dyadic accumulation `∏_{p≤2^k} p ≤ 4^{2^k}`.
  * Rounding term `⌊2x/m⌋ − 2⌊x/m⌋ ∈ {0,1}` (from uniqueness of the quotient).
  Axiom-free.
-/
import TruncPolyF2Lower.Support.ChainRows
import TruncPolyF2Lower.Support.Choose
set_option genInjectivity false
set_option genCtorIdx false

namespace PositiveChain

open ArithKit (nbeq_refl nbeq_eq band_left band_right band_intro nsub_add_cancel nadd_sub_cancel)
open NatKit (choose fact choose_mul_fact choose_succ choose_zero fact_pos)

/-! ## 1. Small-column / big-row split -/

/-- Number of small columns (true) -/
def smallCnt : List Bool → Nat
  | [] => 0
  | b :: P => bif b then smallCnt P + 1 else smallCnt P

/-- Number of big rows (false) -/
def largeCnt : List Bool → Nat
  | [] => 0
  | b :: P => bif b then largeCnt P else largeCnt P + 1

theorem small_add_large : ∀ P : List Bool, smallCnt P + largeCnt P = P.length
  | [] => rfl
  | b :: P => by
    have ih := small_add_large P
    show (bif b then smallCnt P + 1 else smallCnt P) + (bif b then largeCnt P else largeCnt P + 1) = P.length + 1
    cases b with
    | true => show smallCnt P + 1 + largeCnt P = P.length + 1; rw [← ih]; nring [smallCnt P, largeCnt P]
    | false => show smallCnt P + (largeCnt P + 1) = P.length + 1; rw [← ih]; nring [smallCnt P, largeCnt P]

/-- Adds, for every big row, the number of small columns (the first `s` plus those seen so far) -/
def pairSumAux : List Bool → Nat → Nat
  | [], _ => 0
  | b :: P, s => bif b then pairSumAux P (s + 1) else s + pairSumAux P s

def pairSum (P : List Bool) : Nat := pairSumAux P 0

theorem pairSumAux_le : ∀ (P : List Bool) (s : Nat), pairSumAux P s ≤ (s + smallCnt P) * largeCnt P
  | [], _ => Nat.zero_le _
  | b :: P, s => by
    have ih0 := pairSumAux_le P s
    have ih1 := pairSumAux_le P (s + 1)
    show (bif b then pairSumAux P (s + 1) else s + pairSumAux P s)
      ≤ (s + (bif b then smallCnt P + 1 else smallCnt P)) * (bif b then largeCnt P else largeCnt P + 1)
    cases b with
    | true =>
      show pairSumAux P (s + 1) ≤ (s + (smallCnt P + 1)) * largeCnt P
      have e : s + (smallCnt P + 1) = s + 1 + smallCnt P := by nring [s, smallCnt P]
      rw [e]; exact ih1
    | false =>
      show s + pairSumAux P s ≤ (s + smallCnt P) * (largeCnt P + 1)
      lin [s, smallCnt P, largeCnt P, pairSumAux P s] using ih0

/-- `pairSum P ≤ s·(u−s)`: at most (small columns) × (big rows) -/
theorem pairSum_le (P : List Bool) : pairSum P ≤ smallCnt P * largeCnt P := by
  have h := pairSumAux_le P 0
  rw [Nat.zero_add] at h; exact h

/-- `4·pairSum ≤ u²` -/
theorem pairSum_quarter (P : List Bool) : 4 * pairSum P ≤ P.length * P.length := by
  rw [← small_add_large P]
  exact Nat.le_trans (Nat.mul_le_mul_left 4 (pairSum_le P)) (amgm _ _)

/-- If `s ≤ u`, then `4 s (u − s) ≤ u²` -/
theorem four_s_us (s u : Nat) (h : s ≤ u) : 4 * (s * (u - s)) ≤ u * u := by
  have e : s + (u - s) = u := by rw [Nat.add_comm]; exact nsub_add_cancel h
  have := amgm s (u - s)
  rw [e] at this; exact this

/-! ## 2. Integer vectors in an ℓ¹ ball -/

/-- `f 0 + … + f (T-1)` -/
def sumF (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | T + 1 => sumF f T + f T

/-- Number of `d`-dimensional integer vectors of ℓ¹ radius `T` (last coordinate `a`: `a = 0`, or `|a| = k ≥ 1` with two signs) -/
def ball : Nat → Nat → Nat
  | 0, _ => 1
  | d + 1, T => ball d T + 2 * sumF (ball d) T

/-- ℓ¹ norm -/
def l1 : List Int → Nat
  | [] => 0
  | x :: v => x.natAbs + l1 v

def consAll (x : Int) : List (List Int) → List (List Int)
  | [] => []
  | v :: L => (x :: v) :: consAll x L

def app : List (List Int) → List (List Int) → List (List Int)
  | [], M => M
  | v :: L, M => v :: app L M

/-- First coordinate `±(k+1)` (`k < T`) with remaining radius `T − (k+1)` -/
def shellL (B : Nat → List (List Int)) (T : Nat) : Nat → List (List Int)
  | 0 => []
  | k + 1 => app (shellL B T k) (app (consAll (Int.ofNat (k + 1)) (B (T - (k + 1))))
      (consAll (Int.negSucc k) (B (T - (k + 1)))))

/-- Vector list -/
def ballL : Nat → Nat → List (List Int)
  | 0, _ => [[]]
  | d + 1, T => app (consAll 0 (ballL d T)) (shellL (ballL d) T T)

theorem app_length : ∀ L M : List (List Int), (app L M).length = L.length + M.length
  | [], M => (Nat.zero_add _).symm
  | _ :: L, M => by
    show (app L M).length + 1 = L.length + 1 + M.length
    rw [app_length L M]; nring [L.length, M.length]

theorem consAll_length (x : Int) : ∀ L : List (List Int), (consAll x L).length = L.length
  | [] => rfl
  | _ :: L => by show (consAll x L).length + 1 = L.length + 1; rw [consAll_length x L]

theorem mem_app_left {v : List Int} : ∀ {L : List (List Int)} (M : List (List Int)), v ∈ L → v ∈ app L M
  | [], _, h => nomatch h
  | _ :: L, M, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (mem_app_left M h')

theorem mem_app_right {v : List Int} : ∀ (L : List (List Int)) {M : List (List Int)}, v ∈ M → v ∈ app L M
  | [], _, h => h
  | _ :: L, _, h => List.Mem.tail _ (mem_app_right L h)

theorem mem_consAll {x : Int} {v : List Int} : ∀ {L : List (List Int)}, v ∈ L → (x :: v) ∈ consAll x L
  | [], h => nomatch h
  | _ :: L, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (mem_consAll h')

/-- Length of the shell list: `∑_{k<K} 2·|B (T − (k+1))|` -/
def shellLen (f : Nat → Nat) (T : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => shellLen f T k + 2 * f (T - (k + 1))

theorem shellL_len (B : Nat → List (List Int)) (T : Nat) : ∀ k : Nat,
    (shellL B T k).length = shellLen (fun b => (B b).length) T k
  | 0 => rfl
  | k + 1 => by
    show (app (shellL B T k) (app (consAll _ (B (T - (k + 1)))) (consAll _ (B (T - (k + 1)))))).length
      = shellLen (fun b => (B b).length) T k + 2 * (B (T - (k + 1))).length
    rw [app_length, app_length, consAll_length, consAll_length, shellL_len B T k, Nat.two_mul]

/-- `∑_{k<K} f (T − (k+1)) = ∑_{b<T} f b` (`K = T`) -/
theorem shellLen_eq (f : Nat → Nat) : ∀ T : Nat, shellLen f T T = 2 * sumF f T
  | 0 => rfl
  | T + 1 => by
    have key : ∀ k, k ≤ T → shellLen f (T + 1) (k + 1) = 2 * f T + shellLen f T k := by
      intro k
      induction k with
      | zero =>
        intro _
        show 0 + 2 * f (T + 1 - (0 + 1)) = 2 * f T + 0
        rw [Nat.zero_add, Nat.zero_add, nadd_sub_cancel]; rfl
      | succ k ih =>
        intro hk
        show shellLen f (T + 1) (k + 1) + 2 * f (T + 1 - (k + 1 + 1)) = 2 * f T + (shellLen f T k + 2 * f (T - (k + 1)))
        rw [ih (Nat.le_of_succ_le hk)]
        have e : T + 1 - (k + 1 + 1) = T - (k + 1) := Nat.succ_sub_succ T (k + 1)
        rw [e]; nring [f T, shellLen f T k, f (T - (k + 1))]
    rw [key T (Nat.le_refl T), shellLen_eq f T]
    show 2 * f T + 2 * sumF f T = 2 * (sumF f T + f T)
    nring [f T, sumF f T]

theorem shellLen_congr {f g : Nat → Nat} (h : ∀ b, f b = g b) (T : Nat) : ∀ k : Nat,
    shellLen f T k = shellLen g T k
  | 0 => rfl
  | k + 1 => by
    show shellLen f T k + 2 * f (T - (k + 1)) = shellLen g T k + 2 * g (T - (k + 1))
    rw [shellLen_congr h T k, h]

theorem ballL_length : ∀ d T : Nat, (ballL d T).length = ball d T
  | 0, _ => rfl
  | d + 1, T => by
    show (app (consAll 0 (ballL d T)) (shellL (ballL d) T T)).length = ball d T + 2 * sumF (ball d) T
    rw [app_length, consAll_length, ballL_length d T, shellL_len, ← shellLen_eq,
      shellLen_congr (fun b => ballL_length d b)]

theorem mem_shell {B : Nat → List (List Int)} {T k : Nat} {u : List Int}
    (hu : u ∈ app (consAll (Int.ofNat (k + 1)) (B (T - (k + 1)))) (consAll (Int.negSucc k) (B (T - (k + 1))))) :
    ∀ K, k < K → u ∈ shellL B T K
  | 0, h => absurd h (Nat.not_lt_zero k)
  | K + 1, h => by
    show u ∈ app (shellL B T K) (app (consAll _ (B (T - (K + 1)))) (consAll _ (B (T - (K + 1)))))
    cases lt_or_eq_of_le' (Nat.le_of_lt_succ h) with
    | inl hl => exact mem_app_left _ (mem_shell hu K hl)
    | inr he => rw [← he]; exact mem_app_right _ hu

theorem le_sub_of_add_le {a b T : Nat} (h : a + b ≤ T) : b ≤ T - a := by
  obtain ⟨e, he⟩ := Nat.le.dest h
  rw [← he, Nat.add_assoc, ArithKit.nadd_sub_cancel_left]; exact Nat.le_add_right b e

/-- Completeness: every integer vector of length `d` and ℓ¹ norm `≤ T` lies in `ballL d T` -/
theorem ballL_complete : ∀ (d T : Nat) (v : List Int), v.length = d → l1 v ≤ T → v ∈ ballL d T
  | 0, _, [], _, _ => List.Mem.head _
  | 0, _, _ :: _, h, _ => Nat.noConfusion h
  | d + 1, _, [], h, _ => Nat.noConfusion h
  | d + 1, T, x :: w, h, hl => by
    have hw : w.length = d := Nat.succ.inj h
    have hl' : x.natAbs + l1 w ≤ T := hl
    show x :: w ∈ app (consAll 0 (ballL d T)) (shellL (ballL d) T T)
    cases x with
    | ofNat k =>
      cases k with
      | zero =>
        have h0 : 0 + l1 w ≤ T := hl'
        have : l1 w ≤ T := by rw [Nat.zero_add] at h0; exact h0
        exact mem_app_left _ (mem_consAll (ballL_complete d T w hw this))
      | succ k =>
        have hl' : (k + 1) + l1 w ≤ T := hl'
        have hk : k < T := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.le_trans (Nat.le_add_right _ _) hl')
        have hw' := ballL_complete d (T - (k + 1)) w hw (le_sub_of_add_le hl')
        exact mem_app_right _ (mem_shell (mem_app_left _ (mem_consAll hw')) T hk)
    | negSucc k =>
      have hl' : (k + 1) + l1 w ≤ T := hl'
      have hk : k < T := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.le_trans (Nat.le_add_right _ _) hl')
      have hw' := ballL_complete d (T - (k + 1)) w hw (le_sub_of_add_le hl')
      exact mem_app_right _ (mem_shell (mem_app_right _ (mem_consAll hw')) T hk)

theorem sumF_mono {f g : Nat → Nat} (h : ∀ b, f b ≤ g b) : ∀ T, sumF f T ≤ sumF g T
  | 0 => Nat.le_refl 0
  | T + 1 => Nat.add_le_add (sumF_mono h T) (h T)

theorem sumF_mul (c : Nat) (f : Nat → Nat) : ∀ T, sumF (fun b => c * f b) T = c * sumF f T
  | 0 => rfl
  | T + 1 => by
    show sumF (fun b => c * f b) T + c * f T = c * (sumF f T + f T)
    rw [sumF_mul c f T, Nat.mul_add]


/-- Hockey stick: `∑_{b ≤ T} C(b+d, d) = C(T+d+1, d+1)` -/
theorem hockey (d : Nat) : ∀ T : Nat, sumF (fun b => choose (b + d) d) (T + 1) = choose (T + d + 1) (d + 1)
  | 0 => by
    show 0 + choose (0 + d) d = choose (0 + d + 1) (d + 1)
    rw [Nat.zero_add, Nat.zero_add, NatKit.choose_self, NatKit.choose_self]
  | T + 1 => by
    show sumF (fun b => choose (b + d) d) (T + 1) + choose (T + 1 + d) d = choose (T + 1 + d + 1) (d + 1)
    rw [hockey d T]
    have e : T + d + 1 = T + 1 + d := by nring [T, d]
    rw [e, choose_succ]
    exact Nat.add_comm _ _

/-- Size of the ball: `|ball d T| ≤ 2^d · C(T+d, d)` -/
theorem ball_le : ∀ d T : Nat, ball d T ≤ 2 ^ d * choose (T + d) d
  | 0, T => by show 1 ≤ 1 * choose (T + 0) 0; rw [choose_zero]; exact Nat.le_refl 1
  | d + 1, T => by
    show ball d T + 2 * sumF (ball d) T ≤ 2 ^ d * 2 * choose (T + (d + 1)) (d + 1)
    have h1 := ball_le d T
    have h2 : sumF (ball d) T ≤ 2 ^ d * sumF (fun b => choose (b + d) d) T := by
      rw [← sumF_mul]; exact sumF_mono (fun b => ball_le d b) T
    have e : choose (T + (d + 1)) (d + 1) = choose (T + d) d + sumF (fun b => choose (b + d) d) T := by
      show choose (T + d + 1) (d + 1) = _
      rw [← hockey d T]; exact Nat.add_comm _ _
    rw [e]
    lin [ball d T, sumF (ball d) T, 2 ^ d, choose (T + d) d, sumF (fun b => choose (b + d) d) T]
      using h1, Nat.mul_le_mul_left 2 h2

/-- Counting form: all vectors of length `d` and ℓ¹ norm `≤ T` lie in one list of length at most `2^d C(T+d,d)` -/
theorem l1_ball_count (d T : Nat) :
    (∀ v : List Int, v.length = d → l1 v ≤ T → v ∈ ballL d T) ∧ (ballL d T).length ≤ 2 ^ d * choose (T + d) d :=
  ⟨ballL_complete d T, by rw [ballL_length]; exact ball_le d T⟩

/-! ## 3. Central binomial coefficients -/

/-- `C(2n, n)` -/
def cb (n : Nat) : Nat := choose (n + n) n

theorem cb_pos (n : Nat) : 0 < cb n := NatKit.choose_pos (Nat.le_add_left n n)

/-- `(n+1)·C(2n+2, n+1) = 2(2n+1)·C(2n, n)` -/
theorem cb_rec (n : Nat) : (n + 1) * cb (n + 1) = 2 * (2 * n + 1) * cb n := by
  have F0 := fact_pos n
  have e0 : cb n * (fact n * fact n) = fact (n + n) := choose_mul_fact n n
  have e1 : cb (n + 1) * (fact (n + 1) * fact (n + 1)) = fact (n + 1 + (n + 1)) := choose_mul_fact (n + 1) (n + 1)
  have ei : n + 1 + (n + 1) = n + n + 1 + 1 := by nring [n]
  have ef : fact (n + n + 1 + 1) = (n + n + 1 + 1) * ((n + n + 1) * fact (n + n)) := rfl
  have ef1 : fact (n + 1) = (n + 1) * fact n := rfl
  rw [ei, ef, ← e0, ef1] at e1
  have pos : 0 < (n + 1) * (fact n * fact n) := Nat.mul_pos (Nat.succ_pos n) (Nat.mul_pos F0 F0)
  apply Nat.eq_of_mul_eq_mul_left pos
  have l : (n + 1) * (fact n * fact n) * ((n + 1) * cb (n + 1))
      = cb (n + 1) * ((n + 1) * fact n * ((n + 1) * fact n)) := by
    nring [n, fact n, cb (n + 1)]
  have r : (n + 1) * (fact n * fact n) * (2 * (2 * n + 1) * cb n)
      = (n + n + 1 + 1) * ((n + n + 1) * (cb n * (fact n * fact n))) := by
    nring [n, fact n, cb n]
  rw [l, r]; exact e1

/-- `4^n ≤ (2n+1)·C(2n,n)` -/
theorem cb_lower : ∀ n : Nat, 4 ^ n ≤ (2 * n + 1) * cb n
  | 0 => Nat.le_refl 1
  | n + 1 => by
    have ih := cb_lower n
    apply Nat.le_of_mul_le_mul_left (c := n + 1) _ (Nat.succ_pos n)
    have e : (n + 1) * ((2 * (n + 1) + 1) * cb (n + 1)) = (2 * n + 3) * ((n + 1) * cb (n + 1)) := by
      nring [n, cb (n + 1)]
    rw [e, cb_rec]
    have e2 : (2 * n + 3) * (2 * (2 * n + 1) * cb n) = 2 * (2 * n + 3) * ((2 * n + 1) * cb n) := by
      nring [n, cb n]
    rw [e2]
    show (n + 1) * (4 ^ n * 4) ≤ _
    have h3 := Nat.mul_le_mul_left (2 * (2 * n + 3)) ih
    exact Nat.le_trans (by lin [n, 4 ^ n] using Nat.zero_le 0) h3

theorem le_sumTo (f : Nat → Nat) : ∀ d : Nat, f d ≤ NatKit.sumTo f d
  | 0 => Nat.le_refl _
  | _ + 1 => Nat.le_add_left _ _

theorem two_pow_double : ∀ n : Nat, 2 ^ (n + n) = 4 ^ n
  | 0 => rfl
  | n + 1 => by
    have e : n + 1 + (n + 1) = n + n + 1 + 1 := by nring [n]
    rw [e]
    show 2 ^ (n + n) * 2 * 2 = 4 ^ n * 4
    rw [two_pow_double n, NatKit.mul_assoc]

/-- `C(2n,n) ≤ 4^n` -/
theorem cb_upper (n : Nat) : cb n ≤ 4 ^ n := by
  have h1 : cb n ≤ NatKit.sumChoose (n + n) n := by
    show choose (n + n) n ≤ NatKit.sumTo (choose (n + n)) n
    exact le_sumTo _ n
  have h2 : NatKit.sumChoose (n + n) n ≤ NatKit.sumChoose (n + n) (n + n) := NatKit.sumTo_mono _ (Nat.le_add_left n n)
  have h3 : NatKit.sumChoose (n + n) (n + n + 0) = 2 ^ (n + n) := NatKit.sumChoose_full (n + n) 0
  have h3' : NatKit.sumChoose (n + n) (n + n) = 2 ^ (n + n) := h3
  rw [h3', two_pow_double] at h2
  exact Nat.le_trans h1 h2

/-! ## 4. Primes -/

/-- Divisibility (defined directly, since core lemmas such as `Nat.dvd_refl` rely on axioms) -/
def Dv (a b : Nat) : Prop := ∃ c, b = a * c

/-- Prime -/
def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, Dv d p → d = 1 ∨ d = p

theorem dv_refl (a : Nat) : Dv a a := ⟨1, (Nat.mul_one a).symm⟩
theorem dv_mul_right (a b : Nat) : Dv a (a * b) := ⟨b, rfl⟩
theorem dv_mul_left (a b : Nat) : Dv a (b * a) := ⟨b, Nat.mul_comm b a⟩
theorem dv_mul_of {a b : Nat} (h : Dv a b) (c : Nat) : Dv a (b * c) := by
  obtain ⟨k, hk⟩ := h; exact ⟨k * c, by rw [hk, NatKit.mul_assoc]⟩
theorem dv_mul_of_left {a b : Nat} (h : Dv a b) (c : Nat) : Dv a (c * b) := by
  rw [Nat.mul_comm]; exact dv_mul_of h c

theorem dv_le {a b : Nat} (h : Dv a b) (hb : 0 < b) : a ≤ b := by
  obtain ⟨c, hc⟩ := h
  cases c with
  | zero => rw [hc, Nat.mul_zero] at hb; exact absurd hb (Nat.lt_irrefl 0)
  | succ c => rw [hc]; exact le_mul_of_pos_right a (Nat.succ_pos c)

/-- If `X + p·Y = p·Z`, then `p ∣ X` -/
theorem dv_of_add_mul {p X Y Z : Nat} (hp : 0 < p) (h : X + p * Y = p * Z) : Dv p X := by
  have hle : p * Y ≤ p * Z := by rw [← h]; exact Nat.le_add_left _ _
  have hYZ : Y ≤ Z := Nat.le_of_mul_le_mul_left hle hp
  obtain ⟨W, hW⟩ := Nat.le.dest hYZ
  refine ⟨W, ?_⟩
  rw [← hW, Nat.mul_add] at h
  apply ArithKit.nadd_right_cancel (c := p * Y)
  rw [h]; exact Nat.add_comm _ _

/-- Euclid for a small factor: if `0 < a < p` and `p ∣ a·b`, then `p ∣ b` -/
theorem euclid_small {p : Nat} (hp : IsPrime p) : ∀ N a b : Nat, a < N → 0 < a → a < p → Dv p (a * b) → Dv p b
  | 0, _, _, h, _, _, _ => absurd h (Nat.not_lt_zero _)
  | N + 1, a, b, hN, ha, hap, hd => by
    have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp.1
    cases lt_or_eq_of_le' ha with
    | inr e => rw [← e, Nat.one_mul] at hd; exact hd
    | inl h1 =>
      obtain ⟨q, hq⟩ := ArithKit.mod_spec p a
      have hr : p % a < a := Nat.mod_lt p ha
      cases hr0 : p % a with
      | zero =>
        have hdv : Dv a p := ⟨q, by rw [hr0, Nat.add_zero] at hq; exact hq⟩
        cases hp.2 a hdv with
        | inl e => rw [e] at h1; exact absurd h1 (Nat.lt_irrefl 1)
        | inr e => rw [e] at hap; exact absurd hap (Nat.lt_irrefl p)
      | succ r =>
        rw [hr0] at hq hr
        obtain ⟨t, ht⟩ := hd
        -- p·b = q·(a·b) + (r+1)·b = q·(p·t) + (r+1)·b
        have h3 : p * b = q * (a * b) + (r + 1) * b := by rw [hq]; nring [a, q, r, b]
        rw [ht] at h3
        have key : (r + 1) * b + p * (q * t) = p * b := by rw [h3]; nring [p, q, t, r, b]
        exact euclid_small hp N (r + 1) b (Nat.lt_of_lt_of_le hr (Nat.le_of_lt_succ hN)) (Nat.succ_pos r)
          (Nat.lt_trans hr hap) (dv_of_add_mul hp0 key)

/-- Euclid's lemma -/
theorem euclid {p a b : Nat} (hp : IsPrime p) (h : Dv p (a * b)) : Dv p a ∨ Dv p b := by
  have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  obtain ⟨k, hk⟩ := ArithKit.mod_spec a p
  have hr : a % p < p := Nat.mod_lt a hp0
  cases hr0 : a % p with
  | zero => left; exact ⟨k, by rw [hr0, Nat.add_zero] at hk; exact hk⟩
  | succ r =>
    right
    rw [hr0] at hk hr
    obtain ⟨t, ht⟩ := h
    have key : (r + 1) * b + p * (k * b) = p * t := by
      rw [← ht, hk]; nring [p, k, r, b]
    exact euclid_small hp (r + 2) (r + 1) b (Nat.lt_succ_self _) (Nat.succ_pos r) hr (dv_of_add_mul hp0 key)

theorem prime_not_dv_one {p : Nat} (hp : IsPrime p) : ¬ Dv p 1 := fun h =>
  absurd (Nat.le_trans hp.1 (dv_le h Nat.zero_lt_one)) (by decide)

theorem prime_dv_fact {p : Nat} (hp : IsPrime p) : ∀ m, p ≤ m → Dv p (fact m)
  | 0, h => absurd (Nat.le_trans hp.1 h) (by decide)
  | m + 1, h => by
    show Dv p ((m + 1) * fact m)
    cases lt_or_eq_of_le' h with
    | inr e => rw [← e]; exact dv_mul_right p _
    | inl hl => exact dv_mul_of_left (prime_dv_fact hp m (Nat.le_of_lt_succ hl)) _

theorem prime_not_dv_fact {p : Nat} (hp : IsPrime p) : ∀ m, m < p → ¬ Dv p (fact m)
  | 0, _ => prime_not_dv_one hp
  | m + 1, h => by
    intro hd
    cases euclid hp hd with
    | inl h1 => exact absurd (dv_le h1 (Nat.succ_pos m)) (Nat.not_le_of_lt h)
    | inr h2 => exact prime_not_dv_fact hp m (Nat.lt_trans (Nat.lt_succ_self m) h) h2

/-- A prime `n < p ≤ 2n` divides `C(2n, n)` -/
theorem prime_dv_cb {p n : Nat} (hp : IsPrime p) (h1 : n < p) (h2 : p ≤ n + n) : Dv p (cb n) := by
  have e0 : cb n * (fact n * fact n) = fact (n + n) := choose_mul_fact n n
  have hd : Dv p (cb n * (fact n * fact n)) := by rw [e0]; exact prime_dv_fact hp _ h2
  cases euclid hp hd with
  | inl h => exact h
  | inr h =>
    cases euclid hp h with
    | inl h' => exact absurd h' (prime_not_dv_fact hp n h1)
    | inr h' => exact absurd h' (prime_not_dv_fact hp n h1)

/-- Collecting distinct prime factors: if `a ∣ N`, `p ∣ N` and `p ∤ a`, then `a·p ∣ N` -/
theorem dv_mul_prime {a p N : Nat} (hp : IsPrime p) (ha : Dv a N) (hpN : Dv p N) (hna : ¬ Dv p a) :
    Dv (a * p) N := by
  obtain ⟨b, hb⟩ := ha
  rw [hb] at hpN
  cases euclid hp hpN with
  | inl h => exact absurd h hna
  | inr h =>
    obtain ⟨c, hc⟩ := h
    exact ⟨c, by rw [hb, hc, NatKit.mul_assoc]⟩

/-- Primality test by trial division -/
def primeB (p : Nat) : Bool := Nat.ble 2 p && allBelow p (fun d => !(Nat.ble 2 d) || !(Nat.beq (p % d) 0))

theorem primeB_sound {p : Nat} (h : primeB p = true) : IsPrime p := by
  have h2 : 2 ≤ p := Nat.le_of_ble_eq_true (band_left h)
  have hall := allBelow_spec (band_right h)
  refine ⟨h2, ?_⟩
  intro d hd
  have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) h2
  have hdp : d ≤ p := dv_le hd hp0
  cases lt_or_eq_of_le' hdp with
  | inr e => exact Or.inr e
  | inl hl =>
    have hb := hall d hl
    cases d with
    | zero => obtain ⟨c, hc⟩ := hd; rw [Nat.zero_mul] at hc; rw [hc] at hp0; exact absurd hp0 (Nat.lt_irrefl 0)
    | succ d =>
      cases d with
      | zero => exact Or.inl rfl
      | succ d =>
        have hb' : (!(Nat.beq (p % (d + 2)) 0)) = true := by
          have e : Nat.ble 2 (d + 2) = true := Nat.ble_eq_true_of_le (Nat.le_add_left 2 d)
          rw [e] at hb; exact hb
        obtain ⟨c, hc⟩ := hd
        have hm : p % (d + 2) = 0 := ArithKit.mod_eq_of (q := c) (by rw [Nat.add_zero]; exact hc) (Nat.succ_pos _)
        rw [hm] at hb'; exact Bool.noConfusion hb'

theorem primeB_complete {p : Nat} (hp : IsPrime p) : primeB p = true := by
  refine band_intro (Nat.ble_eq_true_of_le hp.1) (allBelow_intro ?_)
  intro d hd
  cases h2 : Nat.ble 2 d with
  | false => rfl
  | true =>
    show (!(Nat.beq (p % d) 0)) = true
    cases hm : Nat.beq (p % d) 0 with
    | false => rfl
    | true =>
      have e := nbeq_eq hm
      obtain ⟨q, hq⟩ := ArithKit.mod_spec p d
      rw [e, Nat.add_zero] at hq
      cases hp.2 d ⟨q, hq⟩ with
      | inl e1 => rw [e1] at h2; exact Bool.noConfusion h2
      | inr e1 => rw [e1] at hd; exact absurd hd (Nat.lt_irrefl p)

/-- `prodP lo m = ∏_{lo < k ≤ lo + m, k prime} k` -/
def prodP (lo : Nat) : Nat → Nat
  | 0 => 1
  | m + 1 => prodP lo m * (bif primeB (lo + m + 1) then lo + m + 1 else 1)

theorem not_dv_prodP {q lo : Nat} (hq : IsPrime q) : ∀ m, lo + m < q → ¬ Dv q (prodP lo m)
  | 0, _ => prime_not_dv_one hq
  | m + 1, h => by
    intro hd
    cases euclid hq hd with
    | inl h1 => exact not_dv_prodP hq m (Nat.lt_trans (Nat.lt_succ_self _) h) h1
    | inr h2 =>
      revert h2
      cases primeB (lo + m + 1) with
      | true => intro h2; exact absurd (dv_le h2 (Nat.succ_pos _)) (Nat.not_le_of_lt h)
      | false => exact prime_not_dv_one hq

/-- `∏_{n<p≤2n} p ∣ C(2n,n)` -/
theorem prodP_dv_cb (n : Nat) : ∀ m, m ≤ n → Dv (prodP n m) (cb n)
  | 0, _ => ⟨cb n, (Nat.one_mul _).symm⟩
  | m + 1, h => by
    have ih := prodP_dv_cb n m (Nat.le_of_succ_le h)
    show Dv (prodP n m * (bif primeB (n + m + 1) then n + m + 1 else 1)) (cb n)
    cases hb : primeB (n + m + 1) with
    | false => show Dv (prodP n m * 1) (cb n); rw [Nat.mul_one]; exact ih
    | true =>
      have hp := primeB_sound hb
      have hle : n + m + 1 ≤ n + n := Nat.add_le_add_left h n
      exact dv_mul_prime hp ih (prime_dv_cb hp (Nat.lt_of_lt_of_le (Nat.lt_succ_self n)
        (Nat.succ_le_succ (Nat.le_add_right n m))) hle) (not_dv_prodP hp m (Nat.lt_succ_self _))

/-- `∏_{n<p≤2n} p ≤ C(2n,n) ≤ 4^n` -/
theorem prodP_le_cb (n : Nat) : prodP n n ≤ cb n ∧ cb n ≤ 4 ^ n :=
  ⟨dv_le (prodP_dv_cb n n (Nat.le_refl n)) (cb_pos n), cb_upper n⟩

theorem prodP_split (N : Nat) : ∀ M, prodP 0 (N + M) = prodP 0 N * prodP N M
  | 0 => (Nat.mul_one _).symm
  | M + 1 => by
    show prodP 0 (N + M) * (bif primeB (0 + (N + M) + 1) then 0 + (N + M) + 1 else 1)
      = prodP 0 N * (prodP N M * (bif primeB (N + M + 1) then N + M + 1 else 1))
    rw [prodP_split N M, Nat.zero_add, NatKit.mul_assoc]

/-- Dyadic accumulation: `∏_{p ≤ 2^k} p ≤ 4^{2^k}` -/
theorem theta_dyadic : ∀ k : Nat, prodP 0 (2 ^ k) ≤ 4 ^ (2 ^ k)
  | 0 => by decide
  | k + 1 => by
    have e : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by show 2 ^ k * 2 = _; exact Nat.mul_two _
    rw [e, prodP_split, pw_add]
    have h1 := theta_dyadic k
    have h2 := prodP_le_cb (2 ^ k)
    exact Nat.mul_le_mul h1 (Nat.le_trans h2.1 h2.2)

/-! ## 5. Rounding term -/

/-- If `x = m q + r` and `2x = m q' + r'` (`r, r' < m`), then `2q ≤ q' ≤ 2q + 1`: `⌊2x/m⌋ − 2⌊x/m⌋ ∈ {0,1}` -/
theorem half_term {m x q r q' r' : Nat} (hr : r < m) (hr' : r' < m) (h1 : x = m * q + r)
    (h2 : 2 * x = m * q' + r') : 2 * q ≤ q' ∧ q' ≤ 2 * q + 1 := by
  cases Nat.lt_or_ge (2 * r) m with
  | inl hs =>
    have e : m * (2 * q) + 2 * r = m * q' + r' := by rw [← h2, h1]; nring [m, q, r]
    have u := (ArithKit.divmod_unique hs hr' e).1
    rw [← u]; exact ⟨Nat.le_refl _, Nat.le_succ _⟩
  | inr hs =>
    obtain ⟨t, ht⟩ := Nat.le.dest hs
    have htm : t < m := by
      have : m + t < m + m := by rw [ht]; lin [m, r] using hr, hr
      exact Nat.lt_of_add_lt_add_left this
    have e : m * (2 * q + 1) + t = m * q' + r' := by
      rw [← h2, h1]
      have : 2 * (m * q + r) = m * (2 * q) + (m + t) := by rw [ht]; nring [m, q, r]
      rw [this]; nring [m, q, t]
    have u := (ArithKit.divmod_unique htm hr' e).1
    rw [← u]; exact ⟨Nat.le_succ _, Nat.le_refl _⟩

end PositiveChain

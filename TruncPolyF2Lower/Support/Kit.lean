/-
  Kit: list, division and power tools of the support library.
  Built directly, without the List library lemmas or the Nat division lemmas (which use propext). Axiom-free.
-/
import TruncPolyF2Lower.Support.KitDefs
set_option genInjectivity false
set_option genCtorIdx false

namespace ListKit
open PositiveChain
open ArithKit (nsub_add_cancel nsub_eq_of_eq_add)

/-! ## 1. Division (unfolding the core `Nat.div.go` directly, in the style of `ArithKit.modGo_spec`) -/

theorem divGo_spec {y : Nat} (hy : 0 < y) : ∀ (fuel x : Nat) (h : x < fuel),
    y * Nat.div.go y hy fuel x h ≤ x ∧ x < y * (Nat.div.go y hy fuel x h + 1)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, x, h => by
    show y * (if h' : y ≤ x then Nat.div.go y hy fuel (x - y) (Nat.div_rec_fuel_lemma hy h' h) + 1 else 0) ≤ x ∧
      x < y * ((if h' : y ≤ x then Nat.div.go y hy fuel (x - y) (Nat.div_rec_fuel_lemma hy h' h) + 1 else 0) + 1)
    by_cases hyx : y ≤ x
    · rw [dite_eq_left hyx]
      have ih := divGo_spec hy fuel (x - y) (Nat.div_rec_fuel_lemma hy hyx h)
      have e : x - y + y = x := nsub_add_cancel hyx
      generalize Nat.div.go y hy fuel (x - y) (Nat.div_rec_fuel_lemma hy hyx h) = q at ih ⊢
      generalize x - y = r at ih e
      rw [← e]
      constructor
      · lin [y, q, r] using ih.1
      · lin [y, q, r] using ih.2
    · rw [dite_eq_right hyx]
      constructor
      · rw [Nat.mul_zero]; exact Nat.zero_le x
      · rw [Nat.zero_add, Nat.mul_one]; exact Nat.lt_of_not_le hyx

/-- `y·⌊x/y⌋ ≤ x < y·(⌊x/y⌋+1)` -/
theorem div_spec (x : Nat) {y : Nat} (hy : 0 < y) : y * (x / y) ≤ x ∧ x < y * (x / y + 1) := by
  show y * Nat.div x y ≤ x ∧ x < y * (Nat.div x y + 1)
  unfold Nat.div
  rw [dite_eq_left hy]
  exact divGo_spec hy _ _ _

/-- If `y·b ≤ x`, then `b ≤ ⌊x/y⌋` -/
theorem le_div_of_mul_le {x y b : Nat} (hy : 0 < y) (h : y * b ≤ x) : b ≤ x / y := by
  cases Nat.lt_or_ge (x / y) b with
  | inl hl =>
    have h1 : y * (x / y + 1) ≤ y * b := Nat.mul_le_mul_left y hl
    exact absurd (Nat.lt_of_lt_of_le (div_spec x hy).2 (Nat.le_trans h1 h)) (Nat.lt_irrefl x)
  | inr hg => exact hg

/-! ## 2. Powers -/

theorem pw_mul (b w : Nat) : ∀ e : Nat, b ^ (w * e) = (b ^ w) ^ e
  | 0 => by rw [Nat.mul_zero]; rfl
  | e + 1 => by
    show b ^ (w * e + w) = (b ^ w) ^ e * b ^ w
    rw [pw_add, pw_mul b w e]

theorem mul_pw (x y : Nat) : ∀ e : Nat, (x * y) ^ e = x ^ e * y ^ e
  | 0 => rfl
  | e + 1 => by
    show (x * y) ^ e * (x * y) = x ^ e * x * (y ^ e * y)
    rw [mul_pw x y e]; nring [x ^ e, y ^ e, x, y]

theorem pw_le_pw_left {x y : Nat} (h : x ≤ y) (e : Nat) : x ^ e ≤ y ^ e := Nat.pow_le_pow_left h e

theorem pw_le_pw_right {b : Nat} (hb : 1 ≤ b) {m n : Nat} (h : m ≤ n) : b ^ m ≤ b ^ n :=
  Nat.pow_le_pow_right hb h

/-- If `2^m ≤ 2^n`, then `m ≤ n` -/
theorem le_of_two_pow_le {m n : Nat} (h : 2 ^ m ≤ 2 ^ n) : m ≤ n := by
  cases Nat.lt_or_ge n m with
  | inl hl =>
    have h1 : 2 ^ (n + 1) ≤ 2 ^ m := pw_le_pw_right (Nat.le_succ 1) hl
    have h2 : 1 ≤ 2 ^ n := pw_pos (Nat.le_succ 1) n
    have h3 : 2 ^ (n + 1) = 2 ^ n * 2 := rfl
    rw [h3] at h1
    have h4 := Nat.le_trans h1 h
    exfalso
    lin [2 ^ n] using h4, h2
  | inr hg => exact hg

theorem pw_one_le (n : Nat) {b : Nat} (hb : 1 ≤ b) : 1 ≤ b ^ n := pw_pos hb n

theorem le_pw_self {b : Nat} (hb : 1 ≤ b) : ∀ n : Nat, 1 ≤ n → b ≤ b ^ n
  | 0, h => absurd h (Nat.not_succ_le_zero 0)
  | n + 1, _ => by
    show b ≤ b ^ n * b
    exact le_mul_of_pos_left b (pw_pos hb n)

/-- Monomial lower bound: if `2^{w_j} ≤ g_j` for `j < n`, then `2^{∑ w_j e_j} ≤ ∏ g_j^{e_j}` -/
theorem two_pow_wsum_le_mono {g e w : Nat → Nat} : ∀ n : Nat, (∀ j, j < n → 2 ^ w j ≤ g j) →
    2 ^ sumF (fun j => w j * e j) n ≤ mono n g e
  | 0, _ => Nat.le_refl 1
  | n + 1, hw => by
    show 2 ^ (sumF (fun j => w j * e j) n + w n * e n) ≤ mono n g e * g n ^ e n
    rw [pw_add, pw_mul]
    exact Nat.mul_le_mul (two_pow_wsum_le_mono n (fun j hj => hw j (Nat.lt_succ_of_lt hj)))
      (pw_le_pw_left (hw n (Nat.lt_succ_self n)) (e n))

/-! ## 3. Finite sums -/

theorem sumF_congr {f f' : Nat → Nat} : ∀ {n : Nat}, (∀ j, j < n → f j = f' j) → sumF f n = sumF f' n
  | 0, _ => rfl
  | n + 1, h => by
    show sumF f n + f n = sumF f' n + f' n
    rw [sumF_congr (fun j hj => h j (Nat.lt_succ_of_lt hj)), h n (Nat.lt_succ_self n)]

theorem sumF_le {f f' : Nat → Nat} : ∀ {n : Nat}, (∀ j, j < n → f j ≤ f' j) → sumF f n ≤ sumF f' n
  | 0, _ => Nat.le_refl 0
  | n + 1, h => Nat.add_le_add (sumF_le (fun j hj => h j (Nat.lt_succ_of_lt hj))) (h n (Nat.lt_succ_self n))

theorem sumF_mul_right (c : Nat) (f : Nat → Nat) : ∀ n, sumF (fun b => f b * c) n = sumF f n * c
  | 0 => (Nat.zero_mul c).symm
  | n + 1 => by
    show sumF (fun b => f b * c) n + f n * c = (sumF f n + f n) * c
    rw [sumF_mul_right c f n, NatKit.add_mul]

theorem sumF_two_pow : ∀ n, sumF (fun u => 2 ^ u) n + 1 = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    show sumF (fun u => 2 ^ u) n + 2 ^ n + 1 = 2 ^ n * 2
    rw [Nat.add_right_comm, sumF_two_pow n, Nat.mul_two]

/-! ## 4. List tools -/

def cat {α : Type} : List α → List α → List α
  | [], M => M
  | x :: L, M => x :: cat L M

theorem cat_length {α : Type} : ∀ (L M : List α), (cat L M).length = L.length + M.length
  | [], M => (Nat.zero_add _).symm
  | _ :: L, M => by
    show (cat L M).length + 1 = L.length + 1 + M.length
    rw [cat_length L M]; nring [L.length, M.length]

theorem mem_cat_left {α : Type} {v : α} : ∀ {L : List α} (M : List α), v ∈ L → v ∈ cat L M
  | [], _, h => by cases h
  | _ :: _, M, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (mem_cat_left M h')

theorem mem_cat_right {α : Type} {v : α} : ∀ (L : List α) {M : List α}, v ∈ M → v ∈ cat L M
  | [], _, h => h
  | _ :: L, _, h => List.Mem.tail _ (mem_cat_right L h)

def lmap {α β : Type} (f : α → β) : List α → List β
  | [] => []
  | x :: L => f x :: lmap f L

theorem lmap_length {α β : Type} (f : α → β) : ∀ L : List α, (lmap f L).length = L.length
  | [] => rfl
  | _ :: L => by show (lmap f L).length + 1 = L.length + 1; rw [lmap_length f L]

theorem mem_lmap {α β : Type} (f : α → β) {x : α} : ∀ {L : List α}, x ∈ L → f x ∈ lmap f L
  | [], h => by cases h
  | _ :: _, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (mem_lmap f h')

/-- Product list: every element of `L` paired with every element of `M` through `f` -/
def prodL {α β γ : Type} (f : α → β → γ) : List α → List β → List γ
  | [], _ => []
  | x :: L, M => cat (lmap (f x) M) (prodL f L M)

theorem prodL_length {α β γ : Type} (f : α → β → γ) : ∀ (L : List α) (M : List β),
    (prodL f L M).length = L.length * M.length
  | [], M => (Nat.zero_mul _).symm
  | _ :: L, M => by
    show (cat _ (prodL f L M)).length = (L.length + 1) * M.length
    rw [cat_length, lmap_length, prodL_length f L M]; nring [L.length, M.length]

theorem mem_prodL {α β γ : Type} (f : α → β → γ) {x : α} {y : β} : ∀ {L : List α} {M : List β},
    x ∈ L → y ∈ M → f x y ∈ prodL f L M
  | [], _, h, _ => by cases h
  | _ :: L, M, h, hy => by
    cases h with
    | head => exact mem_cat_left _ (mem_lmap (f x) hy)
    | tail _ h' => exact mem_cat_right _ (mem_prodL f h' hy)

/-- Reversed vector `vecR z n = [z (n-1), …, z 0]` -/
def vecR {α : Type} (z : Nat → α) : Nat → List α
  | 0 => []
  | n + 1 => z n :: vecR z n

theorem vecR_length {α : Type} (z : Nat → α) : ∀ n, (vecR z n).length = n
  | 0 => rfl
  | n + 1 => by show (vecR z n).length + 1 = n + 1; rw [vecR_length z n]

theorem l1_vecR (z : Nat → Int) : ∀ n, l1 (vecR z n) = sumF (fun j => (z j).natAbs) n
  | 0 => rfl
  | n + 1 => by
    show (z n).natAbs + l1 (vecR z n) = sumF (fun j => (z j).natAbs) n + (z n).natAbs
    rw [l1_vecR z n]; exact Nat.add_comm _ _

/-- Sum of a list of natural numbers -/
def lsumN : List Nat → Nat
  | [] => 0
  | x :: L => x + lsumN L

theorem lsumN_vecR (e : Nat → Nat) : ∀ n, lsumN (vecR e n) = sumF e n
  | 0 => rfl
  | n + 1 => by
    show e n + lsumN (vecR e n) = sumF e n + e n
    rw [lsumN_vecR e n]; exact Nat.add_comm _ _

/-! ## 5. Exponent lists: all natural-number lists of length `d` and sum `≤ T` (length `C(T+d,d)`) -/

def eshell (B : Nat → List (List Nat)) (T : Nat) : Nat → List (List Nat)
  | 0 => []
  | k + 1 => cat (eshell B T k) (lmap (List.cons (T - k)) (B k))

def expL : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | d + 1, T => eshell (expL d) T (T + 1)

theorem eshell_length (B : Nat → List (List Nat)) (T : Nat) : ∀ k,
    (eshell B T k).length = sumF (fun b => (B b).length) k
  | 0 => rfl
  | k + 1 => by
    show (cat (eshell B T k) _).length = _
    rw [cat_length, lmap_length, eshell_length B T k]; rfl

theorem expL_length : ∀ d T, (expL d T).length = NatKit.choose (T + d) d
  | 0, T => by rw [NatKit.choose_zero]; rfl
  | d + 1, T => by
    show (eshell (expL d) T (T + 1)).length = NatKit.choose (T + d + 1) (d + 1)
    rw [eshell_length, sumF_congr (fun b _ => expL_length d b), hockey]

theorem mem_eshell_mono (B : Nat → List (List Nat)) (T : Nat) {v : List Nat} {k : Nat} :
    ∀ {m : Nat}, k ≤ m → v ∈ eshell B T k → v ∈ eshell B T m
  | _, Nat.le.refl, h => h
  | _, Nat.le.step hm, h => mem_cat_left _ (mem_eshell_mono B T hm h)

theorem expL_complete : ∀ (d T : Nat) (v : List Nat), v.length = d → lsumN v ≤ T → v ∈ expL d T
  | 0, _, [], _, _ => List.Mem.head _
  | 0, _, _ :: _, hl, _ => Nat.noConfusion hl
  | _ + 1, _, [], hl, _ => Nat.noConfusion hl
  | d + 1, T, x :: w, hl, hs => by
    have hw : w.length = d := Nat.succ.inj hl
    have hs' : x + lsumN w ≤ T := hs
    have hxT : x ≤ T := Nat.le_trans (Nat.le_add_right x _) hs'
    have e1 : T = x + (T - x) := by rw [Nat.add_comm]; exact (nsub_add_cancel hxT).symm
    have e2 : T - (T - x) = x := nsub_eq_of_eq_add e1
    have hk : lsumN w ≤ T - x := by
      have h3 : lsumN w + x ≤ T - x + x := by rw [nsub_add_cancel hxT, Nat.add_comm]; exact hs'
      exact NatKit.le_of_add_le_add_right x h3
    have m1 : w ∈ expL d (T - x) := expL_complete d (T - x) w hw hk
    have m2 : x :: w ∈ lmap (List.cons (T - (T - x))) (expL d (T - x)) := by
      rw [e2]; exact mem_lmap (List.cons x) m1
    have m3 : x :: w ∈ eshell (expL d) T (T - x + 1) := mem_cat_right _ m2
    exact mem_eshell_mono (expL d) T (Nat.succ_le_succ (Nat.sub_le T x)) m3

end ListKit

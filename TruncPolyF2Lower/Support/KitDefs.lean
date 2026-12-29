/-
  KitDefs: counting constants and lemma M1 of the support library.
  `Bexact` is the pattern-sum dynamic programme described below.
  Axiom-free (no omega, no simp).
-/
import TruncPolyF2Lower.Support.ChainCount
set_option genInjectivity false
set_option genCtorIdx false

namespace ListKit
open PositiveChain
open ArithKit (cnt cnt_eq_zero cnt_erase nbeq_refl nbeq_eq band_left band_right)

/-! ## 1. Counting constants -/

/-- Pattern sum: `k` rows remain and `s` small rows precede.
   Small-row weight `sm`, big-row weight `bg * bb s` (`bb s` = ball over the preceding `s` small columns). -/
def patSum (sm bg : Nat) (bb : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | k + 1, s => sm * patSum sm bg bb k (s + 1) + bg * bb s * patSum sm bg bb k s

/-- Upper bound for the size of the description list: `∑_{u ≤ a} ∑_{patterns} ∏ row weights · C(X+a, a)`.
   Small rows: `ball a (2σ)`, big rows: `ball a ⌊2X/σ⌋ · ball s_i (2X)`. -/
def Bexact (a X σ : Nat) : Nat :=
  sumF (fun u => patSum (ball a (2 * σ)) (ball a (2 * X / σ)) (fun s => ball s (2 * X)) u 0) (a + 1)
    * NatKit.choose (X + a) a

/-- Closed form (M7). `Q = ⌊a²/4⌋`. -/
def Bclosed (a X σ : Nat) : Nat :=
  2 ^ (a + 1) * ball a (2 * σ) ^ a * ball a (2 * X / σ) ^ a * 2 ^ (a * a)
    * (6 * (2 * X + a)) ^ (a * a / 4) * NatKit.choose (X + a) a

/-! ## 2. M1: a covering list bounds the count -/

theorem not_mem_nil {i : Nat} (h : i ∈ ([] : List Nat)) : False := by cases h

theorem mem_cons_cases {i x : Nat} {D : List Nat} (h : i ∈ x :: D) : i = x ∨ i ∈ D := by
  cases h with
  | head => exact Or.inl rfl
  | tail _ h' => exact Or.inr h'

/-- M1 `cnt_le_of_cover`: if every `i < n` with `p i` occurs in the list `D`, then `cnt n p ≤ |D|` -/
theorem cnt_le_of_cover : ∀ (D : List Nat) (n : Nat) (p : Nat → Bool),
    (∀ i, i < n → p i = true → i ∈ D) → cnt n p ≤ D.length
  | [], n, p, h => by
    rw [cnt_eq_zero (fun i hi => ?_)]
    · exact Nat.le_refl 0
    · cases hp : p i with
      | false => rfl
      | true => exact (not_mem_nil (h i hi hp)).elim
  | x :: D, n, p, h => by
    have ih := cnt_le_of_cover D n (fun i => p i && !(Nat.beq i x)) (by
      intro i hi hb
      cases mem_cons_cases (h i hi (band_left hb)) with
      | inl e =>
        have hb2 := band_right hb
        rw [e, nbeq_refl] at hb2; exact Bool.noConfusion hb2
      | inr m => exact m)
    exact Nat.le_trans (cnt_erase n x p) (Nat.add_le_add_right ih 1)

/-! ## 3. Binary logarithm (structural recursion) -/

def lgAux : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, n => if n < 2 then 0 else lgAux f (n / 2) + 1

def lg (n : Nat) : Nat := lgAux n n

/-- A candidate value for λ0 (kept for completeness) -/
def lam0 (c1 c2 e1 e2 : Nat) : Nat := 16 + (16 * c1 * e2 / (c2 * e1) + 16) ^ 2
def X0 (c1 c2 e1 e2 : Nat) : Nat := 2 ^ lam0 c1 c2 e1 e2

end ListKit

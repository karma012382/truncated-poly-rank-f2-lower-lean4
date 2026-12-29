/-!
# NatArith: axiom-free arithmetic basics

`omega` and `simp` use axioms, so a reflective checker based on natural-number polynomial
normalisation is built here instead.

* `nring [x, y]` : a polynomial identity with atoms `x, y`
* `lin [x, y] using h₁, h₂` : an inequality (`≤`, `<`, `False`) obtained by adding the hypotheses `h₁, h₂` once each
-/

namespace NatKit

/-! ## 1. Polynomial representation and normalisation -/

-- The automatically generated `injEq` theorems use `propext`, so they are not generated.
set_option genInjectivity false in
inductive PE where
  | atom (i : Nat)
  | lit (n : Nat)
  | add (a b : PE)
  | mul (a b : PE)

def nth : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, i + 1 => nth l i

def PE.ev (ρ : List Nat) : PE → Nat
  | .atom i => nth ρ i
  | .lit n => n
  | .add a b => a.ev ρ + b.ev ρ
  | .mul a b => a.ev ρ * b.ev ρ

/-- Monomial: a sorted list of atom indices -/
abbrev Mono := List Nat

abbrev Poly := List (Mono × Nat)

def evM (ρ : List Nat) : Mono → Nat
  | [] => 1
  | i :: m => nth ρ i * evM ρ m

def evP (ρ : List Nat) : Poly → Nat
  | [] => 0
  | t :: p => t.2 * evM ρ t.1 + evP ρ p

theorem mul_assoc (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ, ih, Nat.mul_add]

theorem mul_left_comm (a b c : Nat) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc, ← mul_assoc, Nat.mul_comm a b]

def insA (i : Nat) : Mono → Mono
  | [] => [i]
  | j :: m => if Nat.ble i j = true then i :: j :: m else j :: insA i m

theorem evM_insA (ρ : List Nat) (i : Nat) (m : Mono) :
    evM ρ (insA i m) = nth ρ i * evM ρ m := by
  induction m with
  | nil => rfl
  | cons j m ih =>
    unfold insA
    split
    · rfl
    · show nth ρ j * evM ρ (insA i m) = nth ρ i * (nth ρ j * evM ρ m)
      rw [ih, mul_left_comm]

def mulM : Mono → Mono → Mono
  | [], m' => m'
  | i :: m, m' => insA i (mulM m m')

theorem evM_mulM (ρ : List Nat) (m m' : Mono) :
    evM ρ (mulM m m') = evM ρ m * evM ρ m' := by
  induction m with
  | nil => exact (Nat.one_mul _).symm
  | cons i m ih =>
    show evM ρ (insA i (mulM m m')) = nth ρ i * evM ρ m * evM ρ m'
    rw [evM_insA, ih, mul_assoc]

def eqM : Mono → Mono → Bool
  | [], [] => true
  | i :: m, j :: m' => Nat.beq i j && eqM m m'
  | [], _ :: _ => false
  | _ :: _, [] => false

theorem and_true_split {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a with
  | false => exact absurd (show false = true from h) (by decide)
  | true => exact ⟨rfl, h⟩

theorem eqM_sound : ∀ (m m' : Mono), eqM m m' = true → m = m'
  | [], [], _ => rfl
  | i :: m, j :: m', h => by
    have h2 := and_true_split h
    rw [Nat.eq_of_beq_eq_true h2.1, eqM_sound m m' h2.2]
  | [], _ :: _, h => absurd h (by intro h; cases h)
  | _ :: _, [], h => absurd h (by intro h; cases h)

/-- Order on monomials (used only to make the normal form unique) -/
def ltM : Mono → Mono → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | i :: m, j :: m' => Nat.blt i j || (Nat.beq i j && ltM m m')

def addT (m : Mono) (c : Nat) : Poly → Poly
  | [] => [(m, c)]
  | t :: p =>
    if eqM m t.1 = true then (t.1, c + t.2) :: p
    else if ltM m t.1 = true then (m, c) :: t :: p
    else t :: addT m c p

theorem evP_addT (ρ : List Nat) (m : Mono) (c : Nat) (p : Poly) :
    evP ρ (addT m c p) = c * evM ρ m + evP ρ p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    unfold addT
    split
    · rename_i h
      have h' := eqM_sound _ _ h
      show (c + t.2) * evM ρ t.1 + evP ρ p = c * evM ρ m + (t.2 * evM ρ t.1 + evP ρ p)
      rw [h', Nat.mul_comm (c + t.2), Nat.mul_add, Nat.mul_comm _ c, Nat.mul_comm _ t.2,
        Nat.add_assoc]
    · split
      · rfl
      · show t.2 * evM ρ t.1 + evP ρ (addT m c p) = c * evM ρ m + (t.2 * evM ρ t.1 + evP ρ p)
        rw [ih, Nat.add_left_comm]

def addP : Poly → Poly → Poly
  | [], q => q
  | t :: p, q => addT t.1 t.2 (addP p q)

theorem evP_addP (ρ : List Nat) (p q : Poly) : evP ρ (addP p q) = evP ρ p + evP ρ q := by
  induction p with
  | nil => exact (Nat.zero_add _).symm
  | cons t p ih =>
    show evP ρ (addT t.1 t.2 (addP p q)) = t.2 * evM ρ t.1 + evP ρ p + evP ρ q
    rw [evP_addT, ih, Nat.add_assoc]

def mulT (m : Mono) (c : Nat) : Poly → Poly
  | [] => []
  | t :: p => addT (mulM m t.1) (c * t.2) (mulT m c p)

theorem mul_mul_mul_comm (a b c d : Nat) : a * b * (c * d) = a * c * (b * d) := by
  rw [mul_assoc, mul_assoc, mul_left_comm b c d]

theorem evP_mulT (ρ : List Nat) (m : Mono) (c : Nat) (p : Poly) :
    evP ρ (mulT m c p) = c * evM ρ m * evP ρ p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    show evP ρ (addT (mulM m t.1) (c * t.2) (mulT m c p))
      = c * evM ρ m * (t.2 * evM ρ t.1 + evP ρ p)
    rw [evP_addT, ih, evM_mulM, Nat.mul_add, mul_mul_mul_comm]

def mulP : Poly → Poly → Poly
  | [], _ => []
  | t :: p, q => addP (mulT t.1 t.2 q) (mulP p q)

theorem add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

theorem evP_mulP (ρ : List Nat) (p q : Poly) : evP ρ (mulP p q) = evP ρ p * evP ρ q := by
  induction p with
  | nil => exact (Nat.zero_mul _).symm
  | cons t p ih =>
    show evP ρ (addP (mulT t.1 t.2 q) (mulP p q)) = (t.2 * evM ρ t.1 + evP ρ p) * evP ρ q
    rw [evP_addP, evP_mulT, ih, add_mul]

def PE.norm : PE → Poly
  | .atom i => [([i], 1)]
  | .lit 0 => []
  | .lit (n + 1) => [([], n + 1)]
  | .add a b => addP a.norm b.norm
  | .mul a b => mulP a.norm b.norm

theorem evP_norm (ρ : List Nat) : ∀ e : PE, evP ρ e.norm = e.ev ρ
  | .atom i => by
    show 1 * (nth ρ i * 1) + 0 = nth ρ i
    rw [Nat.add_zero, Nat.one_mul, Nat.mul_one]
  | .lit 0 => rfl
  | .lit (n + 1) => by
    show (n + 1) * 1 + 0 = n + 1
    rw [Nat.add_zero, Nat.mul_one]
  | .add a b => by
    show evP ρ (addP a.norm b.norm) = a.ev ρ + b.ev ρ
    rw [evP_addP, evP_norm ρ a, evP_norm ρ b]
  | .mul a b => by
    show evP ρ (mulP a.norm b.norm) = a.ev ρ * b.ev ρ
    rw [evP_mulP, evP_norm ρ a, evP_norm ρ b]

/-! ## 2. Coefficient-wise comparison -/

theorem sub_add_cancel : ∀ {a b : Nat}, b ≤ a → a - b + b = a
  | a, 0, _ => rfl
  | 0, b + 1, h => absurd h (Nat.not_succ_le_zero b)
  | a + 1, b + 1, h => by
    rw [Nat.succ_sub_succ]
    show (a - b + b) + 1 = a + 1
    rw [sub_add_cancel (Nat.le_of_succ_le_succ h)]

/-- Subtracts `c·m` from `q`; `none` if a coefficient is too small. -/
def subT (m : Mono) (c : Nat) : Poly → Option Poly
  | [] => none
  | t :: q =>
    if eqM m t.1 = true then
      (if Nat.ble c t.2 = true then some ((t.1, t.2 - c) :: q) else none)
    else match subT m c q with
      | none => none
      | some q' => some (t :: q')

theorem subT_sound (ρ : List Nat) (m : Mono) (c : Nat) :
    ∀ (q q' : Poly), subT m c q = some q' → evP ρ q = c * evM ρ m + evP ρ q'
  | [], _, h => by cases h
  | t :: q, q', h => by
    unfold subT at h
    split at h
    · rename_i he
      split at h
      · rename_i hc
        cases h
        have hc' := Nat.le_of_ble_eq_true hc
        show t.2 * evM ρ t.1 + evP ρ q
          = c * evM ρ m + ((t.2 - c) * evM ρ t.1 + evP ρ q)
        rw [eqM_sound _ _ he, ← Nat.add_assoc, ← add_mul, Nat.add_comm c, sub_add_cancel hc']
      · cases h
    · split at h
      · cases h
      · rename_i q'' hq
        cases h
        show t.2 * evM ρ t.1 + evP ρ q = c * evM ρ m + (t.2 * evM ρ t.1 + evP ρ q'')
        rw [subT_sound ρ m c q q'' hq, Nat.add_left_comm]

def leP : Poly → Poly → Bool
  | [], _ => true
  | t :: p, q =>
    if Nat.beq t.2 0 = true then leP p q
    else match subT t.1 t.2 q with
      | none => false
      | some q' => leP p q'

theorem leP_sound (ρ : List Nat) : ∀ (p q : Poly), leP p q = true → evP ρ p ≤ evP ρ q
  | [], _, _ => Nat.zero_le _
  | t :: p, q, h => by
    unfold leP at h
    split at h
    · rename_i h0
      show t.2 * evM ρ t.1 + evP ρ p ≤ evP ρ q
      rw [Nat.eq_of_beq_eq_true h0, Nat.zero_mul, Nat.zero_add]
      exact leP_sound ρ p q h
    · split at h
      · cases h
      · rename_i q' hq
        rw [subT_sound ρ _ _ _ _ hq]
        exact Nat.add_le_add_left (leP_sound ρ p q' h) _

/-! ## 3. Reading expressions through type classes -/

class Lk (ρ : List Nat) (x : Nat) (i : outParam Nat) : Prop where
  eq : nth ρ i = x

instance (priority := high) lkHead {x : Nat} {ρ : List Nat} : Lk (x :: ρ) x 0 := ⟨rfl⟩

instance lkTail {x y i : Nat} {ρ : List Nat} [h : Lk ρ x i] : Lk (y :: ρ) x (i + 1) := ⟨h.eq⟩

class Rf (ρ : List Nat) (x : Nat) (e : outParam PE) : Prop where
  eq : e.ev ρ = x

instance (priority := low) rfAtom {ρ : List Nat} {x i : Nat} [h : Lk ρ x i] :
    Rf ρ x (.atom i) := ⟨h.eq⟩

instance rfAdd {ρ : List Nat} {a b : Nat} {A B : PE} [ha : Rf ρ a A] [hb : Rf ρ b B] :
    Rf ρ (a + b) (.add A B) := ⟨by show A.ev ρ + B.ev ρ = a + b; rw [ha.eq, hb.eq]⟩

instance rfMul {ρ : List Nat} {a b : Nat} {A B : PE} [ha : Rf ρ a A] [hb : Rf ρ b B] :
    Rf ρ (a * b) (.mul A B) := ⟨by show A.ev ρ * B.ev ρ = a * b; rw [ha.eq, hb.eq]⟩

instance rfSucc {ρ : List Nat} {a : Nat} {A : PE} [ha : Rf ρ a A] :
    Rf ρ (Nat.succ a) (.add A (.lit 1)) := ⟨by show A.ev ρ + 1 = a + 1; rw [ha.eq]⟩

instance rfLit {ρ : List Nat} {n : Nat} : Rf ρ (OfNat.ofNat n) (.lit n) := ⟨rfl⟩
instance rfZero {ρ : List Nat} : Rf ρ (nat_lit 0) (.lit 0) := ⟨rfl⟩
instance rfOne {ρ : List Nat} : Rf ρ (nat_lit 1) (.lit 1) := ⟨rfl⟩

/-- Inequality shapes usable as goals -/
class LeF (P : Prop) (a b : outParam Nat) : Prop where
  to : P → a ≤ b
  back : a ≤ b → P

instance leLe {a b : Nat} : LeF (a ≤ b) a b := ⟨id, id⟩
instance leLt {a b : Nat} : LeF (a < b) (a + 1) b := ⟨id, id⟩
instance leFalse : LeF False 1 0 := ⟨False.elim, fun h => absurd h (Nat.not_succ_le_zero 0)⟩

/-- Shapes usable as hypotheses -/
class Hy (P : Prop) (a b : outParam Nat) : Prop where
  to : P → a ≤ b

instance hyLe {P : Prop} {a b : Nat} [h : LeF P a b] : Hy P a b := ⟨h.to⟩
instance hyEq {a b : Nat} : Hy (a = b) a b := ⟨Nat.le_of_eq⟩
instance hyTrue : Hy True 0 0 := ⟨fun _ => Nat.le_refl 0⟩
instance hyAnd {P Q : Prop} {a b c d : Nat} [h : Hy P a b] [h' : Hy Q c d] :
    Hy (P ∧ Q) (a + c) (b + d) := ⟨fun x => Nat.add_le_add (h.to x.1) (h'.to x.2)⟩

theorem le_of_add_le_add_right : ∀ {a b : Nat} (c : Nat), a + c ≤ b + c → a ≤ b
  | _, _, 0, h => h
  | _, _, c + 1, h => le_of_add_le_add_right c (Nat.le_of_succ_le_succ h)

theorem add_right_cancel {a b c : Nat} (h : a + c = b + c) : a = b :=
  Nat.le_antisymm (le_of_add_le_add_right c (Nat.le_of_eq h))
    (le_of_add_le_add_right c (Nat.le_of_eq h.symm))

theorem add_left_cancel {a b c : Nat} (h : c + a = c + b) : a = b := by
  rw [Nat.add_comm c, Nat.add_comm c] at h; exact add_right_cancel h

theorem lin_core (ρ : List Nat) {G H : Prop} {a b c d : Nat} {A B C D : PE}
    [g : LeF G a b] [h : Hy H c d] [ra : Rf ρ a A] [rb : Rf ρ b B] [rc : Rf ρ c C]
    [rd : Rf ρ d D] (hh : H)
    (chk : leP (PE.add A D).norm (PE.add B C).norm = true) : G := by
  have h1 := leP_sound ρ _ _ chk
  rw [evP_norm, evP_norm] at h1
  have h2 : A.ev ρ + D.ev ρ ≤ B.ev ρ + C.ev ρ := h1
  rw [ra.eq, rb.eq, rc.eq, rd.eq] at h2
  have h3 : a + d ≤ b + d := Nat.le_trans h2 (Nat.add_le_add_left (h.to hh) b)
  exact g.back (le_of_add_le_add_right d h3)

theorem ring_core (ρ : List Nat) {a b : Nat} {A B : PE} [ra : Rf ρ a A] [rb : Rf ρ b B]
    (chk : (leP A.norm B.norm && leP B.norm A.norm) = true) : a = b := by
  have h := and_true_split chk
  have h1 := leP_sound ρ _ _ h.1
  have h2 := leP_sound ρ _ _ h.2
  rw [evP_norm, evP_norm, ra.eq, rb.eq] at h1 h2
  exact Nat.le_antisymm h1 h2

syntax "nring" "[" term,* "]" : tactic
macro_rules
  | `(tactic| nring [$ts,*]) => `(tactic| exact ring_core [$ts,*] (by decide))

syntax "lin" "[" term,* "]" ("using" term,+)? : tactic
macro_rules
  | `(tactic| lin [$ts,*]) => `(tactic| exact lin_core [$ts,*] trivial (by decide))
  | `(tactic| lin [$ts,*] using $h) => `(tactic| exact lin_core [$ts,*] $h (by decide))
  | `(tactic| lin [$ts,*] using $h, $h', $hs,*) =>
    `(tactic| lin [$ts,*] using And.intro $h $h', $hs,*)
  | `(tactic| lin [$ts,*] using $h, $h') =>
    `(tactic| lin [$ts,*] using And.intro $h $h')

end NatKit

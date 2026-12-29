import TruncPolyF2Lower.Base
/-!
# Flag witnesses

Explicit rows `w9`, `w10`, `w11` of flags of lengths 22, 25 and 28, checked by `decide +kernel`
through the verified checker `ok` (`ok_sound`).
-/
set_option genInjectivity false
set_option genCtorIdx false
set_option maxRecDepth 20000
set_option maxHeartbeats 200000000
namespace TruncPolyF2
variable {C : Type}
def every (l : List C) (k : Nat) : List (Row C) → Row C → Bool
  | [], x => Nat.ble k (wt x l)
  | a::r, x => every l k r x && every l k r (plus x a)
def ok (l : List C) : List (Row C) → Bool
  | [] => true
  | a::r => every l (r.length+1) r a && ok l r

theorem every_ok (l : List C) (k) (r : List (Row C)) (x v : Row C)
    (h : every l k r x = true) (hv : Span r v) : k ≤ wt (plus x v) l := by
  induction r generalizing x v with
  | nil =>
    rw [wt_eq _ (x:=plus x v) (y:=x) (fun c => by unfold plus; rw [hv c,Bool.xor_false])]
    exact Nat.le_of_ble_eq_true h
  | cons a r ih =>
    rw [every] at h
    obtain ⟨p,q⟩ := NatKit.and_true_split h
    obtain ⟨b,z,hz,e⟩ := hv
    cases b
    · rw [wt_eq _ (x:=plus x v) (y:=plus x z) (fun c => by unfold plus; rw [e,Bool.false_and,Bool.false_xor])]
      exact ih _ _ p hz
    · rw [wt_eq _ (x:=plus x v) (y:=plus (plus x a) z) (fun c => by
        unfold plus; rw [e]; exact (Bool.xor_assoc _ _ _).symm)]
      exact ih _ _ q hz
theorem ok_sound (l : List C) (r : List (Row C)) (h : ok l r = true) : Good 0 l r := by
  induction r with
  | nil => exact trivial
  | cons x r ih =>
    rw [ok] at h
    obtain ⟨p,q⟩ := NatKit.and_true_split h
    refine ⟨fun v hv => ?_,ih q⟩
    rw [Nat.pow_zero,Nat.one_mul]
    exact every_ok _ _ _ _ _ p hv
def coords : Nat → List Nat
 | 0 => []
 | j+1 => j :: coords j
def expand (r : List Nat) : List (Row Nat) :=
  r.map (fun x j => Nat.beq ((x / 2^j) % 2) 1)
def w9 := [1023,16320,57912,110880,133424,263456,526864,1065248,2097152]
def w10 := [2047,65472,247344,439724,962360,1741184,2130064,4730880,8389120,25167360]
def w11 := [4095,131008,986168,1868340,3885312,6373796,9978784,18759824,39813120,67633152,206045184]
theorem flag9_22_exists : Flag 9 22 :=
  ⟨Nat,coords 22,expand w9,rfl,rfl,ok_sound _ _ (by decide +kernel)⟩
theorem flag10_25_exists : Flag 10 25 :=
  ⟨Nat,coords 25,expand w10,rfl,rfl,ok_sound _ _ (by decide +kernel)⟩
theorem flag11_28_exists : Flag 11 28 :=
  ⟨Nat,coords 28,expand w11,rfl,rfl,ok_sound _ _ (by decide +kernel)⟩
end TruncPolyF2
#print axioms TruncPolyF2.flag11_28_exists

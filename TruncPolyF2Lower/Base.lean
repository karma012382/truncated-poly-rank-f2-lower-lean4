import TruncPolyF2Lower.Support.Kit
/-!
# Rows, spans and weight flags

`ceil m s = ⌈m / 2^s⌉`, the budget recursion and `FG n = Σ_{j<n} ⌈(n-j)/2^j⌉`.
Rows over a coordinate list, F₂ spans (`Span`), the ascending weight condition `Good` and the
flag existence statement `Flag n N`. The binary shift identity `balance`:
wt(g+v) + wt(v) = wt(g) + 2·wt_{outside supp g}(v).
-/
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 3000000
namespace TruncPolyF2
open ArithKit
def ceil (m s : Nat) := (m + 2^s - 1) / 2^s
theorem ceil_spec (m s b : Nat) : ceil m s ≤ b ↔ m ≤ 2^s*b := by
  have hp := PositiveChain.pw_pos (a:=2) (Nat.le_succ 1) s
  have h := ListKit.div_spec (m+2^s-1) hp
  have e := nsub_add_cancel (Nat.le_trans hp (Nat.le_add_left (2^s) m))
  generalize (m+2^s-1) = x at h e
  unfold ceil
  rw [← show x = m+2^s-1 from nsub_eq_of_eq_add e.symm |>.symm]
  generalize 2^s = d at *
  constructor
  · intro t
    have z := Nat.mul_le_mul_left d t
    generalize x/d = q at *
    lin [x,m,d,b,q] using z,h.2,Nat.le_of_eq e.symm
  · intro t
    cases Nat.lt_or_ge b (x/d) with
    | inr k => exact k
    | inl k =>
      have z := Nat.mul_le_mul_left d k
      generalize x/d = q at *
      exfalso
      lin [x,m,d,b,q] using z,h.1,t,Nat.le_of_eq e

def half (m : Nat) := ceil m 1
theorem ceil_div2_succ (m s : Nat) : half (ceil m s) = ceil m (s+1) := by
  have eq (b : Nat) : half (ceil m s) ≤ b ↔ ceil m (s+1) ≤ b := by
    unfold half
    exact (ceil_spec _ 1 _).trans ((ceil_spec m s (2*b)).trans (by
      rw [← nmul_assoc]; exact (ceil_spec m (s+1) b).symm))
  exact Nat.le_antisymm ((eq _).mpr (Nat.le_refl _)) ((eq _).mp (Nat.le_refl _))
def budget : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, s => ceil (n+1) s + budget n (s+1)
def FG (n : Nat) := budget n 0
theorem sizes : FG 9 = 21 ∧ FG 10 = 24 ∧ FG 11 = 27 := by decide +kernel

variable {C : Type}
abbrev Row (C : Type) := C → Bool
def plus (x y : Row C) : Row C := fun c => x c ^^ y c
def bit : Bool → Nat | false => 0 | true => 1
def wt (x : Row C) : List C → Nat
  | [] => 0
  | a::l => wt x l + bit (x a)
def All (P : C → Prop) : List C → Prop
  | [] => True
  | a::l => P a ∧ All P l
def Span : List (Row C) → Row C → Prop
  | [], y => ∀ c, y c = false
  | x::r, y => ∃ (b : Bool) (z : Row C), Span r z ∧ ∀ c, y c = ((b && x c) ^^ z c)
def Good (s : Nat) (l : List C) : List (Row C) → Prop
  | [] => True
  | x::r => (∀ z, Span r z → r.length+1 ≤ 2^s * wt (plus x z) l) ∧ Good s l r
def Flag (n N : Nat) := ∃ (C : Type) (l : List C) (r : List (Row C)),
  l.length = N ∧ r.length = n ∧ Good 0 l r

theorem wt_eq {x y : Row C} (l : List C) (h : ∀ c, x c = y c) : wt x l = wt y l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [wt,wt,ih,h]
theorem wt_zero (l : List C) (x : Row C) (h : All (fun c => x c = false) l) : wt x l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [wt,h.1,ih h.2]; rfl
theorem zerospan (r : List (Row C)) : Span r (fun _ => false) := by
  induction r with
  | nil => exact fun _ => rfl
  | cons a r ih => exact ⟨false,_,ih,fun _ => rfl⟩
theorem span_add {r : List (Row C)} {x y} (hx : Span r x) (hy : Span r y) :
    Span r (plus x y) := by
  induction r generalizing x y with
  | nil => intro c; unfold plus; rw [hx,hy]; rfl
  | cons a r ih =>
    obtain ⟨b,v,hv,ev⟩ := hx
    obtain ⟨d,w,hw,ew⟩ := hy
    refine ⟨b ^^ d,_,ih hv hw,fun c => ?_⟩
    unfold plus
    rw [ev,ew]
    cases b <;> cases d <;> cases a c <;> cases v c <;> cases w c <;> rfl
theorem span_step {r : List (Row C)} {z} (h : Span r z) (a : Row C) : Span (a::r) z :=
  ⟨false,z,h,fun _ => (Bool.false_xor _).symm⟩

theorem minimum (l : List C) (r : List (Row C)) (a : Row C) :
    ∃ v, Span r v ∧ ∀ z, Span r z → wt (plus a v) l ≤ wt (plus a z) l := by
  induction r generalizing a with
  | nil =>
    refine ⟨_,zerospan [],fun z hz => Nat.le_of_eq (wt_eq l (fun c => ?_))⟩
    unfold plus; rw [hz]
  | cons x r ih =>
    have branch (b : Bool) : ∃ v, Span (x::r) v ∧ ∀ z, Span r z →
        wt (plus a v) l ≤ wt (plus a (fun c => (b && x c) ^^ z c)) l := by
      let t := fun c => a c ^^ (b && x c)
      obtain ⟨w,hw,hm⟩ := ih t
      have e (z : Row C) : wt (plus a (fun c => (b && x c) ^^ z c)) l = wt (plus t z) l :=
        wt_eq _ (fun c => (Bool.xor_assoc _ _ _).symm)
      refine ⟨_,⟨b,w,hw,fun _ => rfl⟩,fun z hz => ?_⟩
      rw [e,e]; exact hm _ hz
    obtain ⟨v,hv,mv⟩ := branch false
    obtain ⟨w,hw,mw⟩ := branch true
    cases Nat.le_total (wt (plus a v) l) (wt (plus a w) l) with
    | inl t =>
      refine ⟨_,hv,fun z hz => ?_⟩
      obtain ⟨b,u,hu,e⟩ := hz
      rw [wt_eq l (x:=plus a z) (y:=plus a (fun c => (b && x c) ^^ u c)) (fun c => congrArg (a c ^^ ·) (e c))]
      cases b
      · exact mv _ hu
      · exact Nat.le_trans t (mw _ hu)
    | inr t =>
      refine ⟨_,hw,fun z hz => ?_⟩
      obtain ⟨b,u,hu,e⟩ := hz
      rw [wt_eq l (x:=plus a z) (y:=plus a (fun c => (b && x c) ^^ u c)) (fun c => congrArg (a c ^^ ·) (e c))]
      cases b
      · exact Nat.le_trans t (mv _ hu)
      · exact mw _ hu

def keep (g : Row C) (b : Bool) : List C → List C
  | [] => []
  | c::l => bif g c == b then c::keep g b l else keep g b l

theorem balance (l : List C) (g v : Row C) :
    wt (plus g v) l + wt v l = wt g l + 2 * wt v (keep g false l) := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [wt,wt,wt,keep]
    change wt (plus g v) l + bit (g c ^^ v c) + _ = _
    cases eg : g c
    · change _ = _ + 2 * wt v (c :: keep g false l)
      rw [wt]
      cases ev : v c
      · exact ih
      · change wt (plus g v) l + 1 + (wt v l+1) = wt g l + 2*(wt v (keep g false l)+1)
        rw [Nat.mul_succ, ← Nat.add_assoc (wt g l), ← ih, Nat.add_right_comm _ 1 (wt v l + 1)]
        rfl
    · change _ = wt g l + 1 + 2 * wt v (keep g false l)
      rw [Nat.add_right_comm (wt g l), ← ih]
      cases v c
      · exact Nat.add_right_comm _ 1 _
      · rfl
end TruncPolyF2
#print axioms TruncPolyF2.ceil_spec
#print axioms TruncPolyF2.minimum
#print axioms TruncPolyF2.balance

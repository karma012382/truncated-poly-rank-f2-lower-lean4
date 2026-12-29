import TruncPolyF2Lower.End
/-!
# Public statements

Textbook definitions, independent of the internal vocabulary of the library:

* `MyT n a b k` is coefficient `k` of the product of two binary polynomials of degree `< n`,
  truncated modulo `X^n`: `⊕_{t ≤ k} a_t b_{k-t}`.
* `MyAlg n r U V W` says that `U V W : Fin r → Fin n → Bool` is a bilinear F₂ algorithm with `r`
  products for this product: `MyT n a b k = ⊕_{c < r} ⟨U c, a⟩ ⟨V c, b⟩ W c k` for all `a b k`.
  The least such `r` is the bilinear rank `R_{F_2}(T_n)`.
* `fg n = Σ_{j<n} ⌈(n-j)/2^j⌉`, written with natural-number division.

Main statements (all checked without axioms):

* `rank_ge_FG` : every bilinear F₂ algorithm for `T_n` has at least `fg n` products (every `n`);
  `rank12_ge_31` is the case `n = 12`.
* `rank9_ge_22`, `rank10_ge_25`, `rank11_ge_28` : if the tight CNF `emitTightCNF n` is unsatisfiable,
  every algorithm has at least `fg n + 1` = 22, 25, 28 products. `rank_of_dimacs` derives the same from a
  numbered clause list that decodes into the symbolic CNF (`Printed`).
* `flag9_22`, `flag10_25`, `flag11_28` : under the same hypotheses the shortest length of a binary
  flag code with the ascending weight condition is exactly 22, 25, 28; the witnesses
  `flag9_22_witness`, `flag10_25_witness`, `flag11_28_witness` hold without hypotheses.
-/
set_option genInjectivity false
set_option genCtorIdx false

namespace TruncPolyF2Lower

/-! ## Textbook definitions -/

/-- `xsum f m = f 0 ⊕ f 1 ⊕ … ⊕ f (m-1)` -/
def xsum (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | m+1 => xsum f m ^^ f m

/-- zero extension of a length-n vector -/
def padB {n : Nat} (f : Fin n → Bool) (t : Nat) : Bool := if h : t < n then f ⟨t, h⟩ else false

/-- truncated product: coefficient k of a·b mod X^n is ⊕_{t ≤ k} a_t b_{k-t} -/
def MyT (n : Nat) (a b : Fin n → Bool) (k : Fin n) : Bool :=
  xsum (fun t => padB a t && padB b (k.val - t)) (k.val + 1)

/-- F₂ inner product -/
def MyDot {n : Nat} (x y : Fin n → Bool) : Bool := xsum (fun t => padB x t && padB y t) n

/-- a bilinear F₂ algorithm with r products for the n-truncated product -/
def MyAlg (n r : Nat) (U V W : Fin r → Fin n → Bool) : Prop :=
  ∀ (a b : Fin n → Bool) (k : Fin n),
    MyT n a b k = xsum (padB (fun c => MyDot (U c) a && MyDot (V c) b && W c k)) r

/-- `sumTo f m = f 0 + f 1 + … + f (m-1)` -/
def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m+1 => sumTo f m + f m

/-- `fg n = Σ_{j<n} ⌈(n-j)/2^j⌉` -/
def fg (n : Nat) : Nat := sumTo (fun j => (n - j + 2 ^ j - 1) / 2 ^ j) n

theorem fg_values : fg 9 = 21 ∧ fg 10 = 24 ∧ fg 11 = 27 ∧ fg 12 = 31 := ⟨rfl, rfl, rfl, rfl⟩

/-! ## Agreement with the library definitions -/

theorem xsum_congr {f g : Nat → Bool} (h : ∀ i, f i = g i) (m : Nat) : xsum f m = xsum g m := by
  induction m with
  | zero => rfl
  | succ m ih => show (xsum f m ^^ f m) = (xsum g m ^^ g m); rw [ih, h m]

theorem xsum_shift (f : Nat → Bool) (m : Nat) :
    xsum f (m+1) = (f 0 ^^ xsum (fun i => f (i+1)) m) := by
  induction m with
  | zero => show (false ^^ f 0) = (f 0 ^^ false); cases f 0 <;> rfl
  | succ m ih =>
    show (xsum f (m+1) ^^ f (m+1)) = (f 0 ^^ (xsum (fun i => f (i+1)) m ^^ f (m+1)))
    rw [ih]
    cases f 0 <;> cases xsum (fun i => f (i+1)) m <;> cases f (m+1) <;> rfl

/-- `j+1-(i+1) = j-i`, proved directly (the core lemma `Nat.add_sub_add_right` uses `propext`) -/
theorem sub_ss (j i : Nat) : j + 1 - (i + 1) = j - i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg Nat.pred ih

theorem conv_eq (a b : Nat → Bool) (j : Nat) :
    TruncPolyF2.conv a b j = xsum (fun i => a i && b (j - i)) (j+1) := by
  induction j generalizing a with
  | zero => show (a 0 && b 0) = (false ^^ (a 0 && b 0)); cases a 0 <;> cases b 0 <;> rfl
  | succ j ih =>
    rw [xsum_shift]
    show ((a 0 && b (j+1)) ^^ TruncPolyF2.conv (TruncPolyF2.sh a) b j) = _
    rw [ih]
    show _ = ((a 0 && b (j+1)) ^^ _)
    exact congrArg ((a 0 && b (j+1)) ^^ ·)
      (xsum_congr (fun i => congrArg (a (i+1) && ·) (congrArg b (sub_ss j i).symm)) _)

theorem T_eq (n : Nat) (a b : Fin n → Bool) (k : Fin n) : TruncPolyF2.T n a b k = MyT n a b k :=
  conv_eq _ _ _

theorem parity_map {C D : Type} (f : D → Bool) (g : C → D) (l : List C) :
    TruncPolyF2.parity f (l.map g) = TruncPolyF2.parity (fun c => f (g c)) l := by
  induction l with
  | nil => rfl
  | cons c l ih => show (f (g c) ^^ TruncPolyF2.parity f (l.map g)) = (f (g c) ^^ _); rw [ih]

theorem parity_eq (r : Nat) (f : Fin r → Bool) :
    TruncPolyF2.parity f (TruncPolyF2.indices r) = xsum (padB f) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [xsum_shift]
    show (f ⟨0, Nat.zero_lt_succ r⟩ ^^ TruncPolyF2.parity f ((TruncPolyF2.indices r).map Fin.succ)) = _
    rw [parity_map, ih]
    have h0 : padB f 0 = f ⟨0, Nat.zero_lt_succ r⟩ := dite_eq_left (Nat.zero_lt_succ r)
    rw [h0]
    refine congrArg (f ⟨0, Nat.zero_lt_succ r⟩ ^^ ·) (xsum_congr (fun t => ?_) r)
    by_cases h : t < r
    · show padB (fun c => f (Fin.succ c)) t = padB f (t+1)
      unfold padB
      rw [dite_eq_left h, dite_eq_left (Nat.succ_lt_succ h)]
      rfl
    · show padB (fun c => f (Fin.succ c)) t = padB f (t+1)
      unfold padB
      rw [dite_eq_right h, dite_eq_right (fun e => h (Nat.lt_of_succ_lt_succ e))]

theorem dot_eq {n : Nat} (x y : Fin n → Bool) : TruncPolyF2.dot x y = MyDot x y := by
  unfold TruncPolyF2.dot MyDot
  rw [parity_eq]
  refine xsum_congr (fun t => ?_) n
  unfold padB
  by_cases h : t < n
  · rw [dite_eq_left h, dite_eq_left h, dite_eq_left h]
  · rw [dite_eq_right h, dite_eq_right h, dite_eq_right h]; rfl

/-- every algorithm in the textbook sense is a `TruncPolyF2.BilinearDecomp` -/
def toDecomp {n r : Nat} {U V W : Fin r → Fin n → Bool} (alg : MyAlg n r U V W) :
    TruncPolyF2.BilinearDecomp n r where
  u := U
  v := V
  w := W
  spec := fun a b k => by
    rw [T_eq, alg a b k, parity_eq]
    refine xsum_congr (fun t => ?_) r
    unfold padB
    by_cases h : t < r
    · rw [dite_eq_left h, dite_eq_left h]
      show (MyDot (U ⟨t, h⟩) a && MyDot (V ⟨t, h⟩) b && W ⟨t, h⟩ k) =
        (TruncPolyF2.dot (U ⟨t, h⟩) a && TruncPolyF2.dot (V ⟨t, h⟩) b && W ⟨t, h⟩ k)
      rw [dot_eq, dot_eq]
    · rw [dite_eq_right h, dite_eq_right h]

theorem sumTo_congr {f g : Nat → Nat} (h : ∀ i, f i = g i) (m : Nat) : sumTo f m = sumTo g m := by
  induction m with
  | zero => rfl
  | succ m ih => show sumTo f m + f m = sumTo g m + g m; rw [ih, h m]

theorem sumTo_shift (f : Nat → Nat) (m : Nat) :
    sumTo f (m+1) = f 0 + sumTo (fun i => f (i+1)) m := by
  induction m with
  | zero => exact Nat.zero_add (f 0)
  | succ m ih =>
    show sumTo f (m+1) + f (m+1) = f 0 + (sumTo (fun i => f (i+1)) m + f (m+1))
    rw [ih]
    exact Nat.add_assoc _ _ _

theorem add_one_add (s i : Nat) : s + 1 + i = s + (i + 1) := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg (· + 1) ih

theorem budget_sum (m : Nat) : ∀ s,
    TruncPolyF2.budget m s = sumTo (fun j => TruncPolyF2.ceil (m - j) (s + j)) m := by
  induction m with
  | zero => intro s; rfl
  | succ m ih =>
    intro s
    rw [sumTo_shift]
    show TruncPolyF2.ceil (m+1) s + TruncPolyF2.budget m (s+1) = _
    rw [ih (s+1)]
    exact congrArg (TruncPolyF2.ceil (m+1) s + ·) (sumTo_congr (fun i => by
      show TruncPolyF2.ceil (m - i) (s + 1 + i) = TruncPolyF2.ceil (m + 1 - (i + 1)) (s + (i + 1))
      rw [sub_ss, add_one_add]) m)

/-- the closed form: the library's `FG` is `fg` -/
theorem FG_eq_fg (n : Nat) : TruncPolyF2.FG n = fg n :=
  (budget_sum n 0).trans (sumTo_congr (fun j =>
    congrArg (fun t => (n - j + 2 ^ t - 1) / 2 ^ t) (Nat.zero_add j)) n)

/-! ## Main statements -/

/-- for every `n`, every bilinear F₂ algorithm for `T_n` has at least `fg n` products -/
theorem rank_ge_FG (n r : Nat) (U V W : Fin r → Fin n → Bool) (alg : MyAlg n r U V W) : fg n ≤ r :=
  FG_eq_fg n ▸ (TruncPolyF2.normalize (TruncPolyF2.rank_to_flag (toDecomp alg))).1

/-- every bilinear F₂ algorithm for the 12-truncated product has at least 31 products -/
theorem rank12_ge_31 (r : Nat) (U V W : Fin r → Fin 12 → Bool) (alg : MyAlg 12 r U V W) : 31 ≤ r :=
  rank_ge_FG 12 r U V W alg

/-- general reduction: UNSAT of the tight CNF for `n` gives at least `fg n + 1` products -/
theorem rank_ge_FG_succ (n : Nat) (h : TruncPolyF2.UNSAT (TruncPolyF2.emitTightCNF n))
    (r : Nat) (U V W : Fin r → Fin n → Bool) (alg : MyAlg n r U V W) : fg n + 1 ≤ r :=
  FG_eq_fg n ▸ TruncPolyF2.rank_lower h r (toDecomp alg)

/-- the same from a numbered clause list `d` whose decoded clauses all belong to the symbolic CNF -/
theorem rank_of_dimacs (n : Nat) {key : Nat → TruncPolyF2.Var} {d : TruncPolyF2.Dimacs}
    (p : TruncPolyF2.Printed key (TruncPolyF2.emitTightCNF n) d) (u : TruncPolyF2.NumberUNSAT d)
    (r : Nat) (U V W : Fin r → Fin n → Bool) (alg : MyAlg n r U V W) : fg n + 1 ≤ r :=
  rank_ge_FG_succ n (TruncPolyF2.printed_unsat p u) r U V W alg

theorem rank9_ge_22 (h : TruncPolyF2.UNSAT (TruncPolyF2.emitTightCNF 9))
    (r : Nat) (U V W : Fin r → Fin 9 → Bool) (alg : MyAlg 9 r U V W) : 22 ≤ r :=
  rank_ge_FG_succ 9 h r U V W alg

theorem rank10_ge_25 (h : TruncPolyF2.UNSAT (TruncPolyF2.emitTightCNF 10))
    (r : Nat) (U V W : Fin r → Fin 10 → Bool) (alg : MyAlg 10 r U V W) : 25 ≤ r :=
  rank_ge_FG_succ 10 h r U V W alg

theorem rank11_ge_28 (h : TruncPolyF2.UNSAT (TruncPolyF2.emitTightCNF 11))
    (r : Nat) (U V W : Fin r → Fin 11 → Bool) (alg : MyAlg 11 r U V W) : 28 ≤ r :=
  rank_ge_FG_succ 11 h r U V W alg

/-- explicit flags of lengths 22, 25, 28 (no hypothesis) -/
theorem flag9_22_witness : TruncPolyF2.Flag 9 22 := TruncPolyF2.flag9_22_exists
theorem flag10_25_witness : TruncPolyF2.Flag 10 25 := TruncPolyF2.flag10_25_exists
theorem flag11_28_witness : TruncPolyF2.Flag 11 28 := TruncPolyF2.flag11_28_exists

/-- exact shortest flag lengths under the UNSAT hypotheses -/
theorem flag9_22 (u : TruncPolyF2.UNSAT (TruncPolyF2.emitTightCNF 9)) : TruncPolyF2.FlagExact 9 22 :=
  (TruncPolyF2.flag9 u).1
theorem flag10_25 (u : TruncPolyF2.UNSAT (TruncPolyF2.emitTightCNF 10)) : TruncPolyF2.FlagExact 10 25 :=
  (TruncPolyF2.flag10 u).1
theorem flag11_28 (u : TruncPolyF2.UNSAT (TruncPolyF2.emitTightCNF 11)) : TruncPolyF2.FlagExact 11 28 :=
  (TruncPolyF2.flag11 u).1

/-- `FlagExact`, `FlagGE` and `Flag` unfolded for n = 11 -/
theorem flag11_28_unfolded (u : TruncPolyF2.UNSAT (TruncPolyF2.emitTightCNF 11)) :
    (∀ N, TruncPolyF2.Flag 11 N → 28 ≤ N) ∧
    ∃ (C : Type) (l : List C) (rows : List (C → Bool)),
      l.length = 28 ∧ rows.length = 11 ∧ TruncPolyF2.Good 0 l rows :=
  ⟨(flag11_28 u).1, (flag11_28 u).2⟩

/-- non-vacuity of `MyAlg`: the one-product algorithm for n = 1 -/
theorem alg_nonvacuous : MyAlg 1 1 (fun _ _ => true) (fun _ _ => true) (fun _ _ => true) := by
  intro a b k
  have e : k.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ k.isLt)
  unfold MyT
  rw [e]
  show (false ^^ (padB a 0 && padB b 0)) =
    (false ^^ ((false ^^ (true && padB a 0)) && (false ^^ (true && padB b 0)) && true))
  cases padB a 0 <;> cases padB b 0 <;> rfl

end TruncPolyF2Lower

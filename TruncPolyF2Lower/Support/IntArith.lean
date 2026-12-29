/-
  IntArith: axiom-free arithmetic foundations.
  * Natural-number and integer laws whose core proofs use `propext` are proved again here.
  * A polynomial identity checker `ring` with a soundness proof (no meta code; the kernel evaluates).
  * `noncomputable def`: no executable code is generated, so no auxiliary unsafe declarations appear.
  * `genInjectivity false`: the generated `injEq` theorems use `propext`, so they are switched off.
-/
set_option genInjectivity false
set_option genCtorIdx false
namespace ArithKit

/-! ## 1. Natural numbers -/

theorem nmul_assoc (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, ih]

theorem nadd_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

theorem nadd_left_cancel {a b c : Nat} (h : a + b = a + c) : b = c := by
  induction a with
  | zero => rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | succ a ih => rw [Nat.succ_add, Nat.succ_add] at h; exact ih (Nat.succ.inj h)

theorem nadd_right_cancel {a b c : Nat} (h : a + c = b + c) : a = b := by
  rw [Nat.add_comm a, Nat.add_comm b] at h; exact nadd_left_cancel h

theorem nadd_sub_cancel (a b : Nat) : a + b - b = a := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.add_succ, Nat.succ_sub_succ]; exact ih

theorem nadd_sub_cancel_left (a b : Nat) : b + a - b = a := by
  rw [Nat.add_comm]; exact nadd_sub_cancel a b

theorem nsub_add_cancel {a b : Nat} (h : b ≤ a) : a - b + b = a := by
  obtain ⟨c, hc⟩ := Nat.le.dest h
  rw [← hc, nadd_sub_cancel_left, Nat.add_comm]

theorem nsub_eq_of_eq_add {a b c : Nat} (h : a = c + b) : a - b = c := by
  rw [h]; exact nadd_sub_cancel c b

/-! ## 2. Integer ring laws -/

theorem sn_succ (m n : Nat) : Int.subNatNat (m+1) (n+1) = Int.subNatNat m n := by
  unfold Int.subNatNat
  rw [Nat.succ_sub_succ, Nat.succ_sub_succ]

theorem sn_add (k m n : Nat) : Int.subNatNat (k+m) (k+n) = Int.subNatNat m n := by
  induction k with
  | zero => rw [Nat.zero_add, Nat.zero_add]
  | succ k ih => rw [Nat.succ_add, Nat.succ_add]; exact (sn_succ _ _).trans ih

theorem sn_eq {m n p q : Nat} (h : m + q = p + n) :
    Int.subNatNat m n = Int.subNatNat p q := by
  rw [← sn_add q m n, ← sn_add n p q, Nat.add_comm q m, h, Nat.add_comm p n, Nat.add_comm q n]

theorem sn_zero (m : Nat) : Int.subNatNat m 0 = Int.ofNat m := by
  unfold Int.subNatNat
  rw [Nat.zero_sub]; rfl

theorem sn_self_add (n k : Nat) : Int.subNatNat (n+k) n = Int.ofNat k :=
  (sn_add n k 0).trans (sn_zero k)

theorem sn_neg_add (m k : Nat) : Int.subNatNat m (m+(k+1)) = Int.negSucc k :=
  sn_add m 0 (k+1)

/-- Every integer is a difference of two natural numbers. -/
theorem sn_rep (a : Int) : ∃ m n, a = Int.subNatNat m n := by
  cases a with
  | ofNat m => exact ⟨m, 0, (sn_zero m).symm⟩
  | negSucc n => exact ⟨0, n+1, rfl⟩

/-- Normal form of a difference: `m = n + k` or `n = m + (k+1)`. -/
theorem sn_cases (m n : Nat) :
    (∃ k, m = n + k) ∨ (∃ k, n = m + (k+1)) := by
  cases Nat.lt_or_ge m n with
  | inl h =>
    obtain ⟨k, hk⟩ := Nat.le.dest h
    exact Or.inr ⟨k, by rw [← hk, Nat.succ_add]; rfl⟩
  | inr h =>
    obtain ⟨k, hk⟩ := Nat.le.dest h
    exact Or.inl ⟨k, hk.symm⟩

theorem sn_add_sn (a b c d : Nat) :
    Int.subNatNat a b + Int.subNatNat c d = Int.subNatNat (a+c) (b+d) := by
  cases sn_cases a b with
  | inl h =>
    obtain ⟨k, rfl⟩ := h
    cases sn_cases c d with
    | inl h' =>
      obtain ⟨l, rfl⟩ := h'
      rw [sn_self_add, sn_self_add, Nat.add_add_add_comm, sn_self_add]; rfl
    | inr h' =>
      obtain ⟨l, rfl⟩ := h'
      rw [sn_self_add, sn_neg_add]
      show Int.subNatNat k (l+1) = _
      apply sn_eq
      rw [Nat.add_assoc b k c, ← Nat.add_assoc b c (l+1), ← Nat.add_assoc k, Nat.add_comm k (b+c),
        Nat.add_assoc b c k, Nat.add_comm c k]
  | inr h =>
    obtain ⟨k, rfl⟩ := h
    cases sn_cases c d with
    | inl h' =>
      obtain ⟨l, rfl⟩ := h'
      rw [sn_neg_add, sn_self_add]
      show Int.subNatNat l (k+1) = _
      apply sn_eq
      rw [Nat.add_assoc a (k+1) d, Nat.add_left_comm l a, Nat.add_assoc a (d+l),
        Nat.add_comm (k+1) d, ← Nat.add_assoc l d, Nat.add_comm l d]
    | inr h' =>
      obtain ⟨l, rfl⟩ := h'
      rw [sn_neg_add, sn_neg_add, Nat.add_add_add_comm]
      show Int.negSucc (k+l+1) = _
      have e : (k+1) + (l+1) = (k+l+1)+1 := by
        rw [Nat.add_add_add_comm]
      rw [e, sn_neg_add]

theorem neg_sn (a b : Nat) : -Int.subNatNat a b = Int.subNatNat b a := by
  cases sn_cases a b with
  | inl h =>
    obtain ⟨k, rfl⟩ := h
    rw [sn_self_add]
    cases k with
    | zero => exact (sn_self_add b 0).symm
    | succ k => rw [sn_neg_add]; rfl
  | inr h => obtain ⟨k, rfl⟩ := h; rw [sn_neg_add, sn_self_add]; rfl

theorem zadd_comm (a b : Int) : a + b = b + a := by
  obtain ⟨m, n, rfl⟩ := sn_rep a
  obtain ⟨p, q, rfl⟩ := sn_rep b
  rw [sn_add_sn, sn_add_sn, Nat.add_comm m, Nat.add_comm n]

theorem zadd_assoc (a b c : Int) : a + b + c = a + (b + c) := by
  obtain ⟨m, n, rfl⟩ := sn_rep a
  obtain ⟨p, q, rfl⟩ := sn_rep b
  obtain ⟨r, s, rfl⟩ := sn_rep c
  rw [sn_add_sn, sn_add_sn, sn_add_sn, sn_add_sn, Nat.add_assoc, Nat.add_assoc]

theorem zadd_zero (a : Int) : a + 0 = a := by
  cases a with
  | ofNat m => rfl
  | negSucc n => rfl

theorem zzero_add (a : Int) : 0 + a = a := by rw [zadd_comm, zadd_zero]

theorem zadd_neg (a : Int) : a + -a = 0 := by
  obtain ⟨m, n, rfl⟩ := sn_rep a
  rw [neg_sn, sn_add_sn, Nat.add_comm n m]
  exact sn_self_add (m+n) 0

theorem zneg_add_self (a : Int) : -a + a = 0 := by rw [zadd_comm, zadd_neg]

theorem zneg_ofNat_mul_ofNat (m n : Nat) :
    -(Int.ofNat m) * Int.ofNat n = -(Int.ofNat (m*n)) := by
  cases m with
  | zero => rw [Nat.zero_mul]; show Int.ofNat (0*n) = _; rw [Nat.zero_mul]; rfl
  | succ m => rfl

theorem zneg_mul (a b : Int) : -a * b = -(a*b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact zneg_ofNat_mul_ofNat m n
    | negSucc n =>
      cases m with
      | zero =>
        show Int.negOfNat (0 * (n+1)) = -(Int.negOfNat (0 * (n+1)))
        rw [Nat.zero_mul]; rfl
      | succ m =>
        show Int.ofNat ((m+1) * (n+1)) = -(Int.negOfNat ((m+1) * (n+1)))
        rw [Int.negOfNat_eq, Int.neg_neg]
  | negSucc m =>
    cases b with
    | ofNat n =>
      show Int.ofNat ((m+1) * n) = -(Int.negOfNat ((m+1) * n))
      rw [Int.negOfNat_eq, Int.neg_neg]
    | negSucc n => rfl

theorem zmul_comm (a b : Int) : a * b = b * a := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact congrArg Int.ofNat (Nat.mul_comm m n)
    | negSucc n => exact congrArg Int.negOfNat (Nat.mul_comm m (n+1))
  | negSucc m =>
    cases b with
    | ofNat n => exact congrArg Int.negOfNat (Nat.mul_comm (m+1) n)
    | negSucc n => exact congrArg Int.ofNat (Nat.mul_comm (m+1) (n+1))

theorem zmul_neg (a b : Int) : a * -b = -(a*b) := by
  rw [zmul_comm, zneg_mul, zmul_comm]

/-- Every integer is a natural number or the negation of one. -/
theorem zsign_cases (a : Int) : (∃ n, a = Int.ofNat n) ∨ (∃ n, a = -Int.ofNat n) := by
  cases a with
  | ofNat m => exact Or.inl ⟨m, rfl⟩
  | negSucc n => exact Or.inr ⟨n+1, rfl⟩

theorem zmul_assoc (a b c : Int) : a * b * c = a * (b * c) := by
  have h1 : ∀ m n k, Int.ofNat m * Int.ofNat n * Int.ofNat k
      = Int.ofNat m * (Int.ofNat n * Int.ofNat k) :=
    fun m n k => congrArg Int.ofNat (nmul_assoc m n k)
  have h2 : ∀ m n (c : Int), Int.ofNat m * Int.ofNat n * c
      = Int.ofNat m * (Int.ofNat n * c) := by
    intro m n c
    cases zsign_cases c with
    | inl hc => obtain ⟨k, rfl⟩ := hc; exact h1 m n k
    | inr hc => obtain ⟨k, rfl⟩ := hc; rw [zmul_neg, zmul_neg, zmul_neg, h1]
  have h3 : ∀ m (b c : Int), Int.ofNat m * b * c = Int.ofNat m * (b * c) := by
    intro m b c
    cases zsign_cases b with
    | inl hb => obtain ⟨n, rfl⟩ := hb; exact h2 m n c
    | inr hb => obtain ⟨n, rfl⟩ := hb; rw [zmul_neg, zneg_mul, zneg_mul, zmul_neg, h2]
  cases zsign_cases a with
  | inl ha => obtain ⟨m, rfl⟩ := ha; exact h3 m b c
  | inr ha => obtain ⟨m, rfl⟩ := ha; rw [zneg_mul, zneg_mul, zneg_mul, h3]

theorem sn_mul_ofNat (c d n : Nat) :
    Int.ofNat n * Int.subNatNat c d = Int.subNatNat (n*c) (n*d) := by
  cases sn_cases c d with
  | inl h =>
    obtain ⟨k, rfl⟩ := h
    rw [sn_self_add, Nat.mul_add, sn_self_add]; rfl
  | inr h =>
    obtain ⟨k, rfl⟩ := h
    rw [sn_neg_add, Nat.mul_add]
    show Int.negOfNat (n * (k+1)) = _
    rw [Int.negOfNat_eq, ← sn_zero, neg_sn]
    exact (sn_add (n*c) 0 _).symm

theorem zmul_add (a b c : Int) : a * (b + c) = a * b + a * c := by
  have key : ∀ m (b c : Int), Int.ofNat m * (b + c) = Int.ofNat m * b + Int.ofNat m * c := by
    intro m b c
    obtain ⟨p, q, rfl⟩ := sn_rep b
    obtain ⟨r, s, rfl⟩ := sn_rep c
    rw [sn_add_sn, sn_mul_ofNat, sn_mul_ofNat, sn_mul_ofNat, sn_add_sn, Nat.mul_add, Nat.mul_add]
  have negadd : ∀ x y : Int, -(x + y) = -x + -y := by
    intro x y
    obtain ⟨p, q, rfl⟩ := sn_rep x
    obtain ⟨r, s, rfl⟩ := sn_rep y
    rw [sn_add_sn, neg_sn, neg_sn, neg_sn, sn_add_sn]
  cases zsign_cases a with
  | inl ha => obtain ⟨m, rfl⟩ := ha; exact key m b c
  | inr ha => obtain ⟨m, rfl⟩ := ha; rw [zneg_mul, zneg_mul, zneg_mul, key, negadd]

theorem zadd_mul (a b c : Int) : (a + b) * c = a * c + b * c := by
  rw [zmul_comm, zmul_add, zmul_comm c a, zmul_comm c b]

theorem zneg_add (a b : Int) : -(a + b) = -a + -b := by
  rw [Int.neg_eq_neg_one_mul, zmul_add, ← Int.neg_eq_neg_one_mul, ← Int.neg_eq_neg_one_mul]

theorem zmul_zero (a : Int) : a * 0 = 0 := Int.mul_zero a
theorem zzero_mul (a : Int) : 0 * a = 0 := by rw [zmul_comm, zmul_zero]
theorem zmul_one (a : Int) : a * 1 = a := by rw [zmul_comm, Int.one_mul]

theorem zadd_add_add_comm (a b c d : Int) : a + b + (c + d) = a + c + (b + d) := by
  rw [zadd_assoc, zadd_assoc, ← zadd_assoc b c d, zadd_comm b c, zadd_assoc c b d]

theorem zadd_left_comm (a b c : Int) : a + (b + c) = b + (a + c) := by
  rw [← zadd_assoc, zadd_comm a b, zadd_assoc]

theorem zmul_left_comm (a b c : Int) : a * (b * c) = b * (a * c) := by
  rw [← zmul_assoc, zmul_comm a b, zmul_assoc]

/-! ## 3. Polynomial identity checker

`E` is an expression in variables and constants with `+`, `-`, `*` (no division). `norm` expands it into a
list of monomials, and `ringE` is the soundness theorem: if every coefficient of the expanded difference is 0,
the two expressions agree under every assignment. Usage:
`ring3 x y z (fun x y z => lhs) (fun x y z => rhs) rfl`; the kernel checks `rfl` by evaluation. -/

inductive E where
  | v (i : Nat)
  | c (n : Int)
  | add (a b : E)
  | mul (a b : E)
  | neg (a : E)
  | sub (a b : E)

instance : Add E := ⟨E.add⟩
instance : Mul E := ⟨E.mul⟩
instance : Neg E := ⟨E.neg⟩
instance : Sub E := ⟨E.sub⟩
instance (n : Nat) : OfNat E n := ⟨E.c (Int.ofNat n)⟩

noncomputable def E.ev (ρ : Nat → Int) : E → Int
  | .v i => ρ i
  | .c n => n
  | .add a b => a.ev ρ + b.ev ρ
  | .mul a b => a.ev ρ * b.ev ρ
  | .neg a => -a.ev ρ
  | .sub a b => a.ev ρ - b.ev ρ

/-- Lists of (monomial, coefficient); a monomial is a sorted list of variable indices -/
abbrev Poly := List (List Nat × Int)

noncomputable def evM (ρ : Nat → Int) : List Nat → Int
  | [] => 1
  | i :: m => ρ i * evM ρ m

noncomputable def evP (ρ : Nat → Int) : Poly → Int
  | [] => 0
  | (m, c) :: p => c * evM ρ m + evP ρ p

noncomputable def insM (i : Nat) : List Nat → List Nat
  | [] => [i]
  | j :: m => match Nat.ble i j with
    | true => i :: j :: m
    | false => j :: insM i m

noncomputable def mulM : List Nat → List Nat → List Nat
  | [], m => m
  | i :: l, m => insM i (mulM l m)

noncomputable def eqM : List Nat → List Nat → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | i :: l, j :: m => match Nat.beq i j with
    | true => eqM l m
    | false => false

noncomputable def ltM : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | i :: l, j :: m => match Nat.beq i j with
    | true => ltM l m
    | false => Nat.ble i j

noncomputable def insP (m : List Nat) (c : Int) : Poly → Poly
  | [] => [(m, c)]
  | (m', c') :: p => match eqM m m' with
    | true => (m', c + c') :: p
    | false => match ltM m m' with
      | true => (m, c) :: (m', c') :: p
      | false => (m', c') :: insP m c p

noncomputable def addP : Poly → Poly → Poly
  | [], q => q
  | (m, c) :: p, q => insP m c (addP p q)

noncomputable def mulT (m : List Nat) (c : Int) : Poly → Poly
  | [] => []
  | (m', c') :: p => (mulM m m', c * c') :: mulT m c p

noncomputable def mulP : Poly → Poly → Poly
  | [], _ => []
  | (m, c) :: p, q => addP (mulT m c q) (mulP p q)

noncomputable def E.norm : E → Poly
  | .v i => [([i], 1)]
  | .c n => [([], n)]
  | .add a b => addP a.norm b.norm
  | .mul a b => mulP a.norm b.norm
  | .neg a => mulT [] (-1) a.norm
  | .sub a b => addP a.norm (mulT [] (-1) b.norm)

noncomputable def isZ : Int → Bool
  | .ofNat 0 => true
  | .ofNat (_+1) => false
  | .negSucc _ => false

noncomputable def zeroP : Poly → Bool
  | [] => true
  | (_, c) :: p => match isZ c with
    | true => zeroP p
    | false => false

theorem evM_insM (ρ : Nat → Int) (i : Nat) (m : List Nat) :
    evM ρ (insM i m) = ρ i * evM ρ m := by
  induction m with
  | nil => rfl
  | cons j m ih =>
    unfold insM
    cases Nat.ble i j with
    | true => rfl
    | false => show ρ j * evM ρ (insM i m) = ρ i * (ρ j * evM ρ m); rw [ih, zmul_left_comm]

theorem evM_mulM (ρ : Nat → Int) (l m : List Nat) :
    evM ρ (mulM l m) = evM ρ l * evM ρ m := by
  induction l with
  | nil => exact (Int.one_mul _).symm
  | cons i l ih =>
    show evM ρ (insM i (mulM l m)) = ρ i * evM ρ l * evM ρ m
    rw [evM_insM, ih, zmul_assoc]

theorem nbeq_eq {i j : Nat} (h : Nat.beq i j = true) : i = j := Nat.eq_of_beq_eq_true h

theorem eqM_eq : ∀ {l m : List Nat}, eqM l m = true → l = m
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | i :: l, j :: m, h => by
    unfold eqM at h
    cases hij : Nat.beq i j with
    | true => rw [hij] at h; rw [nbeq_eq hij, eqM_eq h]
    | false => rw [hij] at h; exact nomatch h

theorem evP_insP (ρ : Nat → Int) (m : List Nat) (c : Int) (p : Poly) :
    evP ρ (insP m c p) = c * evM ρ m + evP ρ p := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    obtain ⟨m', c'⟩ := x
    unfold insP
    cases h : eqM m m' with
    | true =>
      show (c + c') * evM ρ m' + evP ρ p = c * evM ρ m + (c' * evM ρ m' + evP ρ p)
      rw [eqM_eq h, zadd_mul, zadd_assoc]
    | false =>
      show evP ρ (match ltM m m' with
        | true => (m, c) :: (m', c') :: p
        | false => (m', c') :: insP m c p) = _
      cases ltM m m' with
      | true => rfl
      | false =>
        show c' * evM ρ m' + evP ρ (insP m c p) = c * evM ρ m + (c' * evM ρ m' + evP ρ p)
        rw [ih, zadd_left_comm]

theorem evP_addP (ρ : Nat → Int) (p q : Poly) : evP ρ (addP p q) = evP ρ p + evP ρ q := by
  induction p with
  | nil => exact (zzero_add _).symm
  | cons x p ih =>
    obtain ⟨m, c⟩ := x
    show evP ρ (insP m c (addP p q)) = c * evM ρ m + evP ρ p + evP ρ q
    rw [evP_insP, ih, zadd_assoc]

theorem evP_mulT (ρ : Nat → Int) (m : List Nat) (c : Int) (p : Poly) :
    evP ρ (mulT m c p) = c * evM ρ m * evP ρ p := by
  induction p with
  | nil => exact (zmul_zero _).symm
  | cons x p ih =>
    obtain ⟨m', c'⟩ := x
    show c * c' * evM ρ (mulM m m') + evP ρ (mulT m c p)
      = c * evM ρ m * (c' * evM ρ m' + evP ρ p)
    rw [ih, evM_mulM, zmul_add, zmul_assoc c c', zmul_assoc c (evM ρ m) (c' * _),
      zmul_left_comm c' (evM ρ m)]

theorem evP_mulP (ρ : Nat → Int) (p q : Poly) : evP ρ (mulP p q) = evP ρ p * evP ρ q := by
  induction p with
  | nil => exact (zzero_mul _).symm
  | cons x p ih =>
    obtain ⟨m, c⟩ := x
    show evP ρ (addP (mulT m c q) (mulP p q)) = (c * evM ρ m + evP ρ p) * evP ρ q
    rw [evP_addP, evP_mulT, ih, zadd_mul]

theorem evP_neg (ρ : Nat → Int) (p : Poly) : evP ρ (mulT [] (-1) p) = -evP ρ p := by
  rw [evP_mulT]
  show -1 * 1 * evP ρ p = -evP ρ p
  rw [zmul_one, ← Int.neg_eq_neg_one_mul]

theorem evP_norm (ρ : Nat → Int) (e : E) : evP ρ e.norm = e.ev ρ := by
  induction e with
  | v i =>
    show 1 * (ρ i * 1) + 0 = ρ i
    rw [zadd_zero, Int.one_mul, zmul_one]
  | c n =>
    show n * 1 + 0 = n
    rw [zadd_zero, zmul_one]
  | add a b iha ihb =>
    show evP ρ (addP a.norm b.norm) = a.ev ρ + b.ev ρ
    rw [evP_addP, iha, ihb]
  | mul a b iha ihb =>
    show evP ρ (mulP a.norm b.norm) = a.ev ρ * b.ev ρ
    rw [evP_mulP, iha, ihb]
  | neg a iha =>
    show evP ρ (mulT [] (-1) a.norm) = -a.ev ρ
    rw [evP_neg, iha]
  | sub a b iha ihb =>
    show evP ρ (addP a.norm (mulT [] (-1) b.norm)) = a.ev ρ - b.ev ρ
    rw [evP_addP, evP_neg, iha, ihb, Int.sub_eq_add_neg]

theorem isZ_eq : ∀ {c : Int}, isZ c = true → c = 0
  | .ofNat 0, _ => rfl
  | .ofNat (_+1), h => nomatch h
  | .negSucc _, h => nomatch h

theorem evP_zeroP (ρ : Nat → Int) {p : Poly} (h : zeroP p = true) : evP ρ p = 0 := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    obtain ⟨m, c⟩ := x
    unfold zeroP at h
    cases hc : isZ c with
    | true =>
      rw [hc] at h
      show c * evM ρ m + evP ρ p = 0
      rw [isZ_eq hc, zzero_mul, zzero_add]; exact ih h
    | false => rw [hc] at h; exact nomatch h

theorem zeq_of_sub {a b : Int} (h : a - b = 0) : a = b := by
  have : a - b + b = b := by rw [h, zzero_add]
  rw [Int.sub_eq_add_neg, zadd_assoc, zneg_add_self, zadd_zero] at this
  exact this

theorem zsub_self (a : Int) : a - a = 0 := by rw [Int.sub_eq_add_neg, zadd_neg]

theorem zsub_eq_zero {a b : Int} (h : a = b) : a - b = 0 := by rw [h, zsub_self]

/-- Soundness: if all coefficients of the expanded difference vanish, the two expressions agree for every integer assignment. -/
theorem ringE (ρ : Nat → Int) (a b : E) (h : zeroP (E.sub a b).norm = true) :
    a.ev ρ = b.ev ρ := by
  apply zeq_of_sub
  have := evP_norm ρ (E.sub a b)
  rw [evP_zeroP ρ h] at this
  exact this.symm

/-- Builds an environment from a list of variable values. -/
noncomputable def env : List Int → Nat → Int
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, i+1 => env l i

theorem ring1 (x : Int) (f g : E → E)
    (h : zeroP (E.sub (f (.v 0)) (g (.v 0))).norm = true) :
    (f (.v 0)).ev (env [x]) = (g (.v 0)).ev (env [x]) := ringE _ _ _ h

theorem ring2 (x y : Int) (f g : E → E → E)
    (h : zeroP (E.sub (f (.v 0) (.v 1)) (g (.v 0) (.v 1))).norm = true) :
    (f (.v 0) (.v 1)).ev (env [x, y]) = (g (.v 0) (.v 1)).ev (env [x, y]) := ringE _ _ _ h

theorem ring3 (x y z : Int) (f g : E → E → E → E)
    (h : zeroP (E.sub (f (.v 0) (.v 1) (.v 2)) (g (.v 0) (.v 1) (.v 2))).norm = true) :
    (f (.v 0) (.v 1) (.v 2)).ev (env [x, y, z])
      = (g (.v 0) (.v 1) (.v 2)).ev (env [x, y, z]) := ringE _ _ _ h

theorem ring4 (x y z w : Int) (f g : E → E → E → E → E)
    (h : zeroP (E.sub (f (.v 0) (.v 1) (.v 2) (.v 3)) (g (.v 0) (.v 1) (.v 2) (.v 3))).norm
      = true) :
    (f (.v 0) (.v 1) (.v 2) (.v 3)).ev (env [x, y, z, w])
      = (g (.v 0) (.v 1) (.v 2) (.v 3)).ev (env [x, y, z, w]) := ringE _ _ _ h

theorem ring5 (x y z w u : Int) (f g : E → E → E → E → E → E)
    (h : zeroP (E.sub (f (.v 0) (.v 1) (.v 2) (.v 3) (.v 4))
      (g (.v 0) (.v 1) (.v 2) (.v 3) (.v 4))).norm = true) :
    (f (.v 0) (.v 1) (.v 2) (.v 3) (.v 4)).ev (env [x, y, z, w, u])
      = (g (.v 0) (.v 1) (.v 2) (.v 3) (.v 4)).ev (env [x, y, z, w, u]) := ringE _ _ _ h

theorem ring6 (x y z w u t : Int) (f g : E → E → E → E → E → E → E)
    (h : zeroP (E.sub (f (.v 0) (.v 1) (.v 2) (.v 3) (.v 4) (.v 5))
      (g (.v 0) (.v 1) (.v 2) (.v 3) (.v 4) (.v 5))).norm = true) :
    (f (.v 0) (.v 1) (.v 2) (.v 3) (.v 4) (.v 5)).ev (env [x, y, z, w, u, t])
      = (g (.v 0) (.v 1) (.v 2) (.v 3) (.v 4) (.v 5)).ev (env [x, y, z, w, u, t]) :=
  ringE _ _ _ h

example (a b c : Int) : (a + b) * c = c * b + a * c :=
  ring3 a b c (fun a b c => (a + b) * c) (fun a b c => c * b + a * c) rfl

example (a b : Int) : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b :=
  ring2 a b (fun a b => (a - b) * (a - b)) (fun a b => a * a - 2 * (a * b) + b * b) rfl

/-! ## 4. Linear combinations: an equation from integer multiples of hypotheses -/

theorem lc1 {a b e f : Int} (h : a = b) (x : Int) (H : e - f = x * (a - b)) : e = f := by
  rw [h, zsub_self, zmul_zero] at H; exact zeq_of_sub H

theorem lc2 {a b c d e f : Int} (h : a = b) (h' : c = d) (x y : Int)
    (H : e - f = x * (a - b) + y * (c - d)) : e = f := by
  rw [h, h', zsub_self, zsub_self, zmul_zero, zmul_zero, zadd_zero] at H; exact zeq_of_sub H

theorem lc3 {a b c d a' b' e f : Int} (h : a = b) (h' : c = d) (h'' : a' = b') (x y z : Int)
    (H : e - f = x * (a - b) + y * (c - d) + z * (a' - b')) : e = f := by
  rw [h, h', h'', zsub_self, zsub_self, zsub_self, zmul_zero, zmul_zero, zmul_zero, zadd_zero,
    zadd_zero] at H
  exact zeq_of_sub H

/-! ## 5. From natural numbers to integers -/

theorem zcast_inj {m n : Nat} (h : (m : Int) = (n : Int)) : m = n := Int.ofNat.inj h

theorem zcast_eq {m n : Nat} (h : m = n) : (m : Int) = (n : Int) := by rw [h]

theorem zcast_sub {m n : Nat} (h : n ≤ m) : ((m - n : Nat) : Int) = (m : Int) - (n : Int) := by
  obtain ⟨c, rfl⟩ := Nat.le.dest h
  rw [nadd_sub_cancel_left, Int.natCast_add]
  exact ring2 (n : Int) (c : Int) (fun _ c => c) (fun n c => n + c - n) rfl

theorem zcast_ne_zero {n : Nat} (h : 0 < n) : (n : Int) ≠ 0 := by
  intro e
  have : n = 0 := zcast_inj e
  rw [this] at h; exact Nat.lt_irrefl 0 h

/-! ## 6. No zero divisors, squares -/

theorem zmul_eq_zero {a b : Int} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  have key : ∀ m n : Nat, Int.ofNat m * Int.ofNat n = 0 →
      Int.ofNat m = 0 ∨ Int.ofNat n = 0 := by
    intro m n h
    have h' : m * n = 0 := Int.ofNat.inj h
    cases Nat.mul_eq_zero.1 h' with
    | inl h => rw [h]; exact Or.inl rfl
    | inr h => rw [h]; exact Or.inr rfl
  cases zsign_cases a with
  | inl ha =>
    obtain ⟨m, rfl⟩ := ha
    cases zsign_cases b with
    | inl hb => obtain ⟨n, rfl⟩ := hb; exact key m n h
    | inr hb =>
      obtain ⟨n, rfl⟩ := hb
      rw [zmul_neg] at h
      cases key m n (Int.neg_eq_zero.1 h) with
      | inl h => exact Or.inl h
      | inr h => exact Or.inr (Int.neg_eq_zero.2 h)
  | inr ha =>
    obtain ⟨m, rfl⟩ := ha
    rw [zneg_mul] at h
    have h := Int.neg_eq_zero.1 h
    cases zsign_cases b with
    | inl hb =>
      obtain ⟨n, rfl⟩ := hb
      cases key m n h with
      | inl h => exact Or.inl (Int.neg_eq_zero.2 h)
      | inr h => exact Or.inr h
    | inr hb =>
      obtain ⟨n, rfl⟩ := hb
      rw [zmul_neg] at h
      cases key m n (Int.neg_eq_zero.1 h) with
      | inl h => exact Or.inl (Int.neg_eq_zero.2 h)
      | inr h => exact Or.inr (Int.neg_eq_zero.2 h)

theorem zmul_ne_zero {a b : Int} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 :=
  fun h => (zmul_eq_zero h).elim ha hb

theorem zeq_zero_of_mul {a b : Int} (ha : a ≠ 0) (h : a * b = 0) : b = 0 :=
  (zmul_eq_zero h).resolve_left ha

theorem zmul_left_cancel {a b c : Int} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  apply zeq_of_sub
  apply zeq_zero_of_mul ha
  exact lc1 h 1 (ring3 a b c (fun a b c => a * (b - c) - 0) (fun a b c => 1 * (a * b - a * c)) rfl)

/-- The square of an integer is a natural number, and it is 0 only if the base is 0. -/
theorem zsq_nat (a : Int) : ∃ m : Nat, a * a = (m : Int) ∧ (m = 0 → a = 0) := by
  refine ⟨a.natAbs * a.natAbs, Int.natAbs_mul_self.symm, fun h => ?_⟩
  have h0 : a.natAbs = 0 := (Nat.mul_eq_zero.1 h).elim id id
  cases Int.natAbs_eq a with
  | inl e => rw [e, h0]; rfl
  | inr e => rw [e, h0]; rfl

/-! ## 7. Remainders -/

theorem modGo_spec {y : Nat} (hy : 0 < y) : ∀ (fuel x : Nat) (h : x < fuel),
    ∃ q, x = y * q + Nat.modCore.go y hy fuel x h
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | fuel+1, x, h => by
    show ∃ q, x = y * q + (if h' : y ≤ x then
      Nat.modCore.go y hy fuel (x - y) (Nat.div_rec_fuel_lemma hy h' h) else x)
    by_cases hyx : y ≤ x
    · rw [dite_eq_left hyx]
      obtain ⟨q, hq⟩ := modGo_spec hy fuel (x - y) (Nat.div_rec_fuel_lemma hy hyx h)
      refine ⟨q+1, ?_⟩
      have e : x - y + y = x := nsub_add_cancel hyx
      rw [Nat.mul_succ, Nat.add_right_comm, ← hq, e]
    · rw [dite_eq_right hyx]; exact ⟨0, by rw [Nat.mul_zero, Nat.zero_add]⟩

theorem modCore_spec (x y : Nat) : ∃ q, x = y * q + Nat.modCore x y := by
  unfold Nat.modCore
  by_cases hy : 0 < y
  · rw [dite_eq_left hy]; exact modGo_spec hy _ _ _
  · rw [dite_eq_right hy]; exact ⟨0, by rw [Nat.mul_zero, Nat.zero_add]⟩

theorem mod_spec (a n : Nat) : ∃ q, a = n * q + a % n := by
  cases a with
  | zero => exact ⟨0, by rw [Nat.mul_zero, Nat.zero_add]; rfl⟩
  | succ a =>
    show ∃ q, a+1 = n * q + (if n ≤ a+1 then Nat.modCore (a+1) n else a+1)
    by_cases h : n ≤ a+1
    · rw [ite_eq_left h]; exact modCore_spec _ _
    · rw [ite_eq_right h]; exact ⟨0, by rw [Nat.mul_zero, Nat.zero_add]⟩

/-- Uniqueness of quotient and remainder -/
theorem divmod_unique {n q q' r r' : Nat} (hr : r < n) (hr' : r' < n)
    (h : n * q + r = n * q' + r') : q = q' ∧ r = r' := by
  have key : ∀ {q q' r r' : Nat}, r < n → n * q + r = n * q' + r' → ¬ q < q' := by
    intro q q' r r' hr h hlt
    have h1 : n * (q+1) ≤ n * q' := Nat.mul_le_mul_left n hlt
    rw [Nat.mul_succ] at h1
    have h2 : n * q + r < n * q + n := Nat.add_lt_add_left hr _
    have h3 : n * q + r < n * q' + r' :=
      Nat.lt_of_lt_of_le h2 (Nat.le_trans h1 (Nat.le_add_right _ _))
    rw [h] at h3; exact Nat.lt_irrefl _ h3
  have hq : q = q' := Nat.le_antisymm (Nat.le_of_not_lt (key hr' h.symm)) (Nat.le_of_not_lt (key hr h))
  refine ⟨hq, ?_⟩
  rw [hq] at h; exact nadd_left_cancel h

theorem mod_eq_of {a n q r : Nat} (h : a = n * q + r) (hr : r < n) : a % n = r := by
  obtain ⟨q', hq'⟩ := mod_spec a n
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hr
  exact (divmod_unique (Nat.mod_lt a hn) hr (hq'.symm.trans h)).2

end ArithKit

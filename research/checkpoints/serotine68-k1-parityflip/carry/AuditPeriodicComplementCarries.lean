import P196.K1Finite.PeriodicComplementCarries

open K1Twist

/-! Exact public contracts. The original two-pass composition and the carry
field/reset assumptions are exposed. No linter is disabled. -/

example : ∀ (w : List Nat) (j : Nat),
    twoPassCarry w j = IncomingCarry.carryIn (fun i => w.getD i 0)
      (IncomingCarry.carryIn (fun i => w.getD i 0) 0 w.length) j := by
  intro w j
  rfl

example : ∀ (x c : Nat) (_hx : x ≤ 18) (_hc : c ≤ 1),
    (if 10 ≤ x + c then 1 else 0) = (x + c) / 10 :=
  @K1Twist.decimal_threshold_eq_quotient

example : ∀ (p : Nat) (q r c d : Int → Nat) (s : Int)
    (_hq : ∀ i, q i ≤ 18)
    (_hr : ∀ a, ∃ j, a ≤ j ∧ j < a + (p : Int) ∧ q j ≠ 9)
    (_hcomp : ∀ i, q i + r (i + s) = 18)
    (_hc : (∀ i, c i ≤ 1) ∧ ∀ i, c (i + 1) = (q i + c i) / 10)
    (_hd : (∀ i, d i ≤ 1) ∧ ∀ i, d (i + 1) = (r i + d i) / 10),
    ∀ i, c i + d (i + s) = 1 :=
  @K1Twist.shifted_complementary_left_fields

example : ∀ (w : List Nat) (_hw : ∀ x ∈ w, x ≤ 18)
    (j : Nat) (_hj : j ≤ w.length),
    twoPassCarry w j ≤ 1 :=
  @K1Twist.twoPassCarry_bit

example : ∀ (w : List Nat) (_hw : ∀ x ∈ w, x ≤ 18)
    (j : Nat) (_hj : j < w.length),
    twoPassCarry w (j + 1) =
      if 10 ≤ w.getD j 0 + twoPassCarry w j then 1 else 0 :=
  @K1Twist.twoPassCarry_threshold_step

example : ∀ (w : List Nat) (_hw : ∀ x ∈ w, x ≤ 18),
    twoPassCarry w w.length =
      IncomingCarry.carryIn (fun i => w.getD i 0) 0 w.length :=
  @K1Twist.twoPassCarry_cycle

example : ∀ (w : List Nat) (_hw : ∀ x ∈ w, x ≤ 18)
    (_hm : 0 < w.length)
    (_hn : ∃ j, j < w.length ∧ w.getD j 0 ≠ 9)
    (j : Nat) (_hj : j ≤ w.length),
    twoPassCarry w j =
      PaperPeriodicCarry.left w.length
        (PaperPeriodicCarry.row w.length (fun k => w.getD k 0)) (j : Int) :=
  @K1Twist.twoPassCarry_eq_left

example : ∀ (m : Nat) (w : Nat → Nat) (j : Nat),
    PaperPeriodicCarry.left m (PaperPeriodicCarry.row m w) (j : Int) =
      PaperPeriodicCarry.left m (PaperPeriodicCarry.row m w) ((j % m : Nat) : Int) :=
  @K1Twist.periodic_left_nat_mod

example : ∀ (A B : List Nat) (m s : Nat)
    (_hA : A.length = m) (_hB : B.length = m) (_hm : 0 < m)
    (_hAb : ∀ x ∈ A, x ≤ 18) (_hBb : ∀ x ∈ B, x ≤ 18)
    (_hn : ∃ j, j < m ∧ A.getD j 0 ≠ 9)
    (_hcomp : ∀ j, j < m → B.getD ((j + s) % m) 0 + A.getD j 0 = 18),
    ∀ j, j < m → twoPassCarry A j + twoPassCarry B ((j + s) % m) = 1 :=
  @K1Twist.twoPassCarry_complement_of_pointwise

#print axioms K1Twist.decimal_threshold_eq_quotient
#print axioms K1Twist.shifted_complementary_left_fields
#print axioms K1Twist.twoPassCarry_bit
#print axioms K1Twist.twoPassCarry_threshold_step
#print axioms K1Twist.twoPassCarry_cycle
#print axioms K1Twist.twoPassCarry_eq_left
#print axioms K1Twist.periodic_left_nat_mod
#print axioms K1Twist.twoPassCarry_complement_of_pointwise

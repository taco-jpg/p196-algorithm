import Std

namespace NineEighthAssociativityDiagnostic01

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private structure Eight where
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
  c4 : Nat
  c5 : Nat
  c6 : Nat
  c7 : Nat

private abbrev SmallEight (p : Eight) : Prop :=
  p.c0 ≤ 9 ∧ p.c1 ≤ 9 ∧ p.c2 ≤ 9 ∧ p.c3 ≤ 9 ∧ p.c4 ≤ 9 ∧ p.c5 ≤ 9 ∧ p.c6 ≤ 9 ∧ p.c7 ≤ 9

private abbrev IncomingSupport (x z : Nat) : Prop :=
  (x = 0 → z = 9 ∨ 15 ≤ z) ∧
  (x = 1 → z ≤ 7) ∧
  (x = 4 → 2 ≤ z ∧ z ≤ 13) ∧
  (x = 6 → z ≤ 15) ∧
  (x = 8 → 8 ≤ z ∧ z ≤ 17) ∧
  (x = 9 → 9 ≤ z)

private abbrev JointSupport (x z : Nat) : Prop :=
  (x = 0 ∧ z = 9) ∨
  (x = 0 ∧ z = 15) ∨
  (x = 0 ∧ z = 16) ∨
  (x = 0 ∧ z = 17) ∨
  (x = 0 ∧ z = 18) ∨
  (x = 1 ∧ z = 5) ∨
  (x = 1 ∧ z = 6) ∨
  (x = 4 ∧ z = 4) ∨
  (x = 4 ∧ z = 7) ∨
  (x = 4 ∧ z = 8) ∨
  (x = 4 ∧ z = 9) ∨
  (x = 8 ∧ z = 8) ∨
  (x = 8 ∧ z = 9) ∨
  (x = 8 ∧ z = 14) ∨
  (x = 8 ∧ z = 15) ∨
  (x = 8 ∧ z = 16) ∨
  (x = 8 ∧ z = 17) ∨
  (x = 9 ∧ z = 9)

private def smallEightTest (p : Eight) : Bool :=
  decide (p.c0 ≤ 9) && decide (p.c1 ≤ 9) && decide (p.c2 ≤ 9) && decide (p.c3 ≤ 9) && decide (p.c4 ≤ 9) && decide (p.c5 ≤ 9) && decide (p.c6 ≤ 9) && decide (p.c7 ≤ 9)

private def incomingTest (x z : Nat) : Bool :=
  (!decide (x = 0) || (decide (z = 9) || decide (15 ≤ z))) &&
  (!decide (x = 1) || decide (z ≤ 7)) &&
  (!decide (x = 4) || (decide (2 ≤ z) && decide (z ≤ 13))) &&
  (!decide (x = 6) || decide (z ≤ 15)) &&
  (!decide (x = 8) || (decide (8 ≤ z) && decide (z ≤ 17))) &&
  (!decide (x = 9) || decide (9 ≤ z))

private def jointTest (x z : Nat) : Bool :=
  (decide (x = 0) && decide (z = 9)) ||
  (decide (x = 0) && decide (z = 15)) ||
  (decide (x = 0) && decide (z = 16)) ||
  (decide (x = 0) && decide (z = 17)) ||
  (decide (x = 0) && decide (z = 18)) ||
  (decide (x = 1) && decide (z = 5)) ||
  (decide (x = 1) && decide (z = 6)) ||
  (decide (x = 4) && decide (z = 4)) ||
  (decide (x = 4) && decide (z = 7)) ||
  (decide (x = 4) && decide (z = 8)) ||
  (decide (x = 4) && decide (z = 9)) ||
  (decide (x = 8) && decide (z = 8)) ||
  (decide (x = 8) && decide (z = 9)) ||
  (decide (x = 8) && decide (z = 14)) ||
  (decide (x = 8) && decide (z = 15)) ||
  (decide (x = 8) && decide (z = 16)) ||
  (decide (x = 8) && decide (z = 17)) ||
  (decide (x = 9) && decide (z = 9))

private theorem smallEightTest_iff (p : Eight) :
    smallEightTest p = true ↔ SmallEight p := by
  simp only [smallEightTest, SmallEight, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

private theorem incomingTest_iff (x z : Nat) :
    incomingTest x z = true ↔ IncomingSupport x z := by
  simp only [incomingTest, IncomingSupport, Bool.and_eq_true, Bool.or_eq_true,
    not_decide_eq_true, decide_eq_true_eq, Decidable.imp_iff_not_or, and_assoc]

private theorem jointTest_iff (x z : Nat) :
    jointTest x z = true ↔ JointSupport x z := by
  simp only [jointTest, JointSupport, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, or_assoc]

#print axioms smallEightTest_iff
#print axioms incomingTest_iff
#print axioms jointTest_iff

end NineEighthAssociativityDiagnostic01

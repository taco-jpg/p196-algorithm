import P196.NeutralNineCap.AlternatingOverflowFourthCoefficient

/-! A finite arithmetic diagnostic for the exact fourth-step formula.
The witness concerns relaxed inward carries only. No symmetric complete
row, compatible center, original orbit or actual196 entry is asserted.
-/
namespace NeutralNineCap.AlternatingOverflowFourthDiagnostic
open NeutralNineCap.AlternatingOverflowFourthCoefficient

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def phaseSecond (n : Nat) : Nat :=
  match n%4 with
  | 0 => 12
  | 1 => 13
  | 2 => 14
  | _ => 16

def phaseThird (n : Nat) : Nat :=
  match n%4 with
  | 0 => 9
  | 1 => 5
  | 2 => 8
  | _ => 16

def fourth (n : Nat) : Nat :=
  match n%8 with
  | 0 => 10
  | 1 => 1
  | 2 => 4
  | 3 => 16
  | 4 => 9
  | 5 => 0
  | 6 => 2
  | _ => 12

def innerPort (n : Nat) : Nat := if n%8=4 then 1 else 0

/-- A literal eight-pair arithmetic loop, with bounded coefficients
and ports. Its reflected third-column carry has the required four-phase
pattern. This is not an original physical-row witness. -/
theorem finite_eight_pair_loop :
    ∀ i : Fin 8,
      fourth i.val≤18 ∧ innerPort i.val≤1 ∧
      (fourth i.val+innerPort i.val)/10=
        (if i.val%4=0 ∨ i.val%4=3 then 1 else 0) ∧
      fourthStep (phaseSecond i.val) (phaseThird i.val)
        (fourth i.val) (innerPort i.val) 0=fourth (i.val+1) := by
  decide

/-- First-three period four does not force fourth-coordinate period four
in this relaxed arithmetic model. -/
theorem fourth_not_four_periodic : fourth 4≠fourth 0 := by decide

#print axioms finite_eight_pair_loop
#print axioms fourth_not_four_periodic
end NeutralNineCap.AlternatingOverflowFourthDiagnostic

import P196.NeutralNineCap.AlternatingOverflowFourthDiagnostic
import P196.NeutralNineCap.AlternatingOverflowJointStep

/-! Exact compatibility of the accepted relaxed eight-pair diagnostic
with the original imported jointStep.  No complete symmetric row,
finite center, cap return or actual196 occurrence is asserted. -/
namespace NeutralNineCap.AlternatingOverflowFourthJointDiagnostic
open NeutralNineCap.AlternatingOverflowFourthDiagnostic
open NeutralNineCap.AlternatingOverflowFourthCoefficient
open NeutralNineCap.AlternatingOverflowJointStep
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def flatFourth (x y u : Nat) : Nat :=
  2*y+(x+1)/10+u-10*((y+(x+1)/10)/10+(y+u)/10)

/-- The literal eighth-pair witness also respects the exact preceding
two-coordinate transition, with the reflected carries induced by its
fourth cell.  The growing third-column subtraction is the one in the
already accepted jointStep; no phase value is imposed on the inner port. -/
theorem finite_eight_pair_joint_compatible :
    ∀ i : Fin 8,
      let a := phaseSecond i.val
      let x := phaseThird i.val
      let y := fourth i.val
      let u := innerPort i.val
      jointStep a x ((y+u)/10) ((flatFourth x y u+0)/10)=
        (phaseSecond (i.val+1),phaseThird (i.val+1)) := by
  decide

/-- A complete local arithmetic loop for the three displayed coordinates.
This combines the accepted fourth equation with the new exact joint check.
All ports remain relaxed; no physical finite-row witness follows. -/
theorem finite_eight_pair_joint_and_fourth :
    ∀ i : Fin 8,
      let a := phaseSecond i.val
      let x := phaseThird i.val
      let y := fourth i.val
      let u := innerPort i.val
      y≤18 ∧ u≤1 ∧
      jointStep a x ((y+u)/10) ((flatFourth x y u+0)/10)=
        (phaseSecond (i.val+1),phaseThird (i.val+1)) ∧
      fourthStep a x y u 0=fourth (i.val+1) := by
  intro i
  exact ⟨(finite_eight_pair_loop i).1,(finite_eight_pair_loop i).2.1,
    finite_eight_pair_joint_compatible i,(finite_eight_pair_loop i).2.2.2⟩

#print axioms finite_eight_pair_joint_compatible
#print axioms finite_eight_pair_joint_and_fourth
end NeutralNineCap.AlternatingOverflowFourthJointDiagnostic

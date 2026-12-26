import P196.Boundaries.UniformCaps.NeutralNineRightWidthSevenConstruction.RootCheck

/-!
Four width-seven roots selected by the four-spacer
necessary charge calculation. These exact checks concern fixedCarry 0 only.
No assertion about any other root, width, or actual LEFT carry is made.
-/
namespace NeutralNineRightWidthSevenHeadFour

open NeutralNineRightWidthSevenConstruction
open NeutralNineRightFiniteSearch.Converse
open NeutralNineCap

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem reject_1_10 :
    checkRoot 0 [4,9,9,9,1,10,4] = false := by
  decide +kernel

theorem reject_3_1 :
    checkRoot 0 [4,9,9,9,3,1,4] = false := by
  decide +kernel

theorem reject_12_10 :
    checkRoot 0 [4,9,9,9,12,10,4] = false := by
  decide +kernel

theorem reject_14_1 :
    checkRoot 0 [4,9,9,9,14,1,4] = false := by
  decide +kernel

/-- The predicate includes each of the four literal roots exactly once. -/
def Candidate (A : List Nat) : Prop :=
  A = [4,9,9,9,1,10,4] ∨ A = [4,9,9,9,3,1,4] ∨
  A = [4,9,9,9,12,10,4] ∨ A = [4,9,9,9,14,1,4]

theorem candidate_rejected (A : List Nat) (hA : Candidate A) :
    checkRoot 0 A = false := by
  rcases hA with rfl | rfl | rfl | rfl
  · exact reject_1_10
  · exact reject_3_1
  · exact reject_12_10
  · exact reject_14_1

theorem candidate_no_certificate (A : List Nat) (hA : Candidate A) :
    ¬ RootCertificate (fixedCarry 0) A := by
  intro hcert
  have hw : A.length = 7 := by
    rcases hA with rfl | rfl | rfl | rfl <;> rfl
  have ht : checkRoot 0 A = true := by
    letI : Decidable (A.length = 7 ∧ RootCertificate (fixedCarry 0) A) := by
      unfold RootCertificate
      infer_instance
    unfold checkRoot
    apply decide_eq_true
    exact ⟨hw, hcert⟩
  have hf := candidate_rejected A hA
  rw [hf] at ht
  cases ht

/-- A genuine return with one of these roots would supply the rejected
certificate. The original 228-edge predicate is used without alteration. -/
theorem candidate_no_returning (Q : Nat → List Nat)
    (hQ : Candidate (Q 0)) :
    ¬ ReturningNeutralRightCap (fixedCarry 0) Q := by
  intro hR
  exact candidate_no_certificate (Q 0) hQ
    (certificate_of_returning (fixedCarry 0) Q hR)

#print axioms reject_1_10
#print axioms reject_3_1
#print axioms reject_12_10
#print axioms reject_14_1
#print axioms candidate_rejected
#print axioms candidate_no_certificate
#print axioms candidate_no_returning

end NeutralNineRightWidthSevenHeadFour


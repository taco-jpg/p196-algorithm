import P196.CarrySwitchOriginalPredecessor

open PaperThreeRun
open N152CarrySeparation.CarrySwitchSeedBound
open N152CarrySeparation.CarrySwitchPhysicalSeeds
open N152CarrySeparation.CarrySwitchPhysicalEvolution
open N152CarrySeparation.CarrySwitchOriginalRuns
open N152CarrySeparation.CarrySwitchCofinalProfile
open N152CarrySeparation.CarrySwitchCofinalMaximal
open N152CarrySeparation.CarrySwitchMaximalRuns
namespace N152CarrySeparation.CarrySwitchOriginalPredecessor.ImportedTypeAudit
noncomputable section
set_option autoImplicit false

example (q : Nat → Nat) (L threshold : Nat)
    (sourcePattern sourceCenter targetPattern targetCenter : List Nat)
    (sourceProfile : Fin sourcePattern.length → Option Nat)
    (targetProfile : Fin targetPattern.length → Option Nat) :
    Prop :=
  N152CarrySeparation.CarrySwitchOriginalPredecessor.JointActualProfiles q L threshold sourcePattern sourceCenter targetPattern targetCenter sourceProfile targetProfile

example (q : Nat → Nat) (L threshold : Nat)
    (sourcePattern sourceCenter targetPattern targetCenter : List Nat)
    (sourceProfile : Fin sourcePattern.length → Option Nat)
    (targetProfile : Fin targetPattern.length → Option Nat)
    (h : JointActualProfiles q L threshold sourcePattern sourceCenter
      targetPattern targetCenter sourceProfile targetProfile) :
    Profile (ActualControl q L threshold sourcePattern sourceCenter)
      (actualLengths q L sourcePattern.length) sourceProfile :=
  N152CarrySeparation.CarrySwitchOriginalPredecessor.joint_actual_profiles_source q L threshold sourcePattern sourceCenter targetPattern targetCenter sourceProfile targetProfile h

example (q : Nat → Nat) (L B threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (hLow : ∀ t, threshold ≤ t →
      (transitionSupport (halfWidth q L t) (low q L t)).length ≤ B)
    (targetPattern targetCenter : List Nat)
    (targetProfile : Fin targetPattern.length → Option Nat)
    (hTarget : Profile (ActualControl q L threshold targetPattern targetCenter)
      (actualLengths q L targetPattern.length) targetProfile) :
    ∃ sourcePattern sourceCenter : List Nat,
      sourcePattern.length ≤ 78*(6*B+5)+1 ∧ sourceCenter.length ≤ 1 ∧
      ∃ sourceProfile : Fin sourcePattern.length → Option Nat,
        JointActualProfiles q L threshold sourcePattern sourceCenter
          targetPattern targetCenter sourceProfile targetProfile :=
  N152CarrySeparation.CarrySwitchOriginalPredecessor.actual_profile_joint_predecessor q L B threshold ha hLow targetPattern targetCenter targetProfile hTarget

example (q : Nat → Nat) (L B threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (hLow : ∀ t, threshold ≤ t →
      (transitionSupport (halfWidth q L t) (low q L t)).length ≤ B)
    (targetPattern targetCenter : List Nat)
    (targetProfile : Fin targetPattern.length → Option Nat)
    (hTarget : MaximalProfile (ActualControl q L threshold targetPattern targetCenter)
      (actualLengths q L targetPattern.length) targetProfile) :
    ∃ sourcePattern sourceCenter : List Nat,
      sourcePattern.length ≤ 78*(6*B+5)+1 ∧ sourceCenter.length ≤ 1 ∧
      ∃ sourceProfile : Fin sourcePattern.length → Option Nat,
        JointActualProfiles q L threshold sourcePattern sourceCenter
          targetPattern targetCenter sourceProfile targetProfile :=
  N152CarrySeparation.CarrySwitchOriginalPredecessor.maximal_profile_joint_predecessor q L B threshold ha hLow targetPattern targetCenter targetProfile hTarget

example (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (sourcePattern sourceCenter targetPattern targetCenter : List Nat)
    (sourceProfile : Fin sourcePattern.length → Option Nat)
    (targetProfile : Fin targetPattern.length → Option Nat)
    (h : JointActualProfiles q L threshold sourcePattern sourceCenter
      targetPattern targetCenter sourceProfile targetProfile) (T H : Nat) :
    ∃ n, T ≤ n ∧
      FoldedDecimal.Admissible (fullWidth q L n) (rows q L n) ∧
      FoldedDecimal.Admissible (fullWidth q L (n+1)) (rows q L (n+1)) ∧
      Reduced (actualRuns q L n) ∧
      expand (actualRuns q L n)=halfWord (rows q L n) (fullWidth q L n) ∧
      Reduced (actualRuns q L (n+1)) ∧
      expand (actualRuns q L (n+1))=
        halfWord (rows q L (n+1)) (fullWidth q L (n+1)) ∧
      ActualControl q L threshold sourcePattern sourceCenter H n ∧
      ActualControl q L threshold targetPattern targetCenter H (n+1) ∧
      (∀ i, coordinateMatch (sourceProfile i) H
        (actualLengths q L sourcePattern.length n i)) ∧
      (∀ i, coordinateMatch (targetProfile i) H
        (actualLengths q L targetPattern.length (n+1) i)) ∧
      rows q L (n+1)=FoldedDecimal.nextColumns (rows q L n) (fullWidth q L n) ∧
      fullWidth q L (n+1)=FoldedDecimal.nextWidth (rows q L n) (fullWidth q L n) :=
  N152CarrySeparation.CarrySwitchOriginalPredecessor.joint_actual_profiles_witness q L threshold ha sourcePattern sourceCenter targetPattern targetCenter sourceProfile targetProfile h T H

#print axioms N152CarrySeparation.CarrySwitchOriginalPredecessor.joint_actual_profiles_source
#print axioms N152CarrySeparation.CarrySwitchOriginalPredecessor.actual_profile_joint_predecessor
#print axioms N152CarrySeparation.CarrySwitchOriginalPredecessor.maximal_profile_joint_predecessor
#print axioms N152CarrySeparation.CarrySwitchOriginalPredecessor.joint_actual_profiles_witness

end
end N152CarrySeparation.CarrySwitchOriginalPredecessor.ImportedTypeAudit

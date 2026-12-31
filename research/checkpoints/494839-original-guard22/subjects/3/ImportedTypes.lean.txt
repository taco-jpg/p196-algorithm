import P196.CarrySwitchConditionedActual

open PaperThreeRun
open N152CarrySeparation.CarrySwitchSeedBound
open N152CarrySeparation.CarrySwitchPhysicalSeeds
open N152CarrySeparation.CarrySwitchPhysicalEvolution
open N152CarrySeparation.CarrySwitchOriginalRuns
open N152CarrySeparation.CarrySwitchCofinalProfile
open N152CarrySeparation.CarrySwitchCofinalMaximal
open N152CarrySeparation.CarrySwitchMaximalRuns
open N152CarrySeparation.CarrySwitchOriginalPredecessor
namespace N152CarrySeparation.CarrySwitchConditionedActual.ImportedTypeAudit
noncomputable section
set_option autoImplicit false

example (q : Nat → Nat) (L B threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (hLow : ∀ t, threshold ≤ t →
      (transitionSupport (halfWidth q L t) (low q L t)).length ≤ B)
    (R : Nat → Nat → Prop) (hDown : Downward R) (hLive : Live R) :
  ∃ pattern center : List Nat,
      pattern.length ≤ 78*(6*B+5)+1 ∧ center.length ≤ 1 ∧
      ∃ profile : Fin pattern.length → Option Nat,
        Profile (fun K n => R K n ∧ ActualControl q L threshold pattern center K n)
          (actualLengths q L pattern.length) profile :=
  N152CarrySeparation.CarrySwitchConditionedActual.conditioned_actual_profile q L B threshold ha hLow R hDown hLive

example (q : Nat → Nat) (L threshold : Nat)
    (R : Nat → Nat → Prop)
    (sourcePattern sourceCenter targetPattern targetCenter : List Nat)
    (sourceProfile : Fin sourcePattern.length → Option Nat)
    (targetProfile : Fin targetPattern.length → Option Nat) :
  Prop :=
  N152CarrySeparation.CarrySwitchConditionedActual.ConditionedJointActualProfiles q L threshold R sourcePattern sourceCenter targetPattern targetCenter sourceProfile targetProfile

example (q : Nat → Nat) (L B threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (hLow : ∀ t, threshold ≤ t →
      (transitionSupport (halfWidth q L t) (low q L t)).length ≤ B)
    (R : Nat → Nat → Prop) (hDown : Downward R)
    (targetPattern targetCenter : List Nat)
    (targetProfile : Fin targetPattern.length → Option Nat)
    (hTarget : Profile
      (fun K n => R K n ∧ ActualControl q L threshold targetPattern targetCenter K n)
      (actualLengths q L targetPattern.length) targetProfile) :
  ∃ sourcePattern sourceCenter : List Nat,
      sourcePattern.length ≤ 78*(6*B+5)+1 ∧ sourceCenter.length ≤ 1 ∧
      ∃ sourceProfile : Fin sourcePattern.length → Option Nat,
        ConditionedJointActualProfiles q L threshold R sourcePattern sourceCenter
          targetPattern targetCenter sourceProfile targetProfile :=
  N152CarrySeparation.CarrySwitchConditionedActual.conditioned_profile_joint_predecessor q L B threshold ha hLow R hDown targetPattern targetCenter targetProfile hTarget

example (q : Nat → Nat) (L threshold : Nat) (R : Nat → Nat → Prop)
    (sourcePattern sourceCenter targetPattern targetCenter : List Nat)
    (sourceProfile : Fin sourcePattern.length → Option Nat)
    (targetProfile : Fin targetPattern.length → Option Nat)
    (h : ConditionedJointActualProfiles q L threshold R sourcePattern sourceCenter
      targetPattern targetCenter sourceProfile targetProfile) :
  JointActualProfiles q L threshold sourcePattern sourceCenter
      targetPattern targetCenter sourceProfile targetProfile :=
  N152CarrySeparation.CarrySwitchConditionedActual.conditioned_joint_forget q L threshold R sourcePattern sourceCenter targetPattern targetCenter sourceProfile targetProfile h

example (q : Nat → Nat) (L threshold : Nat) (R : Nat → Nat → Prop)
    (sourcePattern sourceCenter targetPattern targetCenter : List Nat)
    (sourceProfile : Fin sourcePattern.length → Option Nat)
    (targetProfile : Fin targetPattern.length → Option Nat)
    (h : ConditionedJointActualProfiles q L threshold R sourcePattern sourceCenter
      targetPattern targetCenter sourceProfile targetProfile) :
  Profile
      (fun K n => R K (n+1) ∧ ActualControl q L threshold sourcePattern sourceCenter K n)
      (actualLengths q L sourcePattern.length) sourceProfile :=
  N152CarrySeparation.CarrySwitchConditionedActual.conditioned_joint_source_profile q L threshold R sourcePattern sourceCenter targetPattern targetCenter sourceProfile targetProfile h

#print axioms N152CarrySeparation.CarrySwitchConditionedActual.conditioned_actual_profile
#print axioms N152CarrySeparation.CarrySwitchConditionedActual.conditioned_profile_joint_predecessor
#print axioms N152CarrySeparation.CarrySwitchConditionedActual.conditioned_joint_forget
#print axioms N152CarrySeparation.CarrySwitchConditionedActual.conditioned_joint_source_profile

end
end N152CarrySeparation.CarrySwitchConditionedActual.ImportedTypeAudit

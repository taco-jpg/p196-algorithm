import CompactSpatialTwoLayerMeeting

namespace Rec0Rotation.CompactSpatialTwoLayerMeetingAudit
open W20Spatial
open Rec0Rotation.CompactSpatialIncomingTransfer
open Rec0Rotation.CompactSpatialIncomingGroups
open Rec0Rotation.CompactSpatialTwoLayerMeeting
set_option autoImplicit false
set_option Elab.async false

example : ∀ (p r q : Profile) (x y : Column)
    (hout : Link p x r) (hin : Link r y q)
    (i : Time) (hi : i.val%4=2),
    11*(r i).lo+y i+x (tick i)+(r i).hi=
      y (tick i)+10*(q i).lo+10*(p i).hi+(p i).lo+(p i).delay :=
  @Rec0Rotation.CompactSpatialTwoLayerMeeting.growing_two_layer_balance

example : ∀ (p q : Profile) (O M : Time → Fin 2)
    (x : Column) (hq : ∀ i, (q i).hi≤1) (hM : CarryCompatible q O M)
    (hout : Link p x (predecessorProfile q O M)),
    (∀ i : Time, i.val%2=0 →
      recoveredLowValue p q O i=(M i).val ∧
      (recoveredLow p q O i).val=(M i).val) ∧
    predecessorProfile q O M=predecessorProfile q O (recoveredLow p q O) ∧
    CarryCompatible q O (recoveredLow p q O) ∧
    Link p x (predecessorProfile q O (recoveredLow p q O)) ∧
    Link (predecessorProfile q O (recoveredLow p q O)) (predecessorColumn q O) q :=
  @Rec0Rotation.CompactSpatialTwoLayerMeeting.recover_same_middle

example : ∀ (p q : Profile) (O : Time → Fin 2)
    (hp : ∀ i, (p i).lo≤1) (hq : ∀ i, (q i).hi≤1),
    (∃ M : Time → Fin 2, ∃ x : Column,
      CarryCompatible q O M ∧ Link p x (predecessorProfile q O M)) ↔
    CarryCompatible q O (recoveredLow p q O) ∧
      ∀ b : CompactSpatialIncomingGroups.Group,
        ∃ e : CompactSpatialIncomingGroups.OddChoice,
        GroupMatches p (predecessorProfile q O (recoveredLow p q O)) b
          (prescribedChoice p hp b e) :=
  @Rec0Rotation.CompactSpatialTwoLayerMeeting.two_layer_meeting_iff

example : ∀ (u : Nat) (q : Profile) (O : Time → Fin 2)
    (hp : ∀ i : Time, (donorPort u i.val).lo≤1)
    (hq : ∀ i, (q i).hi≤1),
    (∃ M : Time → Fin 2, ∃ x : Column,
      CarryCompatible q O M ∧
      Link (fun i => donorPort u i.val) x (predecessorProfile q O M)) ↔
    CarryCompatible q O (recoveredLow (fun i => donorPort u i.val) q O) ∧
      ∀ b : CompactSpatialIncomingGroups.Group,
        ∃ e : CompactSpatialIncomingGroups.OddChoice,
        GroupMatches (fun i => donorPort u i.val)
          (predecessorProfile q O (recoveredLow (fun i => donorPort u i.val) q O)) b
          (prescribedChoice (fun i => donorPort u i.val) hp b e) :=
  @Rec0Rotation.CompactSpatialTwoLayerMeeting.donor_two_layer_meeting_iff

#check @Rec0Rotation.CompactSpatialTwoLayerMeeting.growing_two_layer_balance
#print axioms Rec0Rotation.CompactSpatialTwoLayerMeeting.growing_two_layer_balance
#check @Rec0Rotation.CompactSpatialTwoLayerMeeting.recover_same_middle
#print axioms Rec0Rotation.CompactSpatialTwoLayerMeeting.recover_same_middle
#check @Rec0Rotation.CompactSpatialTwoLayerMeeting.two_layer_meeting_iff
#print axioms Rec0Rotation.CompactSpatialTwoLayerMeeting.two_layer_meeting_iff
#check @Rec0Rotation.CompactSpatialTwoLayerMeeting.donor_two_layer_meeting_iff
#print axioms Rec0Rotation.CompactSpatialTwoLayerMeeting.donor_two_layer_meeting_iff
end Rec0Rotation.CompactSpatialTwoLayerMeetingAudit

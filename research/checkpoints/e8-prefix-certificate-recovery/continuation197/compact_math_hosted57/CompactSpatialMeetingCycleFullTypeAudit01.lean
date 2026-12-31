import CompactSpatialMeetingCycle
open W20Spatial
open Rec0Rotation.CompactSpatialIncomingTransfer
open Rec0Rotation.CompactSpatialIncomingGroups
open Rec0Rotation.CompactSpatialTwoLayerMeeting
open Rec0Rotation.CompactSpatialMeetingCycle
set_option pp.all true
set_option pp.universes true

example : ∀ (p q : Profile) (W V : Word)
    (b : Rec0Rotation.CompactSpatialIncomingGroups.Group) (h : W b=V b) (r : Fin 4),
    middle p q W (atTime b r)=middle p q V (atTime b r) ∧
    predecessorColumn q (oddWord W) (atTime b r)=
      predecessorColumn q (oddWord V) (atTime b r) :=
  @Rec0Rotation.CompactSpatialMeetingCycle.middle_group_support

#check @Rec0Rotation.CompactSpatialMeetingCycle.middle_group_support
#print axioms Rec0Rotation.CompactSpatialMeetingCycle.middle_group_support

example : ∀ (p q : Profile) (hp : ∀ i, (p i).lo≤1)
    (W V : Word) (b : Rec0Rotation.CompactSpatialIncomingGroups.Group)
    (h : W b=V b) (hn : W (nextGroup b)=V (nextGroup b)),
    Residual p q hp W b ↔ Residual p q hp V b :=
  @Rec0Rotation.CompactSpatialMeetingCycle.residual_support

#check @Rec0Rotation.CompactSpatialMeetingCycle.residual_support
#print axioms Rec0Rotation.CompactSpatialMeetingCycle.residual_support

example : ∀ (p q : Profile) (hp : ∀ i, (p i).lo≤1)
    (hq : ∀ i, (q i).hi≤1) (W : Word),
    Cycle (meetingEdge p q hp) W ↔
      ∃ M : Time → Fin 2, ∃ x : Column,
        CarryCompatible q (oddWord W) M ∧
        Link p x (predecessorProfile q (oddWord W) M) :=
  @Rec0Rotation.CompactSpatialMeetingCycle.cycle_meeting_iff

#check @Rec0Rotation.CompactSpatialMeetingCycle.cycle_meeting_iff
#print axioms Rec0Rotation.CompactSpatialMeetingCycle.cycle_meeting_iff

example : ∀ (E : EdgeTable) (w : Trace)
    (h : searchTrace E=some w),
    Cycle E (traceWord w) :=
  @Rec0Rotation.CompactSpatialMeetingCycle.searchTrace_sound

#check @Rec0Rotation.CompactSpatialMeetingCycle.searchTrace_sound
#print axioms Rec0Rotation.CompactSpatialMeetingCycle.searchTrace_sound

example : ∀ (E : EdgeTable) (W : Word) (h : Cycle E W),
    ∃ w : Trace, searchTrace E=some w :=
  @Rec0Rotation.CompactSpatialMeetingCycle.searchTrace_complete

#check @Rec0Rotation.CompactSpatialMeetingCycle.searchTrace_complete
#print axioms Rec0Rotation.CompactSpatialMeetingCycle.searchTrace_complete

example : ∀ (p q : Profile) (hp : ∀ i, (p i).lo≤1)
    (hq : ∀ i, (q i).hi≤1) (m : Meeting)
    (h : solveMeeting p q hp=some m),
    Link p m.outerColumn m.middleProfile ∧
    Link m.middleProfile m.innerColumn q ∧
    m.innerColumn=predecessorColumn q (oddWord m.choices) ∧
    m.outerColumn=rebuild p m.middleProfile ∧
    Cycle (meetingEdge p q hp) m.choices :=
  @Rec0Rotation.CompactSpatialMeetingCycle.solveMeeting_sound

#check @Rec0Rotation.CompactSpatialMeetingCycle.solveMeeting_sound
#print axioms Rec0Rotation.CompactSpatialMeetingCycle.solveMeeting_sound

example : ∀ (p q r : Profile) (x y : Column)
    (hp : ∀ i, (p i).lo≤1) (hq : ∀ i, (q i).hi≤1)
    (hout : Link p x r) (hin : Link r y q),
    ∃ m : Meeting, solveMeeting p q hp=some m :=
  @Rec0Rotation.CompactSpatialMeetingCycle.solveMeeting_complete

#check @Rec0Rotation.CompactSpatialMeetingCycle.solveMeeting_complete
#print axioms Rec0Rotation.CompactSpatialMeetingCycle.solveMeeting_complete

example : ∀ (p q : Profile) (hp : ∀ i, (p i).lo≤1)
    (hq : ∀ i, (q i).hi≤1),
    (∃ m : Meeting, solveMeeting p q hp=some m) ↔
      ∃ r : Profile, ∃ x y : Column, Link p x r ∧ Link r y q :=
  @Rec0Rotation.CompactSpatialMeetingCycle.solveMeeting_iff

#check @Rec0Rotation.CompactSpatialMeetingCycle.solveMeeting_iff
#print axioms Rec0Rotation.CompactSpatialMeetingCycle.solveMeeting_iff

#check @Rec0Rotation.CompactSpatialMeetingCycle.solveMeeting

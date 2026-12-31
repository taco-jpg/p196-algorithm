import CompactSpatialIncomingGroups
open W20Spatial
open Rec0Rotation
open Rec0Rotation.CompactSpatialIncomingTransfer
open Rec0Rotation.CompactSpatialIncomingGroups
set_option autoImplicit false
set_option Elab.async false

example (q : Profile) (O M : Time → Fin 2) :
    CarryCompatible q O M ↔
      ∀ b : Group, GroupCompatible q b (observedChoice O M b) :=
  Rec0Rotation.CompactSpatialIncomingGroups.carry_iff_groups q O M

example (q : Profile) (hhi : ∀ i, (q i).hi≤1)
    (K : Group → Choice) (hK : ∀ b, GroupCompatible q b (K b)) :
    Link (predecessorProfile q (chosenOdd K) (chosenLow K))
      (predecessorColumn q (chosenOdd K)) q :=
  Rec0Rotation.CompactSpatialIncomingGroups.group_assignment_link q hhi K hK

example (q : Profile) (hhi : ∀ i, (q i).hi≤1) :
    (∃ p : Profile, ∃ x : Column, Link p x q) ↔
      ∀ b : Group, ∃ c : Choice, GroupCompatible q b c :=
  Rec0Rotation.CompactSpatialIncomingGroups.incoming_iff_groups q hhi

example (p q : Profile) (hhi : ∀ i, (q i).hi≤1) :
    (∃ x : Column, Link p x q) ↔
      ∀ b : Group, ∃ c : Choice, GroupMatches p q b c :=
  Rec0Rotation.CompactSpatialIncomingGroups.prescribed_source_iff p q hhi

example (u : Nat) (q : Profile) (hhi : ∀ i, (q i).hi≤1) :
    (∃ x : Column, Link (fun i => donorPort u i.val) x q) ↔
      ∀ b : Group, ∃ c : Choice,
        GroupMatches (fun i => donorPort u i.val) q b c :=
  Rec0Rotation.CompactSpatialIncomingGroups.donor_source_iff u q hhi

example (p q : Profile)
    (hlo : ∀ i, (p i).lo≤1) (hhi : ∀ i, (q i).hi≤1) :
    (∃ x : Column, Link p x q) ↔
      ∀ b : Group, ∃ e : OddChoice,
        GroupMatches p q b (prescribedChoice p hlo b e) :=
  Rec0Rotation.CompactSpatialIncomingGroups.prescribed_source_iff_four p q hlo hhi

example (u : Nat) (q : Profile)
    (hlo : ∀ i : Time, (donorPort u i.val).lo≤1)
    (hhi : ∀ i, (q i).hi≤1) :
    (∃ x : Column, Link (fun i => donorPort u i.val) x q) ↔
      ∀ b : Group, ∃ e : OddChoice,
        GroupMatches (fun i => donorPort u i.val) q b
          (prescribedChoice (fun i => donorPort u i.val) hlo b e) :=
  Rec0Rotation.CompactSpatialIncomingGroups.donor_source_iff_four u q hlo hhi

#print Rec0Rotation.CompactSpatialIncomingGroups.carry_iff_groups
#print axioms Rec0Rotation.CompactSpatialIncomingGroups.carry_iff_groups
#print Rec0Rotation.CompactSpatialIncomingGroups.group_assignment_link
#print axioms Rec0Rotation.CompactSpatialIncomingGroups.group_assignment_link
#print Rec0Rotation.CompactSpatialIncomingGroups.incoming_iff_groups
#print axioms Rec0Rotation.CompactSpatialIncomingGroups.incoming_iff_groups
#print Rec0Rotation.CompactSpatialIncomingGroups.prescribed_source_iff
#print axioms Rec0Rotation.CompactSpatialIncomingGroups.prescribed_source_iff
#print Rec0Rotation.CompactSpatialIncomingGroups.donor_source_iff
#print axioms Rec0Rotation.CompactSpatialIncomingGroups.donor_source_iff
#print Rec0Rotation.CompactSpatialIncomingGroups.prescribed_source_iff_four
#print axioms Rec0Rotation.CompactSpatialIncomingGroups.prescribed_source_iff_four
#print Rec0Rotation.CompactSpatialIncomingGroups.donor_source_iff_four
#print axioms Rec0Rotation.CompactSpatialIncomingGroups.donor_source_iff_four

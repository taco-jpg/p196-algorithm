import CompactSpatialOutgoingTransfer

namespace Rec0Rotation.CompactSpatialOutgoingTransferAudit
open W20Spatial
open Rec0Rotation.CompactSpatialIncomingTransfer
open Rec0Rotation.CompactSpatialOutgoingTransfer
set_option autoImplicit false

example : ∀ (p q : Profile) (x : Column)
    (hp : ValidProfile p) (hq : ValidProfile q),
Link p x q ↔ Link (dualProfile q) (dualColumn x) (dualProfile p) :=
  @Rec0Rotation.CompactSpatialOutgoingTransfer.dual_link_iff

example : ∀ (p : Profile) (hp : ValidProfile p)
    (O M : Time → Fin 2) (h : CarryCompatible (dualProfile p) O M),
ValidProfile (outgoingProfile p O M) ∧
    Link p (outgoingColumn p O) (outgoingProfile p O M) ∧
    W20Spatial.rebuild p (outgoingProfile p O M)=outgoingColumn p O :=
  @Rec0Rotation.CompactSpatialOutgoingTransfer.outgoing_construct

example : ∀ (p : Profile) (hp : ValidProfile p)
    (q : Profile) (x : Column),
(ValidProfile q ∧ Link p x q) ↔
    ∃ O M : Time → Fin 2,
      q=outgoingProfile p O M ∧ x=outgoingColumn p O ∧
      (∀ i, (M i).val=(dualProfile q i).lo) ∧
      (∀ i, i.val%2≠0 →
        ((O i).val=1 ↔ (dualProfile q i).hi≠(dualProfile p i).lo)) ∧
      CarryCompatible (dualProfile p) O M :=
  @Rec0Rotation.CompactSpatialOutgoingTransfer.outgoing_transfer_iff

example : ∀ (p : Profile) (O : Time → Fin 2)
    (i : Time) (hi : i.val%4=0),
outgoingColumn p O i=residueValue (p i).hi (p i).lo (p i).delay :=
  @Rec0Rotation.CompactSpatialOutgoingTransfer.outgoing_deleting_column

#check @Rec0Rotation.CompactSpatialOutgoingTransfer.dual_link_iff
#print axioms Rec0Rotation.CompactSpatialOutgoingTransfer.dual_link_iff
#check @Rec0Rotation.CompactSpatialOutgoingTransfer.outgoing_construct
#print axioms Rec0Rotation.CompactSpatialOutgoingTransfer.outgoing_construct
#check @Rec0Rotation.CompactSpatialOutgoingTransfer.outgoing_transfer_iff
#print axioms Rec0Rotation.CompactSpatialOutgoingTransfer.outgoing_transfer_iff
#check @Rec0Rotation.CompactSpatialOutgoingTransfer.outgoing_deleting_column
#print axioms Rec0Rotation.CompactSpatialOutgoingTransfer.outgoing_deleting_column
end Rec0Rotation.CompactSpatialOutgoingTransferAudit

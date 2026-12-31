import CompactSpatialIncomingTransfer
open W20Spatial
open Rec0Rotation.CompactSpatialTwelveExtension
open Rec0Rotation.CompactSpatialTwelveSecondExtension
open Rec0Rotation.CompactSpatialIncomingTransfer
set_option autoImplicit false
set_option Elab.async false

example (p q : Profile) (x : Column)
    (hhi : ∀ i, (q i).hi≤1) :
    Link p x q ↔
    ∃ O M : Time → Fin 2,
      p=predecessorProfile q O M ∧ x=predecessorColumn q O ∧
      (∀ i, (M i).val=(p i).lo) ∧
      (∀ i, i.val%2≠0 → ((O i).val=1 ↔ (p i).hi≠(q i).lo)) ∧
      CarryCompatible q O M :=
  Rec0Rotation.CompactSpatialIncomingTransfer.incoming_transfer_iff p q x hhi

example (B C D E F : TwelveBlock → Fin 2)
    (N O M : Time → Fin 2)
    (hBD : ∀ j, (B j).val≤(D j).val)
    (hEB : ∀ j, (E j).val≤(B j).val)
    (h2 : ∀ i, (phase i).val=2 →
      (N i).val≤4*(C (block i)).val+2*(D (block i)).val-(B (block i)).val)
    (h6 : ∀ i, (phase i).val=6 → (B (block i)).val≤(N i).val)
    (hcarry : CarryCompatible (outerProfile B C D E F N) O M) :
    Link (predecessorProfile (outerProfile B C D E F N) O M)
      (predecessorColumn (outerProfile B C D E F N) O) (outerProfile B C D E F N) ∧
    Link (outerProfile B C D E F N) (outerColumn B C D E F)
      (innerProfile B C D E F) :=
  Rec0Rotation.CompactSpatialIncomingTransfer.second_family_transfer B C D E F N O M hBD hEB h2 h6 hcarry

#print Rec0Rotation.CompactSpatialIncomingTransfer.incoming_transfer_iff
#print axioms Rec0Rotation.CompactSpatialIncomingTransfer.incoming_transfer_iff
#print Rec0Rotation.CompactSpatialIncomingTransfer.second_family_transfer
#print axioms Rec0Rotation.CompactSpatialIncomingTransfer.second_family_transfer

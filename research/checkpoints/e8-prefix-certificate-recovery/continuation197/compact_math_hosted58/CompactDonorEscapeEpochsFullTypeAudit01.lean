import CompactDonorEscapeEpochs
open W20Spatial
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorSecondBranchPatch (Branches phase80 epoch80)
open Rec0Rotation.CompactDonorBranchPatch (at80)
open Rec0Rotation.CompactDonorEscapeEpochs
set_option autoImplicit false

example (B : Branches)
    (p0 p1 q0 q1 : Profile) (x0 x1 : Column)
    (h0 : Link p0 x0 q0) (h1 : Link p1 x1 q1)
    (hzero : ∀ i : Time, phase80 i=0 → x0 i=x1 i) :
    Link (epochChoice B p0 p1) (epochChoice B x0 x1)
      (epochChoice B q0 q1) :=
  Rec0Rotation.CompactDonorEscapeEpochs.epoch_choice_link B p0 p1 q0 q1 x0 x1 h0 h1 hzero

#check @Rec0Rotation.CompactDonorEscapeEpochs.epoch_choice_link
#print axioms Rec0Rotation.CompactDonorEscapeEpochs.epoch_choice_link

example {α : Type} (B : Branches) (x0 x1 : Time → α)
    (j : Fin 3) (r : Fin 80) :
    epochChoice B x0 x1 (at80 j r)=
      if (B j).val=0 then x0 (at80 j r) else x1 (at80 j r) :=
  Rec0Rotation.CompactDonorEscapeEpochs.epoch_choice_at B x0 x1 j r

#check @Rec0Rotation.CompactDonorEscapeEpochs.epoch_choice_at
#print axioms Rec0Rotation.CompactDonorEscapeEpochs.epoch_choice_at

example (B : Branches) :
    Link (donorProfile 0) (selectedColumnOne B) (selectedProfileOne B) ∧
    Link (selectedProfileOne B) (selectedColumnTwo B) (selectedProfileTwo B) ∧
    Link (selectedProfileTwo B) (selectedColumnThree B) (selectedProfileThree B) ∧
    Link (selectedProfileThree B) (selectedColumnFour B) (selectedProfileFour B) ∧
    (∀ i : Time, Valid i.val (selectedProfileOne B i)) ∧
    (∀ i : Time, Valid i.val (selectedProfileTwo B i)) ∧
    (∀ i : Time, Valid i.val (selectedProfileThree B i)) ∧
    (∀ i : Time, Valid i.val (selectedProfileFour B i)) :=
  Rec0Rotation.CompactDonorEscapeEpochs.independent_epoch_four_links B

#check @Rec0Rotation.CompactDonorEscapeEpochs.independent_epoch_four_links
#print axioms Rec0Rotation.CompactDonorEscapeEpochs.independent_epoch_four_links

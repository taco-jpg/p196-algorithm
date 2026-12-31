import CompactDonorEscapeFourColumns
open W20Spatial
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorSecondBranchPatch
open Rec0Rotation.CompactDonorCarryEscape
open Rec0Rotation.CompactDonorBranchPatch (at80)
open Rec0Rotation.CompactDonorEscapeFourColumns
set_option autoImplicit false

example :
    Link (donorProfile 0) (firstColumn branches) middle ∧
    Link middle columnTwo profileTwo ∧
    Link profileTwo columnThree profileThree ∧
    Link profileThree columnFour profileFour ∧
    (∀ i : Time, Valid i.val (middle i)) ∧
    (∀ i : Time, Valid i.val (profileTwo i)) ∧
    (∀ i : Time, Valid i.val (profileThree i)) ∧
    (∀ i : Time, Valid i.val (profileFour i)) :=
  Rec0Rotation.CompactDonorEscapeFourColumns.four_original_links

#check @Rec0Rotation.CompactDonorEscapeFourColumns.four_original_links
#print axioms Rec0Rotation.CompactDonorEscapeFourColumns.four_original_links

example (j : Fin 3) :
    columnTwo (at80 j ⟨41,by omega⟩)=4 ∧
    columnTwo (at80 j ⟨42,by omega⟩)=8 ∧
    columnTwo≠secondColumn branches ∧
    profileTwo (at80 j ⟨48,by omega⟩)=(⟨1,0,6⟩ : Port) :=
  Rec0Rotation.CompactDonorEscapeFourColumns.second_escape_readout j

#check @Rec0Rotation.CompactDonorEscapeFourColumns.second_escape_readout
#print axioms Rec0Rotation.CompactDonorEscapeFourColumns.second_escape_readout

example (j : Fin 3) (r : Fin 8) :
    columnThree (at80 j ⟨36+r.val,by omega⟩)=thirdCoefficient r.val :=
  Rec0Rotation.CompactDonorEscapeFourColumns.third_coefficient_readout j r

#check @Rec0Rotation.CompactDonorEscapeFourColumns.third_coefficient_readout
#print axioms Rec0Rotation.CompactDonorEscapeFourColumns.third_coefficient_readout

example (j : Fin 3) (r : Fin 18) :
    columnFour (at80 j ⟨32+r.val,by omega⟩)=fourthCoefficient r.val :=
  Rec0Rotation.CompactDonorEscapeFourColumns.fourth_coefficient_readout j r

#check @Rec0Rotation.CompactDonorEscapeFourColumns.fourth_coefficient_readout
#print axioms Rec0Rotation.CompactDonorEscapeFourColumns.fourth_coefficient_readout

example (B : Branches) (p : Profile) (x : Column)
    (h : Link (escapedInner B) x p)
    (hp : ∀ i : Time, Valid i.val (p i)) : False :=
  Rec0Rotation.CompactDonorEscapeFourColumns.wrapped_witness_no_next_link B p x h hp

#check @Rec0Rotation.CompactDonorEscapeFourColumns.wrapped_witness_no_next_link
#print axioms Rec0Rotation.CompactDonorEscapeFourColumns.wrapped_witness_no_next_link

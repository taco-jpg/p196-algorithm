import CompactDonorEscapeFourthRetarget
open W20Spatial
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorSecondBranchPatch
open Rec0Rotation.CompactDonorEscapeFourColumns
open Rec0Rotation.CompactDonorEscapeFourthRetarget
set_option autoImplicit false

example :
    Link (donorProfile 0) (firstColumn branches) middle ∧
    Link middle columnTwo profileTwo ∧
    Link profileTwo columnThree profileThree ∧
    Link profileThree columnFour retargetFourth ∧
    (∀ i : Time, Valid i.val (middle i)) ∧
    (∀ i : Time, Valid i.val (profileTwo i)) ∧
    (∀ i : Time, Valid i.val (profileThree i)) ∧
    (∀ i : Time, Valid i.val (retargetFourth i)) :=
  Rec0Rotation.CompactDonorEscapeFourthRetarget.retargeted_four_links

#check @Rec0Rotation.CompactDonorEscapeFourthRetarget.retargeted_four_links
#print axioms Rec0Rotation.CompactDonorEscapeFourthRetarget.retargeted_four_links

example (p q : Profile) (x : Column)
    (h4 : Link profileThree columnFour p)
    (h5 : Link p x q) : False :=
  Rec0Rotation.CompactDonorEscapeFourthRetarget.fourth_column_no_fifth p q x h4 h5

#check @Rec0Rotation.CompactDonorEscapeFourthRetarget.fourth_column_no_fifth
#print axioms Rec0Rotation.CompactDonorEscapeFourthRetarget.fourth_column_no_fifth

example (p : Profile) (x : Column)
    (h : Link retargetFourth x p) : False :=
  Rec0Rotation.CompactDonorEscapeFourthRetarget.retarget_fourth_no_next p x h

#check @Rec0Rotation.CompactDonorEscapeFourthRetarget.retarget_fourth_no_next
#print axioms Rec0Rotation.CompactDonorEscapeFourthRetarget.retarget_fourth_no_next


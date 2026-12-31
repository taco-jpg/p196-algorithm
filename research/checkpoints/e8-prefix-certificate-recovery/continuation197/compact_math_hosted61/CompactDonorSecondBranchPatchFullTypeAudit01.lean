import CompactDonorSecondBranchPatch
open W20Spatial
open Rec0Rotation
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorSecondBranchPatch
set_option autoImplicit false
set_option Elab.async false

example (B : Branches) :
    Link (donorProfile 0) (firstColumn B) (middleProfile B) ∧
    Link (middleProfile B) (secondColumn B) (innerProfile B) ∧
    (∀ i : Time, Valid i.val (middleProfile B i)) ∧
    (∀ i : Time, Valid i.val (innerProfile B i)) :=
  donor_two_column_branch B

example (B : Branches) (j : Fin 3) :
    firstColumn B (CompactDonorBranchPatch.at80 j 45)=4+5*(B j).val ∧
    middleProfile B (CompactDonorBranchPatch.at80 j 48)=
      (⟨0,(B j).val,3-(B j).val⟩ : Port) ∧
    secondColumn B (CompactDonorBranchPatch.at80 j 48)=3+9*(B j).val ∧
    innerProfile B (CompactDonorBranchPatch.at80 j 48)=
      (⟨(B j).val,1,4+(B j).val⟩ : Port) :=
  donor_branch_readout B j

#check @Rec0Rotation.CompactDonorSecondBranchPatch.donor_two_column_branch
#print axioms Rec0Rotation.CompactDonorSecondBranchPatch.donor_two_column_branch
#check @Rec0Rotation.CompactDonorSecondBranchPatch.donor_branch_readout
#print axioms Rec0Rotation.CompactDonorSecondBranchPatch.donor_branch_readout

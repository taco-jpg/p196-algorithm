import CompactDonorThirdBranchPatch
open W20Spatial
open Rec0Rotation
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorSecondBranchPatch
open Rec0Rotation.CompactDonorThirdBranchPatch
set_option autoImplicit false
set_option Elab.async false

example (B : Branches) :
    Link (donorProfile 0) (firstColumn B) (middleProfile B) ∧
    Link (middleProfile B) (secondColumn B) (retargetedProfile B) ∧
    Link (retargetedProfile B) (thirdColumn B) (thirdProfile B) ∧
    (∀ i : Time, Valid i.val (middleProfile B i)) ∧
    (∀ i : Time, Valid i.val (retargetedProfile B i)) ∧
    (∀ i : Time, Valid i.val (thirdProfile B i)) :=
  donor_three_column_branch B

example (B : Branches) (j : Fin 3) :
    retargetedProfile B (CompactDonorBranchPatch.at80 j 48)=
      (⟨(B j).val,1-(B j).val,4+2*(B j).val⟩ : Port) ∧
    thirdColumn B (CompactDonorBranchPatch.at80 j 48)=14-9*(B j).val ∧
    thirdProfile B (CompactDonorBranchPatch.at80 j 48)=
      (⟨1-(B j).val,0,4-(B j).val⟩ : Port) :=
  donor_third_branch_readout B j

#check @Rec0Rotation.CompactDonorThirdBranchPatch.donor_three_column_branch
#print axioms Rec0Rotation.CompactDonorThirdBranchPatch.donor_three_column_branch
#check @Rec0Rotation.CompactDonorThirdBranchPatch.donor_third_branch_readout
#print axioms Rec0Rotation.CompactDonorThirdBranchPatch.donor_third_branch_readout

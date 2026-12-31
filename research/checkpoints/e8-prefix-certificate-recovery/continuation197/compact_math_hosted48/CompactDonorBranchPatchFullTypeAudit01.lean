import CompactDonorBranchPatch

open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
set_option autoImplicit false
set_option Elab.async false

example (A B : Branches) (x : Column) (q : Profile)
    (h : Link donor x q) (hq : ∀ i : Time, Valid i.val (q i))
    (hx : Anchors x) :
    Link donor (patchedColumn A B x) (patchedProfile A B q) ∧
      ∀ i : Time, Valid i.val (patchedProfile A B q i) :=
  donor_branch_patch A B x q h hq hx

example (A B : Branches) (x : Column) (q : Profile) :
    (∀ i : Time, phase i≠25 → phase i≠26 → phase i≠27 → phase i≠45 →
      patchedColumn A B x i=x i) ∧
    (∀ i : Time, phase i≠24 → phase i≠25 → phase i≠26 → phase i≠27 →
      phase i≠44 → phase i≠45 → patchedProfile A B q i=q i) :=
  patch_support A B x q

example (A B A' B' : Branches) (x : Column) (q : Profile) :
    patchedColumn A B (patchedColumn A' B' x)=patchedColumn A B x ∧
    patchedProfile A B (patchedProfile A' B' q)=patchedProfile A B q :=
  patch_overwrite A B A' B' x q

example (A B : Branches) (x : Column) (q : Profile)
    (h : Link donor x q) (hq : ∀ i : Time, Valid i.val (q i))
    (ha : Anchors x) (hs : SelectedHeads A B x) :
    patchedColumn A B x=x ∧ patchedProfile A B q=q :=
  patch_complete A B x q h hq ha hs

#check Rec0Rotation.CompactDonorBranchPatch.donor_branch_patch
#print axioms Rec0Rotation.CompactDonorBranchPatch.donor_branch_patch
#check Rec0Rotation.CompactDonorBranchPatch.patch_support
#print axioms Rec0Rotation.CompactDonorBranchPatch.patch_support
#check Rec0Rotation.CompactDonorBranchPatch.patch_overwrite
#print axioms Rec0Rotation.CompactDonorBranchPatch.patch_overwrite
#check Rec0Rotation.CompactDonorBranchPatch.patch_complete
#print axioms Rec0Rotation.CompactDonorBranchPatch.patch_complete

#check @Rec0Rotation.CompactDonorBranchPatch.donor_branch_patch
#check @Rec0Rotation.CompactDonorBranchPatch.patch_support
#check @Rec0Rotation.CompactDonorBranchPatch.patch_overwrite
#check @Rec0Rotation.CompactDonorBranchPatch.patch_complete

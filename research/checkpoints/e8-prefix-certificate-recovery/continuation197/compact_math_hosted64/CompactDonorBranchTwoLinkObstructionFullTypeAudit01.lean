import CompactDonorBranchTwoLinkObstruction
open W20Spatial
open Rec0Rotation.CompactDonorSecondBranchPatch
open Rec0Rotation.CompactDonorBranchPatch (at80)
open Rec0Rotation.CompactDonorBranchTwoLinkObstruction
set_option autoImplicit false
set_option Elab.async false

example (j : Fin 3) (p q r : Profile) (x y : Column)
    (hp38 : p (at80 j ⟨38,by omega⟩)=(⟨0,1,4⟩ : Port))
    (hp39 : p (at80 j ⟨39,by omega⟩)=(⟨1,1,0⟩ : Port))
    (hp40 : p (at80 j ⟨40,by omega⟩)=(⟨0,0,8⟩ : Port))
    (hp41 : p (at80 j ⟨41,by omega⟩)=(⟨0,1,0⟩ : Port))
    (hx : Link p x q) (hy : Link q y r)
    (hr : ∀ i : Time, Valid i.val (r i)) : False :=
  four_port_two_link_obstruction j p q r x y hp38 hp39 hp40 hp41 hx hy hr

example (B : Branches) (j : Fin 3) (hB : B j=(1 : Fin 2))
    (p q r : Profile) (x y : Column)
    (hp : ∀ i : Time, phase80 i≠48 → p i=innerProfile B i)
    (hx : Link p x q) (hy : Link q y r)
    (hr : ∀ i : Time, Valid i.val (r i)) : False :=
  selected_branch_no_two_more_links B j hB p q r x y hp hx hy hr

#check @Rec0Rotation.CompactDonorBranchTwoLinkObstruction.four_port_two_link_obstruction
#print axioms Rec0Rotation.CompactDonorBranchTwoLinkObstruction.four_port_two_link_obstruction
#check @Rec0Rotation.CompactDonorBranchTwoLinkObstruction.selected_branch_no_two_more_links
#print axioms Rec0Rotation.CompactDonorBranchTwoLinkObstruction.selected_branch_no_two_more_links

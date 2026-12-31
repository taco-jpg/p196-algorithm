import CompactDonorBranchColumnObstruction
open W20Spatial
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorSecondBranchPatch
open Rec0Rotation.CompactDonorBranchPatch (at80)
open Rec0Rotation.CompactDonorBranchColumnObstruction
set_option autoImplicit false
set_option Elab.async false

example (B : Branches) (j : Fin 3) (hB : B j=(1 : Fin 2))
    (p q r : Profile) (x : Column)
    (hfirst : Link (donorProfile 0) (firstColumn B) p)
    (hsecond : Link p (secondColumn B) q)
    (hthird : Link q x r)
    (hr : ∀ i : Time, Valid i.val (r i)) :
    q (at80 j ⟨38,by omega⟩)=(⟨0,1,4⟩ : Port) ∧
    q (at80 j ⟨39,by omega⟩)=(⟨1,1,0⟩ : Port) ∧
    q (at80 j ⟨40,by omega⟩)=(⟨0,0,8⟩ : Port) ∧
    q (at80 j ⟨41,by omega⟩)=(⟨0,1,0⟩ : Port) :=
  selected_columns_force_blocking_ports B j hB p q r x hfirst hsecond hthird hr

example (B : Branches) (j : Fin 3) (hB : B j=(1 : Fin 2))
    (p q r s : Profile) (x y : Column)
    (hfirst : Link (donorProfile 0) (firstColumn B) p)
    (hsecond : Link p (secondColumn B) q)
    (hthird : Link q x r)
    (hfourth : Link r y s)
    (hs : ∀ i : Time, Valid i.val (s i)) : False :=
  selected_columns_no_four_link_continuation B j hB p q r s x y
    hfirst hsecond hthird hfourth hs

#check @Rec0Rotation.CompactDonorBranchColumnObstruction.selected_columns_force_blocking_ports
#print axioms Rec0Rotation.CompactDonorBranchColumnObstruction.selected_columns_force_blocking_ports
#check @Rec0Rotation.CompactDonorBranchColumnObstruction.selected_columns_no_four_link_continuation
#print axioms Rec0Rotation.CompactDonorBranchColumnObstruction.selected_columns_no_four_link_continuation

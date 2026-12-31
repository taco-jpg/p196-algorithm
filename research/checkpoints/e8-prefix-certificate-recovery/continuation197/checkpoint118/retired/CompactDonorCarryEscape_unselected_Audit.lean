import CompactDonorCarryEscape
open W20Spatial
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorSecondBranchPatch
open Rec0Rotation.CompactDonorBranchPatch (at80)
open Rec0Rotation.CompactDonorCarryEscape
set_option autoImplicit false

example (B : Branches) :
    Link (donorProfile 0) (firstColumn B) (escapedMiddle B) ∧
    Link (escapedMiddle B) (escapedColumn B) (escapedInner B) ∧
    (∀ i : Time, Valid i.val (escapedMiddle B i)) ∧
    (∀ i : Time, Valid i.val (escapedInner B i)) :=
  Rec0Rotation.CompactDonorCarryEscape.donor_same_first_escape B

#check @Rec0Rotation.CompactDonorCarryEscape.donor_same_first_escape
#print axioms Rec0Rotation.CompactDonorCarryEscape.donor_same_first_escape

example (B : Branches) (j : Fin 3) :
    escapedColumn B (at80 j ⟨41,by omega⟩)=3+(B j).val ∧
    escapedColumn B (at80 j ⟨42,by omega⟩)=6+2*(B j).val ∧
    escapedColumn B (at80 j ⟨41,by omega⟩)≠
      secondColumn B (at80 j ⟨41,by omega⟩) ∧
    escapedColumn B (at80 j ⟨42,by omega⟩)≠
      secondColumn B (at80 j ⟨42,by omega⟩) :=
  Rec0Rotation.CompactDonorCarryEscape.escape_coefficients_41_42 B j

#check @Rec0Rotation.CompactDonorCarryEscape.escape_coefficients_41_42
#print axioms Rec0Rotation.CompactDonorCarryEscape.escape_coefficients_41_42

example (B : Branches) (j : Fin 3) :
    escapedMiddle B (at80 j ⟨42,by omega⟩)=(⟨0,0,4⟩ : Port) ∧
    escapedInner B (at80 j ⟨40,by omega⟩)=(⟨0,0,3+(B j).val⟩ : Port) ∧
    escapedInner B (at80 j ⟨41,by omega⟩)=(⟨0,0,0⟩ : Port) ∧
    escapedInner B (at80 j ⟨42,by omega⟩)=(⟨0,1,7+2*(B j).val⟩ : Port) :=
  Rec0Rotation.CompactDonorCarryEscape.escape_ports_40_42 B j

#check @Rec0Rotation.CompactDonorCarryEscape.escape_ports_40_42
#print axioms Rec0Rotation.CompactDonorCarryEscape.escape_ports_40_42

example (B : Branches) (j : Fin 3) :
    escapedMiddle B (at80 j ⟨0,by omega⟩)=(⟨1,1,3⟩ : Port) ∧
    escapedColumn B (at80 j ⟨0,by omega⟩)=12 ∧
    escapedColumn B (at80 j ⟨77,by omega⟩)=4 ∧
    escapedColumn B (at80 j ⟨78,by omega⟩)=9 ∧
    escapedColumn B (at80 j ⟨79,by omega⟩)=16 ∧
    escapedInner B (at80 j ⟨0,by omega⟩)=(⟨1,0,2⟩ : Port) ∧
    secondColumn B (at80 j ⟨0,by omega⟩)=3 :=
  Rec0Rotation.CompactDonorCarryEscape.escape_wrap_readout B j

#check @Rec0Rotation.CompactDonorCarryEscape.escape_wrap_readout
#print axioms Rec0Rotation.CompactDonorCarryEscape.escape_wrap_readout

example (B : Branches) :
    ∀ C : Branches, escapedColumn B≠secondColumn C :=
  Rec0Rotation.CompactDonorCarryEscape.escape_outside_all_second_recipes B

#check @Rec0Rotation.CompactDonorCarryEscape.escape_outside_all_second_recipes
#print axioms Rec0Rotation.CompactDonorCarryEscape.escape_outside_all_second_recipes

example (B : Branches) (x : Column) (q : Profile)
    (hx : Link (escapedInner B) x q) : False :=
  Rec0Rotation.CompactDonorCarryEscape.escape_wrap_no_third_link B x q hx

#check @Rec0Rotation.CompactDonorCarryEscape.escape_wrap_no_third_link
#print axioms Rec0Rotation.CompactDonorCarryEscape.escape_wrap_no_third_link

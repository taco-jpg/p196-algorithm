import CompactDonorThirdCarry2632

namespace Rec0Rotation.CompactDonorThirdCarry2632Audit
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

example
    (B : Branches) (p q r : Profile) (x y : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r)
    (hr : ∀ i : Time, Valid i.val (r i)) (j : Epoch) :
    q (at80 j ⟨28,by omega⟩)=
      (⟨0,1,3+5*(p (at80 j ⟨30,by omega⟩)).hi⟩ : Port) ∧
    y (at80 j ⟨28,by omega⟩)=13+5*(p (at80 j ⟨30,by omega⟩)).hi := by
  exact Rec0Rotation.CompactDonorThirdCarry2632.patched_third_second_carry28
    B p q r x y hfirst hsecond hthird hr j

example
    (x y z w : Column) (p q r s : Profile)
    (h0 : Link (donorProfile 0) x p)
    (h1 : Link p y q) (h2 : Link q z r) (h3 : Link r w s) :
    ∃ B : Branches,
      x=patchedColumn (fun _ => 1) B (donorColumn 0) ∧
      patchedProfile (fun _ => 1) B p=p ∧
      ∀ j : Epoch,
        q (at80 j ⟨28,by omega⟩)=
          (⟨0,1,3+5*(p (at80 j ⟨30,by omega⟩)).hi⟩ : Port) ∧
        z (at80 j ⟨28,by omega⟩)=13+5*(p (at80 j ⟨30,by omega⟩)).hi := by
  exact Rec0Rotation.CompactDonorThirdCarry2632.donor_four_links_second_carry28
    x y z w p q r s h0 h1 h2 h3

#check @Rec0Rotation.CompactDonorThirdCarry2632.patched_third_second_carry28
#print axioms Rec0Rotation.CompactDonorThirdCarry2632.patched_third_second_carry28
#check @Rec0Rotation.CompactDonorThirdCarry2632.donor_four_links_second_carry28
#print axioms Rec0Rotation.CompactDonorThirdCarry2632.donor_four_links_second_carry28
end Rec0Rotation.CompactDonorThirdCarry2632Audit

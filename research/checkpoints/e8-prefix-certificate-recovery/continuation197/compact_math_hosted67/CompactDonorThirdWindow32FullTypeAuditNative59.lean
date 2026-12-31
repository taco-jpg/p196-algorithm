import CompactDonorThirdWindow32

namespace Rec0Rotation.CompactDonorThirdWindow32Audit
open W20Spatial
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
    q (at80 j ⟨30,by omega⟩)=
      (⟨(p (at80 j ⟨30,by omega⟩)).hi,
        (p (at80 j ⟨30,by omega⟩)).hi,4⟩ : Port) ∧
    q (at80 j ⟨32,by omega⟩)=
      (⟨0,0,4*(p (at80 j ⟨34,by omega⟩)).hi+
        2*(p (at80 j ⟨36,by omega⟩)).hi⟩ : Port) ∧
    y (at80 j ⟨32,by omega⟩)=
      4*(p (at80 j ⟨34,by omega⟩)).hi+
        2*(p (at80 j ⟨36,by omega⟩)).hi ∧
    ((p (at80 j ⟨30,by omega⟩)).hi=1 →
      (p (at80 j ⟨34,by omega⟩)).hi=1 ∧
      (p (at80 j ⟨36,by omega⟩)).hi=1) := by
  exact Rec0Rotation.CompactDonorThirdWindow32.patched_third_carries32
    B p q r x y hfirst hsecond hthird hr j

example
    (B : Branches) (p q r : Profile) (x y : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r)
    (hr : ∀ i : Time, Valid i.val (r i)) (j : Epoch)
    (hone : (p (at80 j ⟨30,by omega⟩)).hi=1) :
    (p (at80 j ⟨34,by omega⟩)).hi=1 ∧
    (p (at80 j ⟨36,by omega⟩)).hi=1 ∧
    q (at80 j ⟨32,by omega⟩)=(⟨0,0,6⟩ : Port) ∧
    y (at80 j ⟨32,by omega⟩)=6 ∧
    q (at80 j ⟨36,by omega⟩)=
      (⟨1,0,4+4*(p (at80 j ⟨38,by omega⟩)).hi⟩ : Port) ∧
    y (at80 j ⟨33,by omega⟩)=12+(p (at80 j ⟨38,by omega⟩)).hi+
      4*(q (at80 j ⟨34,by omega⟩)).hi ∧
    y (at80 j ⟨34,by omega⟩)=4+2*(p (at80 j ⟨38,by omega⟩)).hi+
      9*(q (at80 j ⟨34,by omega⟩)).hi ∧
    y (at80 j ⟨35,by omega⟩)=11+2*(p (at80 j ⟨38,by omega⟩)).hi ∧
    y (at80 j ⟨36,by omega⟩)=3+4*(p (at80 j ⟨38,by omega⟩)).hi ∧
    (q (at80 j ⟨34,by omega⟩)).hi+(p (at80 j ⟨38,by omega⟩)).hi≤1 ∧
    (r (at80 j ⟨33,by omega⟩)).hi=(q (at80 j ⟨34,by omega⟩)).hi ∧
    (r (at80 j ⟨33,by omega⟩)).lo=1 := by
  exact Rec0Rotation.CompactDonorThirdWindow32.patched_high30_middle
    B p q r x y hfirst hsecond hthird hr j hone

example
    (x y z w : Column) (p q r s : Profile)
    (h0 : Link (donorProfile 0) x p)
    (h1 : Link p y q) (h2 : Link q z r) (h3 : Link r w s) :
    ∃ B : Branches,
      x=patchedColumn (fun _ => 1) B (donorColumn 0) ∧
      patchedProfile (fun _ => 1) B p=p ∧
      ∀ j : Epoch,
        q (at80 j ⟨30,by omega⟩)=
          (⟨(p (at80 j ⟨30,by omega⟩)).hi,
            (p (at80 j ⟨30,by omega⟩)).hi,4⟩ : Port) ∧
        q (at80 j ⟨32,by omega⟩)=
          (⟨0,0,4*(p (at80 j ⟨34,by omega⟩)).hi+
            2*(p (at80 j ⟨36,by omega⟩)).hi⟩ : Port) ∧
        z (at80 j ⟨32,by omega⟩)=
          4*(p (at80 j ⟨34,by omega⟩)).hi+
            2*(p (at80 j ⟨36,by omega⟩)).hi ∧
        ((p (at80 j ⟨30,by omega⟩)).hi=1 →
          (p (at80 j ⟨34,by omega⟩)).hi=1 ∧
          (p (at80 j ⟨36,by omega⟩)).hi=1) := by
  exact Rec0Rotation.CompactDonorThirdWindow32.donor_four_links_carries32
    x y z w p q r s h0 h1 h2 h3

#check @Rec0Rotation.CompactDonorThirdWindow32.patched_third_carries32
#print axioms Rec0Rotation.CompactDonorThirdWindow32.patched_third_carries32
#check @Rec0Rotation.CompactDonorThirdWindow32.patched_high30_middle
#print axioms Rec0Rotation.CompactDonorThirdWindow32.patched_high30_middle
#check @Rec0Rotation.CompactDonorThirdWindow32.donor_four_links_carries32
#print axioms Rec0Rotation.CompactDonorThirdWindow32.donor_four_links_carries32
end Rec0Rotation.CompactDonorThirdWindow32Audit

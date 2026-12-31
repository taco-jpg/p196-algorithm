import CompactDonorFourthHigh30

open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn

set_option autoImplicit false
set_option Elab.async false

example
    (B : Branches) (p q r s : Profile) (x y z : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r) (hfourth : Link r z s)
    (hs : ∀ i : Time, Valid i.val (s i)) (j : Epoch)
    (hone : (p (at80 j ⟨30,by omega⟩)).hi=1) :
    (q (at80 j ⟨34,by omega⟩)).hi=0 ∧
    r (at80 j ⟨30,by omega⟩)=(⟨1,1,8⟩ : Port) ∧
    r (at80 j ⟨32,by omega⟩)=
      (⟨0,1,5+(p (at80 j ⟨38,by omega⟩)).hi⟩ : Port) ∧
    z (at80 j ⟨28,by omega⟩)=9 ∧
    z (at80 j ⟨29,by omega⟩)=9 ∧
    z (at80 j ⟨30,by omega⟩)=18 ∧
    z (at80 j ⟨31,by omega⟩)=17 ∧
    z (at80 j ⟨32,by omega⟩)=15+(p (at80 j ⟨38,by omega⟩)).hi ∧
    s (at80 j ⟨28,by omega⟩)=(⟨1,0,0⟩ : Port) ∧
    s (at80 j ⟨29,by omega⟩)=(⟨0,0,0⟩ : Port) ∧
    s (at80 j ⟨31,by omega⟩)=
      (⟨1,(p (at80 j ⟨38,by omega⟩)).hi,0⟩ : Port) :=
  Rec0Rotation.CompactDonorFourthHigh30.patched_fourth_high30 B p q r s x y z
    hfirst hsecond hthird hfourth hs j hone

#check @Rec0Rotation.CompactDonorFourthHigh30.patched_fourth_high30
#print axioms Rec0Rotation.CompactDonorFourthHigh30.patched_fourth_high30

example
    (x y z w v : Column) (p q r s t : Profile)
    (h0 : Link (donorProfile 0) x p)
    (h1 : Link p y q) (h2 : Link q z r)
    (h3 : Link r w s) (h4 : Link s v t) :
    ∃ B : Branches,
      x=patchedColumn (fun _ => 1) B (donorColumn 0) ∧
      patchedProfile (fun _ => 1) B p=p ∧
      ∀ j : Epoch, (p (at80 j ⟨30,by omega⟩)).hi=1 →
        (q (at80 j ⟨34,by omega⟩)).hi=0 ∧
        r (at80 j ⟨30,by omega⟩)=(⟨1,1,8⟩ : Port) ∧
        r (at80 j ⟨32,by omega⟩)=
          (⟨0,1,5+(p (at80 j ⟨38,by omega⟩)).hi⟩ : Port) ∧
        w (at80 j ⟨28,by omega⟩)=9 ∧
        w (at80 j ⟨29,by omega⟩)=9 ∧
        w (at80 j ⟨30,by omega⟩)=18 ∧
        w (at80 j ⟨31,by omega⟩)=17 ∧
        w (at80 j ⟨32,by omega⟩)=15+(p (at80 j ⟨38,by omega⟩)).hi ∧
        s (at80 j ⟨28,by omega⟩)=(⟨1,0,0⟩ : Port) ∧
        s (at80 j ⟨29,by omega⟩)=(⟨0,0,0⟩ : Port) ∧
        s (at80 j ⟨31,by omega⟩)=
          (⟨1,(p (at80 j ⟨38,by omega⟩)).hi,0⟩ : Port) :=
  Rec0Rotation.CompactDonorFourthHigh30.donor_five_links_high30 x y z w v p q r s t h0 h1 h2 h3 h4

#check @Rec0Rotation.CompactDonorFourthHigh30.donor_five_links_high30
#print axioms Rec0Rotation.CompactDonorFourthHigh30.donor_five_links_high30

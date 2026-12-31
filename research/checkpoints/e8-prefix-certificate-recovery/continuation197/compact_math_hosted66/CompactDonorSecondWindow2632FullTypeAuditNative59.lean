import CompactDonorSecondWindow2632
open W20Spatial
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
set_option autoImplicit false

example
    (B : Branches) (p q : Profile) (x : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hq : ∀ i : Time, Valid i.val (q i))
    (j : Epoch) :
    p (at80 j ⟨27,by omega⟩)=(⟨1,1,0⟩ : Port) ∧
    p (at80 j ⟨28,by omega⟩)=(⟨1,0,8⟩ : Port) ∧
    p (at80 j ⟨29,by omega⟩)=(⟨1,1,0⟩ : Port) ∧
    (p (at80 j ⟨30,by omega⟩)).lo=1 ∧
    (p (at80 j ⟨30,by omega⟩)).delay=5+(p (at80 j ⟨30,by omega⟩)).hi ∧
    p (at80 j ⟨31,by omega⟩)=(⟨0,1,0⟩ : Port) ∧
    x (at80 j ⟨26,by omega⟩)=5 ∧
    x (at80 j ⟨27,by omega⟩)=13 ∧
    x (at80 j ⟨28,by omega⟩)=7 ∧
    x (at80 j ⟨29,by omega⟩)=11+5*(p (at80 j ⟨30,by omega⟩)).hi ∧
    x (at80 j ⟨30,by omega⟩)=4+9*(p (at80 j ⟨30,by omega⟩)).hi ∧
    x (at80 j ⟨31,by omega⟩)=10 ∧
    x (at80 j ⟨32,by omega⟩)=1 ∧
    (q (at80 j ⟨26,by omega⟩)).lo=0 ∧
    (q (at80 j ⟨26,by omega⟩)).delay=5+(q (at80 j ⟨26,by omega⟩)).hi ∧
    q (at80 j ⟨27,by omega⟩)=(⟨1,0,0⟩ : Port) ∧
    (q (at80 j ⟨28,by omega⟩)).lo=0 ∧
    (q (at80 j ⟨28,by omega⟩)).delay+(q (at80 j ⟨28,by omega⟩)).hi=4+5*(p (at80 j ⟨30,by omega⟩)).hi ∧
    q (at80 j ⟨29,by omega⟩)=(⟨1,1-(p (at80 j ⟨30,by omega⟩)).hi,0⟩ : Port) ∧
    (q (at80 j ⟨30,by omega⟩)).lo=(p (at80 j ⟨30,by omega⟩)).hi ∧
    (q (at80 j ⟨30,by omega⟩)).delay+(p (at80 j ⟨30,by omega⟩)).hi=4+(q (at80 j ⟨30,by omega⟩)).hi ∧
    q (at80 j ⟨31,by omega⟩)=(⟨1,1,0⟩ : Port) ∧
    (q (at80 j ⟨32,by omega⟩)).lo=0 :=
  Rec0Rotation.CompactDonorSecondWindow2632.patched_second_window B p q x hfirst hsecond hq j

#check @Rec0Rotation.CompactDonorSecondWindow2632.patched_second_window
#print axioms Rec0Rotation.CompactDonorSecondWindow2632.patched_second_window

example
    (B : Branches) (p q r : Profile) (x y : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r)
    (hr : ∀ i : Time, Valid i.val (r i)) (j : Epoch)
    (hone : (p (at80 j ⟨30,by omega⟩)).hi=1) :
    q (at80 j ⟨28,by omega⟩)=(⟨0,1,8⟩ : Port) ∧
    q (at80 j ⟨30,by omega⟩)=(⟨1,1,4⟩ : Port) ∧
    r (at80 j ⟨28,by omega⟩)=(⟨1,0,0⟩ : Port) ∧
    y (at80 j ⟨28,by omega⟩)=18 ∧
    y (at80 j ⟨29,by omega⟩)=8 ∧
    y (at80 j ⟨30,by omega⟩)=17+(r (at80 j ⟨29,by omega⟩)).hi ∧
    y (at80 j ⟨31,by omega⟩)=12+(r (at80 j ⟨29,by omega⟩)).hi ∧
    y (at80 j ⟨32,by omega⟩)=5+2*(r (at80 j ⟨29,by omega⟩)).hi+(r (at80 j ⟨31,by omega⟩)).hi ∧
    (r (at80 j ⟨29,by omega⟩)).lo=0 ∧
    (r (at80 j ⟨30,by omega⟩)).lo=1 ∧
    (r (at80 j ⟨31,by omega⟩)).lo=1 :=
  Rec0Rotation.CompactDonorSecondWindow2632.patched_third_high30 B p q r x y hfirst hsecond hthird hr j hone

#check @Rec0Rotation.CompactDonorSecondWindow2632.patched_third_high30
#print axioms Rec0Rotation.CompactDonorSecondWindow2632.patched_third_high30

example
    (x y z w : Column) (p q r s : Profile)
    (h0 : Link (donorProfile 0) x p)
    (h1 : Link p y q) (h2 : Link q z r) (h3 : Link r w s) :
    ∃ B : Branches,
      x=patchedColumn (fun _ => 1) B (donorColumn 0) ∧
      patchedProfile (fun _ => 1) B p=p ∧
      ∀ j : Epoch, (p (at80 j ⟨30,by omega⟩)).hi=1 →
      q (at80 j ⟨28,by omega⟩)=(⟨0,1,8⟩ : Port) ∧
      q (at80 j ⟨30,by omega⟩)=(⟨1,1,4⟩ : Port) ∧
      r (at80 j ⟨28,by omega⟩)=(⟨1,0,0⟩ : Port) ∧
      z (at80 j ⟨28,by omega⟩)=18 ∧
      z (at80 j ⟨29,by omega⟩)=8 ∧
      z (at80 j ⟨30,by omega⟩)=17+(r (at80 j ⟨29,by omega⟩)).hi ∧
      z (at80 j ⟨31,by omega⟩)=12+(r (at80 j ⟨29,by omega⟩)).hi ∧
      z (at80 j ⟨32,by omega⟩)=5+2*(r (at80 j ⟨29,by omega⟩)).hi+(r (at80 j ⟨31,by omega⟩)).hi ∧
      (r (at80 j ⟨29,by omega⟩)).lo=0 ∧
      (r (at80 j ⟨30,by omega⟩)).lo=1 ∧
      (r (at80 j ⟨31,by omega⟩)).lo=1 :=
  Rec0Rotation.CompactDonorSecondWindow2632.donor_four_links_high30 x y z w p q r s h0 h1 h2 h3

#check @Rec0Rotation.CompactDonorSecondWindow2632.donor_four_links_high30
#print axioms Rec0Rotation.CompactDonorSecondWindow2632.donor_four_links_high30


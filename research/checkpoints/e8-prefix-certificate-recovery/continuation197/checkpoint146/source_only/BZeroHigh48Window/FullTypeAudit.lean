import CompactDonorBZeroHigh48Window
open Agent120.Neutral LatticeBand P8UniversalPump W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorBranchPatch
set_option autoImplicit false
set_option Elab.async false
#check @Rec0Rotation.CompactDonorBZeroHigh48Window.b_zero_high48_third_window
#print Rec0Rotation.CompactDonorBZeroHigh48Window.b_zero_high48_third_window
#print axioms Rec0Rotation.CompactDonorBZeroHigh48Window.b_zero_high48_third_window
example
    (B : Branches) (p q r s : Profile) (x y z : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r)
    (hfourth : Link r z s) (j : Epoch) (hB : B j=0)
    (h48 : (p (at80 j 48)).hi=1) :
    (q (at80 j 46)).hi=0 ∧
    (r (at80 j 44)).lo=1 ∧ (r (at80 j 44)).delay+(r (at80 j 44)).hi+5=y (at80 j 45) ∧
    (r (at80 j 46)).lo=0 ∧ (r (at80 j 46)).delay=y (at80 j 46)+(r (at80 j 46)).hi ∧
    y (at80 j 47)=y (at80 j 46)+6 ∧
    (r (at80 j 48)).lo=(q (at80 j 48)).hi ∧
    (r (at80 j 48)).delay+(r (at80 j 48)).hi+y (at80 j 48)=10*(q (at80 j 48)).hi+y (at80 j 49) ∧
    (((p (at80 j 50)).hi=0 ∧ (p (at80 j 52)).hi=1 ∧ (q (at80 j 48))=(⟨1,1,0⟩ : Port) ∧
      y (at80 j 45)=11 ∧ y (at80 j 46)=3 ∧ y (at80 j 47)=9 ∧ y (at80 j 48)=9 ∧
      (r (at80 j 45))=(⟨1,1,0⟩ : Port) ∧ (r (at80 j 47))=(⟨0,1,0⟩ : Port)) ∨
     ((p (at80 j 50)).hi=0 ∧ (p (at80 j 52)).hi=1 ∧ (q (at80 j 48))=(⟨1,0,1⟩ : Port) ∧
      y (at80 j 45)=12 ∧ y (at80 j 46)=4 ∧ y (at80 j 47)=10 ∧ y (at80 j 48)=0 ∧
      (r (at80 j 45))=(⟨1,0,0⟩ : Port) ∧ (r (at80 j 47))=(⟨1,0,0⟩ : Port)) ∨
     ((p (at80 j 50)).hi=1 ∧ (p (at80 j 52)).hi=0 ∧ (q (at80 j 48))=(⟨1,0,4⟩ : Port) ∧
      y (at80 j 45)=12 ∧ y (at80 j 46)=5 ∧ y (at80 j 47)=11 ∧ y (at80 j 48)=3 ∧
      (r (at80 j 45))=(⟨1,1,0⟩ : Port) ∧ (r (at80 j 47))=(⟨1,1,0⟩ : Port)) ∨
     ((p (at80 j 50)).hi=1 ∧ (p (at80 j 52)).hi=1 ∧ (q (at80 j 48))=(⟨1,0,6⟩ : Port) ∧
      y (at80 j 45)=13 ∧ y (at80 j 46)=6 ∧ y (at80 j 47)=12 ∧ y (at80 j 48)=5 ∧
      (r (at80 j 45))=(⟨1,0,0⟩ : Port) ∧ (r (at80 j 47))=(⟨1,1,0⟩ : Port)) ∨
     ((p (at80 j 50)).hi=0 ∧ (p (at80 j 52)).hi=1 ∧ (q (at80 j 48))=(⟨1,1,0⟩ : Port) ∧
      y (at80 j 45)=14 ∧ y (at80 j 46)=8 ∧ y (at80 j 47)=14 ∧ y (at80 j 48)=9 ∧
      (r (at80 j 45))=(⟨1,0,0⟩ : Port) ∧ (r (at80 j 47))=(⟨1,1,0⟩ : Port))) :=
  Rec0Rotation.CompactDonorBZeroHigh48Window.b_zero_high48_third_window
    B p q r s x y z hfirst hsecond hthird hfourth j hB h48

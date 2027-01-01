import CompactDonorBZeroActualWindow

open Agent120.Neutral LatticeBand P8UniversalPump W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorBranchPatch

#check Rec0Rotation.CompactDonorBZeroActualWindow.b_zero_four_links_right_window
#print Rec0Rotation.CompactDonorBZeroActualWindow.b_zero_four_links_right_window
#print axioms Rec0Rotation.CompactDonorBZeroActualWindow.b_zero_four_links_right_window
example
    (B : Branches) (p q r s : Profile) (x y z : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r)
    (hfourth : Link r z s) (j : Epoch) (hB : B j=0) :
    p (at80 j 44)=(⟨0,0,1⟩ : Port) ∧
    x (at80 j 43)=10 ∧ x (at80 j 44)=1 ∧
    x (at80 j 45)=5+2*(p (at80 j 48)).hi ∧
    x (at80 j 46)=11+4*(p (at80 j 48)).hi ∧
    x (at80 j 47)=1+4*(p (at80 j 48)).hi ∧
    x (at80 j 48)=3+9*(p (at80 j 48)).hi ∧
    q (at80 j 43)=(⟨1,0,0⟩ : Port) ∧
    q (at80 j 44)=(⟨0,1,3+2*(p (at80 j 48)).hi⟩ : Port) ∧
    q (at80 j 45)=(⟨0,1,0⟩ : Port) ∧
    (q (at80 j 46)).lo=1 ∧
    (q (at80 j 46)).delay=1+4*(p (at80 j 48)).hi+(q (at80 j 46)).hi ∧
    q (at80 j 47)=(⟨0,(p (at80 j 48)).hi,0⟩ : Port) ∧
    (q (at80 j 48)).lo=(p (at80 j 48)).hi ∧
    (q (at80 j 48)).delay+(q (at80 j 48)).hi+3=
      (p (at80 j 48)).hi+x (at80 j 49) ∧
    y (at80 j 43)=6+(p (at80 j 48)).hi ∧
    y (at80 j 44)=13+2*(p (at80 j 48)).hi ∧
    r (at80 j 43)=(⟨0,0,0⟩ : Port) ∧
    1≤(p (at80 j 48)).hi+(p (at80 j 50)).hi :=
  Rec0Rotation.CompactDonorBZeroActualWindow.b_zero_four_links_right_window
    B p q r s x y z hfirst hsecond hthird hfourth j hB

#check Rec0Rotation.CompactDonorBZeroActualWindow.donor_six_links_zero_branch_carries
#print Rec0Rotation.CompactDonorBZeroActualWindow.donor_six_links_zero_branch_carries
#print axioms Rec0Rotation.CompactDonorBZeroActualWindow.donor_six_links_zero_branch_carries
example
    (a x y z w v : Column) (p q r s t u : Profile)
    (h0 : Link (donorProfile 0) a p) (h1 : Link p x q)
    (h2 : Link q y r) (h3 : Link r z s)
    (h4 : Link s w t) (h5 : Link t v u) :
    ∃ B : Branches,
      a=Rec0Rotation.CompactDonorSecondBranchPatch.firstColumn B ∧
      patchedProfile (fun _ => 1) B p=p ∧
      ∀ j : Epoch, (p (at80 j 30)).hi=0 ∧
        (B j=0 →
          p (at80 j 44)=(⟨0,0,1⟩ : Port) ∧
          q (at80 j 44)=(⟨0,1,3+2*(p (at80 j 48)).hi⟩ : Port) ∧
          y (at80 j 44)=13+2*(p (at80 j 48)).hi ∧
          r (at80 j 43)=(⟨0,0,0⟩ : Port) ∧
          1≤(p (at80 j 48)).hi+(p (at80 j 50)).hi) :=
  Rec0Rotation.CompactDonorBZeroActualWindow.donor_six_links_zero_branch_carries
    a x y z w v p q r s t u h0 h1 h2 h3 h4 h5

import CompactDonorThirdWindow4044

open Agent120.Neutral LatticeBand P8UniversalPump W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorSecondWindow32
open Rec0Rotation.CompactDonorThirdWindow4044
set_option autoImplicit false
set_option Elab.async false
set_option pp.universes true
set_option pp.explicit true

#print Rec0Rotation.CompactDonorThirdWindow4044.b_one_third_carry_window
#print axioms Rec0Rotation.CompactDonorThirdWindow4044.b_one_third_carry_window

example
    (B : Branches) (p q r : Profile) (y z : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p y q) (hthird : Link q z r)
    (hr : ∀ i : Time, Valid i.val (r i))
    (j : Epoch) (hB : B j=1)
    (hp44 : p (at80 j 44)=(⟨0,0,6⟩ : Port))
    (a b c : Fin 2)
    (hp : SourceWindow a.val b.val c.val (readProfile j p)) :
    q (at80 j 40)=(⟨0,0,4+4*(p (at80 j 42)).hi⟩ : Port) ∧
    z (at80 j 40)=4+4*(p (at80 j 42)).hi ∧
    ((p (at80 j 42)).hi=0 → q (at80 j 42)=(⟨0,1,9⟩ : Port)) := by
  exact b_one_third_carry_window B p q r y z hfirst hsecond hthird hr j hB hp44 a b c hp

#print Rec0Rotation.CompactDonorThirdWindow4044.b_one_four_links_carry_window
#print axioms Rec0Rotation.CompactDonorThirdWindow4044.b_one_four_links_carry_window

example
    (B : Branches) (p q r s : Profile) (y z w : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p y q) (hthird : Link q z r) (hfourth : Link r w s)
    (j : Epoch) (hB : B j=1)
    (hp44 : p (at80 j 44)=(⟨0,0,6⟩ : Port))
    (a b c : Fin 2)
    (hp : SourceWindow a.val b.val c.val (readProfile j p)) :
    q (at80 j 40)=(⟨0,0,4+4*(p (at80 j 42)).hi⟩ : Port) ∧
    z (at80 j 40)=4+4*(p (at80 j 42)).hi ∧
    ((p (at80 j 42)).hi=0 → q (at80 j 42)=(⟨0,1,9⟩ : Port)) := by
  exact b_one_four_links_carry_window B p q r s y z w hfirst hsecond hthird hfourth j hB hp44 a b c hp

#print Rec0Rotation.CompactDonorThirdWindow4044.b_one_four_links_valid_low42
#print axioms Rec0Rotation.CompactDonorThirdWindow4044.b_one_four_links_valid_low42

example
    (B : Branches) (p q r s : Profile) (y z w : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p y q) (hthird : Link q z r) (hfourth : Link r w s)
    (hs : ∀ i : Time, Valid i.val (s i))
    (j : Epoch) (hB : B j=1)
    (hp44 : p (at80 j 44)=(⟨0,0,6⟩ : Port))
    (a b c : Fin 2)
    (hp : SourceWindow a.val b.val c.val (readProfile j p)) :
    (p (at80 j 42)).hi=0 ∧
    q (at80 j 40)=(⟨0,0,4⟩ : Port) ∧
    z (at80 j 40)=4 ∧ q (at80 j 42)=(⟨0,1,9⟩ : Port) := by
  exact b_one_four_links_valid_low42 B p q r s y z w hfirst hsecond hthird hfourth hs j hB hp44 a b c hp

#print Rec0Rotation.CompactDonorThirdWindow4044.b_one_five_links_low42
#print axioms Rec0Rotation.CompactDonorThirdWindow4044.b_one_five_links_low42

example
    (B : Branches) (p q r s t : Profile) (y z w v : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p y q) (hthird : Link q z r)
    (hfourth : Link r w s) (hfifth : Link s v t)
    (j : Epoch) (hB : B j=1)
    (hp44 : p (at80 j 44)=(⟨0,0,6⟩ : Port))
    (a b c : Fin 2)
    (hp : SourceWindow a.val b.val c.val (readProfile j p)) :
    (p (at80 j 42)).hi=0 ∧
    q (at80 j 40)=(⟨0,0,4⟩ : Port) ∧
    z (at80 j 40)=4 ∧ q (at80 j 42)=(⟨0,1,9⟩ : Port) := by
  exact b_one_five_links_low42 B p q r s t y z w v hfirst hsecond hthird hfourth hfifth j hB hp44 a b c hp


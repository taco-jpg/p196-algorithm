import CompactDonorBOneRightWindow

open Agent120.Neutral LatticeBand P8UniversalPump W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorSecondWindow32
open Rec0Rotation.CompactDonorBOneRightWindow
set_option autoImplicit false
set_option Elab.async false
set_option pp.universes true
set_option pp.explicit true

#print Rec0Rotation.CompactDonorBOneRightWindow.RightReadout

#print Rec0Rotation.CompactDonorBOneRightWindow.b_one_low42_right_window
#print axioms Rec0Rotation.CompactDonorBOneRightWindow.b_one_low42_right_window

example
    (B : Branches) (p q r : Profile) (y z : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p y q) (hthird : Link q z r)
    (hr : ∀ i : Time, Valid i.val (r i))
    (j : Epoch) (hB : B j=1)
    (hp44 : p (at80 j 44)=(⟨0,0,6⟩ : Port))
    (a b c : Fin 2)
    (hp : SourceWindow a.val b.val c.val (readProfile j p))
    (hzero : (p (at80 j 42)).hi=0) :
    RightReadout q r z j := by
  exact b_one_low42_right_window B p q r y z hfirst hsecond hthird hr j hB hp44 a b c hp hzero

#print Rec0Rotation.CompactDonorBOneRightWindow.b_one_five_links_right_window
#print axioms Rec0Rotation.CompactDonorBOneRightWindow.b_one_five_links_right_window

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
    RightReadout q r z j := by
  exact b_one_five_links_right_window B p q r s t y z w v hfirst hsecond hthird hfourth hfifth j hB hp44 a b c hp


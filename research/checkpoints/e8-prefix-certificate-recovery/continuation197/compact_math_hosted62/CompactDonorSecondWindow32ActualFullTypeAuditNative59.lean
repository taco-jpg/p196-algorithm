import CompactDonorSecondWindow32Actual
open W20Spatial
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorSecondWindow32
open Rec0Rotation.CompactDonorSecondWindow32Actual
set_option autoImplicit false
set_option Elab.async false

example (B : Branches) (p q : Profile) (y : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p y q) (hq : ∀ i : Time, Valid i.val (q i))
    (j : Epoch) :
    ∃ a b c : Fin 2,
      a.val=(p (at80 j ⟨34,by omega⟩)).hi ∧
      b.val=(p (at80 j ⟨36,by omega⟩)).hi ∧
      c.val=(p (at80 j ⟨38,by omega⟩)).hi ∧
      SourceWindow a.val b.val c.val (readProfile j p) :=
  donor_source_window B p q y hfirst hsecond hq j

example (B : Branches) (p q : Profile) (y : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p y q) (hq : ∀ i : Time, Valid i.val (q i))
    (j : Epoch) :
    ∃ a b c : Fin 2,
      a.val=(p (at80 j ⟨34,by omega⟩)).hi ∧
      b.val=(p (at80 j ⟨36,by omega⟩)).hi ∧
      c.val=(p (at80 j ⟨38,by omega⟩)).hi ∧
      SourceWindow a.val b.val c.val (readProfile j p) ∧
      WindowData a.val b.val c.val (readColumn j y) (readProfile j q) :=
  donor_second_window B p q y hfirst hsecond hq j

example (x y z : Column) (p q r : Profile)
    (h0 : Link (donorProfile 0) x p)
    (h1 : Link p y q) (h2 : Link q z r) :
    ∃ B : Branches,
      x=patchedColumn (fun _ => 1) B (donorColumn 0) ∧
      patchedProfile (fun _ => 1) B p=p ∧
      ∀ j : Epoch, ∃ a b c : Fin 2,
        a.val=(p (at80 j ⟨34,by omega⟩)).hi ∧
        b.val=(p (at80 j ⟨36,by omega⟩)).hi ∧
        c.val=(p (at80 j ⟨38,by omega⟩)).hi ∧
        SourceWindow a.val b.val c.val (readProfile j p) ∧
        WindowData a.val b.val c.val (readColumn j y) (readProfile j q) :=
  donor_three_links_window x y z p q r h0 h1 h2

#check @Rec0Rotation.CompactDonorSecondWindow32Actual.donor_source_window
#print axioms Rec0Rotation.CompactDonorSecondWindow32Actual.donor_source_window
#check @Rec0Rotation.CompactDonorSecondWindow32Actual.donor_second_window
#print axioms Rec0Rotation.CompactDonorSecondWindow32Actual.donor_second_window
#check @Rec0Rotation.CompactDonorSecondWindow32Actual.donor_three_links_window
#print axioms Rec0Rotation.CompactDonorSecondWindow32Actual.donor_three_links_window

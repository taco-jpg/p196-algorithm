import CompactDonorC1TerminalTen
open W20Spatial
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false

#check @Rec0Rotation.CompactDonorC1TerminalTen.b_one_one38_terminal_ten
#print Rec0Rotation.CompactDonorC1TerminalTen.b_one_one38_terminal_ten
#print axioms Rec0Rotation.CompactDonorC1TerminalTen.b_one_one38_terminal_ten

example
    (B : Branches) (p q r s t u v : Profile) (x y z a b c : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r)
    (hfourth : Link r z s) (hfifth : Link s a t)
    (hsixth : Link t b u) (hseventh : Link u c v)
    (j : Epoch) (hB : B j=1)
    (h30 : (p (at80 j ⟨30,by omega⟩)).hi=0)
    (h34 : (p (at80 j ⟨34,by omega⟩)).hi=0)
    (h36 : (p (at80 j ⟨36,by omega⟩)).hi=0)
    (h38 : (p (at80 j ⟨38,by omega⟩)).hi=1)
    (E : Time → Fin 2) (cs : List Column)
    (htail : Joined cs v (fun i => portFamily i.val (E i))) :
    a (at80 j ⟨38,by omega⟩)=6 ∧
    (t (at80 j ⟨39,by omega⟩)).hi=1 ∧
    z (at80 j ⟨41,by omega⟩)=10 := by
  exact Rec0Rotation.CompactDonorC1TerminalTen.b_one_one38_terminal_ten
    B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 E cs htail

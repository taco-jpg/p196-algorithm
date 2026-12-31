import CompactDonorHighFiftyModeTwoObstruction
namespace Rec0Rotation.CompactDonorHighFiftyModeTwoObstructionAudit
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorFirstCarryRestrictions
open Rec0Rotation.CompactDonorBOneActualWindow
open Rec0Rotation.CompactDonorLow30One38
open Rec0Rotation.CompactDonorLow30One38ModeTwo
open Rec0Rotation.CompactDonorHighFiftyLow48
open Rec0Rotation.CompactDonorHighFiftyHigh52
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
open Rec0Rotation.CompactDonorHighFiftyModeTwoObstruction
set_option autoImplicit false
set_option Elab.async false

#check @Rec0Rotation.CompactDonorHighFiftyModeTwoObstruction.b_one_mode_two_high50_no_terminal_cap
#print Rec0Rotation.CompactDonorHighFiftyModeTwoObstruction.b_one_mode_two_high50_no_terminal_cap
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
    (hmode : a (at80 j ⟨38,by omega⟩)=2)
    (h50 : (p (at80 j 50)).hi=1)
    (E : Time → Fin 2) (cs : List Column) :
    ¬ Joined cs v (fun i => portFamily i.val (E i)) := by
  exact b_one_mode_two_high50_no_terminal_cap B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode h50 E cs
#print axioms Rec0Rotation.CompactDonorHighFiftyModeTwoObstruction.b_one_mode_two_high50_no_terminal_cap

end Rec0Rotation.CompactDonorHighFiftyModeTwoObstructionAudit

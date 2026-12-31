import CompactDonorLow30One38NineModeOneObstruction

/-! Complete public types and dependency readouts for the source-only obstruction. -/
namespace Rec0Rotation.CompactDonorLow30One38NineModeOneObstructionAudit
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorFirstCarryRestrictions
open Rec0Rotation.CompactDonorSecondWindow32Actual
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorBOneActualWindow
open Rec0Rotation.CompactDonorBOneRightWindow
open Rec0Rotation.CompactDonorLow30One38
open Rec0Rotation.CompactDonorLow30One38NineModeOneRight
open Rec0Rotation.CompactDonorHighFiftyLow48
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

#check @Rec0Rotation.CompactDonorLow30One38NineModeOneObstruction.b_one_four_links_high50_column45
#print Rec0Rotation.CompactDonorLow30One38NineModeOneObstruction.b_one_four_links_high50_column45
example
    (B : Branches) (p q r s : Profile) (x y z : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r)
    (hfourth : Link r z s)
    (j : Epoch) (hB : B j=1) (h50 : (p (at80 j 50)).hi=1) :
    (y (at80 j 45)=2 ∨ y (at80 j 45)=3 ∨ y (at80 j 45)=7) ∧
    (6≤y (at80 j 45) →
      y (at80 j 45)=7 ∧ (q (at80 j 46)).hi=1 ∧
      y (at80 j 46)=14+(p (at80 j 52)).hi ∧
      r (at80 j 45)=(⟨0,(p (at80 j 52)).hi,0⟩ : Port) ∧
      (r (at80 j 46)).lo=1 ∧
      (r (at80 j 46)).delay=4+(p (at80 j 52)).hi+(r (at80 j 46)).hi) := by
  exact Rec0Rotation.CompactDonorLow30One38NineModeOneObstruction.b_one_four_links_high50_column45 B p q r s x y z
    hfirst hsecond hthird hfourth j hB h50
#print axioms Rec0Rotation.CompactDonorLow30One38NineModeOneObstruction.b_one_four_links_high50_column45

#check @Rec0Rotation.CompactDonorLow30One38NineModeOneObstruction.b_one_four_links_high50_ne_five
#print Rec0Rotation.CompactDonorLow30One38NineModeOneObstruction.b_one_four_links_high50_ne_five
example
    (B : Branches) (p q r s : Profile) (x y z : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r)
    (hfourth : Link r z s)
    (j : Epoch) (hB : B j=1) (h50 : (p (at80 j 50)).hi=1) :
    y (at80 j 45)≠5 := by
  exact Rec0Rotation.CompactDonorLow30One38NineModeOneObstruction.b_one_four_links_high50_ne_five B p q r s x y z
    hfirst hsecond hthird hfourth j hB h50
#print axioms Rec0Rotation.CompactDonorLow30One38NineModeOneObstruction.b_one_four_links_high50_ne_five

#check @Rec0Rotation.CompactDonorLow30One38NineModeOneObstruction.b_one_one38_one_no_terminal_cap
#print Rec0Rotation.CompactDonorLow30One38NineModeOneObstruction.b_one_one38_one_no_terminal_cap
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
    (hone : a (at80 j ⟨38,by omega⟩)=1)
    (E : Time → Fin 2) (cs : List Column) :
    ¬ Joined cs v (fun i => portFamily i.val (E i)) := by
  exact Rec0Rotation.CompactDonorLow30One38NineModeOneObstruction.b_one_one38_one_no_terminal_cap B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hone E cs
#print axioms Rec0Rotation.CompactDonorLow30One38NineModeOneObstruction.b_one_one38_one_no_terminal_cap

end Rec0Rotation.CompactDonorLow30One38NineModeOneObstructionAudit

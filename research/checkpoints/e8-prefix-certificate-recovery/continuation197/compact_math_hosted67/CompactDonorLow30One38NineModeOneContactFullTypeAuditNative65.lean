import CompactDonorLow30One38NineModeOneContact

namespace Rec0Rotation.CompactDonorLow30One38NineModeOneContactAudit
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts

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
    (E : Time → Fin 2) (cs : List Column)
    (htail : Joined cs v (fun i => portFamily i.val (E i))) :
    t (at80 j ⟨36,by omega⟩)=(⟨0,0,6⟩ : Port) ∧
    u (at80 j ⟨34,by omega⟩)=(⟨1,0,2⟩ : Port) ∧
    u (at80 j ⟨35,by omega⟩)=(⟨0,1,0⟩ : Port) ∧
    u (at80 j ⟨36,by omega⟩)=(⟨0,0,3⟩ : Port) ∧
    u (at80 j ⟨37,by omega⟩)=(⟨1,0,0⟩ : Port) ∧
    (v (at80 j ⟨32,by omega⟩)).delay+(v (at80 j ⟨32,by omega⟩)).hi=
      9+(v (at80 j ⟨32,by omega⟩)).lo ∧
    v (at80 j ⟨33,by omega⟩)=(⟨1,0,0⟩ : Port) ∧
    v (at80 j ⟨34,by omega⟩)=(⟨0,1,9⟩ : Port) ∧
    v (at80 j ⟨35,by omega⟩)=(⟨1,1,0⟩ : Port) ∧
    (v (at80 j ⟨36,by omega⟩)).lo=0 ∧
    (v (at80 j ⟨36,by omega⟩)).hi=1 ∧
    3≤(v (at80 j ⟨36,by omega⟩)).delay ∧
    (v (at80 j ⟨36,by omega⟩)).delay≤5 ∧
    c (at80 j ⟨33,by omega⟩)=14 ∧
    c (at80 j ⟨34,by omega⟩)=8 ∧
    c (at80 j ⟨35,by omega⟩)=11 := by
  exact Rec0Rotation.CompactDonorLow30One38NineModeOneContact.b_one_one38_one_terminal_contact
    B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hone E cs htail

#check @Rec0Rotation.CompactDonorLow30One38NineModeOneContact.b_one_one38_one_terminal_contact
#print axioms Rec0Rotation.CompactDonorLow30One38NineModeOneContact.b_one_one38_one_terminal_contact
end Rec0Rotation.CompactDonorLow30One38NineModeOneContactAudit

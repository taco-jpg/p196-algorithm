import CompactDonorLow30One38NineSixthMiddle
namespace Rec0Rotation.CompactDonorLow30One38NineSixthMiddleAudit
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorFirstCarryRestrictions
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorLow30One38NineCarry
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000


#check @Rec0Rotation.CompactDonorLow30One38NineSixthMiddle.b_one_one38_nine_sixth_middle
#print Rec0Rotation.CompactDonorLow30One38NineSixthMiddle.b_one_one38_nine_sixth_middle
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

    (hmode : a (at80 j ⟨38,by omega⟩)≠2)
    (hnine : z (at80 j ⟨41,by omega⟩)=9)
    (E : Time → Fin 2) (cs : List Column)
    (htail : Joined cs v (fun i => portFamily i.val (E i))) :
    (t (at80 j ⟨40,by omega⟩)).hi=1 ∧
    b (at80 j ⟨40,by omega⟩)=a (at80 j ⟨41,by omega⟩)+1 ∧
    u (at80 j ⟨39,by omega⟩)=(⟨0,(u (at80 j ⟨39,by omega⟩)).hi,0⟩ : Port) ∧
    ((b (at80 j ⟨39,by omega⟩)=8 ∧
       t (at80 j ⟨40,by omega⟩)=(⟨1,1,7+(u (at80 j ⟨39,by omega⟩)).hi⟩ : Port) ∧
       1≤(u (at80 j ⟨39,by omega⟩)).hi+(t (at80 j ⟨41,by omega⟩)).hi ∧
       a (at80 j ⟨41,by omega⟩)=15+(u (at80 j ⟨39,by omega⟩)).hi ∧
       a (at80 j ⟨42,by omega⟩)=10+2*(u (at80 j ⟨39,by omega⟩)).hi+(t (at80 j ⟨41,by omega⟩)).hi ∧
       a (at80 j ⟨43,by omega⟩)=1+2*(u (at80 j ⟨39,by omega⟩)).hi+(t (at80 j ⟨41,by omega⟩)).hi ∧
       a (at80 j ⟨44,by omega⟩)=2+4*(u (at80 j ⟨39,by omega⟩)).hi+2*(t (at80 j ⟨41,by omega⟩)).hi+(t (at80 j ⟨43,by omega⟩)).hi ∧
       t (at80 j ⟨41,by omega⟩)=(⟨1,(t (at80 j ⟨41,by omega⟩)).hi,0⟩ : Port) ∧
       t (at80 j ⟨42,by omega⟩)=(⟨1,(t (at80 j ⟨42,by omega⟩)).hi,2*(u (at80 j ⟨39,by omega⟩)).hi+(t (at80 j ⟨41,by omega⟩)).hi+(t (at80 j ⟨42,by omega⟩)).hi⟩ : Port) ∧
       t (at80 j ⟨43,by omega⟩)=(⟨0,(t (at80 j ⟨43,by omega⟩)).hi,0⟩ : Port)) ∨
     (b (at80 j ⟨39,by omega⟩)=9 ∧ b (at80 j ⟨40,by omega⟩)=18 ∧
       u (at80 j ⟨39,by omega⟩)=(⟨0,0,0⟩ : Port) ∧
       t (at80 j ⟨40,by omega⟩)=(⟨1,1,9⟩ : Port) ∧
       a (at80 j ⟨41,by omega⟩)=17 ∧ a (at80 j ⟨42,by omega⟩)=15 ∧
       a (at80 j ⟨43,by omega⟩)=6 ∧ a (at80 j ⟨44,by omega⟩)=13 ∧
       t (at80 j ⟨41,by omega⟩)=(⟨1,1,0⟩ : Port) ∧
       t (at80 j ⟨42,by omega⟩)=(⟨1,(t (at80 j ⟨42,by omega⟩)).hi,5+(t (at80 j ⟨42,by omega⟩)).hi⟩ : Port) ∧
       t (at80 j ⟨43,by omega⟩)=(⟨0,1,0⟩ : Port) ∧
       s (at80 j ⟨44,by omega⟩)=(⟨0,1,3⟩ : Port))) := by
  exact Rec0Rotation.CompactDonorLow30One38NineSixthMiddle.b_one_one38_nine_sixth_middle B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode hnine E cs htail
#print axioms Rec0Rotation.CompactDonorLow30One38NineSixthMiddle.b_one_one38_nine_sixth_middle
end Rec0Rotation.CompactDonorLow30One38NineSixthMiddleAudit

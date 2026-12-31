import CompactDonorNineLow38Fifth52

open Rec0Rotation W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false

#check @Rec0Rotation.CompactDonorNineLow38Fifth52.b_one_one38_nine_low38_fifth52_balance
#print Rec0Rotation.CompactDonorNineLow38Fifth52.b_one_one38_nine_low38_fifth52_balance

#check @Rec0Rotation.CompactDonorNineLow38Fifth52.b_one_one38_nine_low38_nine52_modes
#print Rec0Rotation.CompactDonorNineLow38Fifth52.b_one_one38_nine_low38_nine52_modes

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
    (h8 : b (at80 j ⟨39,by omega⟩)=8)
    (hK0 : (t (at80 j ⟨38,by omega⟩)).hi=0)
    (E : Time → Fin 2) (cs : List Column)
    (htail : Joined cs v (fun i => portFamily i.val (E i))) :
    (s (at80 j 52)).lo=1 ∧
    z (at80 j 53)=6+(s (at80 j 52)).hi+(s (at80 j 52)).delay ∧
    z (at80 j 53)+10*(t (at80 j 52)).lo=
      8+4*b (at80 j 48)+2*(t (at80 j 49)).hi+
        (t (at80 j 51)).hi+(s (at80 j 52)).hi := by
  exact Rec0Rotation.CompactDonorNineLow38Fifth52.b_one_one38_nine_low38_fifth52_balance
    B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode hnine h8 hK0 E cs htail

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
    (h8 : b (at80 j ⟨39,by omega⟩)=8)
    (hK0 : (t (at80 j ⟨38,by omega⟩)).hi=0)
    (E : Time → Fin 2) (cs : List Column)
    (htail : Joined cs v (fun i => portFamily i.val (E i)))
    (hz : z (at80 j 53)=9) :
    (b (at80 j 48)=0 ∧ (t (at80 j 49)).hi=0 ∧
      (t (at80 j 51)).hi=1 ∧ a (at80 j 52)=2 ∧
      s (at80 j 52)=(⟨1,0,3⟩ : Port) ∧ (t (at80 j 52)).lo=0) ∨
    (b (at80 j 48)=2 ∧ (t (at80 j 49)).hi=1 ∧
      (t (at80 j 51)).hi=0 ∧ a (at80 j 52)=11 ∧
      s (at80 j 52)=(⟨1,1,2⟩ : Port) ∧ (t (at80 j 52)).lo=1) := by
  exact Rec0Rotation.CompactDonorNineLow38Fifth52.b_one_one38_nine_low38_nine52_modes
    B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode hnine h8 hK0 E cs htail hz

#print axioms Rec0Rotation.CompactDonorNineLow38Fifth52.b_one_one38_nine_low38_fifth52_balance
#print axioms Rec0Rotation.CompactDonorNineLow38Fifth52.b_one_one38_nine_low38_nine52_modes

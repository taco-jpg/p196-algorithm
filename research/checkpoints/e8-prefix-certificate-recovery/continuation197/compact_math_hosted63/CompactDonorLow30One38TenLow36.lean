import CompactDonorLow30One38TenContact

/-! The remaining low phase36 branch of the actual coefficient-ten contact.
The final high bound comes from the same finite terminal tail. -/
namespace Rec0Rotation.CompactDonorLow30One38TenLow36
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorFirstCarryRestrictions
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorLow30One38
open Rec0Rotation.CompactDonorLow30One38Middle
open Rec0Rotation.CompactDonorLow30One38OtherModes
open Rec0Rotation.CompactDonorLow30One38TenContact
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem local_low36_left
    (t32 u32 u33 u34 u35 u36 : Port)
    (b32 b33 b34 b35 b36 b37 : Nat)
    (lt32 : t32.lo=1) (dt32 : t32.delay+t32.hi=1)
    (f32 : Step 0 t32 b32 b33 u32)
    (f33 : Step 1 (⟨1,0,0⟩ : Port) b33 b34 u33)
    (f34 : Step 2 (⟨0,1,0⟩ : Port) b34 b35 u34)
    (f35 : Step 3 (⟨1,0,0⟩ : Port) b35 b36 u35)
    (f36 : Step 0 (⟨0,0,8⟩ : Port) b36 b37 u36)
    (h32 : u32.hi≤1) (h33 : u33.hi≤1) (h34 : u34.hi≤1)
    (h35 : u35.hi≤1) (h36 : u36.hi≤1) :
    b32=9*t32.hi ∧ b33=6 ∧ b34=13 ∧ b35=3 ∧ b36=8 ∧
    u32.lo=t32.hi ∧ u32.delay+u32.hi=6+t32.hi ∧
    u33=(⟨0,0,0⟩ : Port) ∧
    u34.lo=1 ∧ u34.delay=3+u34.hi ∧
    u35=(⟨0,1,0⟩ : Port) ∧
    u36.lo=0 ∧ u36.delay+u36.hi+8=b37 := by
  have g36:=f36
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g36
  have eb36 : b36=8 := by omega
  have lu36 : u36.lo=0 := by omega
  have du36 : u36.delay+u36.hi+8=b37 := by omega
  clear g36
  have high35:=f35.2.2.2.2.1
  change (b35+u35.hi)/10=0 at high35
  have upper35 : b35+u35.hi<10 := by omega
  have g35:=f35
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g35
  have eb35 : b35=3 := by
    by_cases hnine : b35=9
    · omega
    · omega
  have eu35 : u35=(⟨0,1,0⟩ : Port) :=
    lowThirtyPortEq _ 0 1 0 (by omega) (by omega) (by omega)
  clear g35
  have g34:=f34
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g34
  have eb34 : b34=13 := by omega
  have lu34 : u34.lo=1 := by omega
  have du34 : u34.delay=3+u34.hi := by omega
  clear g34
  have high33:=f33.2.2.2.2.1
  change (b33+u33.hi)/10=0 at high33
  have upper33 : b33+u33.hi<10 := by omega
  have g33:=f33
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g33
  have eb33 : b33=6 := by
    by_cases hnine : b33=9
    · omega
    · omega
  have eu33 : u33=(⟨0,0,0⟩ : Port) :=
    lowThirtyPortEq _ 0 0 0 (by omega) (by omega) (by omega)
  clear g33
  have bt32:=f32.1.2.1
  have g32:=f32
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,lt32] at g32
  have data32 :
      b32=9*t32.hi ∧ u32.lo=t32.hi ∧
      u32.delay+u32.hi=6+t32.hi := by
    by_cases hz : t32.hi=0
    · have ed : t32.delay=1 := by omega
      have eb : b32=0 := by omega
      exact ⟨by omega,by omega,by omega⟩
    · have ho : t32.hi=1 := by omega
      have ed : t32.delay=0 := by omega
      have eb : b32=9 := by omega
      exact ⟨by omega,by omega,by omega⟩
  exact ⟨data32.1,eb33,eb34,eb35,eb36,data32.2.1,data32.2.2,
    eu33,lu34,du34,eu35,lu36,du36⟩

private theorem local_seventh_high34
    (A : Nat) (hA : A≤1)
    (u32 u34 v32 v33 v34 : Port) (c32 c33 c34 c35 : Nat)
    (lu32 : u32.lo=A) (du32 : u32.delay+u32.hi=6+A)
    (lu34 : u34.lo=1) (du34 : u34.delay=3+u34.hi)
    (g32 : Step 0 u32 c32 c33 v32)
    (g33 : Step 1 (⟨0,0,0⟩ : Port) c33 c34 v33)
    (g34 : Step 2 u34 c34 c35 v34)
    (bv32 : v32.hi≤1) :
    u34=(⟨1,1,4⟩ : Port) ∧ 5≤c33 ∧ 10≤c34 := by
  have bu32:=g32.1.2.1
  have h32:=g32
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,lu32] at h32
  have ec32 : c32=6+9*u32.hi := by
    by_cases hz : u32.hi=0
    · omega
    · have ho : u32.hi=1 := by omega
      omega
  have lower33 : 5≤c33 := by
    by_cases hz : u32.hi=0
    · omega
    · have ho : u32.hi=1 := by omega
      omega
  clear h32
  have high33:=g33.2.2.2.2.1
  change (c33+v33.hi)/10=0 at high33
  have upper33 : c33+v33.hi<10 := by omega
  have h33:=g33
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h33
  have eq34 : c34=2*c33+v33.hi := by omega
  have lower34 : 10≤c34 := by omega
  clear h33
  have bu34:=g34.1.2.1
  have high34:=g34.2.2.2.2.1
  change (c34+v34.hi)/10=u34.hi at high34
  have one34 : u34.hi=1 := by omega
  exact ⟨lowThirtyPortEq _ 1 1 4 lu34 one34 (by omega),lower33,lower34⟩

theorem ten_low36_terminal_middle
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
    (hz41 : z (at80 j ⟨41,by omega⟩)=10)
    (ht36 : (t (at80 j ⟨36,by omega⟩)).hi=0)
    (E : Time → Fin 2) (cs : List Column)
    (hcap : Joined cs v (fun i => portFamily i.val (E i))) :
    t (at80 j ⟨36,by omega⟩)=(⟨0,0,8⟩ : Port) ∧
    b (at80 j ⟨32,by omega⟩)=9*(t (at80 j ⟨32,by omega⟩)).hi ∧
    b (at80 j ⟨33,by omega⟩)=6 ∧
    b (at80 j ⟨34,by omega⟩)=13 ∧
    b (at80 j ⟨35,by omega⟩)=3 ∧
    b (at80 j ⟨36,by omega⟩)=8 ∧
    (u (at80 j ⟨32,by omega⟩)).lo=(t (at80 j ⟨32,by omega⟩)).hi ∧
    (u (at80 j ⟨32,by omega⟩)).delay+(u (at80 j ⟨32,by omega⟩)).hi=
      6+(t (at80 j ⟨32,by omega⟩)).hi ∧
    u (at80 j ⟨33,by omega⟩)=(⟨0,0,0⟩ : Port) ∧
    u (at80 j ⟨34,by omega⟩)=(⟨1,1,4⟩ : Port) ∧
    u (at80 j ⟨35,by omega⟩)=(⟨0,1,0⟩ : Port) ∧
    (u (at80 j ⟨36,by omega⟩)).lo=0 ∧
    (u (at80 j ⟨36,by omega⟩)).delay+(u (at80 j ⟨36,by omega⟩)).hi+8=
      b (at80 j ⟨37,by omega⟩) ∧
    5≤c (at80 j ⟨33,by omega⟩) ∧ 10≤c (at80 j ⟨34,by omega⟩) := by
  obtain ⟨_,_,otherModes⟩ :=
    b_one_one38_other_modes_right B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode
  have ha38 : a (at80 j ⟨38,by omega⟩)=6 := by
    rcases otherModes with nine | ten
    · have hnine:=nine.1
      omega
    · exact ten.1
  clear otherModes
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,lt32,dt32,et33,et34,et35,lt36,dt36⟩ :=
    b_one_one38_seven_links B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38
  obtain ⟨_,_,_,middleModes⟩ :=
    b_one_one38_middle_modes B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38
  have ea37 : a (at80 j ⟨37,by omega⟩)=12 := by
    rcases middleModes with one | two | six
    · have h:=one.2.1
      omega
    · have h:=two.2.1
      omega
    · exact six.1
  clear middleModes
  have et36 : t (at80 j ⟨36,by omega⟩)=(⟨0,0,8⟩ : Port) :=
    lowThirtyPortEq _ 0 0 8 lt36 ht36 (by omega)
  have phase32 : ((⟨32,by omega⟩ : Fin 80).val%4)=0 := by
    change (32 : Nat)%4=0
    decide +kernel
  have phase33 : ((⟨33,by omega⟩ : Fin 80).val%4)=1 := by
    change (33 : Nat)%4=1
    decide +kernel
  have phase34 : ((⟨34,by omega⟩ : Fin 80).val%4)=2 := by
    change (34 : Nat)%4=2
    decide +kernel
  have phase35 : ((⟨35,by omega⟩ : Fin 80).val%4)=3 := by
    change (35 : Nat)%4=3
    decide +kernel
  have phase36 : ((⟨36,by omega⟩ : Fin 80).val%4)=0 := by
    change (36 : Nat)%4=0
    decide +kernel
  have f32:=lowThirtyLinkAt _ _ _ hsixth j ⟨32,by omega⟩ ⟨33,by omega⟩ (by rfl)
  simp only [phase32] at f32
  have f33:=lowThirtyLinkAt _ _ _ hsixth j ⟨33,by omega⟩ ⟨34,by omega⟩ (by rfl)
  simp only [phase33] at f33
  have f34:=lowThirtyLinkAt _ _ _ hsixth j ⟨34,by omega⟩ ⟨35,by omega⟩ (by rfl)
  simp only [phase34] at f34
  have f35:=lowThirtyLinkAt _ _ _ hsixth j ⟨35,by omega⟩ ⟨36,by omega⟩ (by rfl)
  simp only [phase35] at f35
  have f36:=lowThirtyLinkAt _ _ _ hsixth j ⟨36,by omega⟩ ⟨37,by omega⟩ (by rfl)
  simp only [phase36] at f36
  have g32:=lowThirtyLinkAt _ _ _ hseventh j ⟨32,by omega⟩ ⟨33,by omega⟩ (by rfl)
  simp only [phase32] at g32
  have g33:=lowThirtyLinkAt _ _ _ hseventh j ⟨33,by omega⟩ ⟨34,by omega⟩ (by rfl)
  simp only [phase33] at g33
  have g34:=lowThirtyLinkAt _ _ _ hseventh j ⟨34,by omega⟩ ⟨35,by omega⟩ (by rfl)
  simp only [phase34] at g34
  rw [et33] at f33
  rw [et34] at f34
  rw [et35] at f35
  rw [et36] at f36
  obtain ⟨eb32,eb33,eb34,eb35,eb36,lu32,du32,eu33,lu34,du34,eu35,lu36,du36⟩ :=
    local_low36_left _ _ _ _ _ _ _ _ _ _ _ _
      lt32 dt32 f32 f33 f34 f35 f36
      (hseventh (at80 j ⟨32,by omega⟩)).1.2.1
      (hseventh (at80 j ⟨33,by omega⟩)).1.2.1
      (hseventh (at80 j ⟨34,by omega⟩)).1.2.1
      (hseventh (at80 j ⟨35,by omega⟩)).1.2.1
      (hseventh (at80 j ⟨36,by omega⟩)).1.2.1
  rw [eu33] at g33
  have bv32 :=
    (joined_rows_physical E cs v hcap (at80 j ⟨32,by omega⟩)).1.2.1
  obtain ⟨eu34,lc33,lc34⟩ :=
    local_seventh_high34 _ (hsixth (at80 j ⟨32,by omega⟩)).1.2.1
      _ _ _ _ _ _ _ _ _ lu32 du32 lu34 du34 g32 g33 g34 bv32
  exact ⟨et36,eb32,eb33,eb34,eb35,eb36,lu32,du32,eu33,eu34,eu35,
    lu36,du36,lc33,lc34⟩

#print axioms ten_low36_terminal_middle
end Rec0Rotation.CompactDonorLow30One38TenLow36

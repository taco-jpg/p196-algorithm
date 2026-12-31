import CompactDonorLow30RightJoin
import Lean.PrivateName

/-! Complementary C=1 low-H30 continuation for the SAME original chain.
The surviving actual Q44 high field is forced low by the seventh Link;
no later45..48 or49..53 window is reconstructed here. -/
namespace Rec0Rotation.CompactDonorLow30One38
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorFirstCarryRestrictions
open Rec0Rotation.CompactDonorSecondWindow32
open Rec0Rotation.CompactDonorSecondWindow32Actual
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorLow30Middle
open Rec0Rotation.CompactDonorLow30RightJoin
open Rec0Rotation.CompactDonorBOneRightWindow
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

macro "lowOneThirdRightBits" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorLow30RightJoin
    `Rec0Rotation.CompactDonorLow30RightJoin.third_right_bits))


private theorem one38_fifth_prefix
    (s34 t32 t33 t34 t35 : Port) (a32 a33 a34 a35 a36 : Nat)
    (ls34 : s34.lo=0) (ds34 : s34.delay=2+s34.hi)
    (g32 : Step 0 (⟨1,1,9⟩ : Port) a32 a33 t32)
    (g33 : Step 1 (⟨1,0,0⟩ : Port) a33 a34 t33)
    (g34 : Step 2 s34 a34 a35 t34)
    (g35 : Step 3 (⟨0,1,0⟩ : Port) a35 a36 t35)
    (b32 : t32.hi≤1) (d32 : t32.delay≤9)
    (b33 : t33.hi≤1) (b34 : t34.hi≤1) (b35 : t35.hi≤1) :
    a32=18 ∧ (a33=8 ∨ a33=9) ∧ 10≤a35 ∧ a35≤12 ∧ a36≤5 := by
  have bs34:=g34.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance]
    at g32 g33 g34 g35
  have a32eq : a32=18 := by omega
  have range33 : 8≤a33 ∧ a33≤9 := by omega
  have alternatives34 : a34=9 ∨ a34=17 ∨ a34=18 := by omega
  have range35 : 10≤a35 ∧ a35≤12 := by omega
  exact ⟨a32eq,by omega,range35.1,range35.2,by omega⟩

private theorem one38_right_data
    (E : Nat) (hE : E≤1)
    (r38 r40 s36 s37 s38 s39 s40 s41 t36 : Port)
    (z37 z38 z39 z40 z41 z42 a36 a37 : Nat)
    (lr38 : r38.lo=0) (dr38 : r38.delay=8+r38.hi)
    (lr40 : r40.lo=0) (dr40 : r40.delay+r40.hi=1+2*E)
    (f36 : Step 0 (⟨1,1,6⟩ : Port) 15 z37 s36)
    (f37 : Step 1 (⟨1,1,0⟩ : Port) z37 z38 s37)
    (f38 : Step 2 r38 z38 z39 s38)
    (f39 : Step 3 (⟨1,1,0⟩ : Port) z39 z40 s39)
    (f40 : Step 0 r40 z40 z41 s40)
    (f41 : Step 1 (⟨0,1,0⟩ : Port) z41 z42 s41)
    (g36 : Step 0 s36 a36 a37 t36) (upper36 : a36≤5)
    (b36 : s36.hi≤1) (b37 : s37.hi≤1) (b38 : s38.hi≤1)
    (b39 : s39.hi≤1) (b40 : s40.hi≤1) (b41 : s41.hi≤1)
    (bt36 : t36.hi≤1) :
    r38.hi=0 ∧ r40.hi=0 ∧
    s36=(⟨1,0,5+E⟩ : Port) ∧ s37=(⟨1,1-E,0⟩ : Port) ∧
    s38.lo=0 ∧ s38.delay=2+E+s38.hi ∧ s39=(⟨1,0,0⟩ : Port) ∧
    s40.lo=0 ∧ s40.delay+s40.hi+1+2*E=z41 ∧
    z37=10+E ∧ z38=2+E ∧ z39=10+E ∧ z40=1+2*E ∧
    9≤z41 ∧ a36=4+E := by
  have br38:=f38.1.2.1
  have br40:=f40.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance]
    at f36 f37 f38 f39 f40 f41 g36
  have a40 : z40=1+2*E+9*r40.hi := by omega
  have a39 : z39=10+E+4*r40.hi := by omega
  have a38 : z38=2+E+4*r40.hi+9*r38.hi := by omega
  have zero36 : s36.hi=0 := by omega
  have range37 : 10≤z37 ∧ z37≤11 := by omega
  have upper38 : z38≤3 := by omega
  have zeroR38 : r38.hi=0 := by omega
  have zeroR40 : r40.hi=0 := by omega
  have a37 : z37=10+E := by omega
  have p36 : s36=(⟨1,0,5+E⟩ : Port) :=
    lowThirtyPortEq s36 1 0 (5+E) (by omega) zero36 (by omega)
  have p37 : s37=(⟨1,1-E,0⟩ : Port) :=
    lowThirtyPortEq s37 1 (1-E) 0 (by omega) (by omega) (by omega)
  have p39 : s39=(⟨1,0,0⟩ : Port) :=
    lowThirtyPortEq s39 1 0 0 (by omega) (by omega) (by omega)
  exact ⟨zeroR38,zeroR40,p36,p37,by omega,by omega,p39,
    by omega,by omega,a37,by omega,by omega,by omega,by omega,by omega⟩

private theorem one38_fifth_finish
    (E : Nat) (hE : E≤1) (s34 t32 t33 t34 t35 : Port)
    (a32 a33 a34 a35 : Nat)
    (ls34 : s34.lo=0) (ds34 : s34.delay=2+s34.hi)
    (g32 : Step 0 (⟨1,1,9⟩ : Port) a32 a33 t32)
    (g33 : Step 1 (⟨1,0,0⟩ : Port) a33 a34 t33)
    (g34 : Step 2 s34 a34 a35 t34)
    (g35 : Step 3 (⟨0,1,0⟩ : Port) a35 (4+E) t35)
    (b32 : t32.hi≤1) (d32 : t32.delay≤9)
    (b33 : t33.hi≤1) (b34 : t34.hi≤1) (b35 : t35.hi≤1) :
    s34=(⟨0,1,3⟩ : Port) ∧
    a32=18 ∧ a33=9 ∧ a34=9 ∧ a35=12 ∧
    t32.lo=1 ∧ t32.delay+t32.hi=1 ∧
    t33=(⟨1,0,0⟩ : Port) ∧ t34=(⟨0,1,0⟩ : Port) ∧
    t35=(⟨1,E,0⟩ : Port) := by
  have bs34:=g34.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance]
    at g32 g33 g34 g35
  have a32eq : a32=18 := by omega
  have range33 : 8≤a33 ∧ a33≤9 := by omega
  have a35eq : a35=12 := by omega
  have one34 : s34.hi=1 := by omega
  have a34eq : a34=9 := by omega
  have a33eq : a33=9 := by omega
  have p34 : s34=(⟨0,1,3⟩ : Port) :=
    lowThirtyPortEq s34 0 1 3 ls34 one34 (by omega)
  have q33 : t33=(⟨1,0,0⟩ : Port) :=
    lowThirtyPortEq t33 1 0 0 (by omega) (by omega) (by omega)
  have q34 : t34=(⟨0,1,0⟩ : Port) :=
    lowThirtyPortEq t34 0 1 0 (by omega) (by omega) (by omega)
  have q35 : t35=(⟨1,E,0⟩ : Port) :=
    lowThirtyPortEq t35 1 E 0 (by omega) (by omega) (by omega)
  exact ⟨p34,a32eq,a33eq,a34eq,a35eq,by omega,by omega,q33,q34,q35⟩

private theorem one44_impossible
    (t36 s38 s40 u34 u35 u36 t37 t38 t39 t40 : Port)
    (b34 b35 b36 b37 a37 a38 a39 a40 a41 : Nat)
    (lt36 : t36.lo=0) (dt36 : t36.delay+t36.hi+5=a37)
    (ls38 : s38.lo=0) (ds38 : s38.delay=3+s38.hi)
    (ls40 : s40.lo=0) (ds40 : 6≤s40.delay+s40.hi)
    (h34 : Step 2 (⟨0,1,0⟩ : Port) b34 b35 u34)
    (h35 : Step 3 (⟨1,1,0⟩ : Port) b35 b36 u35)
    (h36 : Step 0 t36 b36 b37 u36)
    (g37 : Step 1 (⟨1,0,0⟩ : Port) a37 a38 t37)
    (g38 : Step 2 s38 a38 a39 t38)
    (g39 : Step 3 (⟨1,0,0⟩ : Port) a39 a40 t39)
    (g40 : Step 0 s40 a40 a41 t40)
    (bu34 : u34.hi≤1) (bu35 : u35.hi≤1) (bu36 : u36.hi≤1)
    (bt37 : t37.hi≤1) (bt38 : t38.hi≤1)
    (bt39 : t39.hi≤1) (bt40 : t40.hi≤1) : False := by
  have bt36:=h36.1.2.1
  have bs38:=g38.1.2.1
  have bs40:=g40.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance]
    at h34 h35 h36 g37 g38 g39 g40
  have b35eq : b35=9 := by omega
  have b36eq : b36=0 := by omega
  have zeroT36 : t36.hi=0 := by omega
  have a37eq : a37=5 := by omega
  have range38 : 11≤a38 ∧ a38≤12 := by omega
  have oneS38 : s38.hi=1 := by omega
  have range39 : 5≤a39 ∧ a39≤6 := by omega
  have range40 : 11≤a40 ∧ a40≤14 := by omega
  have oneS40 : s40.hi=1 := by omega
  have small40 : s40.delay≤4 := by omega
  omega


theorem b_one_one38_seven_links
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
    (h38 : (p (at80 j ⟨38,by omega⟩)).hi=1) :
    (q (at80 j ⟨44,by omega⟩)).hi=0 ∧
    r (at80 j ⟨38,by omega⟩)=(⟨0,0,8⟩ : Port) ∧
    r (at80 j ⟨40,by omega⟩)=(⟨0,0,1⟩ : Port) ∧
    s (at80 j ⟨34,by omega⟩)=(⟨0,1,3⟩ : Port) ∧
    s (at80 j ⟨36,by omega⟩)=(⟨1,0,5⟩ : Port) ∧
    s (at80 j ⟨37,by omega⟩)=(⟨1,1,0⟩ : Port) ∧
    (s (at80 j ⟨38,by omega⟩)).lo=0 ∧
    (s (at80 j ⟨38,by omega⟩)).delay=2+(s (at80 j ⟨38,by omega⟩)).hi ∧
    s (at80 j ⟨39,by omega⟩)=(⟨1,0,0⟩ : Port) ∧
    (s (at80 j ⟨40,by omega⟩)).lo=0 ∧
    (s (at80 j ⟨40,by omega⟩)).delay+(s (at80 j ⟨40,by omega⟩)).hi+1=
      z (at80 j ⟨41,by omega⟩) ∧
    z (at80 j ⟨37,by omega⟩)=10 ∧
    z (at80 j ⟨38,by omega⟩)=2 ∧
    z (at80 j ⟨39,by omega⟩)=10 ∧
    z (at80 j ⟨40,by omega⟩)=1 ∧
    a (at80 j ⟨32,by omega⟩)=18 ∧
    a (at80 j ⟨33,by omega⟩)=9 ∧
    a (at80 j ⟨34,by omega⟩)=9 ∧
    a (at80 j ⟨35,by omega⟩)=12 ∧
    a (at80 j ⟨36,by omega⟩)=4 ∧
    (t (at80 j ⟨32,by omega⟩)).lo=1 ∧
    (t (at80 j ⟨32,by omega⟩)).delay+(t (at80 j ⟨32,by omega⟩)).hi=1 ∧
    t (at80 j ⟨33,by omega⟩)=(⟨1,0,0⟩ : Port) ∧
    t (at80 j ⟨34,by omega⟩)=(⟨0,1,0⟩ : Port) ∧
    t (at80 j ⟨35,by omega⟩)=(⟨1,0,0⟩ : Port) ∧
    (t (at80 j ⟨36,by omega⟩)).lo=0 ∧
    (t (at80 j ⟨36,by omega⟩)).delay+(t (at80 j ⟨36,by omega⟩)).hi+4=
      a (at80 j ⟨37,by omega⟩) := by
  have hr : ∀ i : Time, Valid i.val (r i) := fun i => (hfourth i).1
  have hs : ∀ i : Time, Valid i.val (s i) := fun i => (hfifth i).1
  have ht : ∀ i : Time, Valid i.val (t i) := fun i => (hsixth i).1
  have hu : ∀ i : Time, Valid i.val (u i) := fun i => (hseventh i).1
  obtain ⟨kc,q38k,er34,er36,hz32,hz33,hz34,hz35,hz36,es32,es33,ls34,ds34,es35,ls36⟩ :=
    b_one_zero_zero_fourth_data B p q r s t x y z a
      hfirst hsecond hthird hfourth hfifth j hB h30 h34 h36
  have kZero : (q (at80 j ⟨34,by omega⟩)).hi=0 := by omega
  have q38Zero : (q (at80 j ⟨38,by omega⟩)).hi=0 := by omega
  have er36' : r (at80 j ⟨36,by omega⟩)=(⟨1,1,6⟩ : Port) := by
    simpa [h38] using er36
  have hz36' : z (at80 j ⟨36,by omega⟩)=15 := by simpa [h38] using hz36
  have es32' : s (at80 j ⟨32,by omega⟩)=(⟨1,1,9⟩ : Port) := by
    simpa [h38] using es32
  have es33' : s (at80 j ⟨33,by omega⟩)=(⟨1,0,0⟩ : Port) := by
    simpa [h38] using es33
  have ls34' : (s (at80 j ⟨34,by omega⟩)).lo=0 := by simpa [h38] using ls34
  have ds34' : (s (at80 j ⟨34,by omega⟩)).delay=2+(s (at80 j ⟨34,by omega⟩)).hi := by omega
  have es35' : s (at80 j ⟨35,by omega⟩)=(⟨0,1,0⟩ : Port) := by
    simpa [h38] using es35
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,exit36,_⟩ :=
    zero_zero_middle B p q r s x y z hfirst hsecond hthird hfourth hs j h30 h34 h36
  have exit36' : (r (at80 j ⟨36,by omega⟩)).delay+
      (r (at80 j ⟨36,by omega⟩)).hi+2+4*1=y (at80 j ⟨37,by omega⟩) := by
    simpa only [h38] using exit36
  obtain ⟨aa,bb,cc,ha,hb,hc,hp,hw⟩ :=
    donor_second_window B p q x hfirst hsecond (fun i => (hthird i).1) j
  have hp44ctor:=(patched_third_first_carries B p q r x y hfirst hsecond hthird j).2.2 hB
  have index39 : (⟨39,by omega⟩ : Fin 80)=(39 : Fin 80) := by
    apply Fin.ext
    change (39 : Nat)=(39 : Fin 80).val
    decide +kernel
  have index40 : (⟨40,by omega⟩ : Fin 80)=(40 : Fin 80) := by
    apply Fin.ext
    change (40 : Nat)=(40 : Fin 80).val
    decide +kernel
  have index41 : (⟨41,by omega⟩ : Fin 80)=(41 : Fin 80) := by
    apply Fin.ext
    change (41 : Nat)=(41 : Fin 80).val
    decide +kernel
  have index44 : (⟨44,by omega⟩ : Fin 80)=(44 : Fin 80) := by
    apply Fin.ext
    change (44 : Nat)=(44 : Fin 80).val
    decide +kernel
  have hp44 : p (at80 j 44)=(⟨0,0,6⟩ : Port) := by
    simpa only [index44] using hp44ctor
  have right:=b_one_five_links_right_window B p q r s t x y z a
    hfirst hsecond hthird hfourth hfifth j hB hp44 aa bb cc hp
  have hy39 : y (at80 j ⟨39,by omega⟩)=11 := by
    simpa only [index39] using right.coefficient39
  have er39 : r (at80 j ⟨39,by omega⟩)=(⟨1,1,0⟩ : Port) := by
    simpa only [index39] using right.port39
  have lr40 : (r (at80 j ⟨40,by omega⟩)).lo=0 := by
    simpa only [index40] using right.low40
  have dr40 : (r (at80 j ⟨40,by omega⟩)).delay+(r (at80 j ⟨40,by omega⟩)).hi=
      1+2*(q (at80 j 44)).hi := by
    simpa only [index40] using right.delay40
  have er41 : r (at80 j ⟨41,by omega⟩)=(⟨0,1,0⟩ : Port) := by
    simpa only [index41] using right.port41
  have qr37 : readProfile j q 37=q (at80 j ⟨37,by omega⟩) :=
    lowThirtyProfileAt j q ⟨37,by omega⟩
  have qr38 : readProfile j q 38=q (at80 j ⟨38,by omega⟩) :=
    lowThirtyProfileAt j q ⟨38,by omega⟩
  have eq37 : q (at80 j ⟨37,by omega⟩)=(⟨1,1,0⟩ : Port) := by
    simpa only [qr37,hc,h38] using hw.odd37
  have lq38 : (q (at80 j ⟨38,by omega⟩)).lo=1 := by
    simpa only [qr38,hc,h38] using hw.low38
  have dq38 : (q (at80 j ⟨38,by omega⟩)).delay+1=3+(q (at80 j ⟨38,by omega⟩)).hi := by
    have hd:=hw.delay38
    rw [qr38] at hd
    omega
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
  have phase37 : ((⟨37,by omega⟩ : Fin 80).val%4)=1 := by
    change (37 : Nat)%4=1
    decide +kernel
  have phase38 : ((⟨38,by omega⟩ : Fin 80).val%4)=2 := by
    change (38 : Nat)%4=2
    decide +kernel
  have phase39 : ((⟨39,by omega⟩ : Fin 80).val%4)=3 := by
    change (39 : Nat)%4=3
    decide +kernel
  have phase40 : ((⟨40,by omega⟩ : Fin 80).val%4)=0 := by
    change (40 : Nat)%4=0
    decide +kernel
  have phase41 : ((⟨41,by omega⟩ : Fin 80).val%4)=1 := by
    change (41 : Nat)%4=1
    decide +kernel
  have d37:=lowThirtyLinkAt _ _ _ hthird j ⟨37,by omega⟩ ⟨38,by omega⟩ (by rfl)
  simp only [phase37] at d37
  have d38:=lowThirtyLinkAt _ _ _ hthird j ⟨38,by omega⟩ ⟨39,by omega⟩ (by rfl)
  simp only [phase38] at d38
  have f36:=lowThirtyLinkAt _ _ _ hfourth j ⟨36,by omega⟩ ⟨37,by omega⟩ (by rfl)
  simp only [phase36] at f36
  have f37:=lowThirtyLinkAt _ _ _ hfourth j ⟨37,by omega⟩ ⟨38,by omega⟩ (by rfl)
  simp only [phase37] at f37
  have f38:=lowThirtyLinkAt _ _ _ hfourth j ⟨38,by omega⟩ ⟨39,by omega⟩ (by rfl)
  simp only [phase38] at f38
  have f39:=lowThirtyLinkAt _ _ _ hfourth j ⟨39,by omega⟩ ⟨40,by omega⟩ (by rfl)
  simp only [phase39] at f39
  have f40:=lowThirtyLinkAt _ _ _ hfourth j ⟨40,by omega⟩ ⟨41,by omega⟩ (by rfl)
  simp only [phase40] at f40
  have f41:=lowThirtyLinkAt _ _ _ hfourth j ⟨41,by omega⟩ ⟨42,by omega⟩ (by rfl)
  simp only [phase41] at f41
  have g32:=lowThirtyLinkAt _ _ _ hfifth j ⟨32,by omega⟩ ⟨33,by omega⟩ (by rfl)
  simp only [phase32] at g32
  have g33:=lowThirtyLinkAt _ _ _ hfifth j ⟨33,by omega⟩ ⟨34,by omega⟩ (by rfl)
  simp only [phase33] at g33
  have g34:=lowThirtyLinkAt _ _ _ hfifth j ⟨34,by omega⟩ ⟨35,by omega⟩ (by rfl)
  simp only [phase34] at g34
  have g35:=lowThirtyLinkAt _ _ _ hfifth j ⟨35,by omega⟩ ⟨36,by omega⟩ (by rfl)
  simp only [phase35] at g35
  have g36:=lowThirtyLinkAt _ _ _ hfifth j ⟨36,by omega⟩ ⟨37,by omega⟩ (by rfl)
  simp only [phase36] at g36
  have g37:=lowThirtyLinkAt _ _ _ hfifth j ⟨37,by omega⟩ ⟨38,by omega⟩ (by rfl)
  simp only [phase37] at g37
  have g38:=lowThirtyLinkAt _ _ _ hfifth j ⟨38,by omega⟩ ⟨39,by omega⟩ (by rfl)
  simp only [phase38] at g38
  have g39:=lowThirtyLinkAt _ _ _ hfifth j ⟨39,by omega⟩ ⟨40,by omega⟩ (by rfl)
  simp only [phase39] at g39
  have g40:=lowThirtyLinkAt _ _ _ hfifth j ⟨40,by omega⟩ ⟨41,by omega⟩ (by rfl)
  simp only [phase40] at g40
  have k34:=lowThirtyLinkAt _ _ _ hsixth j ⟨34,by omega⟩ ⟨35,by omega⟩ (by rfl)
  simp only [phase34] at k34
  have k35:=lowThirtyLinkAt _ _ _ hsixth j ⟨35,by omega⟩ ⟨36,by omega⟩ (by rfl)
  simp only [phase35] at k35
  have k36:=lowThirtyLinkAt _ _ _ hsixth j ⟨36,by omega⟩ ⟨37,by omega⟩ (by rfl)
  simp only [phase36] at k36
  rw [eq37] at d37
  rw [hy39] at d38
  obtain ⟨_,_,er37,lr38,dr38⟩ :=
    lowOneThirdRightBits (c := 1) (hc := by omega)
      (l38 := lq38) (d38 := dq38) (exit36 := exit36')
      (g37 := d37) (g38 := d38)
      (v36 := (hr (at80 j ⟨36,by omega⟩)).2.1)
      (vd36 := (hr (at80 j ⟨36,by omega⟩)).2.2.1)
      (v37 := (hr (at80 j ⟨37,by omega⟩)).2.1)
      (v38 := (hr (at80 j ⟨38,by omega⟩)).2.1)
  have er37' : r (at80 j ⟨37,by omega⟩)=(⟨1,1,0⟩ : Port) := by
    simpa [q38Zero] using er37
  have lr38' : (r (at80 j ⟨38,by omega⟩)).lo=0 := by
    simpa only [q38Zero] using lr38
  have dr38' : (r (at80 j ⟨38,by omega⟩)).delay=8+(r (at80 j ⟨38,by omega⟩)).hi := by omega
  rw [er36',hz36'] at f36
  rw [er37'] at f37
  rw [er39] at f39
  rw [er41] at f41
  rw [es32'] at g32
  rw [es33'] at g33
  rw [es35'] at g35
  obtain ⟨_,_,_,_,upper36⟩ :=
    one38_fifth_prefix (ls34 := ls34') (ds34 := ds34')
      (g32 := g32) (g33 := g33) (g34 := g34) (g35 := g35)
      (b32 := (ht (at80 j ⟨32,by omega⟩)).2.1)
      (d32 := (ht (at80 j ⟨32,by omega⟩)).2.2.1)
      (b33 := (ht (at80 j ⟨33,by omega⟩)).2.1)
      (b34 := (ht (at80 j ⟨34,by omega⟩)).2.1)
      (b35 := (ht (at80 j ⟨35,by omega⟩)).2.1)
  obtain ⟨zeroR38,zeroR40,ps36,ps37,ls38,ds38,ps39,ls40,ds40,
      z37eq,z38eq,z39eq,z40eq,lower41,a36eq⟩ :=
    one38_right_data
      (E := (q (at80 j 44)).hi) (hE := right.carry44_bound)
      (lr38 := lr38') (dr38 := dr38') (lr40 := lr40) (dr40 := dr40)
      (f36 := f36) (f37 := f37) (f38 := f38)
      (f39 := f39) (f40 := f40) (f41 := f41)
      (g36 := g36) (upper36 := upper36)
      (b36 := (hs (at80 j ⟨36,by omega⟩)).2.1)
      (b37 := (hs (at80 j ⟨37,by omega⟩)).2.1)
      (b38 := (hs (at80 j ⟨38,by omega⟩)).2.1)
      (b39 := (hs (at80 j ⟨39,by omega⟩)).2.1)
      (b40 := (hs (at80 j ⟨40,by omega⟩)).2.1)
      (b41 := (hs (at80 j ⟨41,by omega⟩)).2.1)
      (bt36 := (ht (at80 j ⟨36,by omega⟩)).2.1)
  obtain ⟨ps34,a32eq,a33eq,a34eq,a35eq,lt32,dt32,pt33,pt34,pt35⟩ :=
    one38_fifth_finish
      (E := (q (at80 j 44)).hi) (hE := right.carry44_bound)
      (ls34 := ls34') (ds34 := ds34')
      (g32 := g32) (g33 := g33) (g34 := g34)
      (g35 := by simpa only [a36eq] using g35)
      (b32 := (ht (at80 j ⟨32,by omega⟩)).2.1)
      (d32 := (ht (at80 j ⟨32,by omega⟩)).2.2.1)
      (b33 := (ht (at80 j ⟨33,by omega⟩)).2.1)
      (b34 := (ht (at80 j ⟨34,by omega⟩)).2.1)
      (b35 := (ht (at80 j ⟨35,by omega⟩)).2.1)
  have gg36:=g36
  rw [ps36,a36eq] at gg36
  have t36data :
      (t (at80 j ⟨36,by omega⟩)).lo=0 ∧
      (t (at80 j ⟨36,by omega⟩)).delay+(t (at80 j ⟨36,by omega⟩)).hi+
        4+(q (at80 j 44)).hi=a (at80 j ⟨37,by omega⟩) := by
    have hE:=right.carry44_bound
    have bt36:=(ht (at80 j ⟨36,by omega⟩)).2.1
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at gg36
    exact ⟨by omega,by omega⟩
  have zeroE : (q (at80 j 44)).hi=0 := by
    have hE:=right.carry44_bound
    by_cases oneE : (q (at80 j 44)).hi=1
    · exfalso
      have kk34:=k34
      have kk35:=k35
      have gg37:=g37
      have gg39:=g39
      rw [pt34] at kk34
      rw [pt35] at kk35
      rw [ps37] at gg37
      rw [ps39] at gg39
      exact one44_impossible
        (a37 := a (at80 j ⟨37,by omega⟩))
        (lt36 := t36data.1) (dt36 := by omega)
        (ls38 := ls38) (ds38 := by simpa [oneE] using ds38)
        (ls40 := ls40) (ds40 := by omega)
        (h34 := kk34) (h35 := by simpa [oneE] using kk35)
        (h36 := k36)
        (g37 := by simpa [oneE] using gg37) (g38 := g38)
        (g39 := gg39) (g40 := g40)
        (bu34 := (hu (at80 j ⟨34,by omega⟩)).2.1)
        (bu35 := (hu (at80 j ⟨35,by omega⟩)).2.1)
        (bu36 := (hu (at80 j ⟨36,by omega⟩)).2.1)
        (bt37 := (ht (at80 j ⟨37,by omega⟩)).2.1)
        (bt38 := (ht (at80 j ⟨38,by omega⟩)).2.1)
        (bt39 := (ht (at80 j ⟨39,by omega⟩)).2.1)
        (bt40 := (ht (at80 j ⟨40,by omega⟩)).2.1)
    · omega
  have zeroEctor : (q (at80 j ⟨44,by omega⟩)).hi=0 := by
    simpa only [index44] using zeroE
  have er38final : r (at80 j ⟨38,by omega⟩)=(⟨0,0,8⟩ : Port) :=
    lowThirtyPortEq _ 0 0 8 lr38' zeroR38 (by omega)
  have er40final : r (at80 j ⟨40,by omega⟩)=(⟨0,0,1⟩ : Port) :=
    lowThirtyPortEq _ 0 0 1 lr40 zeroR40 (by omega)
  have ps36final : s (at80 j ⟨36,by omega⟩)=(⟨1,0,5⟩ : Port) := by
    simpa [zeroE] using ps36
  have ps37final : s (at80 j ⟨37,by omega⟩)=(⟨1,1,0⟩ : Port) := by
    simpa [zeroE] using ps37
  have ds38final : (s (at80 j ⟨38,by omega⟩)).delay=
      2+(s (at80 j ⟨38,by omega⟩)).hi := by omega
  have ds40final : (s (at80 j ⟨40,by omega⟩)).delay+
      (s (at80 j ⟨40,by omega⟩)).hi+1=z (at80 j ⟨41,by omega⟩) := by omega
  have pt35final : t (at80 j ⟨35,by omega⟩)=(⟨1,0,0⟩ : Port) := by
    simpa [zeroE] using pt35
  have dt36final : (t (at80 j ⟨36,by omega⟩)).delay+
      (t (at80 j ⟨36,by omega⟩)).hi+4=a (at80 j ⟨37,by omega⟩) := by omega
  exact ⟨zeroEctor,er38final,er40final,ps34,ps36final,ps37final,
    ls38,ds38final,ps39,ls40,ds40final,
    by omega,by omega,by omega,by omega,a32eq,a33eq,a34eq,a35eq,
    by omega,lt32,dt32,pt33,pt34,pt35final,t36data.1,dt36final⟩

#print axioms b_one_one38_seven_links
end Rec0Rotation.CompactDonorLow30One38

import CompactDonorLow30One38NineContactHigh36
import CompactDonorLow30One38ModeTwoTerminalPrefix
import Lean.PrivateName

/-! The actual a38=1 branch of the z41=9 contact.  Every validity fact
for the seventh target is supplied by the SAME finite terminal tail. -/
namespace Rec0Rotation.CompactDonorLow30One38NineModeOneContact
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorLow30One38
open Rec0Rotation.CompactDonorLow30One38Middle
open Rec0Rotation.CompactDonorLow30One38NineContactHigh36
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

macro "nineModeOneTailValid" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `CompactDonorLow30One38ModeTwoTerminalPrefix
    `Rec0Rotation.CompactDonorLow30One38ModeTwoTerminalPrefix.joined_terminal_valid))

private theorem sixth_left
    (t32 u32 u33 u34 u35 u36 : Port)
    (b32 b33 b34 b35 b36 b37 : Nat)
    (lt32 : t32.lo=1) (dt32 : t32.delay+t32.hi=1)
    (g32 : Step 0 t32 b32 b33 u32)
    (g33 : Step 1 (⟨1,0,0⟩ : Port) b33 b34 u33)
    (g34 : Step 2 (⟨0,1,0⟩ : Port) b34 b35 u34)
    (g35 : Step 3 (⟨1,0,0⟩ : Port) b35 b36 u35)
    (g36 : Step 0 (⟨0,0,6⟩ : Port) b36 b37 u36)
    (bu32 : u32.hi≤1) (bu33 : u33.hi≤1)
    (bu34 : u34.hi≤1) (bu35 : u35.hi≤1) (bu36 : u36.hi≤1) :
    u32.lo=t32.hi ∧ u32.delay+u32.hi=5+t32.hi ∧
    u33=(⟨0,1,0⟩ : Port) ∧
    u34.lo=1 ∧ u34.delay=2+u34.hi ∧
    u35=(⟨0,1,0⟩ : Port) ∧
    u36.lo=0 ∧ u36.delay+u36.hi+6=b37 := by
  have high32:=g32.2.2.2.2.1
  have high33:=g33.2.2.2.2.1
  have high34:=g34.2.2.2.2.1
  have high35:=g35.2.2.2.2.1
  have high36:=g36.2.2.2.2.1
  have bt32:=g32.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,lt32]
    at g32 g33 g34 g35 g36
  have eb36 : b36=6 := by omega
  have eb35 : b35=2 := by omega
  have eb34 : b34=12 := by omega
  have eb33 : b33=5 := by omega
  have eb32 : b32=9*t32.hi := by
    have hbit : t32.hi=0 ∨ t32.hi=1 := by omega
    rcases hbit with h0 | h1 <;> omega
  have lu32 : u32.lo=t32.hi := by
    have hbit : t32.hi=0 ∨ t32.hi=1 := by omega
    rcases hbit with h0 | h1 <;> omega
  have eu33 : u33=(⟨0,1,0⟩ : Port) :=
    lowThirtyPortEq _ 0 1 0 (by omega) (by omega) (by omega)
  have eu35 : u35=(⟨0,1,0⟩ : Port) :=
    lowThirtyPortEq _ 0 1 0 (by omega) (by omega) (by omega)
  exact ⟨lu32,by omega,eu33,by omega,by omega,eu35,by omega,by omega⟩

private theorem sixth_right
    (t38 u37 u38 u39 : Port) (b37 b38 b39 b40 : Nat)
    (lower37 : 6≤b37) (lt38 : t38.lo=0) (dt38 : t38.delay=1+t38.hi)
    (g37 : Step 1 (⟨1,0,0⟩ : Port) b37 b38 u37)
    (g38 : Step 2 t38 b38 b39 u38)
    (g39 : Step 3 (⟨0,1,0⟩ : Port) b39 b40 u39)
    (bu37 : u37.hi≤1) (bu38 : u38.hi≤1) (bu39 : u39.hi≤1) :
    (b37=8 ∨ b37=9) ∧ (b37=9 → u37=(⟨1,0,0⟩ : Port)) := by
  have high37:=g37.2.2.2.2.1
  have high38:=g38.2.2.2.2.1
  have high39:=g39.2.2.2.2.1
  have bt38:=g38.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,lt38]
    at g37 g38 g39
  have lower39 : 9≤b39 := by omega
  have upper37 : b37≤9 := by omega
  have lower37' : 8≤b37 := by
    have hbit : t38.hi=0 ∨ t38.hi=1 := by omega
    rcases hbit with h0 | h1 <;> omega
  refine ⟨by omega,?_⟩
  intro heq
  exact lowThirtyPortEq _ 1 0 0 (by omega) (by omega) (by omega)

private theorem seventh_prefix
    (A : Nat) (u32 u34 u36 v32 v33 v34 v35 v36 : Port)
    (c32 c33 c34 c35 c36 c37 : Nat)
    (bA : A≤1) (lu32 : u32.lo=A) (du32 : u32.delay+u32.hi=5+A)
    (lu34 : u34.lo=1) (du34 : u34.delay=2+u34.hi)
    (lu36 : u36.lo=0)
    (lowerCharge36 : 2≤u36.delay+u36.hi) (upperCharge36 : u36.delay+u36.hi≤3)
    (n32 : Step 0 u32 c32 c33 v32)
    (n33 : Step 1 (⟨0,1,0⟩ : Port) c33 c34 v33)
    (n34 : Step 2 u34 c34 c35 v34)
    (n35 : Step 3 (⟨0,1,0⟩ : Port) c35 c36 v35)
    (n36 : Step 0 u36 c36 c37 v36)
    (bv32 : v32.hi≤1) (dv32 : v32.delay≤9)
    (bv33 : v33.hi≤1) (bv34 : v34.hi≤1)
    (bv35 : v35.hi≤1) (bv36 : v36.hi≤1) :
    u34.hi=0 ∧ u36.hi=0 ∧
    c33=14 ∧ c34=8 ∧ c35=11 ∧
    v32.delay+v32.hi=9+v32.lo ∧
    v33=(⟨1,0,0⟩ : Port) ∧
    v34.lo=0 ∧ v34.delay=8+v34.hi ∧
    v35.lo=1 ∧ v35.delay=0 ∧ v35.hi+2=u36.delay ∧
    v36.lo=0 ∧ v36.delay+v36.hi+u36.delay=c37 := by
  have high32:=n32.2.2.2.2.1
  have high33:=n33.2.2.2.2.1
  have high34:=n34.2.2.2.2.1
  have high35:=n35.2.2.2.2.1
  have high36:=n36.2.2.2.2.1
  have bu32:=n32.1.2.1
  have bu34:=n34.1.2.1
  have bu36:=n36.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,lu32,lu34,lu36]
    at n32 n33 n34 n35 n36
  have upper35 : c35≤12 := by omega
  have lower35 : 9≤c35 := by omega
  have upper36 : c36≤9 := by
    by_cases h9 : c35=9
    · omega
    · omega
  have zero36 : u36.hi=0 := by
    have hbit : u36.hi=0 ∨ u36.hi=1 := by omega
    rcases hbit with h0 | h1
    · exact h0
    · omega
  have ec35 : c35=11 := by omega
  have ec32 : c32=5+9*u32.hi := by
    have hbit : u32.hi=0 ∨ u32.hi=1 := by omega
    rcases hbit with h0 | h1 <;> omega
  have upper33 : c33≤15 := by omega
  have zero34 : u34.hi=0 := by
    have hbit : u34.hi=0 ∨ u34.hi=1 := by omega
    rcases hbit with h0 | h1
    · exact h0
    · have ec34 : c34=17 := by omega
      omega
  have ec34 : c34=8 := by omega
  have ec33 : c33=14 := by omega
  have ev33 : v33=(⟨1,0,0⟩ : Port) :=
    lowThirtyPortEq _ 1 0 0 (by omega) (by omega) (by omega)
  have charge32 : v32.delay+v32.hi=9+v32.lo := by
    have hbit : u32.hi=0 ∨ u32.hi=1 := by omega
    rcases hbit with h0 | h1 <;> omega
  exact ⟨zero34,zero36,ec33,ec34,ec35,charge32,ev33,
    by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

private theorem terminal_pair33_34
    (E : Time → Fin 2) (p : Profile) (j : Epoch)
    (hp33 : p (at80 j ⟨33,by omega⟩)=(⟨1,0,0⟩ : Port))
    (hp34 : 8≤(p (at80 j ⟨34,by omega⟩)).delay) :
    p≠(fun i => portFamily i.val (E i)) := by
  intro heq
  have at33:=congrArg (fun f : Profile => f (at80 j ⟨33,by omega⟩)) heq
  change p (at80 j ⟨33,by omega⟩)=
    portFamily (at80 j ⟨33,by omega⟩).val (E (at80 j ⟨33,by omega⟩)) at at33
  rw [hp33] at at33
  have at34:=congrArg (fun f : Profile => (f (at80 j ⟨34,by omega⟩)).delay) heq
  change (p (at80 j ⟨34,by omega⟩)).delay=
    (portFamily (at80 j ⟨34,by omega⟩).val (E (at80 j ⟨34,by omega⟩))).delay at at34
  have terminalLower : 8≤
      (portFamily (at80 j ⟨34,by omega⟩).val (E (at80 j ⟨34,by omega⟩))).delay := by omega
  have hj:=j.isLt
  have casesJ : j.val=0 ∨ j.val=1 ∨ j.val=2 := by omega
  rcases casesJ with h0 | h1 | h2
  · simp [at80,portFamily,h0] at terminalLower <;> omega
  · simp [at80,portFamily,h1] at at33
  · simp [at80,portFamily,h2] at at33

private theorem next_forces_high35
    (v32 v34 v35 w32 w33 w34 w35 : Port)
    (d32 d33 d34 d35 d36 : Nat)
    (dv32 : v32.delay+v32.hi=9+v32.lo)
    (lv34 : v34.lo=0) (dv34 : v34.delay=8+v34.hi)
    (g32 : Step 0 v32 d32 d33 w32)
    (g33 : Step 1 (⟨1,0,0⟩ : Port) d33 d34 w33)
    (g34 : Step 2 v34 d34 d35 w34)
    (g35 : Step 3 v35 d35 d36 w35)
    (bw32 : w32.hi≤1) (bw33 : w33.hi≤1) (bw34 : w34.hi≤1) :
    v35.hi=1 ∧ 8≤d33 ∧ (d34=9 ∨ d34=17 ∨ d34=18) ∧ 16≤d35 := by
  have high32:=g32.2.2.2.2.1
  have high33:=g33.2.2.2.2.1
  have high34:=g34.2.2.2.2.1
  have high35:=g35.2.2.2.2.1
  have lv32:=g32.1.1
  have bv32:=g32.1.2.1
  have bound32:=g32.1.2.2.1
  have bv34:=g34.1.2.1
  have bv35:=g35.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,lv34]
    at g32 g33 g34 g35
  have cases32 : d32=9 ∨ d32=18 := by
    have loBit : v32.lo=0 ∨ v32.lo=1 := by omega
    have hiBit : v32.hi=0 ∨ v32.hi=1 := by omega
    rcases loBit with h0 | h1 <;> rcases hiBit with k0 | k1 <;> omega
  have lower33 : 8≤d33 := by
    rcases cases32 with h9 | h18 <;> omega
  have upper33 : d33≤9 := by omega
  have cases34 : d34=9 ∨ d34=17 ∨ d34=18 := by omega
  have lower35 : 16≤d35 := by
    rcases cases34 with h9 | h17 | h18 <;> omega
  exact ⟨by omega,lower33,cases34,lower35⟩

private theorem next_low34_contact
    (v36 w33 w34 w35 w36 : Port) (d33 d34 d35 d36 d37 : Nat)
    (lower33 : 8≤d33) (lv36 : v36.lo=0)
    (charge36 : v36.delay+v36.hi≤6)
    (g33 : Step 1 (⟨1,0,0⟩ : Port) d33 d34 w33)
    (g34 : Step 2 (⟨0,0,8⟩ : Port) d34 d35 w34)
    (g35 : Step 3 (⟨1,1,0⟩ : Port) d35 d36 w35)
    (g36 : Step 0 v36 d36 d37 w36)
    (bw33 : w33.hi≤1) (bw34 : w34.hi≤1)
    (bw35 : w35.hi≤1) (bw36 : w36.hi≤1) :
    w33=(⟨1,0,0⟩ : Port) ∧
    w34=(⟨0,0,9⟩ : Port) ∧
    w35=(⟨1,0,0⟩ : Port) := by
  have high33:=g33.2.2.2.2.1
  have high34:=g34.2.2.2.2.1
  have high35:=g35.2.2.2.2.1
  have high36:=g36.2.2.2.2.1
  have bv36:=g36.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,lv36]
    at g33 g34 g35 g36
  have ed34 : d34=9 := by omega
  have ed33 : d33=9 := by omega
  have ed35 : d35=17 := by omega
  have lower36 : 15≤d36 := by omega
  have one36 : v36.hi=1 := by omega
  have ed36 : d36=15 := by omega
  exact ⟨lowThirtyPortEq _ 1 0 0 (by omega) (by omega) (by omega),
    lowThirtyPortEq _ 0 0 9 (by omega) (by omega) (by omega),
    lowThirtyPortEq _ 1 0 0 (by omega) (by omega) (by omega)⟩

private theorem triple_no_next
    (k33 k34 k35 : Port) (e33 e34 e35 e36 : Nat)
    (g33 : Step 1 (⟨1,0,0⟩ : Port) e33 e34 k33)
    (g34 : Step 2 (⟨0,0,9⟩ : Port) e34 e35 k34)
    (g35 : Step 3 (⟨1,0,0⟩ : Port) e35 e36 k35) : False := by
  have high33:=g33.2.2.2.2.1
  have high34:=g34.2.2.2.2.1
  have high35:=g35.2.2.2.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance]
    at g33 g34 g35
  have lower35 : 9≤e35 := by omega
  have upper35 : e35≤9 := by omega
  have zero34 : e34=0 := by omega
  omega

private theorem next_high36
    (v36 w35 w36 : Port) (d35 d36 d37 : Nat)
    (lower35 : 16≤d35) (lv36 : v36.lo=0)
    (charge36 : v36.delay+v36.hi≤6)
    (g35 : Step 3 (⟨1,1,0⟩ : Port) d35 d36 w35)
    (g36 : Step 0 v36 d36 d37 w36)
    (bw35 : w35.hi≤1) (bw36 : w36.hi≤1) :
    v36.hi=1 ∧ 3≤v36.delay ∧ v36.delay≤5 := by
  have high35:=g35.2.2.2.2.1
  have high36:=g36.2.2.2.2.1
  have bv36:=g36.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,lv36]
    at g35 g36
  have lower36 : 13≤d36 := by omega
  have one36 : v36.hi=1 := by omega
  exact ⟨one36,by omega,by omega⟩

theorem b_one_one38_one_terminal_contact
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
  have ht : ∀ i : Time, Valid i.val (t i) := fun i => (hsixth i).1
  have hu : ∀ i : Time, Valid i.val (u i) := fun i => (hseventh i).1
  have hv : ∀ i : Time, Valid i.val (v i) := nineModeOneTailValid E cs v htail
  obtain ⟨_,_,_,_,_,_,_,_,_,_,exit40,_,_,_,_,_,_,_,_,_,
      lt32,dt32,et33,et34,et35,lt36,dt36⟩ :=
    b_one_one38_seven_links B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38
  obtain ⟨_,lt38,dt38,modes⟩ :=
    b_one_one38_middle_modes B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38
  have selected : a (at80 j ⟨37,by omega⟩)=10 ∧
      s (at80 j ⟨40,by omega⟩)=(⟨0,0,8⟩ : Port) ∧
      t (at80 j ⟨37,by omega⟩)=(⟨1,0,0⟩ : Port) ∧
      t (at80 j ⟨39,by omega⟩)=(⟨0,1,0⟩ : Port) := by
    rcases modes with m1 | m2 | m3
    · rcases m1 with ⟨e37,_,_,_,e40,eT37,eT39⟩
      exact ⟨e37,e40,eT37,eT39⟩
    · have htwo:=m2.2.1
      omega
    · have hsix:=m3.2.1
      omega
  obtain ⟨ea37,es40,et37,et39⟩ := selected
  have hs40:=congrArg Port.hi es40
  have ds40:=congrArg Port.delay es40
  change (s (at80 j ⟨40,by omega⟩)).hi=0 at hs40
  change (s (at80 j ⟨40,by omega⟩)).delay=8 at ds40
  have hnine : z (at80 j ⟨41,by omega⟩)=9 := by omega
  have hmode : a (at80 j ⟨38,by omega⟩)≠2 := by omega
  have zero36:=b_one_one38_nine_terminal_cap_low36
    B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode hnine E cs htail
  have et36 : t (at80 j ⟨36,by omega⟩)=(⟨0,0,6⟩ : Port) :=
    lowThirtyPortEq _ 0 0 6 lt36 zero36 (by omega)
  have dt38' : (t (at80 j ⟨38,by omega⟩)).delay=
      1+(t (at80 j ⟨38,by omega⟩)).hi := by omega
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
  have g32:=lowThirtyLinkAt _ _ _ hsixth j ⟨32,by omega⟩ ⟨33,by omega⟩ (by rfl)
  simp only [phase32] at g32
  have g33:=lowThirtyLinkAt _ _ _ hsixth j ⟨33,by omega⟩ ⟨34,by omega⟩ (by rfl)
  simp only [phase33,et33] at g33
  have g34:=lowThirtyLinkAt _ _ _ hsixth j ⟨34,by omega⟩ ⟨35,by omega⟩ (by rfl)
  simp only [phase34,et34] at g34
  have g35:=lowThirtyLinkAt _ _ _ hsixth j ⟨35,by omega⟩ ⟨36,by omega⟩ (by rfl)
  simp only [phase35,et35] at g35
  have g36:=lowThirtyLinkAt _ _ _ hsixth j ⟨36,by omega⟩ ⟨37,by omega⟩ (by rfl)
  simp only [phase36,et36] at g36
  have g37:=lowThirtyLinkAt _ _ _ hsixth j ⟨37,by omega⟩ ⟨38,by omega⟩ (by rfl)
  simp only [phase37,et37] at g37
  have g38:=lowThirtyLinkAt _ _ _ hsixth j ⟨38,by omega⟩ ⟨39,by omega⟩ (by rfl)
  simp only [phase38] at g38
  have g39:=lowThirtyLinkAt _ _ _ hsixth j ⟨39,by omega⟩ ⟨40,by omega⟩ (by rfl)
  simp only [phase39,et39] at g39
  have n32:=lowThirtyLinkAt _ _ _ hseventh j ⟨32,by omega⟩ ⟨33,by omega⟩ (by rfl)
  simp only [phase32] at n32
  have n33:=lowThirtyLinkAt _ _ _ hseventh j ⟨33,by omega⟩ ⟨34,by omega⟩ (by rfl)
  simp only [phase33] at n33
  have n34:=lowThirtyLinkAt _ _ _ hseventh j ⟨34,by omega⟩ ⟨35,by omega⟩ (by rfl)
  simp only [phase34] at n34
  have n35:=lowThirtyLinkAt _ _ _ hseventh j ⟨35,by omega⟩ ⟨36,by omega⟩ (by rfl)
  simp only [phase35] at n35
  have n36:=lowThirtyLinkAt _ _ _ hseventh j ⟨36,by omega⟩ ⟨37,by omega⟩ (by rfl)
  simp only [phase36] at n36
  have n37:=lowThirtyLinkAt _ _ _ hseventh j ⟨37,by omega⟩ ⟨38,by omega⟩ (by rfl)
  simp only [phase37] at n37
  obtain ⟨lu32,du32,eu33,lu34,du34,eu35,lu36,du36⟩ :=
    sixth_left (lt32 := lt32) (dt32 := dt32)
      (g32 := g32) (g33 := g33) (g34 := g34) (g35 := g35) (g36 := g36)
      (bu32 := (hu (at80 j ⟨32,by omega⟩)).2.1)
      (bu33 := (hu (at80 j ⟨33,by omega⟩)).2.1)
      (bu34 := (hu (at80 j ⟨34,by omega⟩)).2.1)
      (bu35 := (hu (at80 j ⟨35,by omega⟩)).2.1)
      (bu36 := (hu (at80 j ⟨36,by omega⟩)).2.1)
  obtain ⟨cases37,atNine37⟩ :=
    sixth_right (lower37 := by omega) (lt38 := lt38) (dt38 := dt38')
      (g37 := g37) (g38 := g38) (g39 := g39)
      (bu37 := (hu (at80 j ⟨37,by omega⟩)).2.1)
      (bu38 := (hu (at80 j ⟨38,by omega⟩)).2.1)
      (bu39 := (hu (at80 j ⟨39,by omega⟩)).2.1)
  have lowerCharge36 : 2≤(u (at80 j ⟨36,by omega⟩)).delay+
      (u (at80 j ⟨36,by omega⟩)).hi := by
    rcases cases37 with h8 | h9 <;> omega
  have upperCharge36 : (u (at80 j ⟨36,by omega⟩)).delay+
      (u (at80 j ⟨36,by omega⟩)).hi≤3 := by
    rcases cases37 with h8 | h9 <;> omega
  rw [eu33] at n33
  rw [eu35] at n35
  obtain ⟨hu34,hu36,ec33,ec34,ec35,dv32,ev33,lv34,dv34,lv35,dv35,hv35,lv36,dv36⟩ :=
    seventh_prefix (bA := (ht (at80 j ⟨32,by omega⟩)).2.1)
      (lu32 := lu32) (du32 := du32) (lu34 := lu34) (du34 := du34)
      (lu36 := lu36) (lowerCharge36 := lowerCharge36) (upperCharge36 := upperCharge36)
      (n32 := n32) (n33 := n33) (n34 := n34) (n35 := n35) (n36 := n36)
      (bv32 := (hv (at80 j ⟨32,by omega⟩)).2.1)
      (dv32 := (hv (at80 j ⟨32,by omega⟩)).2.2.1)
      (bv33 := (hv (at80 j ⟨33,by omega⟩)).2.1)
      (bv34 := (hv (at80 j ⟨34,by omega⟩)).2.1)
      (bv35 := (hv (at80 j ⟨35,by omega⟩)).2.1)
      (bv36 := (hv (at80 j ⟨36,by omega⟩)).2.1)
  have eu34 : u (at80 j ⟨34,by omega⟩)=(⟨1,0,2⟩ : Port) :=
    lowThirtyPortEq _ 1 0 2 lu34 hu34 (by omega)
  cases cs with
  | nil =>
    exact False.elim ((terminal_pair33_34 E v j ev33 (by omega)) htail)
  | cons d ds =>
    obtain ⟨w,hd,hrest⟩ := htail
    have hw : ∀ i : Time, Valid i.val (w i) := nineModeOneTailValid E ds w hrest
    have d32:=lowThirtyLinkAt _ _ _ hd j ⟨32,by omega⟩ ⟨33,by omega⟩ (by rfl)
    simp only [phase32] at d32
    have d33:=lowThirtyLinkAt _ _ _ hd j ⟨33,by omega⟩ ⟨34,by omega⟩ (by rfl)
    simp only [phase33,ev33] at d33
    have d34:=lowThirtyLinkAt _ _ _ hd j ⟨34,by omega⟩ ⟨35,by omega⟩ (by rfl)
    simp only [phase34] at d34
    have d35:=lowThirtyLinkAt _ _ _ hd j ⟨35,by omega⟩ ⟨36,by omega⟩ (by rfl)
    simp only [phase35] at d35
    have d36:=lowThirtyLinkAt _ _ _ hd j ⟨36,by omega⟩ ⟨37,by omega⟩ (by rfl)
    simp only [phase36] at d36
    obtain ⟨one35,lower33,_,lower35⟩ :=
      next_forces_high35 (dv32 := dv32) (lv34 := lv34) (dv34 := dv34)
        (g32 := d32) (g33 := d33) (g34 := d34) (g35 := d35)
        (bw32 := (hw (at80 j ⟨32,by omega⟩)).2.1)
        (bw33 := (hw (at80 j ⟨33,by omega⟩)).2.1)
        (bw34 := (hw (at80 j ⟨34,by omega⟩)).2.1)
    have ev35 : v (at80 j ⟨35,by omega⟩)=(⟨1,1,0⟩ : Port) :=
      lowThirtyPortEq _ 1 1 0 lv35 one35 dv35
    have du36' : (u (at80 j ⟨36,by omega⟩)).delay=3 := by omega
    have eu36 : u (at80 j ⟨36,by omega⟩)=(⟨0,0,3⟩ : Port) :=
      lowThirtyPortEq _ 0 0 3 lu36 hu36 du36'
    have eb37 : b (at80 j ⟨37,by omega⟩)=9 := by omega
    have eu37 : u (at80 j ⟨37,by omega⟩)=(⟨1,0,0⟩ : Port) := atNine37 eb37
    rw [eu37] at n37
    have upper37 : c (at80 j ⟨37,by omega⟩)≤9 := by
      have high37:=n37.2.2.2.2.1
      simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at n37
      omega
    have charge36 : (v (at80 j ⟨36,by omega⟩)).delay+
        (v (at80 j ⟨36,by omega⟩)).hi≤6 := by omega
    rw [ev35] at d35
    have one34 : (v (at80 j ⟨34,by omega⟩)).hi=1 := by
      have bv34:=(hv (at80 j ⟨34,by omega⟩)).2.1
      by_cases hzero : (v (at80 j ⟨34,by omega⟩)).hi=0
      · exfalso
        have ev34 : v (at80 j ⟨34,by omega⟩)=(⟨0,0,8⟩ : Port) :=
          lowThirtyPortEq _ 0 0 8 lv34 hzero (by omega)
        have dd34:=d34
        rw [ev34] at dd34
        obtain ⟨ew33,ew34,ew35⟩ :=
          next_low34_contact (lower33 := lower33) (lv36 := lv36) (charge36 := charge36)
            (g33 := d33) (g34 := dd34) (g35 := d35) (g36 := d36)
            (bw33 := (hw (at80 j ⟨33,by omega⟩)).2.1)
            (bw34 := (hw (at80 j ⟨34,by omega⟩)).2.1)
            (bw35 := (hw (at80 j ⟨35,by omega⟩)).2.1)
            (bw36 := (hw (at80 j ⟨36,by omega⟩)).2.1)
        cases ds with
        | nil =>
          have dw34 : (w (at80 j ⟨34,by omega⟩)).delay=9 := congrArg Port.delay ew34
          exact (terminal_pair33_34 E w j ew33 (by omega)) hrest
        | cons e es =>
          obtain ⟨k,he,_⟩ := hrest
          have e33:=lowThirtyLinkAt _ _ _ he j ⟨33,by omega⟩ ⟨34,by omega⟩ (by rfl)
          simp only [phase33,ew33] at e33
          have e34:=lowThirtyLinkAt _ _ _ he j ⟨34,by omega⟩ ⟨35,by omega⟩ (by rfl)
          simp only [phase34,ew34] at e34
          have e35:=lowThirtyLinkAt _ _ _ he j ⟨35,by omega⟩ ⟨36,by omega⟩ (by rfl)
          simp only [phase35,ew35] at e35
          exact triple_no_next (g33 := e33) (g34 := e34) (g35 := e35)
      · omega
    have ev34 : v (at80 j ⟨34,by omega⟩)=(⟨0,1,9⟩ : Port) :=
      lowThirtyPortEq _ 0 1 9 lv34 one34 (by omega)
    obtain ⟨one36,lower36,upper36⟩ :=
      next_high36 (lower35 := lower35) (lv36 := lv36) (charge36 := charge36)
        (g35 := d35) (g36 := d36)
        (bw35 := (hw (at80 j ⟨35,by omega⟩)).2.1)
        (bw36 := (hw (at80 j ⟨36,by omega⟩)).2.1)
    exact ⟨et36,eu34,eu35,eu36,eu37,dv32,ev33,ev34,ev35,lv36,
      one36,lower36,upper36,ec33,ec34,ec35⟩

#print axioms b_one_one38_one_terminal_contact
end Rec0Rotation.CompactDonorLow30One38NineModeOneContact

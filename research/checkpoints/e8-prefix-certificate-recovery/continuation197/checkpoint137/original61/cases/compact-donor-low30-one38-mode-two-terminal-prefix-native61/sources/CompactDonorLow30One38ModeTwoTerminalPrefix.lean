import CompactDonorLow30One38ModeTwoHigh36Cap

/-! A finite terminal-family continuation selects the opposite actual T38 carry.
Validity of the final profile is derived from the SAME Joined continuation. -/
namespace Rec0Rotation.CompactDonorLow30One38ModeTwoTerminalPrefix
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorLow30One38
open Rec0Rotation.CompactDonorLow30One38Middle
open Rec0Rotation.CompactDonorLow30One38ModeTwoSixthContact
open Rec0Rotation.CompactDonorLow30One38ModeTwoHigh36Cap
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem joined_terminal_valid
    (E : Time → Fin 2) (cs : List Column) (p : Profile)
    (h : Joined cs p (fun i => portFamily i.val (E i))) :
    ∀ i : Time, Valid i.val (p i) := by
  cases cs with
  | nil =>
      have heq : p=(fun i => portFamily i.val (E i)) := h
      intro i
      rw [heq]
      exact ((terminal_port_iff i.val _).mpr ⟨E i,rfl⟩).1
  | cons x xs =>
      obtain ⟨m,hm,_⟩ := h
      exact fun i => (hm i).1

private theorem low36_sixth_data
    (t38 u33 u34 u35 u36 u37 u38 : Port)
    (b33 b34 b35 b36 b37 b38 : Nat)
    (lt38 : t38.lo=0) (dt38 : t38.delay=2+t38.hi)
    (g33 : Step 1 (⟨1,0,0⟩ : Port) b33 b34 u33)
    (g34 : Step 2 (⟨0,1,0⟩ : Port) b34 b35 u34)
    (g35 : Step 3 (⟨1,0,0⟩ : Port) b35 b36 u35)
    (g36 : Step 0 (⟨0,0,6⟩ : Port) b36 b37 u36)
    (g37 : Step 1 (⟨1,1,0⟩ : Port) b37 b38 u37)
    (g38 : Step 2 t38 b38 6 u38)
    (bu33 : u33.hi≤1) (bu34 : u34.hi≤1) (bu35 : u35.hi≤1)
    (bu36 : u36.hi≤1) (bu37 : u37.hi≤1) (bu38 : u38.hi≤1) :
    u33=(⟨0,1,0⟩ : Port) ∧
    u34.lo=1 ∧ u34.delay=2+u34.hi ∧
    u35=(⟨0,1,0⟩ : Port) ∧
    u36.lo=0 ∧ u36.delay+u36.hi=5+5*t38.hi ∧
    u37.lo=1 ∧ u37.hi+t38.hi=1 ∧ u37.delay=0 ∧
    u38.lo=t38.hi ∧ u38.delay+t38.hi=4+u38.hi := by
  have bt38:=g38.1.2.1
  have high33:=g33.2.2.2.2.1
  have high34:=g34.2.2.2.2.1
  have high35:=g35.2.2.2.2.1
  have high36:=g36.2.2.2.2.1
  have high37:=g37.2.2.2.2.1
  have high38:=g38.2.2.2.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,lt38]
    at g33 g34 g35 g36 g37 g38
  have eb36 : b36=6 := by omega
  have eb35 : b35=2 := by omega
  have eb34 : b34=12 := by omega
  have eb33 : b33=5 := by omega
  have bit38 : t38.hi=0 ∨ t38.hi=1 := by omega
  have eb38 : b38=4+9*t38.hi := by
    rcases bit38 with h0 | h1 <;> omega
  have eb37 : b37=11+5*t38.hi := by
    rcases bit38 with h0 | h1 <;> omega
  have du38 : u38.delay+t38.hi=4+u38.hi := by
    rcases bit38 with h0 | h1 <;> omega
  exact ⟨lowThirtyPortEq _ 0 1 0 (by omega) (by omega) (by omega),
    by omega,by omega,
    lowThirtyPortEq _ 0 1 0 (by omega) (by omega) (by omega),
    by omega,by omega,by omega,by omega,by omega,by omega,du38⟩

private theorem low38_seventh_impossible
    (u34 u36 v33 v34 v35 v36 : Port)
    (c33 c34 c35 c36 c37 : Nat)
    (lu34 : u34.lo=1) (du34 : u34.delay=2+u34.hi)
    (lu36 : u36.lo=0) (du36 : u36.delay+u36.hi=5)
    (n33 : Step 1 (⟨0,1,0⟩ : Port) c33 c34 v33)
    (n34 : Step 2 u34 c34 c35 v34)
    (n35 : Step 3 (⟨0,1,0⟩ : Port) c35 c36 v35)
    (n36 : Step 0 u36 c36 c37 v36)
    (bv33 : v33.hi≤1) (bv34 : v34.hi≤1)
    (bv35 : v35.hi≤1) (bv36 : v36.hi≤1) : False := by
  have bu34:=n34.1.2.1
  have bu36:=n36.1.2.1
  have high33:=n33.2.2.2.2.1
  have high34:=n34.2.2.2.2.1
  have high35:=n35.2.2.2.2.1
  have high36:=n36.2.2.2.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,lu34,lu36]
    at n33 n34 n35 n36
  have bit36 : u36.hi=0 ∨ u36.hi=1 := by omega
  have ec36 : c36=5+9*u36.hi := by
    rcases bit36 with h0 | h1 <;> omega
  have ec35 : c35=12+5*u36.hi := by
    rcases bit36 with h0 | h1 <;> omega
  have upper35 : c35≤12 := by omega
  have zero36 : u36.hi=0 := by omega
  have ec35' : c35=12 := by omega
  have one34 : u34.hi=1 := by omega
  have ec34 : c34=18 := by omega
  omega

theorem b_one_mode_two_zero50_terminal_cap_prefix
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
    (hzero : (p (at80 j 50)).hi=0)
    (E : Time → Fin 2) (cs : List Column)
    (htail : Joined cs v (fun i => portFamily i.val (E i))) :
    (t (at80 j 36)).hi=0 ∧ (t (at80 j 38)).hi=1 ∧
    u (at80 j 33)=(⟨0,1,0⟩ : Port) ∧
    (u (at80 j 34)).lo=1 ∧
    (u (at80 j 34)).delay=2+(u (at80 j 34)).hi ∧
    u (at80 j 35)=(⟨0,1,0⟩ : Port) ∧
    u (at80 j 36)=(⟨0,1,9⟩ : Port) ∧
    u (at80 j 37)=(⟨1,0,0⟩ : Port) ∧
    (u (at80 j 38)).lo=1 ∧
    (u (at80 j 38)).delay=3+(u (at80 j 38)).hi := by
  have hu : ∀ i : Time, Valid i.val (u i) := fun i => (hseventh i).1
  have hv := joined_terminal_valid E cs v htail
  have zero36 := b_one_mode_two_zero50_terminal_cap_low36 B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode hzero E cs htail
  have sixth := b_one_mode_two_zero50_sixth_contact B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode hzero
  have eb39 := sixth.2.1
  have index33 : (⟨33,by omega⟩ : Fin 80)=(33 : Fin 80) := by
    apply Fin.ext
    change (33 : Nat)=(33 : Fin 80).val
    decide +kernel
  have index34 : (⟨34,by omega⟩ : Fin 80)=(34 : Fin 80) := by
    apply Fin.ext
    change (34 : Nat)=(34 : Fin 80).val
    decide +kernel
  have index35 : (⟨35,by omega⟩ : Fin 80)=(35 : Fin 80) := by
    apply Fin.ext
    change (35 : Nat)=(35 : Fin 80).val
    decide +kernel
  have index36 : (⟨36,by omega⟩ : Fin 80)=(36 : Fin 80) := by
    apply Fin.ext
    change (36 : Nat)=(36 : Fin 80).val
    decide +kernel
  have index37 : (⟨37,by omega⟩ : Fin 80)=(37 : Fin 80) := by
    apply Fin.ext
    change (37 : Nat)=(37 : Fin 80).val
    decide +kernel
  have index38 : (⟨38,by omega⟩ : Fin 80)=(38 : Fin 80) := by
    apply Fin.ext
    change (38 : Nat)=(38 : Fin 80).val
    decide +kernel
  have hm : a (at80 j 38)=2 := by
    simpa only [index38] using hmode
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,et33,et34,et35,lt36,dt36⟩ :=
    b_one_one38_seven_links B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38
  simp only [index33,index34,index35,index36] at et33 et34 et35 lt36 dt36
  have middle := b_one_one38_middle_modes B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38
  simp only [index37,index38] at middle
  obtain ⟨_,lt38,dt38,modes⟩ := middle
  have selected : a (at80 j 37)=10 ∧
      t (at80 j 37)=(⟨1,1,0⟩ : Port) := by
    rcases modes with m1 | m2 | m3
    · have h:=m1.2.1
      omega
    · exact ⟨m2.1,m2.2.2.2.2.2.1⟩
    · have h:=m3.2.1
      omega
  obtain ⟨ea37,et37⟩ := selected
  have et36 : t (at80 j 36)=(⟨0,0,6⟩ : Port) :=
    lowThirtyPortEq _ 0 0 6 lt36 zero36 (by omega)
  have dt38two : (t (at80 j 38)).delay=2+(t (at80 j 38)).hi := by omega
  have phase33 : ((33 : Fin 80).val%4)=1 := by
    change (33 : Nat)%4=1
    decide +kernel
  have phase34 : ((34 : Fin 80).val%4)=2 := by
    change (34 : Nat)%4=2
    decide +kernel
  have phase35 : ((35 : Fin 80).val%4)=3 := by
    change (35 : Nat)%4=3
    decide +kernel
  have phase36 : ((36 : Fin 80).val%4)=0 := by
    change (36 : Nat)%4=0
    decide +kernel
  have phase37 : ((37 : Fin 80).val%4)=1 := by
    change (37 : Nat)%4=1
    decide +kernel
  have phase38 : ((38 : Fin 80).val%4)=2 := by
    change (38 : Nat)%4=2
    decide +kernel
  have g33 : Step 1 (⟨1,0,0⟩ : Port) (b (at80 j 33))
      (b (at80 j 34)) (u (at80 j 33)) := by
    simpa only [phase33,et33] using
      (lowThirtyLinkAt t u b hsixth j (33 : Fin 80) (34 : Fin 80) (by rfl))
  have g34 : Step 2 (⟨0,1,0⟩ : Port) (b (at80 j 34))
      (b (at80 j 35)) (u (at80 j 34)) := by
    simpa only [phase34,et34] using
      (lowThirtyLinkAt t u b hsixth j (34 : Fin 80) (35 : Fin 80) (by rfl))
  have g35 : Step 3 (⟨1,0,0⟩ : Port) (b (at80 j 35))
      (b (at80 j 36)) (u (at80 j 35)) := by
    simpa only [phase35,et35] using
      (lowThirtyLinkAt t u b hsixth j (35 : Fin 80) (36 : Fin 80) (by rfl))
  have g36 : Step 0 (⟨0,0,6⟩ : Port) (b (at80 j 36))
      (b (at80 j 37)) (u (at80 j 36)) := by
    simpa only [phase36,et36] using
      (lowThirtyLinkAt t u b hsixth j (36 : Fin 80) (37 : Fin 80) (by rfl))
  have g37 : Step 1 (⟨1,1,0⟩ : Port) (b (at80 j 37))
      (b (at80 j 38)) (u (at80 j 37)) := by
    simpa only [phase37,et37] using
      (lowThirtyLinkAt t u b hsixth j (37 : Fin 80) (38 : Fin 80) (by rfl))
  have g38 : Step 2 (t (at80 j 38)) (b (at80 j 38))
      6 (u (at80 j 38)) := by
    simpa only [phase38,eb39] using
      (lowThirtyLinkAt t u b hsixth j (38 : Fin 80) (39 : Fin 80) (by rfl))
  obtain ⟨eu33,lu34,du34,eu35,lu36,du36,lu37,hu37,du37,lu38,du38⟩ :=
    low36_sixth_data
      (t (at80 j 38)) (u (at80 j 33)) (u (at80 j 34)) (u (at80 j 35))
      (u (at80 j 36)) (u (at80 j 37)) (u (at80 j 38))
      (b (at80 j 33)) (b (at80 j 34)) (b (at80 j 35))
      (b (at80 j 36)) (b (at80 j 37)) (b (at80 j 38))
      lt38 dt38two g33 g34 g35 g36 g37 g38
      (hu (at80 j 33)).2.1 (hu (at80 j 34)).2.1 (hu (at80 j 35)).2.1
      (hu (at80 j 36)).2.1 (hu (at80 j 37)).2.1 (hu (at80 j 38)).2.1
  have bt38 := (hsixth (at80 j 38)).1.2.1
  have bad : (t (at80 j 38)).hi=0 → False := by
    intro hz
    have du36five : (u (at80 j 36)).delay+(u (at80 j 36)).hi=5 := by omega
    have n33 : Step 1 (⟨0,1,0⟩ : Port) (c (at80 j 33))
        (c (at80 j 34)) (v (at80 j 33)) := by
      simpa only [phase33,eu33] using
        (lowThirtyLinkAt u v c hseventh j (33 : Fin 80) (34 : Fin 80) (by rfl))
    have n34 : Step 2 (u (at80 j 34)) (c (at80 j 34))
        (c (at80 j 35)) (v (at80 j 34)) := by
      simpa only [phase34] using
        (lowThirtyLinkAt u v c hseventh j (34 : Fin 80) (35 : Fin 80) (by rfl))
    have n35 : Step 3 (⟨0,1,0⟩ : Port) (c (at80 j 35))
        (c (at80 j 36)) (v (at80 j 35)) := by
      simpa only [phase35,eu35] using
        (lowThirtyLinkAt u v c hseventh j (35 : Fin 80) (36 : Fin 80) (by rfl))
    have n36 : Step 0 (u (at80 j 36)) (c (at80 j 36))
        (c (at80 j 37)) (v (at80 j 36)) := by
      simpa only [phase36] using
        (lowThirtyLinkAt u v c hseventh j (36 : Fin 80) (37 : Fin 80) (by rfl))
    exact low38_seventh_impossible
      (u (at80 j 34)) (u (at80 j 36))
      (v (at80 j 33)) (v (at80 j 34)) (v (at80 j 35)) (v (at80 j 36))
      (c (at80 j 33)) (c (at80 j 34)) (c (at80 j 35))
      (c (at80 j 36)) (c (at80 j 37))
      lu34 du34 lu36 du36five n33 n34 n35 n36
      (hv (at80 j 33)).2.1 (hv (at80 j 34)).2.1
      (hv (at80 j 35)).2.1 (hv (at80 j 36)).2.1
  have one38 : (t (at80 j 38)).hi=1 := by omega
  have bu36 := (hu (at80 j 36)).2.1
  have upper36 := (hu (at80 j 36)).2.2.1
  have eu36 : u (at80 j 36)=(⟨0,1,9⟩ : Port) :=
    lowThirtyPortEq _ 0 1 9 lu36 (by omega) (by omega)
  have eu37 : u (at80 j 37)=(⟨1,0,0⟩ : Port) :=
    lowThirtyPortEq _ 1 0 0 lu37 (by omega) du37
  exact ⟨zero36,one38,eu33,lu34,du34,eu35,eu36,eu37,by omega,by omega⟩

#print axioms b_one_mode_two_zero50_terminal_cap_prefix
end Rec0Rotation.CompactDonorLow30One38ModeTwoTerminalPrefix

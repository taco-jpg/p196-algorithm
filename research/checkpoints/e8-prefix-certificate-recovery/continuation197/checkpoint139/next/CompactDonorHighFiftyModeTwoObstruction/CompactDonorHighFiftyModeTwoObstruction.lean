import CompactDonorHighFiftyHigh52
import Lean.PrivateName

/-! The remaining low52 branch of the actual C1 coefficient-two high50
contact is incompatible with the SAME fourth/fifth Link exits.
Together with the moving-pair cap obstruction, this excludes its finite
Joined terminal cap without an independent final-target validity premise. -/
namespace Rec0Rotation.CompactDonorHighFiftyModeTwoObstruction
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
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

macro "high50CapPortEq" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorBOneActualWindow
    `Rec0Rotation.CompactDonorBOneActualWindow.port_eq))
macro "high50CapLinkAt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorBOneActualWindow
    `Rec0Rotation.CompactDonorBOneActualWindow.link_at))

private theorem local_low52_exit
    (q46 r44 r45 r46 : Port) (y44 y45 y46 : Nat)
    (l46 : q46.lo=1) (d46 : q46.delay=5+q46.hi)
    (f44 : Step 0 (⟨0,0,1⟩ : Port) y44 y45 r44)
    (f45 : Step 1 (⟨0,0,0⟩ : Port) y45 y46 r45)
    (f46 : Step 2 q46 y46 11 r46)
    (b44 : r44.hi≤1) (b45 : r45.hi≤1) (b46 : r46.hi≤1) :
    (r44.delay+r44.hi=1 ∨ r44.delay+r44.hi=6) ∧
    (r44.delay+r44.hi=1 →
      y45=2 ∧ y46=5 ∧ r45=(⟨0,1,0⟩ : Port) ∧
      r46.lo=0 ∧ r46.delay=5+r46.hi) := by
  have bq46:=f46.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f44 f45 f46
  have ey44 : y44=1 := by omega
  have ey45 : y45=1+r44.delay+r44.hi := by omega
  have ey46 : y46=2*y45+r45.hi := by omega
  refine ⟨?_,?_⟩
  · have cases46 : q46.hi=0 ∨ q46.hi=1 := by omega
    rcases cases46 with h | h
    · have e46 : y46=5 := by omega
      exact Or.inl (by omega)
    · have e46 : y46=14 := by omega
      exact Or.inr (by omega)
  · intro he
    have e45 : y45=2 := by omega
    have hq : q46.hi=0 := by omega
    have e46 : y46=5 := by omega
    exact ⟨e45,e46,
      high50CapPortEq r45 0 1 0 (by omega) (by omega) (by omega),
      by omega,by omega⟩

private theorem local_fourth_contact
    (r46 s44 s45 s46 s47 : Port) (z44 z45 z46 z47 z48 : Nat)
    (lr46 : r46.lo=0) (dr46 : r46.delay=5+r46.hi)
    (f44 : Step 0 (⟨0,1,0⟩ : Port) z44 z45 s44)
    (f45 : Step 1 (⟨0,1,0⟩ : Port) z45 z46 s45)
    (f46 : Step 2 r46 z46 z47 s46)
    (f47 : Step 3 (⟨1,1,0⟩ : Port) z47 z48 s47)
    (b44 : s44.hi≤1) (d44 : s44.delay≤9)
    (b45 : s45.hi≤1) (b46 : s46.hi≤1) (b47 : s47.hi≤1) :
    z44=10 ∧ s44.lo=1 ∧ s44.delay+s44.hi=9 := by
  have br46:=f46.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance]
    at f44 f45 f46 f47
  have e44 : z44=10 := by omega
  have l44 : s44.lo=1 := by omega
  have djoin : s44.delay+s44.hi=z45 := by omega
  have lower45 : 9≤z45 := by omega
  have upper45 : z45≤10 := by omega
  have lower47 : 9≤z47 := by omega
  have e45 : z45=9 := by
    by_cases h : z45=9
    · exact h
    · have ten : z45=10 := by omega
      have upper46 : z46≤1 := by omega
      have rh46 : r46.hi=0 := by omega
      have upper47 : z47≤6 := by omega
      omega
  exact ⟨e44,l44,by omega⟩

private theorem local_fifth_collision
    (s42 s44 t42 t43 t44 : Port) (a42 a43 a44 a45 : Nat)
    (ls42 : s42.lo=0) (ds42 : s42.delay=2+s42.hi)
    (ls44 : s44.lo=1) (ds44 : s44.delay+s44.hi=9)
    (f42 : Step 2 s42 a42 a43 t42)
    (f43 : Step 3 (⟨0,1,0⟩ : Port) a43 a44 t43)
    (f44 : Step 0 s44 a44 a45 t44)
    (b42 : t42.hi≤1) (b43 : t43.hi≤1) (b44 : t44.hi≤1) :
    False := by
  have bs42:=f42.1.2.1
  have bs44:=f44.1.2.1
  have residue42 : a42%10≤9 := by omega
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f42 f43 f44
  have upper43 : a43≤12 := by omega
  have lower43 : 9≤a43 := by omega
  have moving44 : a44=8 ∨ a44=17 := by
    have cases44 : s44.hi=0 ∨ s44.hi=1 := by omega
    rcases cases44 with hz | ho
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have odd44 : a44=9 ∨ a44≤5 := by
    by_cases hn : a43=9
    · exact Or.inl (by omega)
    · have ten : 10≤a43 := by omega
      exact Or.inr (by omega)
  rcases moving44 with h | h <;> rcases odd44 with k | k <;> omega

private theorem actual_low52_impossible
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
    (h52 : (p (at80 j 52)).hi=0) :
    False := by
  have i40 : (⟨40,by omega⟩ : Fin 80)=(40 : Fin 80) := by
    apply Fin.ext
    change (40 : Nat)=40
    rfl
  have i41 : (⟨41,by omega⟩ : Fin 80)=(41 : Fin 80) := by
    apply Fin.ext
    change (41 : Nat)=41
    rfl
  have i42 : (⟨42,by omega⟩ : Fin 80)=(42 : Fin 80) := by
    apply Fin.ext
    change (42 : Nat)=42
    rfl
  have i43 : (⟨43,by omega⟩ : Fin 80)=(43 : Fin 80) := by
    apply Fin.ext
    change (43 : Nat)=43
    rfl
  have i44 : (⟨44,by omega⟩ : Fin 80)=(44 : Fin 80) := by
    apply Fin.ext
    change (44 : Nat)=44
    rfl
  have qh44 : (q (at80 j 44)).hi=0 := by
    simpa only [i44] using
      (b_one_one38_seven_links B p q r s t u v x y z a b c
        hfirst hsecond hthird hfourth hfifth hsixth hseventh
        j hB h30 h34 h36 h38).1
  have hp44 : p (at80 j 44)=(⟨0,0,6⟩ : Port) := by
    simpa only [i44] using
      ((patched_third_first_carries B p q r x y
        hfirst hsecond hthird j).2.2 hB)
  rcases b_one_third_window B p q r x y
      hfirst hsecond hthird j hB hp44 with
    ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ql44,qd44,q45,ql46,qd46,_,_⟩
  have q44 : q (at80 j 44)=(⟨0,0,1⟩ : Port) :=
    high50CapPortEq _ 0 0 1 ql44 qh44 (by omega)
  have read:=b_one_four_links_high_fifty_low48 B p q r s x y z
    hfirst hsecond hthird hfourth j hB h50
  have ey47 : y (at80 j 47)=11 := by
    have h:=read.2.1
    omega
  have er47 : r (at80 j 47)=(⟨1,1,0⟩ : Port) := read.2.2
  have phase42 : (42 : Fin 80).val%4=2 := by
    change (42 : Nat)%4=2
    decide +kernel
  have phase43 : (43 : Fin 80).val%4=3 := by
    change (43 : Nat)%4=3
    decide +kernel
  have phase44 : (44 : Fin 80).val%4=0 := by
    change (44 : Nat)%4=0
    decide +kernel
  have phase45 : (45 : Fin 80).val%4=1 := by
    change (45 : Nat)%4=1
    decide +kernel
  have phase46 : (46 : Fin 80).val%4=2 := by
    change (46 : Nat)%4=2
    decide +kernel
  have phase47 : (47 : Fin 80).val%4=3 := by
    change (47 : Nat)%4=3
    decide +kernel
  have third44 : Step 0 (⟨0,0,1⟩ : Port)
      (y (at80 j 44)) (y (at80 j 45)) (r (at80 j 44)) := by
    simpa only [phase44,q44] using
      (high50CapLinkAt _ _ _ hthird j (44 : Fin 80) (45 : Fin 80) (by rfl))
  have third45 : Step 1 (⟨0,0,0⟩ : Port)
      (y (at80 j 45)) (y (at80 j 46)) (r (at80 j 45)) := by
    simpa only [phase45,q45] using
      (high50CapLinkAt _ _ _ hthird j (45 : Fin 80) (46 : Fin 80) (by rfl))
  have third46 : Step 2 (q (at80 j 46))
      (y (at80 j 46)) 11 (r (at80 j 46)) := by
    simpa only [phase46,ey47] using
      (high50CapLinkAt _ _ _ hthird j (46 : Fin 80) (47 : Fin 80) (by rfl))
  obtain ⟨exit44,refine44⟩:=local_low52_exit
    (l46 := ql46) (d46 := qd46) (f44 := third44) (f45 := third45) (f46 := third46)
    (b44 := (hfourth (at80 j 44)).1.2.1)
    (b45 := (hfourth (at80 j 45)).1.2.1)
    (b46 := (hfourth (at80 j 46)).1.2.1)
  obtain ⟨_,_,_,ls42,ds42,ls43,ds43,_,_,_,ez44,modes⟩ :=
    b_one_one38_mode_two_right B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode
  have picked :
      s (at80 j 40)=(⟨0,1,9⟩ : Port) ∧
      s (at80 j 41)=(⟨1,0,0⟩ : Port) ∧
      r (at80 j 44)=(⟨0,1,0⟩ : Port) := by
    rcases modes with low | high
    · rcases low with ⟨_,_,er⟩
      have hs:=congrArg (fun w : Port => w.delay+w.hi) er
      change (r (at80 j ⟨44,by omega⟩)).delay+
        (r (at80 j ⟨44,by omega⟩)).hi=7+(s (at80 j ⟨43,by omega⟩)).hi at hs
      simp only [i44] at hs
      rcases exit44 with h | h <;> omega
    · rcases high with ⟨es40,lower | upper⟩
      · rcases lower with ⟨es41,er | er | er⟩
        · have hs:=congrArg (fun w : Port => w.delay+w.hi) er
          change (r (at80 j ⟨44,by omega⟩)).delay+
            (r (at80 j ⟨44,by omega⟩)).hi=9 at hs
          simp only [i44] at hs
          rcases exit44 with h | h <;> omega
        · have hs:=congrArg (fun w : Port => w.delay+w.hi) er
          change (r (at80 j ⟨44,by omega⟩)).delay+
            (r (at80 j ⟨44,by omega⟩)).hi=10 at hs
          simp only [i44] at hs
          rcases exit44 with h | h <;> omega
        · exact ⟨by simpa only [i40] using es40,
            by simpa only [i41] using es41,
            by simpa only [i44] using er⟩
      · have er:=upper.2.2.2.1
        have hs:=congrArg (fun w : Port => w.delay+w.hi) er
        change (r (at80 j ⟨44,by omega⟩)).delay+
          (r (at80 j ⟨44,by omega⟩)).hi=2 at hs
        simp only [i44] at hs
        rcases exit44 with h | h <;> omega
  rcases picked with ⟨es40,es41,er44⟩
  have sum44 : (r (at80 j 44)).delay+(r (at80 j 44)).hi=1 := by
    rw [er44]
  obtain ⟨_,_,er45,lr46,dr46⟩:=refine44 sum44
  have fourth44 : Step 0 (⟨0,1,0⟩ : Port)
      (z (at80 j 44)) (z (at80 j 45)) (s (at80 j 44)) := by
    simpa only [phase44,er44] using
      (high50CapLinkAt _ _ _ hfourth j (44 : Fin 80) (45 : Fin 80) (by rfl))
  have fourth45 : Step 1 (⟨0,1,0⟩ : Port)
      (z (at80 j 45)) (z (at80 j 46)) (s (at80 j 45)) := by
    simpa only [phase45,er45] using
      (high50CapLinkAt _ _ _ hfourth j (45 : Fin 80) (46 : Fin 80) (by rfl))
  have fourth46 : Step 2 (r (at80 j 46))
      (z (at80 j 46)) (z (at80 j 47)) (s (at80 j 46)) := by
    simpa only [phase46] using
      (high50CapLinkAt _ _ _ hfourth j (46 : Fin 80) (47 : Fin 80) (by rfl))
  have fourth47 : Step 3 (⟨1,1,0⟩ : Port)
      (z (at80 j 47)) (z (at80 j 48)) (s (at80 j 47)) := by
    simpa only [phase47,er47] using
      (high50CapLinkAt _ _ _ hfourth j (47 : Fin 80) (48 : Fin 80) (by rfl))
  obtain ⟨z44,ls44,ds44⟩:=local_fourth_contact
    (lr46 := lr46) (dr46 := dr46)
    (f44 := fourth44) (f45 := fourth45) (f46 := fourth46) (f47 := fourth47)
    (b44 := (hfifth (at80 j 44)).1.2.1)
    (d44 := (hfifth (at80 j 44)).1.2.2.1)
    (b45 := (hfifth (at80 j 45)).1.2.1)
    (b46 := (hfifth (at80 j 46)).1.2.1)
    (b47 := (hfifth (at80 j 47)).1.2.1)
  have hs40 : (s (at80 j 40)).hi=1 := congrArg Port.hi es40
  have hs41 : (s (at80 j 41)).hi=0 := congrArg Port.hi es41
  have ls42' : (s (at80 j 42)).lo=0 := by
    simpa only [i42] using ls42
  have ds42' : (s (at80 j 42)).delay=2+(s (at80 j 42)).hi := by
    simp only [i40,i41,i42,hs40,hs41] at ds42
    omega
  have hs43 : (s (at80 j 43)).hi=1 := by
    simp only [i40,i41,i43,i44,hs40,hs41] at ez44
    omega
  have es43 : s (at80 j 43)=(⟨0,1,0⟩ : Port) :=
    high50CapPortEq _ 0 1 0
      (by simpa only [i43] using ls43) hs43
      (by simpa only [i43] using ds43)
  have fifth42 : Step 2 (s (at80 j 42))
      (a (at80 j 42)) (a (at80 j 43)) (t (at80 j 42)) := by
    simpa only [phase42] using
      (high50CapLinkAt _ _ _ hfifth j (42 : Fin 80) (43 : Fin 80) (by rfl))
  have fifth43 : Step 3 (⟨0,1,0⟩ : Port)
      (a (at80 j 43)) (a (at80 j 44)) (t (at80 j 43)) := by
    simpa only [phase43,es43] using
      (high50CapLinkAt _ _ _ hfifth j (43 : Fin 80) (44 : Fin 80) (by rfl))
  have fifth44 : Step 0 (s (at80 j 44))
      (a (at80 j 44)) (a (at80 j 45)) (t (at80 j 44)) := by
    simpa only [phase44] using
      (high50CapLinkAt _ _ _ hfifth j (44 : Fin 80) (45 : Fin 80) (by rfl))
  exact local_fifth_collision
    (ls42 := ls42') (ds42 := ds42') (ls44 := ls44) (ds44 := ds44)
    (f42 := fifth42) (f43 := fifth43) (f44 := fifth44)
    (b42 := (hsixth (at80 j 42)).1.2.1)
    (b43 := (hsixth (at80 j 43)).1.2.1)
    (b44 := (hsixth (at80 j 44)).1.2.1)

theorem b_one_mode_two_high50_no_terminal_cap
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
  intro hcap
  have h52:=b_one_mode_two_high50_terminal_low52 B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode h50 E cs hcap
  exact actual_low52_impossible B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode h50 h52

#print axioms b_one_mode_two_high50_no_terminal_cap
end Rec0Rotation.CompactDonorHighFiftyModeTwoObstruction

import CompactDonorLow30One38NineModeOneContact
import CompactDonorZero50TailModes
import Lean.PrivateName

/-! The right contact forced by the SAME coefficient-one terminal cap.
No final-profile validity premise is added. -/
namespace Rec0Rotation.CompactDonorLow30One38NineModeOneRight
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorFirstCarryRestrictions
open Rec0Rotation.CompactDonorSecondWindow32Actual
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorBOneRightWindow
open Rec0Rotation.CompactDonorLow30One38
open Rec0Rotation.CompactDonorLow30One38Middle
open Rec0Rotation.CompactDonorLow30One38OtherModes
open Rec0Rotation.CompactDonorLow30One38NineModeOneContact
open Rec0Rotation.CompactDonorZero50TailModes
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

macro "nineRightTripleNoNext" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `CompactDonorLow30One38NineModeOneContact
    `Rec0Rotation.CompactDonorLow30One38NineModeOneContact.triple_no_next))
macro "nineRightTerminalDelayBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `CompactDonorPersistentNinePair
    `Rec0Rotation.CompactDonorPersistentNinePair.terminal_delay_bound))

private theorem sixth_mid
    (t38 u38 u39 : Port) (b36 b37 b38 b39 b40 : Nat)
    (lt38 : t38.lo=0) (dt38 : t38.delay=1+t38.hi)
    (g36 : Step 0 (⟨0,0,6⟩ : Port) b36 b37 (⟨0,0,3⟩ : Port))
    (g37 : Step 1 (⟨1,0,0⟩ : Port) b37 b38 (⟨1,0,0⟩ : Port))
    (g38 : Step 2 t38 b38 b39 u38)
    (g39 : Step 3 (⟨0,1,0⟩ : Port) b39 b40 u39)
    (bu38 : u38.hi≤1) (bu39 : u39.hi≤1) :
    b37=9 ∧ b38=9 ∧ b39=10+t38.hi ∧
    u39.lo=1 ∧ u39.delay=0 ∧ b40=2*t38.hi+u39.hi ∧
    (t38.hi=0 → u38=(⟨0,0,9⟩ : Port)) ∧
    (t38.hi=1 → u38=(⟨0,1,0⟩ : Port)) := by
  have high38:=g38.2.2.2.2.1
  have high39:=g39.2.2.2.2.1
  have bt38:=g38.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g36 g37
  have eb37 : b37=9 := by omega
  have eb38 : b38=9 := by omega
  clear g36 g37
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,lt38,dt38]
    at g38 g39
  have cases38 : t38.hi=0 ∨ t38.hi=1 := by omega
  have eb39 : b39=10+t38.hi := by
    rcases cases38 with h | h <;> omega
  have low39 : u39.lo=1 := by omega
  have delay39 : u39.delay=0 := by omega
  have eb40 : b40=2*t38.hi+u39.hi := by omega
  refine ⟨eb37,eb38,eb39,low39,delay39,eb40,?_,?_⟩
  · intro hz
    exact lowThirtyPortEq _ 0 0 9 (by omega) (by omega) (by omega)
  · intro ho
    exact lowThirtyPortEq _ 0 1 0 (by omega) (by omega) (by omega)

private theorem high38_pair
    (s42 s43 t40 t41 t42 t43 u40 : Port)
    (a41 a42 a43 a44 b40 b41 : Nat)
    (bb40 : 2≤b40 ∧ b40≤3)
    (ls42 : s42.lo=1) (ds42 : s42.delay+9*s42.hi=9)
    (ls43 : s43.lo=0) (ds43 : s43.delay=0)
    (e40 : Step 0 (⟨0,0,8⟩ : Port) 8 a41 t40)
    (e41 : Step 1 (⟨0,1,0⟩ : Port) a41 a42 t41)
    (e42 : Step 2 s42 a42 a43 t42)
    (e43 : Step 3 s43 a43 a44 t43)
    (g40 : Step 0 t40 b40 b41 u40)
    (bu40 : u40.hi≤1) (bt41 : t41.hi≤1) (bt42 : t42.hi≤1) :
    s42=(⟨1,0,9⟩ : Port) ∧ s43=(⟨0,1,0⟩ : Port) := by
  have high40:=g40.2.2.2.2.1
  have high41:=e41.2.2.2.2.1
  have high42:=e42.2.2.2.2.1
  have high43:=e43.2.2.2.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance]
    at e40 e41 e42 e43 g40
  have ht40 : t40.hi=0 := by omega
  have dt40 : t40.delay=b40 := by omega
  have bounds41 : 10≤a41 ∧ a41≤11 := by omega
  have bounds42 : a42≤3 := by omega
  have hs42 : s42.hi=0 := by omega
  have lower43 : 10≤a43 := by omega
  have hs43 : s43.hi=1 := by omega
  exact ⟨lowThirtyPortEq _ 1 0 9 ls42 hs42 (by omega),
    lowThirtyPortEq _ 0 1 0 ls43 hs43 ds43⟩

private theorem seventh_low38
    (u39 v36 v37 v38 v39 : Port) (c36 c37 c38 c39 c40 : Nat)
    (lv36 : v36.lo=0) (hv36 : v36.hi=1)
    (dv36 : 3≤v36.delay ∧ v36.delay≤5)
    (lu39 : u39.lo=1) (du39 : u39.delay=0)
    (n36 : Step 0 (⟨0,0,3⟩ : Port) c36 c37 v36)
    (n37 : Step 1 (⟨1,0,0⟩ : Port) c37 c38 v37)
    (n38 : Step 2 (⟨0,0,9⟩ : Port) c38 c39 v38)
    (n39 : Step 3 u39 c39 c40 v39)
    (bv38 : v38.hi≤1) (bv39 : v39.hi≤1) :
    c37=9 ∧ c38=9 ∧ c39=18 ∧
    u39=(⟨1,1,0⟩ : Port) ∧
    v37=(⟨1,0,0⟩ : Port) ∧ v38=(⟨0,0,9⟩ : Port) ∧
    v39.lo=1 ∧ v39.delay=0 ∧ c40=17+v39.hi := by
  have high37:=n37.2.2.2.2.1
  have high38:=n38.2.2.2.2.1
  have high39:=n39.2.2.2.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance]
    at n36 n37 n38 n39
  have bounds37 : 7≤c37 ∧ c37≤9 := by omega
  have upper38 : c38≤9 := by omega
  have ec37 : c37=9 := by
    by_cases he : c37=9
    · exact he
    · have low37 : v37.lo=0 := by omega
      omega
  have ec38 : c38=9 := by omega
  have ev37 : v37=(⟨1,0,0⟩ : Port) :=
    lowThirtyPortEq _ 1 0 0 (by omega) (by omega) (by omega)
  have ev38 : v38=(⟨0,0,9⟩ : Port) :=
    lowThirtyPortEq _ 0 0 9 (by omega) (by omega) (by omega)
  have ec39 : c39=18 := by omega
  have eu39 : u39=(⟨1,1,0⟩ : Port) :=
    lowThirtyPortEq _ 1 1 0 lu39 (by omega) du39
  exact ⟨ec37,ec38,ec39,eu39,ev37,ev38,by omega,by omega,by omega⟩

private theorem tail_high39
    (E : Time → Fin 2) (cs : List Column) (v : Profile) (j : Epoch)
    (ev37 : v (at80 j ⟨37,by omega⟩)=(⟨1,0,0⟩ : Port))
    (ev38 : v (at80 j ⟨38,by omega⟩)=(⟨0,0,9⟩ : Port))
    (lv39 : (v (at80 j ⟨39,by omega⟩)).lo=1)
    (dv39 : (v (at80 j ⟨39,by omega⟩)).delay=0)
    (htail : Joined cs v (fun i => portFamily i.val (E i))) :
    (v (at80 j ⟨39,by omega⟩)).hi=1 := by
  have hv:=nineModeOneTailValid E cs v htail
  have bv39:=(hv (at80 j ⟨39,by omega⟩)).2.1
  by_cases hz : (v (at80 j ⟨39,by omega⟩)).hi=0
  · exfalso
    have ev39 : v (at80 j ⟨39,by omega⟩)=(⟨1,0,0⟩ : Port) :=
      lowThirtyPortEq _ 1 0 0 lv39 hz dv39
    cases cs with
    | nil =>
      change v=(fun i => portFamily i.val (E i)) at htail
      have hd:=congrArg Port.delay ev38
      change (v (at80 j ⟨38,by omega⟩)).delay=9 at hd
      rw [htail] at hd
      change (portFamily (at80 j ⟨38,by omega⟩).val
        (E (at80 j ⟨38,by omega⟩))).delay=9 at hd
      have bound:=nineRightTerminalDelayBound
        (at80 j ⟨38,by omega⟩).val (E (at80 j ⟨38,by omega⟩))
      omega
    | cons d ds =>
      obtain ⟨w,hd,_⟩:=htail
      have phase37 : ((⟨37,by omega⟩ : Fin 80).val%4)=1 := by
        change (37 : Nat)%4=1
        decide +kernel
      have phase38 : ((⟨38,by omega⟩ : Fin 80).val%4)=2 := by
        change (38 : Nat)%4=2
        decide +kernel
      have phase39 : ((⟨39,by omega⟩ : Fin 80).val%4)=3 := by
        change (39 : Nat)%4=3
        decide +kernel
      have d37:=lowThirtyLinkAt _ _ _ hd j ⟨37,by omega⟩ ⟨38,by omega⟩ (by rfl)
      simp only [phase37,ev37] at d37
      have d38:=lowThirtyLinkAt _ _ _ hd j ⟨38,by omega⟩ ⟨39,by omega⟩ (by rfl)
      simp only [phase38,ev38] at d38
      have d39:=lowThirtyLinkAt _ _ _ hd j ⟨39,by omega⟩ ⟨40,by omega⟩ (by rfl)
      simp only [phase39,ev39] at d39
      exact nineRightTripleNoNext (g33 := d37) (g34 := d38) (g35 := d39)
  · omega

private theorem zero38_prefix
    (t40 t41 u40 u41 v40 : Port) (a41 a42 b41 b42 c41 : Nat)
    (e40 : Step 0 (⟨0,0,8⟩ : Port) 8 a41 t40)
    (e41 : Step 1 (⟨0,1,0⟩ : Port) a41 a42 t41)
    (g40 : Step 0 t40 1 b41 u40)
    (g41 : Step 1 t41 b41 b42 u41)
    (n40 : Step 0 u40 18 c41 v40)
    (bu40 : u40.hi≤1) (bu41 : u41.hi≤1) (bv40 : v40.hi≤1) :
    t40=(⟨0,0,1⟩ : Port) ∧ t41=(⟨0,1,0⟩ : Port) ∧
    u40=(⟨0,1,8⟩ : Port) ∧ a41=9 ∧ a42=9 ∧ b41=10 ∧ b42≤1 := by
  have high40:=g40.2.2.2.2.1
  have high41:=e41.2.2.2.2.1
  have highN40:=n40.2.2.2.2.1
  have highG41:=g41.2.2.2.2.1
  have bt41:=g41.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance]
    at e40 e41 g40 g41 n40
  have lt40 : t40.lo=0 := by omega
  have ht40 : t40.hi=0 := by omega
  have dt40 : t40.delay=1 := by omega
  have ea41 : a41=9 := by omega
  have lt41 : t41.lo=0 := by omega
  have ht41 : t41.hi=1 := by omega
  have dt41 : t41.delay=0 := by omega
  have ea42 : a42=9 := by omega
  have lu40 : u40.lo=0 := by omega
  have hu40 : u40.hi=1 := by omega
  have du40 : u40.delay=8 := by omega
  have eb41 : b41=10 := by omega
  exact ⟨lowThirtyPortEq _ 0 0 1 lt40 ht40 dt40,
    lowThirtyPortEq _ 0 1 0 lt41 ht41 dt41,
    lowThirtyPortEq _ 0 1 8 lu40 hu40 du40,ea41,ea42,eb41,by omega⟩

private theorem zero38_pair
    (s42 s43 t42 t43 u42 u43 : Port)
    (a43 a44 b42 b43 b44 : Nat)
    (bb42 : b42≤1)
    (ls42 : s42.lo=1) (ds42 : s42.delay+9*s42.hi=9)
    (ls43 : s43.lo=0) (ds43 : s43.delay=0)
    (e42 : Step 2 s42 9 a43 t42)
    (e43 : Step 3 s43 a43 a44 t43)
    (g42 : Step 2 t42 b42 b43 u42)
    (g43 : Step 3 t43 b43 b44 u43)
    (bu42 : u42.hi≤1) :
    s42=(⟨1,0,9⟩ : Port) ∧ s43=(⟨0,1,0⟩ : Port) := by
  have high42:=e42.2.2.2.2.1
  have high43:=e43.2.2.2.2.1
  have highG42:=g42.2.2.2.2.1
  have highG43:=g43.2.2.2.2.1
  have bs42:=e42.1.2.1
  have bt42:=g42.1.2.1
  have bt43:=g43.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance]
    at e42 e43 g42 g43
  have ht42 : t42.hi=0 := by omega
  have hs42 : s42.hi=0 := by omega
  have dt42 : t42.delay=9 := by omega
  have ea43 : a43=9 := by omega
  have lower43 : 10≤b43 := by omega
  have ht43 : t43.hi=1 := by omega
  have hs43 : s43.hi=1 := by omega
  exact ⟨lowThirtyPortEq _ 1 0 9 ls42 hs42 (by omega),
    lowThirtyPortEq _ 0 1 0 ls43 hs43 ds43⟩

theorem b_one_one38_one_terminal_right_contact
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
    s (at80 j ⟨42,by omega⟩)=(⟨1,0,9⟩ : Port) ∧
    s (at80 j ⟨43,by omega⟩)=(⟨0,1,0⟩ : Port) ∧
    r (at80 j ⟨44,by omega⟩)=(⟨0,0,4⟩ : Port) := by
  have hu : ∀ i : Time, Valid i.val (u i) := fun i => (hseventh i).1
  have hv : ∀ i : Time, Valid i.val (v i) := nineModeOneTailValid E cs v htail
  obtain ⟨et36,_,_,eu36,eu37,_,_,_,_,lv36,hv36,dl36,du36,_,_,_⟩ :=
    b_one_one38_one_terminal_contact B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hone E cs htail
  obtain ⟨_,lt38,dt38,modes⟩ :=
    b_one_one38_middle_modes B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38
  have selected :
      a (at80 j ⟨40,by omega⟩)=8 ∧
      s (at80 j ⟨40,by omega⟩)=(⟨0,0,8⟩ : Port) ∧
      t (at80 j ⟨37,by omega⟩)=(⟨1,0,0⟩ : Port) ∧
      t (at80 j ⟨39,by omega⟩)=(⟨0,1,0⟩ : Port) := by
    rcases modes with one | two | six
    · rcases one with ⟨_,_,_,ea40,es40,et37,et39⟩
      exact ⟨ea40,es40,et37,et39⟩
    · have he:=two.2.1
      omega
    · have he:=six.2.1
      omega
  obtain ⟨ea40,es40,et37,et39⟩:=selected
  have dt38' : (t (at80 j ⟨38,by omega⟩)).delay=
      1+(t (at80 j ⟨38,by omega⟩)).hi := by omega
  have hmode : a (at80 j ⟨38,by omega⟩)≠2 := by omega
  obtain ⟨_,_,rightModes⟩ :=
    b_one_one38_other_modes_right B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode
  have right :
      s (at80 j ⟨41,by omega⟩)=(⟨0,1,0⟩ : Port) ∧
      (s (at80 j ⟨42,by omega⟩)).lo=1 ∧
      (s (at80 j ⟨42,by omega⟩)).delay+9*(s (at80 j ⟨42,by omega⟩)).hi=9 ∧
      (s (at80 j ⟨43,by omega⟩)).lo=0 ∧
      (s (at80 j ⟨43,by omega⟩)).delay=0 ∧
      r (at80 j ⟨44,by omega⟩)=
        (⟨0,0,3+2*(s (at80 j ⟨42,by omega⟩)).hi+
          (s (at80 j ⟨43,by omega⟩)).hi⟩ : Port) := by
    rcases rightModes with nine | ten
    · rcases nine with ⟨_,_,es41,ls42,ds42,ls43,ds43,_,_,_,_,er44⟩
      exact ⟨es41,ls42,ds42,ls43,ds43,er44⟩
    · have he:=ten.1
      omega
  obtain ⟨es41,ls42,ds42,ls43,ds43,er44⟩:=right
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
  have phase42 : ((⟨42,by omega⟩ : Fin 80).val%4)=2 := by
    change (42 : Nat)%4=2
    decide +kernel
  have phase43 : ((⟨43,by omega⟩ : Fin 80).val%4)=3 := by
    change (43 : Nat)%4=3
    decide +kernel
  have e40:=lowThirtyLinkAt _ _ _ hfifth j ⟨40,by omega⟩ ⟨41,by omega⟩ (by rfl)
  simp only [phase40,es40,ea40] at e40
  have e41:=lowThirtyLinkAt _ _ _ hfifth j ⟨41,by omega⟩ ⟨42,by omega⟩ (by rfl)
  simp only [phase41,es41] at e41
  have e42:=lowThirtyLinkAt _ _ _ hfifth j ⟨42,by omega⟩ ⟨43,by omega⟩ (by rfl)
  simp only [phase42] at e42
  have e43:=lowThirtyLinkAt _ _ _ hfifth j ⟨43,by omega⟩ ⟨44,by omega⟩ (by rfl)
  simp only [phase43] at e43
  have g36:=lowThirtyLinkAt _ _ _ hsixth j ⟨36,by omega⟩ ⟨37,by omega⟩ (by rfl)
  simp only [phase36,et36,eu36] at g36
  have g37:=lowThirtyLinkAt _ _ _ hsixth j ⟨37,by omega⟩ ⟨38,by omega⟩ (by rfl)
  simp only [phase37,et37,eu37] at g37
  have g38:=lowThirtyLinkAt _ _ _ hsixth j ⟨38,by omega⟩ ⟨39,by omega⟩ (by rfl)
  simp only [phase38] at g38
  have g39:=lowThirtyLinkAt _ _ _ hsixth j ⟨39,by omega⟩ ⟨40,by omega⟩ (by rfl)
  simp only [phase39,et39] at g39
  have g40:=lowThirtyLinkAt _ _ _ hsixth j ⟨40,by omega⟩ ⟨41,by omega⟩ (by rfl)
  simp only [phase40] at g40
  have g41:=lowThirtyLinkAt _ _ _ hsixth j ⟨41,by omega⟩ ⟨42,by omega⟩ (by rfl)
  simp only [phase41] at g41
  have g42:=lowThirtyLinkAt _ _ _ hsixth j ⟨42,by omega⟩ ⟨43,by omega⟩ (by rfl)
  simp only [phase42] at g42
  have g43:=lowThirtyLinkAt _ _ _ hsixth j ⟨43,by omega⟩ ⟨44,by omega⟩ (by rfl)
  simp only [phase43] at g43
  have n36:=lowThirtyLinkAt _ _ _ hseventh j ⟨36,by omega⟩ ⟨37,by omega⟩ (by rfl)
  simp only [phase36,eu36] at n36
  have n37:=lowThirtyLinkAt _ _ _ hseventh j ⟨37,by omega⟩ ⟨38,by omega⟩ (by rfl)
  simp only [phase37,eu37] at n37
  have n38:=lowThirtyLinkAt _ _ _ hseventh j ⟨38,by omega⟩ ⟨39,by omega⟩ (by rfl)
  simp only [phase38] at n38
  have n39:=lowThirtyLinkAt _ _ _ hseventh j ⟨39,by omega⟩ ⟨40,by omega⟩ (by rfl)
  simp only [phase39] at n39
  have n40:=lowThirtyLinkAt _ _ _ hseventh j ⟨40,by omega⟩ ⟨41,by omega⟩ (by rfl)
  simp only [phase40] at n40
  obtain ⟨eb37,eb38,eb39,lu39,du39,eb40,low38,high38⟩ :=
    sixth_mid (lt38 := lt38) (dt38 := dt38')
      (g36 := g36) (g37 := g37) (g38 := g38) (g39 := g39)
      (bu38 := (hu (at80 j ⟨38,by omega⟩)).2.1)
      (bu39 := (hu (at80 j ⟨39,by omega⟩)).2.1)
  have pair :
      s (at80 j ⟨42,by omega⟩)=(⟨1,0,9⟩ : Port) ∧
      s (at80 j ⟨43,by omega⟩)=(⟨0,1,0⟩ : Port) := by
    have bt38:=(hsixth (at80 j ⟨38,by omega⟩)).1.2.1
    by_cases hz : (t (at80 j ⟨38,by omega⟩)).hi=0
    · have eu38:=low38 hz
      have nn38:=n38
      rw [eu38] at nn38
      obtain ⟨ec37,ec38,ec39,eu39,ev37,ev38,lv39,dv39,ec40⟩ :=
        seventh_low38 (lv36 := lv36) (hv36 := hv36) (dv36 := ⟨dl36,du36⟩)
          (lu39 := lu39) (du39 := du39)
          (n36 := n36) (n37 := n37) (n38 := nn38) (n39 := n39)
          (bv38 := (hv (at80 j ⟨38,by omega⟩)).2.1)
          (bv39 := (hv (at80 j ⟨39,by omega⟩)).2.1)
      have one39:=tail_high39 E cs v j ev37 ev38 lv39 dv39 htail
      have ec40' : c (at80 j ⟨40,by omega⟩)=18 := by omega
      have hu39:=congrArg Port.hi eu39
      change (u (at80 j ⟨39,by omega⟩)).hi=1 at hu39
      have eb40' : b (at80 j ⟨40,by omega⟩)=1 := by omega
      have gg40:=g40
      rw [eb40'] at gg40
      have nn40:=n40
      rw [ec40'] at nn40
      obtain ⟨_,_,_,_,ea42,_,bb42⟩ :=
        zero38_prefix (e40 := e40) (e41 := e41) (g40 := gg40) (g41 := g41)
          (n40 := nn40)
          (bu40 := (hu (at80 j ⟨40,by omega⟩)).2.1)
          (bu41 := (hu (at80 j ⟨41,by omega⟩)).2.1)
          (bv40 := (hv (at80 j ⟨40,by omega⟩)).2.1)
      have ee42:=e42
      rw [ea42] at ee42
      exact zero38_pair (bb42 := bb42)
        (ls42 := ls42) (ds42 := ds42) (ls43 := ls43) (ds43 := ds43)
        (e42 := ee42) (e43 := e43) (g42 := g42) (g43 := g43)
        (bu42 := (hu (at80 j ⟨42,by omega⟩)).2.1)
    · have ho : (t (at80 j ⟨38,by omega⟩)).hi=1 := by omega
      have bu39:=(hu (at80 j ⟨39,by omega⟩)).2.1
      have bounds40 : 2≤b (at80 j ⟨40,by omega⟩) ∧
          b (at80 j ⟨40,by omega⟩)≤3 := by omega
      exact high38_pair (bb40 := bounds40)
        (ls42 := ls42) (ds42 := ds42) (ls43 := ls43) (ds43 := ds43)
        (e40 := e40) (e41 := e41) (e42 := e42) (e43 := e43) (g40 := g40)
        (bu40 := (hu (at80 j ⟨40,by omega⟩)).2.1)
        (bt41 := (hsixth (at80 j ⟨41,by omega⟩)).1.2.1)
        (bt42 := (hsixth (at80 j ⟨42,by omega⟩)).1.2.1)
  have hs42:=congrArg Port.hi pair.1
  have hs43:=congrArg Port.hi pair.2
  change (s (at80 j ⟨42,by omega⟩)).hi=0 at hs42
  change (s (at80 j ⟨43,by omega⟩)).hi=1 at hs43
  refine ⟨pair.1,pair.2,?_⟩
  simpa only [hs42,hs43,Nat.mul_zero,Nat.add_zero,
    show (3 : Nat)+1=4 from rfl] using er44

theorem b_one_one38_one_terminal_high50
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
    (p (at80 j 50)).hi=1 := by
  have bp50:=(hsecond (at80 j 50)).1.2.1
  by_cases hz : (p (at80 j 50)).hi=0
  · exfalso
    have contact:=b_one_one38_one_terminal_right_contact
      B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hone E cs htail
    have index44 : (⟨44,by omega⟩ : Fin 80)=(44 : Fin 80) := by
      apply Fin.ext
      change (44 : Nat)=(44 : Fin 80).val
      decide +kernel
    have er44 : r (at80 j 44)=(⟨0,0,4⟩ : Port) := by
      simpa only [index44] using contact.2.2
    have qzero := (b_one_one38_seven_links B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38).1
    have qzero' : (q (at80 j 44)).hi=0 := by
      simpa only [index44] using qzero
    have hp44ctor := (patched_third_first_carries B p q r x y
      hfirst hsecond hthird j).2.2 hB
    have hp44 : p (at80 j 44)=(⟨0,0,6⟩ : Port) := by
      simpa only [index44] using hp44ctor
    obtain ⟨aa,bb,cc,_,_,_,hp,_⟩ :=
      donor_second_window B p q x hfirst hsecond (fun i => (hthird i).1) j
    have right := b_one_five_links_right_window B p q r s t x y z a
      hfirst hsecond hthird hfourth hfifth j hB hp44 aa bb cc hp
    have exit44:=right.exit44
    rw [er44] at exit44
    change 4+0+1=y (at80 j 45)+(q (at80 j 44)).hi at exit44
    have ey45 : y (at80 j 45)=5 := by omega
    have modes := (b_one_zero50_tail_modes B p q r x y
      hfirst hsecond hthird (fun i => (hfourth i).1) j hB hz).1
    rcases modes with low | nine | fourteen
    · rcases low with ⟨_,_,_,e45,_,_,_,_⟩
      omega
    · rcases nine with ⟨_,_,_,e45,_,_,_,_⟩
      omega
    · rcases fourteen with ⟨_,_,_,e45,_,_,_,_⟩
      omega
  · omega

#check @b_one_one38_one_terminal_right_contact
#print axioms b_one_one38_one_terminal_right_contact
#check @b_one_one38_one_terminal_high50
#print axioms b_one_one38_one_terminal_high50
end Rec0Rotation.CompactDonorLow30One38NineModeOneRight

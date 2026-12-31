import CompactDonorThirdCarry2632
import CompactDonorSecondWindow32Actual
import Lean.PrivateName

/-! Actual third-Link carry propagation across the joined26..40 windows.
Every coefficient and profile is from the supplied Links. The first-target
phase30 bit remains a case parameter; no phase42 choice is imposed. -/
namespace Rec0Rotation.CompactDonorThirdWindow32
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorFirstCarryRestrictions
open Rec0Rotation.CompactDonorSecondWindow2632
open Rec0Rotation.CompactDonorThirdCarry2632
open Rec0Rotation.CompactDonorSecondWindow32
open Rec0Rotation.CompactDonorSecondWindow32Actual
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

macro "thirdWindowPortEq" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorFirstCarryRestrictions
    `Rec0Rotation.CompactDonorFirstCarryRestrictions.port_eq))
macro "thirdWindowLinkAt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorFirstCarryRestrictions
    `Rec0Rotation.CompactDonorFirstCarryRestrictions.link_at))
macro "thirdWindowProfileAt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorSecondWindow32
    `Rec0Rotation.CompactDonorSecondWindow32.readProfile_at))

private theorem zero30_next_carries
    (h34 h36 : Nat) (q30 q32 r28 r29 r30 r31 r32 : Port)
    (z28 z29 z30 z31 z32 z33 : Nat)
    (bh34 : h34≤1) (bh36 : h36≤1) (hz28 : z28=13)
    (l30 : q30.lo=0) (d30 : q30.delay=4+q30.hi)
    (l32 : q32.lo=0) (d32 : q32.delay+q32.hi=4*h34+2*h36)
    (h28 : Step 0 (⟨0,1,3⟩ : Port) z28 z29 r28)
    (h29 : Step 1 (⟨1,1,0⟩ : Port) z29 z30 r29)
    (h30 : Step 2 q30 z30 z31 r30)
    (h31 : Step 3 (⟨1,1,0⟩ : Port) z31 z32 r31)
    (h32 : Step 0 q32 z32 z33 r32)
    (v28 : r28.hi≤1) (vd28 : r28.delay≤9)
    (v29 : r29.hi≤1) (v30 : r30.hi≤1)
    (v31 : r31.hi≤1) (v32 : r32.hi≤1) :
    q30=(⟨0,0,4⟩ : Port) ∧
    q32=(⟨0,0,4*h34+2*h36⟩ : Port) ∧
    z29=12+h34 ∧ z30=5+2*h34+h36 ∧
    z31=9+2*h34+h36 ∧ z32=4*h34+2*h36 ∧
    r29=(⟨1,h36,0⟩ : Port) ∧ r31=(⟨1,1,0⟩ : Port) ∧
    r28.lo=1 ∧ r28.delay+r28.hi=9+h34 := by
  have b30:=h30.1.2.1
  have b32:=h32.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h28 h29 h30 h31 h32
  have zero32 : q32.hi=0 := by
    by_cases hz : q32.hi=0
    · exact hz
    have one32 : q32.hi=1 := by omega
    have a32 : z32=9+4*h34+2*h36 := by omega
    have a31 : z31=14+2*h34+h36 := by omega
    have upper31 : z31≤14 := by omega
    omega
  have a32 : z32=4*h34+2*h36 := by omega
  have a31 : z31=9+2*h34+h36 := by omega
  have zero30 : q30.hi=0 := by
    by_cases hz : q30.hi=0
    · exact hz
    have one30 : q30.hi=1 := by omega
    have a30 : z30=14+2*h34+h36 := by omega
    have lower29 : 16≤z29 := by omega
    have upper29 : z29≤13 := by omega
    omega
  have a30 : z30=5+2*h34+h36 := by omega
  have a29 : z29=12+h34 := by omega
  have eq30 : q30=(⟨0,0,4⟩ : Port) :=
    thirdWindowPortEq q30 0 0 4 l30 zero30 (by omega)
  have eq32 : q32=(⟨0,0,4*h34+2*h36⟩ : Port) :=
    thirdWindowPortEq q32 0 0 (4*h34+2*h36) l32 zero32 (by omega)
  have eq29 : r29=(⟨1,h36,0⟩ : Port) :=
    thirdWindowPortEq r29 1 h36 0 (by omega) (by omega) (by omega)
  have eq31 : r31=(⟨1,1,0⟩ : Port) :=
    thirdWindowPortEq r31 1 1 0 (by omega) (by omega) (by omega)
  exact ⟨eq30,eq32,a29,a30,a31,a32,eq29,eq31,by omega,by omega⟩

private theorem high30_next_deleting
    (h34 h36 a b : Nat) (q32 r32 : Port) (z32 z33 : Nat)
    (bh34 : h34≤1) (bh36 : h36≤1) (ba : a≤1) (bb : b≤1)
    (hz : z32=5+2*a+b) (hl : q32.lo=0)
    (hd : q32.delay+q32.hi=4*h34+2*h36)
    (hs : Step 0 q32 z32 z33 r32) (br : r32.hi≤1) :
    h34=1 ∧ h36=1 ∧ a=0 ∧ b=1 ∧ z32=6 ∧
      q32=(⟨0,0,6⟩ : Port) := by
  have h:=hs
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h
  have bq : q32.hi=0 := by omega
  have hz6 : z32=6 := by omega
  have eq : q32=(⟨0,0,6⟩ : Port) :=
    thirdWindowPortEq q32 0 0 6 hl bq (by omega)
  exact ⟨by omega,by omega,by omega,by omega,hz6,eq⟩

private theorem high30_middle_carries
    (h38 : Nat) (q34 q36 r32 r33 r34 r35 r36 : Port)
    (z32 z33 z34 z35 z36 z37 : Nat)
    (bh38 : h38≤1) (hz32 : z32=6)
    (l34 : q34.lo=1) (d34 : q34.delay=6+q34.hi)
    (l36 : q36.lo=1) (d36 : q36.delay+q36.hi=4+4*h38)
    (h32 : Step 0 (⟨0,0,6⟩ : Port) z32 z33 r32)
    (h33 : Step 1 (⟨0,1,0⟩ : Port) z33 z34 r33)
    (h34 : Step 2 q34 z34 z35 r34)
    (h35 : Step 3 (⟨0,1,0⟩ : Port) z35 z36 r35)
    (h36 : Step 0 q36 z36 z37 r36)
    (v32 : r32.hi≤1) (vd32 : r32.delay≤9)
    (v33 : r33.hi≤1) (v34 : r34.hi≤1)
    (v35 : r35.hi≤1) (v36 : r36.hi≤1) :
    q36=(⟨1,0,4+4*h38⟩ : Port) ∧
    z33=12+h38+4*q34.hi ∧ z34=4+2*h38+9*q34.hi ∧
    z35=11+2*h38 ∧ z36=3+4*h38 ∧
    q34.hi+h38≤1 ∧ r33.hi=q34.hi ∧ r33.lo=1 := by
  have b34:=h34.1.2.1
  have b36:=h36.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h32 h33 h34 h35 h36
  have zhi36 : q36.hi=0 := by
    by_cases hz : q36.hi=0
    · exact hz
    have one36 : q36.hi=1 := by omega
    have a36 : z36=12+4*h38 := by omega
    have a35 : z35=16+2*h38 := by omega
    have u35 : z35≤16 := by omega
    have zero38 : h38=0 := by omega
    have one34 : q34.hi=1 := by omega
    have a34 : z34=18 := by omega
    have u34 : z34≤17 := by omega
    omega
  have a36 : z36=3+4*h38 := by omega
  have a35 : z35=11+2*h38 := by omega
  have a34 : z34=4+2*h38+9*q34.hi := by omega
  have a33 : z33=12+h38+4*q34.hi := by
    have qbits : q34.hi=0 ∨ q34.hi=1 := by omega
    have rbits : r33.hi=0 ∨ r33.hi=1 := by omega
    rcases qbits with qzero | qone <;>
      rcases rbits with rzero | rone <;> omega
  have u33 : z33≤16 := by omega
  have eq36 : q36=(⟨1,0,4+4*h38⟩ : Port) :=
    thirdWindowPortEq q36 1 0 (4+4*h38) l36 zhi36 (by omega)
  exact ⟨eq36,a33,a34,a35,a36,by omega,by omega,by omega⟩

theorem patched_third_carries32
    (B : Branches) (p q r : Profile) (x y : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r)
    (hr : ∀ i : Time, Valid i.val (r i)) (j : Epoch) :
    q (at80 j ⟨30,by omega⟩)=
      (⟨(p (at80 j ⟨30,by omega⟩)).hi,
        (p (at80 j ⟨30,by omega⟩)).hi,4⟩ : Port) ∧
    q (at80 j ⟨32,by omega⟩)=
      (⟨0,0,4*(p (at80 j ⟨34,by omega⟩)).hi+
        2*(p (at80 j ⟨36,by omega⟩)).hi⟩ : Port) ∧
    y (at80 j ⟨32,by omega⟩)=
      4*(p (at80 j ⟨34,by omega⟩)).hi+
        2*(p (at80 j ⟨36,by omega⟩)).hi ∧
    ((p (at80 j ⟨30,by omega⟩)).hi=1 →
      (p (at80 j ⟨34,by omega⟩)).hi=1 ∧
      (p (at80 j ⟨36,by omega⟩)).hi=1) := by
  obtain ⟨a,b,c,ha,hb,hc,hp,hw⟩ :=
    donor_second_window B p q x hfirst hsecond (fun i => (hthird i).1) j
  have qr32 : readProfile j q 32=q (at80 j ⟨32,by omega⟩) :=
    thirdWindowProfileAt j q ⟨32,by omega⟩
  have l32 : (q (at80 j ⟨32,by omega⟩)).lo=0 := by
    simpa only [qr32] using hw.low32
  have d32 : (q (at80 j ⟨32,by omega⟩)).delay+
      (q (at80 j ⟨32,by omega⟩)).hi=
      4*(p (at80 j ⟨34,by omega⟩)).hi+
        2*(p (at80 j ⟨36,by omega⟩)).hi := by
    simpa only [qr32,ha,hb] using hw.delay32
  have bh34 := (hsecond (at80 j ⟨34,by omega⟩)).1.2.1
  have bh36 := (hsecond (at80 j ⟨36,by omega⟩)).1.2.1
  have hphase32 : ((⟨32,by omega⟩ : Fin 80).val%4)=0 := by
    change (32 : Nat) % 4 = 0
    decide +kernel
  have g32:=thirdWindowLinkAt _ _ _ hthird j ⟨32,by omega⟩ ⟨33,by omega⟩ (by rfl)
  simp only [hphase32] at g32
  by_cases hz : (p (at80 j ⟨30,by omega⟩)).hi=0
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,e29,l30,d30,e31,_⟩ :=
      patched_second_window B p q x hfirst hsecond (fun i => (hthird i).1) j
    have l30' : (q (at80 j ⟨30,by omega⟩)).lo=0 := by
      simpa only [hz] using l30
    have d30' : (q (at80 j ⟨30,by omega⟩)).delay=
        4+(q (at80 j ⟨30,by omega⟩)).hi := by omega
    have e29' : q (at80 j ⟨29,by omega⟩)=(⟨1,1,0⟩ : Port) := by
      simpa only [hz,Nat.sub_zero] using e29
    have h28:=patched_third_second_carry28 B p q r x y hfirst hsecond hthird hr j
    have e28 : q (at80 j ⟨28,by omega⟩)=(⟨0,1,3⟩ : Port) := by
      simpa only [hz,Nat.mul_zero,Nat.add_zero] using h28.1
    have hy28 : y (at80 j ⟨28,by omega⟩)=13 := by
      simpa only [hz,Nat.mul_zero,Nat.add_zero] using h28.2
    have hphase28 : ((⟨28,by omega⟩ : Fin 80).val%4)=0 := by
      change (28 : Nat) % 4 = 0
      decide +kernel
    have g28:=thirdWindowLinkAt _ _ _ hthird j ⟨28,by omega⟩ ⟨29,by omega⟩ (by rfl)
    simp only [hphase28] at g28
    have hphase29 : ((⟨29,by omega⟩ : Fin 80).val%4)=1 := by
      change (29 : Nat) % 4 = 1
      decide +kernel
    have g29:=thirdWindowLinkAt _ _ _ hthird j ⟨29,by omega⟩ ⟨30,by omega⟩ (by rfl)
    simp only [hphase29] at g29
    have hphase30 : ((⟨30,by omega⟩ : Fin 80).val%4)=2 := by
      change (30 : Nat) % 4 = 2
      decide +kernel
    have g30:=thirdWindowLinkAt _ _ _ hthird j ⟨30,by omega⟩ ⟨31,by omega⟩ (by rfl)
    simp only [hphase30] at g30
    have hphase31 : ((⟨31,by omega⟩ : Fin 80).val%4)=3 := by
      change (31 : Nat) % 4 = 3
      decide +kernel
    have g31:=thirdWindowLinkAt _ _ _ hthird j ⟨31,by omega⟩ ⟨32,by omega⟩ (by rfl)
    simp only [hphase31] at g31
    rw [e28] at g28
    rw [e29'] at g29
    rw [e31] at g31
    obtain ⟨eq30,eq32,_,_,_,hy32,_⟩ := zero30_next_carries
      (h34 := (p (at80 j ⟨34,by omega⟩)).hi)
      (h36 := (p (at80 j ⟨36,by omega⟩)).hi)
      (bh34 := bh34) (bh36 := bh36) (hz28 := hy28)
      (l30 := l30') (d30 := d30') (l32 := l32) (d32 := d32)
      (h28 := g28) (h29 := g29) (h30 := g30) (h31 := g31) (h32 := g32)
      (v28 := (hr (at80 j ⟨28,by omega⟩)).2.1)
      (vd28 := (hr (at80 j ⟨28,by omega⟩)).2.2.1)
      (v29 := (hr (at80 j ⟨29,by omega⟩)).2.1)
      (v30 := (hr (at80 j ⟨30,by omega⟩)).2.1)
      (v31 := (hr (at80 j ⟨31,by omega⟩)).2.1)
      (v32 := (hr (at80 j ⟨32,by omega⟩)).2.1)
    refine ⟨?_,eq32,hy32,?_⟩
    · simpa only [hz] using eq30
    · intro ho
      omega
  · have bh30 := (hsecond (at80 j ⟨30,by omega⟩)).1.2.1
    have ho : (p (at80 j ⟨30,by omega⟩)).hi=1 := by omega
    obtain ⟨_,eq30,_,_,_,_,_,hy32,_,_,_⟩ :=
      patched_third_high30 B p q r x y hfirst hsecond hthird hr j ho
    obtain ⟨h34,h36,_,_,hy32',eq32⟩ := high30_next_deleting
      (p (at80 j ⟨34,by omega⟩)).hi
      (p (at80 j ⟨36,by omega⟩)).hi
      (r (at80 j ⟨29,by omega⟩)).hi
      (r (at80 j ⟨31,by omega⟩)).hi
      (q (at80 j ⟨32,by omega⟩)) (r (at80 j ⟨32,by omega⟩))
      (y (at80 j ⟨32,by omega⟩)) (y (at80 j ⟨33,by omega⟩))
      bh34 bh36
      (hr (at80 j ⟨29,by omega⟩)).2.1
      (hr (at80 j ⟨31,by omega⟩)).2.1
      hy32 l32 d32 g32 (hr (at80 j ⟨32,by omega⟩)).2.1
    refine ⟨?_,?_,?_,?_⟩
    · simpa only [ho] using eq30
    · simpa only [h34,h36,Nat.mul_one,show (4 : Nat)+2=6 from rfl] using eq32
    · simpa only [h34,h36,Nat.mul_one,show (4 : Nat)+2=6 from rfl] using hy32'
    · intro _
      exact ⟨h34,h36⟩

theorem patched_high30_middle
    (B : Branches) (p q r : Profile) (x y : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r)
    (hr : ∀ i : Time, Valid i.val (r i)) (j : Epoch)
    (hone : (p (at80 j ⟨30,by omega⟩)).hi=1) :
    (p (at80 j ⟨34,by omega⟩)).hi=1 ∧
    (p (at80 j ⟨36,by omega⟩)).hi=1 ∧
    q (at80 j ⟨32,by omega⟩)=(⟨0,0,6⟩ : Port) ∧
    y (at80 j ⟨32,by omega⟩)=6 ∧
    q (at80 j ⟨36,by omega⟩)=
      (⟨1,0,4+4*(p (at80 j ⟨38,by omega⟩)).hi⟩ : Port) ∧
    y (at80 j ⟨33,by omega⟩)=12+(p (at80 j ⟨38,by omega⟩)).hi+
      4*(q (at80 j ⟨34,by omega⟩)).hi ∧
    y (at80 j ⟨34,by omega⟩)=4+2*(p (at80 j ⟨38,by omega⟩)).hi+
      9*(q (at80 j ⟨34,by omega⟩)).hi ∧
    y (at80 j ⟨35,by omega⟩)=11+2*(p (at80 j ⟨38,by omega⟩)).hi ∧
    y (at80 j ⟨36,by omega⟩)=3+4*(p (at80 j ⟨38,by omega⟩)).hi ∧
    (q (at80 j ⟨34,by omega⟩)).hi+(p (at80 j ⟨38,by omega⟩)).hi≤1 ∧
    (r (at80 j ⟨33,by omega⟩)).hi=(q (at80 j ⟨34,by omega⟩)).hi ∧
    (r (at80 j ⟨33,by omega⟩)).lo=1 := by
  obtain ⟨_,eq32,hy32,hh⟩ :=
    patched_third_carries32 B p q r x y hfirst hsecond hthird hr j
  obtain ⟨h34,h36⟩ := hh hone
  have eq32' : q (at80 j ⟨32,by omega⟩)=(⟨0,0,6⟩ : Port) := by
    simpa only [h34,h36,Nat.mul_one,show (4 : Nat)+2=6 from rfl] using eq32
  have hy32' : y (at80 j ⟨32,by omega⟩)=6 := by
    simpa only [h34,h36,Nat.mul_one,show (4 : Nat)+2=6 from rfl] using hy32
  obtain ⟨a,b,c,ha,hb,hc,hp,hw⟩ :=
    donor_second_window B p q x hfirst hsecond (fun i => (hthird i).1) j
  have qr33 : readProfile j q 33=q (at80 j ⟨33,by omega⟩) :=
    thirdWindowProfileAt j q ⟨33,by omega⟩
  have qr34 : readProfile j q 34=q (at80 j ⟨34,by omega⟩) :=
    thirdWindowProfileAt j q ⟨34,by omega⟩
  have qr35 : readProfile j q 35=q (at80 j ⟨35,by omega⟩) :=
    thirdWindowProfileAt j q ⟨35,by omega⟩
  have qr36 : readProfile j q 36=q (at80 j ⟨36,by omega⟩) :=
    thirdWindowProfileAt j q ⟨36,by omega⟩
  have eq33 : q (at80 j ⟨33,by omega⟩)=(⟨0,1,0⟩ : Port) := by
    simpa only [qr33,ha,h34] using hw.odd33
  have eq35 : q (at80 j ⟨35,by omega⟩)=(⟨0,1,0⟩ : Port) := by
    simpa only [qr35,hb,h36] using hw.odd35
  have l34 : (q (at80 j ⟨34,by omega⟩)).lo=1 := by
    simpa only [qr34,ha,h34] using hw.low34
  have d34 : (q (at80 j ⟨34,by omega⟩)).delay=
      6+(q (at80 j ⟨34,by omega⟩)).hi := by
    have hd:=hw.delay34
    rw [qr34,hb,h36] at hd
    omega
  have l36 : (q (at80 j ⟨36,by omega⟩)).lo=1 := by
    simpa only [qr36,hb,h36] using hw.low36
  have d36 : (q (at80 j ⟨36,by omega⟩)).delay+
      (q (at80 j ⟨36,by omega⟩)).hi=
      4+4*(p (at80 j ⟨38,by omega⟩)).hi := by
    simpa only [qr36,hb,hc,h36,show (3 : Nat)+1=4 from rfl] using hw.delay36
  have hphase32 : ((⟨32,by omega⟩ : Fin 80).val%4)=0 := by
    change (32 : Nat) % 4 = 0
    decide +kernel
  have g32:=thirdWindowLinkAt _ _ _ hthird j ⟨32,by omega⟩ ⟨33,by omega⟩ (by rfl)
  simp only [hphase32] at g32
  have hphase33 : ((⟨33,by omega⟩ : Fin 80).val%4)=1 := by
    change (33 : Nat) % 4 = 1
    decide +kernel
  have g33:=thirdWindowLinkAt _ _ _ hthird j ⟨33,by omega⟩ ⟨34,by omega⟩ (by rfl)
  simp only [hphase33] at g33
  have hphase34 : ((⟨34,by omega⟩ : Fin 80).val%4)=2 := by
    change (34 : Nat) % 4 = 2
    decide +kernel
  have g34:=thirdWindowLinkAt _ _ _ hthird j ⟨34,by omega⟩ ⟨35,by omega⟩ (by rfl)
  simp only [hphase34] at g34
  have hphase35 : ((⟨35,by omega⟩ : Fin 80).val%4)=3 := by
    change (35 : Nat) % 4 = 3
    decide +kernel
  have g35:=thirdWindowLinkAt _ _ _ hthird j ⟨35,by omega⟩ ⟨36,by omega⟩ (by rfl)
  simp only [hphase35] at g35
  have hphase36 : ((⟨36,by omega⟩ : Fin 80).val%4)=0 := by
    change (36 : Nat) % 4 = 0
    decide +kernel
  have g36:=thirdWindowLinkAt _ _ _ hthird j ⟨36,by omega⟩ ⟨37,by omega⟩ (by rfl)
  simp only [hphase36] at g36
  rw [eq32'] at g32
  rw [eq33] at g33
  rw [eq35] at g35
  have hm:=high30_middle_carries
    (h38 := (p (at80 j ⟨38,by omega⟩)).hi)
    (bh38 := (hsecond (at80 j ⟨38,by omega⟩)).1.2.1)
    (hz32 := hy32') (l34 := l34) (d34 := d34) (l36 := l36) (d36 := d36)
    (h32 := g32) (h33 := g33) (h34 := g34) (h35 := g35) (h36 := g36)
    (v32 := (hr (at80 j ⟨32,by omega⟩)).2.1)
    (vd32 := (hr (at80 j ⟨32,by omega⟩)).2.2.1)
    (v33 := (hr (at80 j ⟨33,by omega⟩)).2.1)
    (v34 := (hr (at80 j ⟨34,by omega⟩)).2.1)
    (v35 := (hr (at80 j ⟨35,by omega⟩)).2.1)
    (v36 := (hr (at80 j ⟨36,by omega⟩)).2.1)
  exact ⟨h34,h36,eq32',hy32',hm⟩

theorem donor_four_links_carries32
    (x y z w : Column) (p q r s : Profile)
    (h0 : Link (donorProfile 0) x p)
    (h1 : Link p y q) (h2 : Link q z r) (h3 : Link r w s) :
    ∃ B : Branches,
      x=patchedColumn (fun _ => 1) B (donorColumn 0) ∧
      patchedProfile (fun _ => 1) B p=p ∧
      ∀ j : Epoch,
        q (at80 j ⟨30,by omega⟩)=
          (⟨(p (at80 j ⟨30,by omega⟩)).hi,
            (p (at80 j ⟨30,by omega⟩)).hi,4⟩ : Port) ∧
        q (at80 j ⟨32,by omega⟩)=
          (⟨0,0,4*(p (at80 j ⟨34,by omega⟩)).hi+
            2*(p (at80 j ⟨36,by omega⟩)).hi⟩ : Port) ∧
        z (at80 j ⟨32,by omega⟩)=
          4*(p (at80 j ⟨34,by omega⟩)).hi+
            2*(p (at80 j ⟨36,by omega⟩)).hi ∧
        ((p (at80 j ⟨30,by omega⟩)).hi=1 →
          (p (at80 j ⟨34,by omega⟩)).hi=1 ∧
          (p (at80 j ⟨36,by omega⟩)).hi=1) := by
  obtain ⟨B,hx,hp,_⟩ := donor_three_links_first_carries x y z p q r h0 h1 h2
  have hf : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p := by
    simpa only [hx] using h0
  refine ⟨B,hx,hp,?_⟩
  intro j
  exact patched_third_carries32 B p q r y z hf h1 h2 (fun i => (h3 i).1) j

#print axioms patched_third_carries32
#print axioms patched_high30_middle
#print axioms donor_four_links_carries32
end Rec0Rotation.CompactDonorThirdWindow32

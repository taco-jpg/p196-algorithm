import CompactDonorThirdWindow32
import Lean.PrivateName

/-! The actual low-H30 continuation, including the coefficient9 zero/zero case.
No inequality excluding that case is assumed. All profiles and columns remain
those of the same supplied Links, with final-target validity stated explicitly. -/
namespace Rec0Rotation.CompactDonorLow30Window
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorFirstCarryRestrictions
open Rec0Rotation.CompactDonorSecondWindow2632
open Rec0Rotation.CompactDonorThirdCarry2632
open Rec0Rotation.CompactDonorSecondWindow32
open Rec0Rotation.CompactDonorSecondWindow32Actual
open Rec0Rotation.CompactDonorThirdWindow32
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

macro "lowThirtyPortEq" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorFirstCarryRestrictions
    `Rec0Rotation.CompactDonorFirstCarryRestrictions.port_eq))
macro "lowThirtyLinkAt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorFirstCarryRestrictions
    `Rec0Rotation.CompactDonorFirstCarryRestrictions.link_at))
macro "lowThirtyProfileAt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorSecondWindow32
    `Rec0Rotation.CompactDonorSecondWindow32.readProfile_at))
macro "lowThirtyZeroData" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorThirdWindow32
    `Rec0Rotation.CompactDonorThirdWindow32.zero30_next_carries))

private theorem zero_high36_forces_zero32
    (c : Nat) (hc : c≤1) (q34 q36 r32 r33 r34 r35 r36 : Port)
    (z33 z34 z35 z36 z37 : Nat)
    (l34 : q34.lo=0) (d34 : q34.delay=3+q34.hi)
    (l36 : q36.lo=0) (d36 : q36.delay+q36.hi=3+4*c)
    (hzero : q36.hi=0)
    (h32 : Step 0 (⟨0,0,0⟩ : Port) 0 z33 r32)
    (h33 : Step 1 (⟨0,0,0⟩ : Port) z33 z34 r33)
    (h34 : Step 2 q34 z34 z35 r34)
    (h35 : Step 3 (⟨0,0,0⟩ : Port) z35 z36 r35)
    (h36 : Step 0 q36 z36 z37 r36)
    (v32 : r32.hi≤1) (v33 : r33.hi≤1) (v34 : r34.hi≤1)
    (v35 : r35.hi≤1) (v36 : r36.hi≤1) :
    r32=(⟨0,0,0⟩ : Port) := by
  have b34:=h34.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance]
    at h32 h33 h34 h35 h36
  have a36 : z36=3+4*c := by omega
  have a35 : z35=1+2*c := by omega
  have onec : c=1 := by omega
  have zero34 : q34.hi=0 := by omega
  have a34 : z34=0 := by omega
  have a33 : z33=0 := by omega
  exact lowThirtyPortEq r32 0 0 0 (by omega) (by omega) (by omega)

private theorem zero_zero_fourth_contradiction
    (r28 r30 s28 s29 s30 s31 s32 : Port)
    (w28 w29 w30 w31 w32 w33 : Nat)
    (l28 : r28.lo=1) (d28 : r28.delay+r28.hi=9)
    (l30 : r30.lo=0) (d30 : r30.delay=5+r30.hi)
    (h28 : Step 0 r28 w28 w29 s28)
    (h29 : Step 1 (⟨1,0,0⟩ : Port) w29 w30 s29)
    (h30 : Step 2 r30 w30 w31 s30)
    (h31 : Step 3 (⟨1,1,0⟩ : Port) w31 w32 s31)
    (h32 : Step 0 (⟨0,0,0⟩ : Port) w32 w33 s32)
    (v28 : s28.hi≤1) (v29 : s29.hi≤1) (v30 : s30.hi≤1)
    (v31 : s31.hi≤1) (v32 : s32.hi≤1) : False := by
  have b28:=h28.1.2.1
  have b30:=h30.1.2.1
  have emit29:=h29.2.2.2.2.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance]
    at h28 h29 h30 h31 h32
  have a32 : w32=0 := by omega
  have a31 : w31=9 := by omega
  have a30 : w30=4+9*r30.hi := by omega
  have a28 : w28=8+9*r28.hi := by omega
  have low29 : 7≤w29 := by omega
  have upper29 : w29≤9 := by omega
  by_cases hnine : w29=9
  · have a30' : w30=9 := by omega
    omega
  · have upperEight : w29≤8 := by omega
    have lower30 : 15≤w30 := by
      have he:=emit29
      change (w29+1)%10+(w29+s29.hi)%10=w30 at he
      rw [Nat.mod_eq_of_lt (show w29+1<10 by omega),
        Nat.mod_eq_of_lt (show w29+s29.hi<10 by omega)] at he
      omega
    omega

theorem patched_low30_readout
    (B : Branches) (p q r : Profile) (x y : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r)
    (hr : ∀ i : Time, Valid i.val (r i)) (j : Epoch)
    (hzero : (p (at80 j ⟨30,by omega⟩)).hi=0) :
    q (at80 j ⟨28,by omega⟩)=(⟨0,1,3⟩ : Port) ∧
    q (at80 j ⟨29,by omega⟩)=(⟨1,1,0⟩ : Port) ∧
    q (at80 j ⟨30,by omega⟩)=(⟨0,0,4⟩ : Port) ∧
    q (at80 j ⟨31,by omega⟩)=(⟨1,1,0⟩ : Port) ∧
    q (at80 j ⟨32,by omega⟩)=(⟨0,0,4*(p (at80 j ⟨34,by omega⟩)).hi+2*(p (at80 j ⟨36,by omega⟩)).hi⟩ : Port) ∧
    y (at80 j ⟨28,by omega⟩)=13 ∧
    y (at80 j ⟨29,by omega⟩)=12+(p (at80 j ⟨34,by omega⟩)).hi ∧
    y (at80 j ⟨30,by omega⟩)=5+2*(p (at80 j ⟨34,by omega⟩)).hi+(p (at80 j ⟨36,by omega⟩)).hi ∧
    y (at80 j ⟨31,by omega⟩)=9+2*(p (at80 j ⟨34,by omega⟩)).hi+(p (at80 j ⟨36,by omega⟩)).hi ∧
    y (at80 j ⟨32,by omega⟩)=4*(p (at80 j ⟨34,by omega⟩)).hi+2*(p (at80 j ⟨36,by omega⟩)).hi ∧
    r (at80 j ⟨29,by omega⟩)=(⟨1,(p (at80 j ⟨36,by omega⟩)).hi,0⟩ : Port) ∧
    r (at80 j ⟨31,by omega⟩)=(⟨1,1,0⟩ : Port) ∧
    (r (at80 j ⟨28,by omega⟩)).lo=1 ∧
    (r (at80 j ⟨28,by omega⟩)).delay+(r (at80 j ⟨28,by omega⟩)).hi=9+(p (at80 j ⟨34,by omega⟩)).hi ∧
    (r (at80 j ⟨30,by omega⟩)).lo=0 ∧
    (r (at80 j ⟨30,by omega⟩)).delay=5+2*(p (at80 j ⟨34,by omega⟩)).hi+(p (at80 j ⟨36,by omega⟩)).hi+(r (at80 j ⟨30,by omega⟩)).hi := by
  obtain ⟨a,b,c,ha,hb,hc,hp,hw⟩ :=
    donor_second_window B p q x hfirst hsecond (fun i => (hthird i).1) j
  have qr32 : readProfile j q 32=q (at80 j ⟨32,by omega⟩) :=
    lowThirtyProfileAt j q ⟨32,by omega⟩
  have l32 : (q (at80 j ⟨32,by omega⟩)).lo=0 := by
    simpa only [qr32] using hw.low32
  have d32 : (q (at80 j ⟨32,by omega⟩)).delay+(q (at80 j ⟨32,by omega⟩)).hi=
      4*(p (at80 j ⟨34,by omega⟩)).hi+2*(p (at80 j ⟨36,by omega⟩)).hi := by
    simpa only [qr32,ha,hb] using hw.delay32
  have bh34:=(hsecond (at80 j ⟨34,by omega⟩)).1.2.1
  have bh36:=(hsecond (at80 j ⟨36,by omega⟩)).1.2.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,e29,l30,d30,e31,_⟩ :=
    patched_second_window B p q x hfirst hsecond (fun i => (hthird i).1) j
  have l30' : (q (at80 j ⟨30,by omega⟩)).lo=0 := by
    simpa only [hzero] using l30
  have d30' : (q (at80 j ⟨30,by omega⟩)).delay=4+(q (at80 j ⟨30,by omega⟩)).hi := by omega
  have e29' : q (at80 j ⟨29,by omega⟩)=(⟨1,1,0⟩ : Port) := by
    simpa only [hzero,Nat.sub_zero] using e29
  have h28:=patched_third_second_carry28 B p q r x y hfirst hsecond hthird hr j
  rw [hzero] at h28
  have e28 : q (at80 j ⟨28,by omega⟩)=(⟨0,1,3⟩ : Port) := by
    simpa only [Nat.mul_zero,Nat.add_zero] using h28.1
  have hy28 : y (at80 j ⟨28,by omega⟩)=13 := by
    simpa only [Nat.mul_zero,Nat.add_zero] using h28.2
  have hphase28 : ((⟨28,by omega⟩ : Fin 80).val%4)=0 := by
    change (28 : Nat)%4=0
    decide +kernel
  have g28:=lowThirtyLinkAt _ _ _ hthird j ⟨28,by omega⟩ ⟨29,by omega⟩ (by rfl)
  simp only [hphase28] at g28
  have hphase29 : ((⟨29,by omega⟩ : Fin 80).val%4)=1 := by
    change (29 : Nat)%4=1
    decide +kernel
  have g29:=lowThirtyLinkAt _ _ _ hthird j ⟨29,by omega⟩ ⟨30,by omega⟩ (by rfl)
  simp only [hphase29] at g29
  have hphase30 : ((⟨30,by omega⟩ : Fin 80).val%4)=2 := by
    change (30 : Nat)%4=2
    decide +kernel
  have g30:=lowThirtyLinkAt _ _ _ hthird j ⟨30,by omega⟩ ⟨31,by omega⟩ (by rfl)
  simp only [hphase30] at g30
  have hphase31 : ((⟨31,by omega⟩ : Fin 80).val%4)=3 := by
    change (31 : Nat)%4=3
    decide +kernel
  have g31:=lowThirtyLinkAt _ _ _ hthird j ⟨31,by omega⟩ ⟨32,by omega⟩ (by rfl)
  simp only [hphase31] at g31
  have hphase32 : ((⟨32,by omega⟩ : Fin 80).val%4)=0 := by
    change (32 : Nat)%4=0
    decide +kernel
  have g32:=lowThirtyLinkAt _ _ _ hthird j ⟨32,by omega⟩ ⟨33,by omega⟩ (by rfl)
  simp only [hphase32] at g32
  rw [e28] at g28
  rw [e29'] at g29
  rw [e31] at g31
  obtain ⟨eq30,eq32,hy29,hy30,hy31,hy32,er29,er31,lr28,dr28⟩ :=
    lowThirtyZeroData
      (h34 := (p (at80 j ⟨34,by omega⟩)).hi) (h36 := (p (at80 j ⟨36,by omega⟩)).hi)
      (bh34 := bh34) (bh36 := bh36) (hz28 := hy28)
      (l30 := l30') (d30 := d30') (l32 := l32) (d32 := d32)
      (h28 := g28) (h29 := g29) (h30 := g30) (h31 := g31) (h32 := g32)
      (v28 := (hr (at80 j ⟨28,by omega⟩)).2.1)
      (vd28 := (hr (at80 j ⟨28,by omega⟩)).2.2.1)
      (v29 := (hr (at80 j ⟨29,by omega⟩)).2.1)
      (v30 := (hr (at80 j ⟨30,by omega⟩)).2.1)
      (v31 := (hr (at80 j ⟨31,by omega⟩)).2.1)
      (v32 := (hr (at80 j ⟨32,by omega⟩)).2.1)
  have br30:=(hr (at80 j ⟨30,by omega⟩)).2.1
  have g30':=g30
  rw [eq30] at g30'
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g30'
  have hy30' : y (at80 j (30 : Fin 80))=
      5+2*(p (at80 j (34 : Fin 80))).hi+(p (at80 j (36 : Fin 80))).hi := hy30
  have lr30 : (r (at80 j ⟨30,by omega⟩)).lo=0 := by
    change (r (at80 j (30 : Fin 80))).lo=0
    omega
  have dr30 : (r (at80 j ⟨30,by omega⟩)).delay=
      5+2*(p (at80 j ⟨34,by omega⟩)).hi+(p (at80 j ⟨36,by omega⟩)).hi+(r (at80 j ⟨30,by omega⟩)).hi := by
    change (r (at80 j (30 : Fin 80))).delay=
      5+2*(p (at80 j (34 : Fin 80))).hi+(p (at80 j (36 : Fin 80))).hi+
        (r (at80 j (30 : Fin 80))).hi
    omega
  exact ⟨e28,e29',eq30,e31,eq32,hy28,hy29,hy30,hy31,hy32,
    er29,er31,lr28,dr28,lr30,dr30⟩

theorem zero_zero_requires_high36
    (B : Branches) (p q r s : Profile) (x y z : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r) (hfourth : Link r z s)
    (hs : ∀ i : Time, Valid i.val (s i)) (j : Epoch)
    (h30 : (p (at80 j ⟨30,by omega⟩)).hi=0)
    (h34 : (p (at80 j ⟨34,by omega⟩)).hi=0) (h36 : (p (at80 j ⟨36,by omega⟩)).hi=0) :
    (q (at80 j ⟨36,by omega⟩)).hi=1 := by
  have hr : ∀ i : Time, Valid i.val (r i) := fun i => (hfourth i).1
  obtain ⟨_,_,_,_,eq32,_,_,_,_,hy32,er29,er31,lr28,dr28,lr30,dr30⟩ :=
    patched_low30_readout B p q r x y hfirst hsecond hthird hr j h30
  have eq32' : q (at80 j ⟨32,by omega⟩)=(⟨0,0,0⟩ : Port) := by
    have h:=eq32
    rw [h34,h36] at h
    simpa only [Nat.mul_zero,Nat.add_zero] using h
  have hy32' : y (at80 j ⟨32,by omega⟩)=0 := by
    have h:=hy32
    rw [h34,h36] at h
    simpa only [Nat.mul_zero,Nat.add_zero] using h
  have er29' : r (at80 j ⟨29,by omega⟩)=(⟨1,0,0⟩ : Port) := by
    simpa only [h36] using er29
  have dr28' : (r (at80 j ⟨28,by omega⟩)).delay+(r (at80 j ⟨28,by omega⟩)).hi=9 := by
    simpa only [h34,Nat.add_zero] using dr28
  have dr30' : (r (at80 j ⟨30,by omega⟩)).delay=5+(r (at80 j ⟨30,by omega⟩)).hi := by
    have h:=dr30
    rw [h34,h36] at h
    simpa only [Nat.mul_zero,Nat.add_zero] using h
  obtain ⟨a,b,c,ha,hb,hc,hp,hw⟩ :=
    donor_second_window B p q x hfirst hsecond (fun i => (hthird i).1) j
  have qr33 : readProfile j q 33=q (at80 j ⟨33,by omega⟩) :=
    lowThirtyProfileAt j q ⟨33,by omega⟩
  have qr34 : readProfile j q 34=q (at80 j ⟨34,by omega⟩) :=
    lowThirtyProfileAt j q ⟨34,by omega⟩
  have qr35 : readProfile j q 35=q (at80 j ⟨35,by omega⟩) :=
    lowThirtyProfileAt j q ⟨35,by omega⟩
  have qr36 : readProfile j q 36=q (at80 j ⟨36,by omega⟩) :=
    lowThirtyProfileAt j q ⟨36,by omega⟩
  have eq33 : q (at80 j ⟨33,by omega⟩)=(⟨0,0,0⟩ : Port) := by
    simpa only [qr33,ha,h34] using hw.odd33
  have eq35 : q (at80 j ⟨35,by omega⟩)=(⟨0,0,0⟩ : Port) := by
    simpa only [qr35,hb,h36] using hw.odd35
  have l34 : (q (at80 j ⟨34,by omega⟩)).lo=0 := by
    simpa only [qr34,ha,h34] using hw.low34
  have d34 : (q (at80 j ⟨34,by omega⟩)).delay=3+(q (at80 j ⟨34,by omega⟩)).hi := by
    have hd:=hw.delay34
    rw [qr34,hb,h36] at hd
    omega
  have l36 : (q (at80 j ⟨36,by omega⟩)).lo=0 := by
    simpa only [qr36,hb,h36] using hw.low36
  have d36 : (q (at80 j ⟨36,by omega⟩)).delay+(q (at80 j ⟨36,by omega⟩)).hi=
      3+4*(p (at80 j ⟨38,by omega⟩)).hi := by
    have h:=hw.delay36
    rw [qr36,hb,hc,h36] at h
    simpa only [Nat.add_zero] using h
  by_cases hz36 : (q (at80 j ⟨36,by omega⟩)).hi=0
  · exfalso
    have hphase28 : ((⟨28,by omega⟩ : Fin 80).val%4)=0 := by
      change (28 : Nat)%4=0
      decide +kernel
    have hphase29 : ((⟨29,by omega⟩ : Fin 80).val%4)=1 := by
      change (29 : Nat)%4=1
      decide +kernel
    have hphase30 : ((⟨30,by omega⟩ : Fin 80).val%4)=2 := by
      change (30 : Nat)%4=2
      decide +kernel
    have hphase31 : ((⟨31,by omega⟩ : Fin 80).val%4)=3 := by
      change (31 : Nat)%4=3
      decide +kernel
    have hphase32 : ((⟨32,by omega⟩ : Fin 80).val%4)=0 := by
      change (32 : Nat)%4=0
      decide +kernel
    have hphase33 : ((⟨33,by omega⟩ : Fin 80).val%4)=1 := by
      change (33 : Nat)%4=1
      decide +kernel
    have hphase34 : ((⟨34,by omega⟩ : Fin 80).val%4)=2 := by
      change (34 : Nat)%4=2
      decide +kernel
    have hphase35 : ((⟨35,by omega⟩ : Fin 80).val%4)=3 := by
      change (35 : Nat)%4=3
      decide +kernel
    have hphase36 : ((⟨36,by omega⟩ : Fin 80).val%4)=0 := by
      change (36 : Nat)%4=0
      decide +kernel
    have g32:=lowThirtyLinkAt _ _ _ hthird j ⟨32,by omega⟩ ⟨33,by omega⟩ (by rfl)
    simp only [hphase32] at g32
    have g33:=lowThirtyLinkAt _ _ _ hthird j ⟨33,by omega⟩ ⟨34,by omega⟩ (by rfl)
    simp only [hphase33] at g33
    have g34:=lowThirtyLinkAt _ _ _ hthird j ⟨34,by omega⟩ ⟨35,by omega⟩ (by rfl)
    simp only [hphase34] at g34
    have g35:=lowThirtyLinkAt _ _ _ hthird j ⟨35,by omega⟩ ⟨36,by omega⟩ (by rfl)
    simp only [hphase35] at g35
    have g36:=lowThirtyLinkAt _ _ _ hthird j ⟨36,by omega⟩ ⟨37,by omega⟩ (by rfl)
    simp only [hphase36] at g36
    rw [eq32',hy32'] at g32
    rw [eq33] at g33
    rw [eq35] at g35
    have er32 : r (at80 j ⟨32,by omega⟩)=(⟨0,0,0⟩ : Port) :=
      zero_high36_forces_zero32
        (p (at80 j ⟨38,by omega⟩)).hi
        (hsecond (at80 j ⟨38,by omega⟩)).1.2.1
        (q (at80 j ⟨34,by omega⟩)) (q (at80 j ⟨36,by omega⟩))
        (r (at80 j ⟨32,by omega⟩)) (r (at80 j ⟨33,by omega⟩))
        (r (at80 j ⟨34,by omega⟩)) (r (at80 j ⟨35,by omega⟩))
        (r (at80 j ⟨36,by omega⟩))
        (y (at80 j ⟨33,by omega⟩)) (y (at80 j ⟨34,by omega⟩))
        (y (at80 j ⟨35,by omega⟩)) (y (at80 j ⟨36,by omega⟩))
        (y (at80 j ⟨37,by omega⟩))
        l34 d34 l36 d36 hz36 g32 g33 g34 g35 g36
        (hr (at80 j ⟨32,by omega⟩)).2.1
        (hr (at80 j ⟨33,by omega⟩)).2.1
        (hr (at80 j ⟨34,by omega⟩)).2.1
        (hr (at80 j ⟨35,by omega⟩)).2.1
        (hr (at80 j ⟨36,by omega⟩)).2.1
    have f28:=lowThirtyLinkAt _ _ _ hfourth j ⟨28,by omega⟩ ⟨29,by omega⟩ (by rfl)
    simp only [hphase28] at f28
    have f29:=lowThirtyLinkAt _ _ _ hfourth j ⟨29,by omega⟩ ⟨30,by omega⟩ (by rfl)
    simp only [hphase29] at f29
    have f30:=lowThirtyLinkAt _ _ _ hfourth j ⟨30,by omega⟩ ⟨31,by omega⟩ (by rfl)
    simp only [hphase30] at f30
    have f31:=lowThirtyLinkAt _ _ _ hfourth j ⟨31,by omega⟩ ⟨32,by omega⟩ (by rfl)
    simp only [hphase31] at f31
    have f32:=lowThirtyLinkAt _ _ _ hfourth j ⟨32,by omega⟩ ⟨33,by omega⟩ (by rfl)
    simp only [hphase32] at f32
    rw [er29'] at f29
    rw [er31] at f31
    rw [er32] at f32
    exact zero_zero_fourth_contradiction
      (l28 := lr28) (d28 := dr28') (l30 := lr30) (d30 := dr30')
      (h28 := f28) (h29 := f29) (h30 := f30) (h31 := f31) (h32 := f32)
      (v28 := (hs (at80 j ⟨28,by omega⟩)).2.1)
      (v29 := (hs (at80 j ⟨29,by omega⟩)).2.1)
      (v30 := (hs (at80 j ⟨30,by omega⟩)).2.1)
      (v31 := (hs (at80 j ⟨31,by omega⟩)).2.1)
      (v32 := (hs (at80 j ⟨32,by omega⟩)).2.1)
  · have bq:=(hthird (at80 j ⟨36,by omega⟩)).1.2.1
    omega

#print axioms patched_low30_readout
#print axioms zero_zero_requires_high36
end Rec0Rotation.CompactDonorLow30Window

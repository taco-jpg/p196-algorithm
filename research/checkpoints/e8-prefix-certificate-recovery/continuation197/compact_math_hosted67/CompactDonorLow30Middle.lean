import CompactDonorLow30Window

/-! Carry data in the surviving zero/zero low-H30 branch.
K is the actual second-target phase34 high carry, and C is the actual
first-target phase38 high carry. Neither is replaced by a chosen value. -/
namespace Rec0Rotation.CompactDonorLow30Middle
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorSecondWindow32
open Rec0Rotation.CompactDonorSecondWindow32Actual
open Rec0Rotation.CompactDonorLow30Window
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem fourth_prefix_bounds
    (r28 r30 s28 s29 s30 s31 : Port) (w28 w29 w30 w31 w32 : Nat)
    (l28 : r28.lo=1) (d28 : r28.delay+r28.hi=9)
    (l30 : r30.lo=0) (d30 : r30.delay=5+r30.hi)
    (h28 : Step 0 r28 w28 w29 s28)
    (h29 : Step 1 (⟨1,0,0⟩ : Port) w29 w30 s29)
    (h30 : Step 2 r30 w30 w31 s30)
    (h31 : Step 3 (⟨1,1,0⟩ : Port) w31 w32 s31)
    (v28 : s28.hi≤1) (v29 : s29.hi≤1)
    (v30 : s30.hi≤1) (v31 : s31.hi≤1) :
    3≤w32 ∧ w32≤12 := by
  have b28:=h28.1.2.1
  have b30:=h30.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance]
    at h28 h29 h30 h31
  have a28 : w28=8+9*r28.hi := by omega
  have low29 : 7≤w29 := by omega
  have upper29 : w29≤9 := by omega
  have a30 : w30=9 ∨ 15≤w30 := by omega
  have low31 : 11≤w31 := by omega
  have upper31 : w31≤15 := by omega
  exact ⟨by omega,by omega⟩

private theorem third_zero_zero_middle
    (c : Nat) (hc : c≤1) (q34 q36 r32 r33 r34 r35 r36 : Port)
    (y33 y34 y35 y36 y37 : Nat)
    (l34 : q34.lo=0) (d34 : q34.delay=3+q34.hi)
    (l36 : q36.lo=0) (d36 : q36.delay+q36.hi=3+4*c)
    (one36 : q36.hi=1)
    (g32 : Step 0 (⟨0,0,0⟩ : Port) 0 y33 r32)
    (g33 : Step 1 (⟨0,0,0⟩ : Port) y33 y34 r33)
    (g34 : Step 2 q34 y34 y35 r34)
    (g35 : Step 3 (⟨0,0,0⟩ : Port) y35 y36 r35)
    (g36 : Step 0 q36 y36 y37 r36)
    (v32 : r32.hi≤1) (v33 : r33.hi≤1) (v34 : r34.hi≤1)
    (v35 : r35.hi≤1) (v36 : r36.hi≤1) :
    q36=(⟨0,1,2+4*c⟩ : Port) ∧
    y33=1+c+5*q34.hi ∧ y34=3+2*c+9*q34.hi ∧
    y35=6+2*c ∧ y36=12+4*c ∧
    r32.lo=0 ∧ r32.delay+r32.hi=1+c+5*q34.hi ∧
    r33=(⟨0,1-q34.hi,0⟩ : Port) ∧
    r34.lo=q34.hi ∧ r34.delay+q34.hi=3+2*c+r34.hi ∧
    r35=(⟨0,0,0⟩ : Port) ∧ r36.lo=1 ∧
    r36.delay+r36.hi+2+4*c=y37 := by
  have bk:=g34.1.2.1
  have emit33:=g33.2.2.2.2.2.1
  have source33:=g33.2.2.2.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance]
    at g32 g33 g34 g35 g36
  have a36 : y36=12+4*c := by omega
  have a35 : y35=6+2*c := by omega
  have a34 : y34=3+2*c+9*q34.hi := by omega
  have a33 : y33=1+c+5*q34.hi := by
    have he:=emit33
    change y33%10+(y33+r33.hi)%10=y34 at he
    change (y33+r33.hi)/10=0 at source33
    have upper33 : y33+r33.hi<10 := by omega
    rw [Nat.mod_eq_of_lt (show y33<10 by omega),
      Nat.mod_eq_of_lt upper33] at he
    have cases34 : q34.hi=0 ∨ q34.hi=1 := by omega
    rcases cases34 with zero | one <;> omega
  have e36 : q36=(⟨0,1,2+4*c⟩ : Port) :=
    lowThirtyPortEq q36 0 1 (2+4*c) l36 one36 (by omega)
  have e33 : r33=(⟨0,1-q34.hi,0⟩ : Port) :=
    lowThirtyPortEq r33 0 (1-q34.hi) 0 (by omega) (by omega) (by omega)
  have e35 : r35=(⟨0,0,0⟩ : Port) :=
    lowThirtyPortEq r35 0 0 0 (by omega) (by omega) (by omega)
  exact ⟨e36,a33,a34,a35,a36,by omega,by omega,e33,by omega,
    by omega,e35,by omega,by omega⟩

private theorem carry32_complement
    (k c : Nat) (hk : k≤1) (hc : c≤1) (r32 s32 : Port)
    (w32 w33 : Nat) (lo : r32.lo=0)
    (ds : r32.delay+r32.hi=1+c+5*k)
    (low : 3≤w32) (high : w32≤12)
    (h32 : Step 0 r32 w32 w33 s32) (v32 : s32.hi≤1) :
    r32=(⟨0,1-k,c+6*k⟩ : Port) ∧ w32+4*k=10+c := by
  have br:=h32.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h32
  have a32 : w32=1+c+5*k+9*r32.hi := by omega
  have hcarr : r32.hi+k=1 := by omega
  have er : r32=(⟨0,1-k,c+6*k⟩ : Port) :=
    lowThirtyPortEq r32 0 (1-k) (c+6*k) lo (by omega) (by omega)
  exact ⟨er,by omega⟩

theorem zero_zero_middle
    (B : Branches) (p q r s : Profile) (x y z : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r) (hfourth : Link r z s)
    (hs : ∀ i : Time, Valid i.val (s i)) (j : Epoch)
    (h30 : (p (at80 j ⟨30,by omega⟩)).hi=0)
    (h34 : (p (at80 j ⟨34,by omega⟩)).hi=0) (h36 : (p (at80 j ⟨36,by omega⟩)).hi=0) :
    q (at80 j ⟨36,by omega⟩)=(⟨0,1,2+4*(p (at80 j ⟨38,by omega⟩)).hi⟩ : Port) ∧
    y (at80 j ⟨33,by omega⟩)=1+(p (at80 j ⟨38,by omega⟩)).hi+5*(q (at80 j ⟨34,by omega⟩)).hi ∧
    y (at80 j ⟨34,by omega⟩)=3+2*(p (at80 j ⟨38,by omega⟩)).hi+9*(q (at80 j ⟨34,by omega⟩)).hi ∧
    y (at80 j ⟨35,by omega⟩)=6+2*(p (at80 j ⟨38,by omega⟩)).hi ∧
    y (at80 j ⟨36,by omega⟩)=12+4*(p (at80 j ⟨38,by omega⟩)).hi ∧
    r (at80 j ⟨32,by omega⟩)=(⟨0,1-(q (at80 j ⟨34,by omega⟩)).hi,(p (at80 j ⟨38,by omega⟩)).hi+6*(q (at80 j ⟨34,by omega⟩)).hi⟩ : Port) ∧
    r (at80 j ⟨33,by omega⟩)=(⟨0,1-(q (at80 j ⟨34,by omega⟩)).hi,0⟩ : Port) ∧
    (r (at80 j ⟨34,by omega⟩)).lo=(q (at80 j ⟨34,by omega⟩)).hi ∧
    (r (at80 j ⟨34,by omega⟩)).delay+(q (at80 j ⟨34,by omega⟩)).hi=3+2*(p (at80 j ⟨38,by omega⟩)).hi+(r (at80 j ⟨34,by omega⟩)).hi ∧
    r (at80 j ⟨35,by omega⟩)=(⟨0,0,0⟩ : Port) ∧
    (r (at80 j ⟨36,by omega⟩)).lo=1 ∧
    (r (at80 j ⟨36,by omega⟩)).delay+(r (at80 j ⟨36,by omega⟩)).hi+2+4*(p (at80 j ⟨38,by omega⟩)).hi=y (at80 j ⟨37,by omega⟩) ∧
    z (at80 j ⟨32,by omega⟩)+4*(q (at80 j ⟨34,by omega⟩)).hi=10+(p (at80 j ⟨38,by omega⟩)).hi := by
  have hr : ∀ i : Time, Valid i.val (r i) := fun i => (hfourth i).1
  obtain ⟨_,_,_,_,eq32,_,_,_,_,hy32,er29,er31,lr28,dr28,lr30,dr30⟩ :=
    patched_low30_readout B p q r x y hfirst hsecond hthird hr j h30
  have eq32' : q (at80 j ⟨32,by omega⟩)=(⟨0,0,0⟩ : Port) := by
    simpa only [h34,h36,Nat.mul_zero,Nat.add_zero] using eq32
  have hy32' : y (at80 j ⟨32,by omega⟩)=0 := by
    simpa only [h34,h36,Nat.mul_zero,Nat.add_zero] using hy32
  have er29' : r (at80 j ⟨29,by omega⟩)=(⟨1,0,0⟩ : Port) := by
    simpa only [h36] using er29
  have dr28' : (r (at80 j ⟨28,by omega⟩)).delay+(r (at80 j ⟨28,by omega⟩)).hi=9 := by
    simpa only [h34,Nat.add_zero] using dr28
  have dr30' : (r (at80 j ⟨30,by omega⟩)).delay=5+(r (at80 j ⟨30,by omega⟩)).hi := by
    simpa only [h34,h36,Nat.mul_zero,Nat.add_zero] using dr30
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
    simpa only [qr36,hb,hc,h36,Nat.mul_zero,Nat.add_zero] using hw.delay36
  have one36:=zero_zero_requires_high36 B p q r s x y z
    hfirst hsecond hthird hfourth hs j h30 h34 h36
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
  obtain ⟨eq36,hy33,hy34,hy35,hy36,lr32,dr32,er33,lr34,dr34,er35,lr36,dr36⟩ :=
    third_zero_zero_middle
      (c := (p (at80 j ⟨38,by omega⟩)).hi) (hc := (hsecond (at80 j ⟨38,by omega⟩)).1.2.1)
      (l34 := l34) (d34 := d34) (l36 := l36) (d36 := d36) (one36 := one36)
      (g32 := g32) (g33 := g33) (g34 := g34) (g35 := g35) (g36 := g36)
      (v32 := (hr (at80 j ⟨32,by omega⟩)).2.1)
      (v33 := (hr (at80 j ⟨33,by omega⟩)).2.1)
      (v34 := (hr (at80 j ⟨34,by omega⟩)).2.1)
      (v35 := (hr (at80 j ⟨35,by omega⟩)).2.1)
      (v36 := (hr (at80 j ⟨36,by omega⟩)).2.1)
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
  obtain ⟨low32,high32⟩:=fourth_prefix_bounds
    (l28 := lr28) (d28 := dr28') (l30 := lr30) (d30 := dr30')
    (h28 := f28) (h29 := f29) (h30 := f30) (h31 := f31)
    (v28 := (hs (at80 j ⟨28,by omega⟩)).2.1)
    (v29 := (hs (at80 j ⟨29,by omega⟩)).2.1)
    (v30 := (hs (at80 j ⟨30,by omega⟩)).2.1)
    (v31 := (hs (at80 j ⟨31,by omega⟩)).2.1)
  obtain ⟨er32,hz32⟩:=carry32_complement
    (k := (q (at80 j ⟨34,by omega⟩)).hi) (c := (p (at80 j ⟨38,by omega⟩)).hi)
    (hk := (hthird (at80 j ⟨34,by omega⟩)).1.2.1)
    (hc := (hsecond (at80 j ⟨38,by omega⟩)).1.2.1)
    (lo := lr32) (ds := dr32) (low := low32) (high := high32)
    (h32 := f32) (v32 := (hs (at80 j ⟨32,by omega⟩)).2.1)
  exact ⟨eq36,hy33,hy34,hy35,hy36,er32,er33,lr34,dr34,er35,lr36,dr36,hz32⟩

#print axioms zero_zero_middle
end Rec0Rotation.CompactDonorLow30Middle

import CompactDonorFirstCarryRestrictions
import Lean.PrivateName

/-! Actual second-column data at phases 26..32 and the next-Link
consequences of the surviving phase30 high-carry-one branch.
All profiles and columns are the same supplied original Link objects. -/
namespace Rec0Rotation.CompactDonorSecondWindow2632
open Agent120.Neutral LatticeBand P8UniversalPump W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorFirstCarryRestrictions
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

macro "windowLinkAt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorFirstCarryRestrictions
    `Rec0Rotation.CompactDonorFirstCarryRestrictions.link_at))

macro "windowFirstValues" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorFirstCarryRestrictions
    `Rec0Rotation.CompactDonorFirstCarryRestrictions.first_values))

macro "windowFirstPorts" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorFirstCarryRestrictions
    `Rec0Rotation.CompactDonorFirstCarryRestrictions.first_port_values))

macro "windowPortEq" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorFirstCarryRestrictions
    `Rec0Rotation.CompactDonorFirstCarryRestrictions.port_eq))

private theorem local_second_window
    (s30 p27 p28 p29 p30 p31 q26 q27 q28 q29 q30 q31 q32 : Port)
    (x26 x27 x28 x29 x30 x31 x32 x33 : Nat)
    (f27 : Step 3 (⟨0,1,0⟩ : Port) 14 9 p27)
    (f28 : Step 0 (⟨1,0,0⟩ : Port) 9 17 p28)
    (f29 : Step 1 (⟨0,1,0⟩ : Port) 17 15 p29)
    (f30 : Step 2 s30 15 8 p30)
    (f31 : Step 3 (⟨1,0,0⟩ : Port) 8 18 p31)
    (h26 : Step 2 (⟨1,0,7⟩ : Port) x26 x27 q26)
    (h27 : Step 3 p27 x27 x28 q27)
    (h28 : Step 0 p28 x28 x29 q28)
    (h29 : Step 1 p29 x29 x30 q29)
    (h30 : Step 2 p30 x30 x31 q30)
    (h31 : Step 3 p31 x31 x32 q31)
    (h32 : Step 0 (⟨1,0,2⟩ : Port) x32 x33 q32)
    (v26 : q26.hi≤1) (v27 : q27.hi≤1) (v28 : q28.hi≤1)
    (v29 : q29.hi≤1) (v30 : q30.hi≤1) (v31 : q31.hi≤1)
    (v32 : q32.hi≤1) :
    p27=(⟨1,1,0⟩ : Port) ∧ p28=(⟨1,0,8⟩ : Port) ∧
    p29=(⟨1,1,0⟩ : Port) ∧ p30.lo=1 ∧ p30.delay=5+p30.hi ∧
    p31=(⟨0,1,0⟩ : Port) ∧
    x26=5 ∧ x27=13 ∧ x28=7 ∧ x29=11+5*p30.hi ∧
    x30=4+9*p30.hi ∧ x31=10 ∧ x32=1 ∧
    q26.lo=0 ∧ q26.delay=5+q26.hi ∧ q27=(⟨1,0,0⟩ : Port) ∧
    q28.lo=0 ∧ q28.delay+q28.hi=4+5*p30.hi ∧
    q29=(⟨1,1-p30.hi,0⟩ : Port) ∧
    q30.lo=p30.hi ∧ q30.delay+p30.hi=4+q30.hi ∧
    q31=(⟨1,1,0⟩ : Port) ∧ q32.lo=0 := by
  have b27:=h27.1.2.1
  have b28:=h28.1.2.1
  have b29:=h29.1.2.1
  have b30:=h30.1.2.1
  have b31:=h31.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f27 f28 f29 f30 f31
  have e27 : p27=(⟨1,1,0⟩ : Port) :=
    windowPortEq p27 1 1 0 (by omega) (by omega) (by omega)
  have e28 : p28=(⟨1,0,8⟩ : Port) :=
    windowPortEq p28 1 0 8 (by omega) (by omega) (by omega)
  have e29 : p29=(⟨1,1,0⟩ : Port) :=
    windowPortEq p29 1 1 0 (by omega) (by omega) (by omega)
  have l30 : p30.lo=1 := by omega
  have d30 : p30.delay=5+p30.hi := by omega
  have e31 : p31=(⟨0,1,0⟩ : Port) :=
    windowPortEq p31 0 1 0 (by omega) (by omega) (by omega)
  clear f27 f28 f29 f30 f31
  rw [e27] at h27
  rw [e28] at h28
  rw [e29] at h29
  rw [e31] at h31
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h26 h27 h28 h29 h30 h31 h32
  have a28 : x28=7 := by omega
  have a27 : x27=13 := by omega
  have a26 : x26=5 := by omega
  have a32 : x32=1 := by omega
  have a31 : x31=10 := by omega
  have a30 : x30=4+9*p30.hi := by omega
  have a29 : x29=11+5*p30.hi := by
    have sourceBit : p30.hi=0 ∨ p30.hi=1 := by omega
    have targetBit : q29.hi=0 ∨ q29.hi=1 := by omega
    rcases sourceBit with hs0 | hs1 <;>
      rcases targetBit with ht0 | ht1 <;> omega
  have r27 : q27=(⟨1,0,0⟩ : Port) :=
    windowPortEq q27 1 0 0 (by omega) (by omega) (by omega)
  have r29 : q29=(⟨1,1-p30.hi,0⟩ : Port) :=
    windowPortEq q29 1 (1-p30.hi) 0 (by omega) (by omega) (by omega)
  have r31 : q31=(⟨1,1,0⟩ : Port) :=
    windowPortEq q31 1 1 0 (by omega) (by omega) (by omega)
  exact ⟨e27,e28,e29,l30,d30,e31,a26,a27,a28,a29,a30,a31,a32,
    by omega,by omega,r27,by omega,by omega,r29,
    by omega,by omega,r31,by omega⟩

private theorem local_third_high30
    (q28 q30 r28 r29 r30 r31 : Port)
    (z28 z29 z30 z31 z32 : Nat)
    (l28 : q28.lo=0) (d28 : q28.delay+q28.hi=9)
    (l30 : q30.lo=1) (d30 : q30.delay=3+q30.hi)
    (h28 : Step 0 q28 z28 z29 r28)
    (h29 : Step 1 (⟨1,0,0⟩ : Port) z29 z30 r29)
    (h30 : Step 2 q30 z30 z31 r30)
    (h31 : Step 3 (⟨1,1,0⟩ : Port) z31 z32 r31)
    (v28 : r28.hi≤1) (v29 : r29.hi≤1)
    (v30 : r30.hi≤1) (v31 : r31.hi≤1) :
    q28=(⟨0,1,8⟩ : Port) ∧ q30=(⟨1,1,4⟩ : Port) ∧
    r28=(⟨1,0,0⟩ : Port) ∧ z28=18 ∧ z29=8 ∧
    z30=17+r29.hi ∧ z31=12+r29.hi ∧
    z32=5+2*r29.hi+r31.hi ∧ r29.lo=0 ∧ r30.lo=1 ∧ r31.lo=1 := by
  have b28:=h28.1.2.1
  have b30:=h30.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h28 h29 h30 h31
  have u29 : z29≤9 := by omega
  have n29 : z29≠9 := by
    intro he
    have a30 : z30=9 := by omega
    have u31 : z31≤4 := by omega
    omega
  have o28 : q28.hi=1 := by
    by_cases ho : q28.hi=1
    · exact ho
    have hz : q28.hi=0 := by omega
    have a28 : z28=9 := by omega
    have low29 : 9≤z29 := by omega
    omega
  have a28 : z28=18 := by omega
  have low29 : 8≤z29 := by omega
  have a29 : z29=8 := by omega
  have a30 : z30=17+r29.hi := by omega
  have o30 : q30.hi=1 := by omega
  have a31 : z31=12+r29.hi := by omega
  have a32 : z32=5+2*r29.hi+r31.hi := by omega
  have e28 : q28=(⟨0,1,8⟩ : Port) :=
    windowPortEq q28 0 1 8 l28 o28 (by omega)
  have e30 : q30=(⟨1,1,4⟩ : Port) :=
    windowPortEq q30 1 1 4 l30 o30 (by omega)
  have eR28 : r28=(⟨1,0,0⟩ : Port) :=
    windowPortEq r28 1 0 0 (by omega) (by omega) (by omega)
  exact ⟨e28,e30,eR28,a28,a29,a30,a31,a32,
    by omega,by omega,by omega⟩

/-- Full actual window; the phase30 high bit and all even second-target high fields are retained. -/
theorem patched_second_window
    (B : Branches) (p q : Profile) (x : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hq : ∀ i : Time, Valid i.val (q i))
    (j : Epoch) :
    p (at80 j ⟨27,by omega⟩)=(⟨1,1,0⟩ : Port) ∧
    p (at80 j ⟨28,by omega⟩)=(⟨1,0,8⟩ : Port) ∧
    p (at80 j ⟨29,by omega⟩)=(⟨1,1,0⟩ : Port) ∧
    (p (at80 j ⟨30,by omega⟩)).lo=1 ∧
    (p (at80 j ⟨30,by omega⟩)).delay=5+(p (at80 j ⟨30,by omega⟩)).hi ∧
    p (at80 j ⟨31,by omega⟩)=(⟨0,1,0⟩ : Port) ∧
    x (at80 j ⟨26,by omega⟩)=5 ∧
    x (at80 j ⟨27,by omega⟩)=13 ∧
    x (at80 j ⟨28,by omega⟩)=7 ∧
    x (at80 j ⟨29,by omega⟩)=11+5*(p (at80 j ⟨30,by omega⟩)).hi ∧
    x (at80 j ⟨30,by omega⟩)=4+9*(p (at80 j ⟨30,by omega⟩)).hi ∧
    x (at80 j ⟨31,by omega⟩)=10 ∧
    x (at80 j ⟨32,by omega⟩)=1 ∧
    (q (at80 j ⟨26,by omega⟩)).lo=0 ∧
    (q (at80 j ⟨26,by omega⟩)).delay=5+(q (at80 j ⟨26,by omega⟩)).hi ∧
    q (at80 j ⟨27,by omega⟩)=(⟨1,0,0⟩ : Port) ∧
    (q (at80 j ⟨28,by omega⟩)).lo=0 ∧
    (q (at80 j ⟨28,by omega⟩)).delay+(q (at80 j ⟨28,by omega⟩)).hi=4+5*(p (at80 j ⟨30,by omega⟩)).hi ∧
    q (at80 j ⟨29,by omega⟩)=(⟨1,1-(p (at80 j ⟨30,by omega⟩)).hi,0⟩ : Port) ∧
    (q (at80 j ⟨30,by omega⟩)).lo=(p (at80 j ⟨30,by omega⟩)).hi ∧
    (q (at80 j ⟨30,by omega⟩)).delay+(p (at80 j ⟨30,by omega⟩)).hi=4+(q (at80 j ⟨30,by omega⟩)).hi ∧
    q (at80 j ⟨31,by omega⟩)=(⟨1,1,0⟩ : Port) ∧
    (q (at80 j ⟨32,by omega⟩)).lo=0 := by
  obtain ⟨hp26,hp32,_⟩:=patched_second_first_carries B p q x hfirst hsecond hq j
  rcases windowFirstValues B j with ⟨c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c42,c43,c44,c45⟩
  rcases windowFirstPorts j with ⟨s25,s27,s28,s29,s31,s43⟩
  have hphase26 : ((⟨26,by omega⟩ : Fin 80).val%4)=2 := by
    change (26 : Nat) % 4 = 2
    decide +kernel
  have hphase27 : ((⟨27,by omega⟩ : Fin 80).val%4)=3 := by
    change (27 : Nat) % 4 = 3
    decide +kernel
  have hphase28 : ((⟨28,by omega⟩ : Fin 80).val%4)=0 := by
    change (28 : Nat) % 4 = 0
    decide +kernel
  have hphase29 : ((⟨29,by omega⟩ : Fin 80).val%4)=1 := by
    change (29 : Nat) % 4 = 1
    decide +kernel
  have hphase30 : ((⟨30,by omega⟩ : Fin 80).val%4)=2 := by
    change (30 : Nat) % 4 = 2
    decide +kernel
  have hphase31 : ((⟨31,by omega⟩ : Fin 80).val%4)=3 := by
    change (31 : Nat) % 4 = 3
    decide +kernel
  have hphase32 : ((⟨32,by omega⟩ : Fin 80).val%4)=0 := by
    change (32 : Nat) % 4 = 0
    decide +kernel
  have f27:=windowLinkAt _ _ _ hfirst j ⟨27,by omega⟩ ⟨28,by omega⟩ (by rfl)
  simp only [hphase27,c27,c28,s27] at f27
  have f28:=windowLinkAt _ _ _ hfirst j ⟨28,by omega⟩ ⟨29,by omega⟩ (by rfl)
  simp only [hphase28,c28,c29,s28] at f28
  have f29:=windowLinkAt _ _ _ hfirst j ⟨29,by omega⟩ ⟨30,by omega⟩ (by rfl)
  simp only [hphase29,c29,c30,s29] at f29
  have f30:=windowLinkAt _ _ _ hfirst j ⟨30,by omega⟩ ⟨31,by omega⟩ (by rfl)
  simp only [hphase30,c30,c31] at f30
  have f31:=windowLinkAt _ _ _ hfirst j ⟨31,by omega⟩ ⟨32,by omega⟩ (by rfl)
  simp only [hphase31,c31,c32,s31] at f31
  have g26:=windowLinkAt _ _ _ hsecond j ⟨26,by omega⟩ ⟨27,by omega⟩ (by rfl)
  simp only [hphase26] at g26
  have g27:=windowLinkAt _ _ _ hsecond j ⟨27,by omega⟩ ⟨28,by omega⟩ (by rfl)
  simp only [hphase27] at g27
  have g28:=windowLinkAt _ _ _ hsecond j ⟨28,by omega⟩ ⟨29,by omega⟩ (by rfl)
  simp only [hphase28] at g28
  have g29:=windowLinkAt _ _ _ hsecond j ⟨29,by omega⟩ ⟨30,by omega⟩ (by rfl)
  simp only [hphase29] at g29
  have g30:=windowLinkAt _ _ _ hsecond j ⟨30,by omega⟩ ⟨31,by omega⟩ (by rfl)
  simp only [hphase30] at g30
  have g31:=windowLinkAt _ _ _ hsecond j ⟨31,by omega⟩ ⟨32,by omega⟩ (by rfl)
  simp only [hphase31] at g31
  have g32:=windowLinkAt _ _ _ hsecond j ⟨32,by omega⟩ ⟨33,by omega⟩ (by rfl)
  simp only [hphase32] at g32
  rw [hp26] at g26
  rw [hp32] at g32
  exact local_second_window
    (f27 := f27)
    (f28 := f28)
    (f29 := f29)
    (f30 := f30)
    (f31 := f31)
    (h26 := g26)
    (h27 := g27)
    (h28 := g28)
    (h29 := g29)
    (h30 := g30)
    (h31 := g31)
    (h32 := g32)
    (v26 := (hq (at80 j ⟨26,by omega⟩)).2.1)
    (v27 := (hq (at80 j ⟨27,by omega⟩)).2.1)
    (v28 := (hq (at80 j ⟨28,by omega⟩)).2.1)
    (v29 := (hq (at80 j ⟨29,by omega⟩)).2.1)
    (v30 := (hq (at80 j ⟨30,by omega⟩)).2.1)
    (v31 := (hq (at80 j ⟨31,by omega⟩)).2.1)
    (v32 := (hq (at80 j ⟨32,by omega⟩)).2.1)

/-- The high-one alternative forces another actual carry pattern; it is not excluded by this theorem. -/
theorem patched_third_high30
    (B : Branches) (p q r : Profile) (x y : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r)
    (hr : ∀ i : Time, Valid i.val (r i)) (j : Epoch)
    (hone : (p (at80 j ⟨30,by omega⟩)).hi=1) :
    q (at80 j ⟨28,by omega⟩)=(⟨0,1,8⟩ : Port) ∧
    q (at80 j ⟨30,by omega⟩)=(⟨1,1,4⟩ : Port) ∧
    r (at80 j ⟨28,by omega⟩)=(⟨1,0,0⟩ : Port) ∧
    y (at80 j ⟨28,by omega⟩)=18 ∧
    y (at80 j ⟨29,by omega⟩)=8 ∧
    y (at80 j ⟨30,by omega⟩)=17+(r (at80 j ⟨29,by omega⟩)).hi ∧
    y (at80 j ⟨31,by omega⟩)=12+(r (at80 j ⟨29,by omega⟩)).hi ∧
    y (at80 j ⟨32,by omega⟩)=5+2*(r (at80 j ⟨29,by omega⟩)).hi+(r (at80 j ⟨31,by omega⟩)).hi ∧
    (r (at80 j ⟨29,by omega⟩)).lo=0 ∧
    (r (at80 j ⟨30,by omega⟩)).lo=1 ∧
    (r (at80 j ⟨31,by omega⟩)).lo=1 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,l28,d28,e29,l30,d30,e31,_⟩ :=
    patched_second_window B p q x hfirst hsecond (fun i => (hthird i).1) j
  have d28' : (q (at80 j ⟨28,by omega⟩)).delay+
      (q (at80 j ⟨28,by omega⟩)).hi=9 := by omega
  have l30' : (q (at80 j ⟨30,by omega⟩)).lo=1 := by omega
  have d30' : (q (at80 j ⟨30,by omega⟩)).delay=
      3+(q (at80 j ⟨30,by omega⟩)).hi := by omega
  have e29' : q (at80 j ⟨29,by omega⟩)=(⟨1,0,0⟩ : Port) := by
    rw [hone] at e29
    exact e29
  have hphase28 : ((⟨28,by omega⟩ : Fin 80).val%4)=0 := by
    change (28 : Nat) % 4 = 0
    decide +kernel
  have g28:=windowLinkAt _ _ _ hthird j ⟨28,by omega⟩ ⟨29,by omega⟩ (by rfl)
  simp only [hphase28] at g28
  have hphase29 : ((⟨29,by omega⟩ : Fin 80).val%4)=1 := by
    change (29 : Nat) % 4 = 1
    decide +kernel
  have g29:=windowLinkAt _ _ _ hthird j ⟨29,by omega⟩ ⟨30,by omega⟩ (by rfl)
  simp only [hphase29] at g29
  have hphase30 : ((⟨30,by omega⟩ : Fin 80).val%4)=2 := by
    change (30 : Nat) % 4 = 2
    decide +kernel
  have g30:=windowLinkAt _ _ _ hthird j ⟨30,by omega⟩ ⟨31,by omega⟩ (by rfl)
  simp only [hphase30] at g30
  have hphase31 : ((⟨31,by omega⟩ : Fin 80).val%4)=3 := by
    change (31 : Nat) % 4 = 3
    decide +kernel
  have g31:=windowLinkAt _ _ _ hthird j ⟨31,by omega⟩ ⟨32,by omega⟩ (by rfl)
  simp only [hphase31] at g31
  rw [e29'] at g29
  rw [e31] at g31
  exact local_third_high30
    (l28 := l28) (d28 := d28') (l30 := l30') (d30 := d30')
    (h28 := g28)
    (h29 := g29)
    (h30 := g30)
    (h31 := g31)
    (v28 := (hr (at80 j ⟨28,by omega⟩)).2.1)
    (v29 := (hr (at80 j ⟨29,by omega⟩)).2.1)
    (v30 := (hr (at80 j ⟨30,by omega⟩)).2.1)
    (v31 := (hr (at80 j ⟨31,by omega⟩)).2.1)

/-- A fourth SAME Link supplies the third target's validity for the universal donor chain. -/
theorem donor_four_links_high30
    (x y z w : Column) (p q r s : Profile)
    (h0 : Link (donorProfile 0) x p)
    (h1 : Link p y q) (h2 : Link q z r) (h3 : Link r w s) :
    ∃ B : Branches,
      x=patchedColumn (fun _ => 1) B (donorColumn 0) ∧
      patchedProfile (fun _ => 1) B p=p ∧
      ∀ j : Epoch, (p (at80 j ⟨30,by omega⟩)).hi=1 →
      q (at80 j ⟨28,by omega⟩)=(⟨0,1,8⟩ : Port) ∧
      q (at80 j ⟨30,by omega⟩)=(⟨1,1,4⟩ : Port) ∧
      r (at80 j ⟨28,by omega⟩)=(⟨1,0,0⟩ : Port) ∧
      z (at80 j ⟨28,by omega⟩)=18 ∧
      z (at80 j ⟨29,by omega⟩)=8 ∧
      z (at80 j ⟨30,by omega⟩)=17+(r (at80 j ⟨29,by omega⟩)).hi ∧
      z (at80 j ⟨31,by omega⟩)=12+(r (at80 j ⟨29,by omega⟩)).hi ∧
      z (at80 j ⟨32,by omega⟩)=5+2*(r (at80 j ⟨29,by omega⟩)).hi+(r (at80 j ⟨31,by omega⟩)).hi ∧
      (r (at80 j ⟨29,by omega⟩)).lo=0 ∧
      (r (at80 j ⟨30,by omega⟩)).lo=1 ∧
      (r (at80 j ⟨31,by omega⟩)).lo=1 := by
  obtain ⟨B,hx,hp,_⟩:=donor_three_links_first_carries x y z p q r h0 h1 h2
  have hf : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p := by
    simpa only [hx] using h0
  refine ⟨B,hx,hp,?_⟩
  intro j hone
  exact patched_third_high30 B p q r y z hf h1 h2 (fun i => (h3 i).1) j hone

#print axioms patched_second_window
#print axioms patched_third_high30
#print axioms donor_four_links_high30
end Rec0Rotation.CompactDonorSecondWindow2632

import CompactDonorThirdWindow32
import Lean.PrivateName

/-! A further actual Link removes the remaining Q34 high bit in the
H30=1 branch. The phase38 bit remains the original first-target field. -/
namespace Rec0Rotation.CompactDonorFourthHigh30
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorFirstCarryRestrictions
open Rec0Rotation.CompactDonorSecondWindow2632
open Rec0Rotation.CompactDonorThirdWindow32
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

macro "fourthHighPortEq" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorFirstCarryRestrictions
    `Rec0Rotation.CompactDonorFirstCarryRestrictions.port_eq))
macro "fourthHighLinkAt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorFirstCarryRestrictions
    `Rec0Rotation.CompactDonorFirstCarryRestrictions.link_at))

private theorem high30_fourth_local
    (c t : Nat) (r30 r32 s28 s29 s30 s31 s32 : Port)
    (w28 w29 w30 w31 w32 w33 : Nat)
    (bc : c≤1) (bt : t≤1)
    (l30 : r30.lo=1) (d30 : r30.delay=7+r30.hi)
    (l32 : r32.lo=0) (d32 : r32.delay+r32.hi=6+c+4*t)
    (h28 : Step 0 (⟨1,0,0⟩ : Port) w28 w29 s28)
    (h29 : Step 1 (⟨0,0,0⟩ : Port) w29 w30 s29)
    (h30 : Step 2 r30 w30 w31 s30)
    (h31 : Step 3 (⟨1,1,0⟩ : Port) w31 w32 s31)
    (h32 : Step 0 r32 w32 w33 s32)
    (v28 : s28.hi≤1) (v29 : s29.hi≤1) (v30 : s30.hi≤1)
    (v31 : s31.hi≤1) (v32 : s32.hi≤1) :
    t=0 ∧ r30=(⟨1,1,8⟩ : Port) ∧ r32=(⟨0,1,5+c⟩ : Port) ∧
    w28=9 ∧ w29=9 ∧ w30=18 ∧ w31=17 ∧ w32=15+c ∧
    s28=(⟨1,0,0⟩ : Port) ∧ s29=(⟨0,0,0⟩ : Port) ∧
    s31=(⟨1,c,0⟩ : Port) := by
  have b30:=h30.1.2.1
  have b32:=h32.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h28 h29 h30 h31 h32
  have a28 : w28=9 := by omega
  have a29 : w29=9 := by omega
  have a30 : w30=18 := by omega
  have one30 : r30.hi=1 := by omega
  have a31 : w31=17 := by omega
  have a32 : w32=15+s31.hi := by omega
  have one32 : r32.hi=1 := by omega
  have tail : s31.hi=c+4*t := by omega
  have zero : t=0 := by omega
  have eq30 : r30=(⟨1,1,8⟩ : Port) :=
    fourthHighPortEq r30 1 1 8 l30 one30 (by omega)
  have eq32 : r32=(⟨0,1,5+c⟩ : Port) :=
    fourthHighPortEq r32 0 1 (5+c) l32 one32 (by omega)
  have eq28 : s28=(⟨1,0,0⟩ : Port) :=
    fourthHighPortEq s28 1 0 0 (by omega) (by omega) (by omega)
  have eq29 : s29=(⟨0,0,0⟩ : Port) :=
    fourthHighPortEq s29 0 0 0 (by omega) (by omega) (by omega)
  have eq31 : s31=(⟨1,c,0⟩ : Port) :=
    fourthHighPortEq s31 1 c 0 (by omega) (by omega) (by omega)
  exact ⟨zero,eq30,eq32,a28,a29,a30,a31,by omega,eq28,eq29,eq31⟩

theorem patched_fourth_high30
    (B : Branches) (p q r s : Profile) (x y z : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r) (hfourth : Link r z s)
    (hs : ∀ i : Time, Valid i.val (s i)) (j : Epoch)
    (hone : (p (at80 j ⟨30,by omega⟩)).hi=1) :
    (q (at80 j ⟨34,by omega⟩)).hi=0 ∧
    r (at80 j ⟨30,by omega⟩)=(⟨1,1,8⟩ : Port) ∧
    r (at80 j ⟨32,by omega⟩)=
      (⟨0,1,5+(p (at80 j ⟨38,by omega⟩)).hi⟩ : Port) ∧
    z (at80 j ⟨28,by omega⟩)=9 ∧
    z (at80 j ⟨29,by omega⟩)=9 ∧
    z (at80 j ⟨30,by omega⟩)=18 ∧
    z (at80 j ⟨31,by omega⟩)=17 ∧
    z (at80 j ⟨32,by omega⟩)=15+(p (at80 j ⟨38,by omega⟩)).hi ∧
    s (at80 j ⟨28,by omega⟩)=(⟨1,0,0⟩ : Port) ∧
    s (at80 j ⟨29,by omega⟩)=(⟨0,0,0⟩ : Port) ∧
    s (at80 j ⟨31,by omega⟩)=
      (⟨1,(p (at80 j ⟨38,by omega⟩)).hi,0⟩ : Port) := by
  have hr : ∀ i : Time, Valid i.val (r i) := fun i => (hfourth i).1
  obtain ⟨_,eq30,er28,_,_,ay30,ay31,ay32,lr29,lr30,lr31⟩ :=
    patched_third_high30 B p q r x y hfirst hsecond hthird hr j hone
  obtain ⟨_,_,eq32,by32,_,ay33,_,_,_,_,_,_⟩ :=
    patched_high30_middle B p q r x y hfirst hsecond hthird hr j hone
  have br29 := (hr (at80 j ⟨29,by omega⟩)).2.1
  have br31 := (hr (at80 j ⟨31,by omega⟩)).2.1
  have rh29 : (r (at80 j ⟨29,by omega⟩)).hi=0 := by omega
  have rh31 : (r (at80 j ⟨31,by omega⟩)).hi=1 := by omega
  have ay30' : y (at80 j ⟨30,by omega⟩)=17 := by omega
  have ay31' : y (at80 j ⟨31,by omega⟩)=12 := by omega
  have hphase28 : ((⟨28,by omega⟩ : Fin 80).val%4)=0 := by
    change (28 : Nat) % 4 = 0
    decide +kernel
  have g28:=fourthHighLinkAt _ _ _ hfourth j ⟨28,by omega⟩ ⟨29,by omega⟩ (by rfl)
  simp only [hphase28] at g28
  have hphase29 : ((⟨29,by omega⟩ : Fin 80).val%4)=1 := by
    change (29 : Nat) % 4 = 1
    decide +kernel
  have g29:=fourthHighLinkAt _ _ _ hfourth j ⟨29,by omega⟩ ⟨30,by omega⟩ (by rfl)
  simp only [hphase29] at g29
  have hphase30 : ((⟨30,by omega⟩ : Fin 80).val%4)=2 := by
    change (30 : Nat) % 4 = 2
    decide +kernel
  have g30:=fourthHighLinkAt _ _ _ hfourth j ⟨30,by omega⟩ ⟨31,by omega⟩ (by rfl)
  simp only [hphase30] at g30
  have hphase31 : ((⟨31,by omega⟩ : Fin 80).val%4)=3 := by
    change (31 : Nat) % 4 = 3
    decide +kernel
  have g31:=fourthHighLinkAt _ _ _ hfourth j ⟨31,by omega⟩ ⟨32,by omega⟩ (by rfl)
  simp only [hphase31] at g31
  have hphase32 : ((⟨32,by omega⟩ : Fin 80).val%4)=0 := by
    change (32 : Nat) % 4 = 0
    decide +kernel
  have g32:=fourthHighLinkAt _ _ _ hfourth j ⟨32,by omega⟩ ⟨33,by omega⟩ (by rfl)
  simp only [hphase32] at g32
  have dr29 : (r (at80 j ⟨29,by omega⟩)).delay=0 :=
    g29.1.2.2.2 (by rfl)
  have dr31 : (r (at80 j ⟨31,by omega⟩)).delay=0 :=
    g31.1.2.2.2 (by rfl)
  have er29 : r (at80 j ⟨29,by omega⟩)=(⟨0,0,0⟩ : Port) :=
    fourthHighPortEq _ 0 0 0 lr29 rh29 dr29
  have er31 : r (at80 j ⟨31,by omega⟩)=(⟨1,1,0⟩ : Port) :=
    fourthHighPortEq _ 1 1 0 lr31 rh31 dr31
  have br30:=g30.1.2.1
  have br32:=g32.1.2.1
  have f30:=fourthHighLinkAt _ _ _ hthird j ⟨30,by omega⟩ ⟨31,by omega⟩ (by rfl)
  simp only [hphase30] at f30
  rw [eq30,ay30',ay31'] at f30
  have dr30 : (r (at80 j ⟨30,by omega⟩)).delay=
      7+(r (at80 j ⟨30,by omega⟩)).hi := by
    have hb:=f30.2.2.2.2.2.2
    change (r (at80 j ⟨30,by omega⟩)).delay=
      (17+(r (at80 j ⟨30,by omega⟩)).hi)%10 at hb
    omega
  have f32:=fourthHighLinkAt _ _ _ hthird j ⟨32,by omega⟩ ⟨33,by omega⟩ (by rfl)
  simp only [hphase32] at f32
  rw [eq32,by32,ay33] at f32
  have lr32 : (r (at80 j ⟨32,by omega⟩)).lo=0 :=
    f32.2.2.2.1.symm
  have dr32 : (r (at80 j ⟨32,by omega⟩)).delay+
      (r (at80 j ⟨32,by omega⟩)).hi=
      6+(p (at80 j ⟨38,by omega⟩)).hi+
        4*(q (at80 j ⟨34,by omega⟩)).hi := by
    have hb:=f32.2.2.2.2.2.2
    change (6+(r (at80 j ⟨32,by omega⟩)).hi)%10+
      (r (at80 j ⟨32,by omega⟩)).delay=
        12+(p (at80 j ⟨38,by omega⟩)).hi+
          4*(q (at80 j ⟨34,by omega⟩)).hi at hb
    omega
  rw [er28] at g28
  rw [er29] at g29
  rw [er31] at g31
  exact high30_fourth_local
    (c := (p (at80 j ⟨38,by omega⟩)).hi)
    (t := (q (at80 j ⟨34,by omega⟩)).hi)
    (bc := (hsecond (at80 j ⟨38,by omega⟩)).1.2.1)
    (bt := (hthird (at80 j ⟨34,by omega⟩)).1.2.1)
    (l30 := lr30) (d30 := dr30) (l32 := lr32) (d32 := dr32)
    (h28 := g28) (h29 := g29) (h30 := g30) (h31 := g31) (h32 := g32)
    (v28 := (hs (at80 j ⟨28,by omega⟩)).2.1)
    (v29 := (hs (at80 j ⟨29,by omega⟩)).2.1)
    (v30 := (hs (at80 j ⟨30,by omega⟩)).2.1)
    (v31 := (hs (at80 j ⟨31,by omega⟩)).2.1)
    (v32 := (hs (at80 j ⟨32,by omega⟩)).2.1)

theorem donor_five_links_high30
    (x y z w v : Column) (p q r s t : Profile)
    (h0 : Link (donorProfile 0) x p)
    (h1 : Link p y q) (h2 : Link q z r)
    (h3 : Link r w s) (h4 : Link s v t) :
    ∃ B : Branches,
      x=patchedColumn (fun _ => 1) B (donorColumn 0) ∧
      patchedProfile (fun _ => 1) B p=p ∧
      ∀ j : Epoch, (p (at80 j ⟨30,by omega⟩)).hi=1 →
        (q (at80 j ⟨34,by omega⟩)).hi=0 ∧
        r (at80 j ⟨30,by omega⟩)=(⟨1,1,8⟩ : Port) ∧
        r (at80 j ⟨32,by omega⟩)=
          (⟨0,1,5+(p (at80 j ⟨38,by omega⟩)).hi⟩ : Port) ∧
        w (at80 j ⟨28,by omega⟩)=9 ∧
        w (at80 j ⟨29,by omega⟩)=9 ∧
        w (at80 j ⟨30,by omega⟩)=18 ∧
        w (at80 j ⟨31,by omega⟩)=17 ∧
        w (at80 j ⟨32,by omega⟩)=15+(p (at80 j ⟨38,by omega⟩)).hi ∧
        s (at80 j ⟨28,by omega⟩)=(⟨1,0,0⟩ : Port) ∧
        s (at80 j ⟨29,by omega⟩)=(⟨0,0,0⟩ : Port) ∧
        s (at80 j ⟨31,by omega⟩)=
          (⟨1,(p (at80 j ⟨38,by omega⟩)).hi,0⟩ : Port) := by
  obtain ⟨B,hx,hp,_⟩ := donor_three_links_first_carries x y z p q r h0 h1 h2
  have hf : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p := by
    simpa only [hx] using h0
  refine ⟨B,hx,hp,?_⟩
  intro j hone
  exact patched_fourth_high30 B p q r s y z w hf h1 h2 h3
    (fun i => (h4 i).1) j hone

end Rec0Rotation.CompactDonorFourthHigh30

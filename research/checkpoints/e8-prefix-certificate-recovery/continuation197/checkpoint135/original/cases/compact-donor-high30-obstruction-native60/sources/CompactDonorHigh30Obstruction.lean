import CompactDonorFourthHigh30
import Lean.PrivateName

/-! The H30=1 branch cannot persist through five actual Links with a
valid fifth target. The sixth-Link corollary supplies that validity. -/
namespace Rec0Rotation.CompactDonorHigh30Obstruction
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorFirstCarryRestrictions
open Rec0Rotation.CompactDonorThirdWindow32
open Rec0Rotation.CompactDonorFourthHigh30
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

macro "high30ObstructionPortEq" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorFirstCarryRestrictions
    `Rec0Rotation.CompactDonorFirstCarryRestrictions.port_eq))
macro "high30ObstructionLinkAt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorFirstCarryRestrictions
    `Rec0Rotation.CompactDonorFirstCarryRestrictions.link_at))

private theorem fifth_local_contradiction
    (c : Nat) (s30 s32 t28 t29 t30 t31 t32 : Port)
    (v28 v29 v30 v31 v32 v33 : Nat)
    (l30 : s30.lo=1) (d30 : s30.delay=8+s30.hi)
    (l32 : s32.lo=1) (d32 : s32.delay+s32.hi+c≤4)
    (h28 : Step 0 (⟨1,0,0⟩ : Port) v28 v29 t28)
    (h29 : Step 1 (⟨0,0,0⟩ : Port) v29 v30 t29)
    (h30 : Step 2 s30 v30 v31 t30)
    (h31 : Step 3 (⟨1,c,0⟩ : Port) v31 v32 t31)
    (h32 : Step 0 s32 v32 v33 t32)
    (b28 : t28.hi≤1) (b29 : t29.hi≤1) (b30 : t30.hi≤1)
    (b31 : t31.hi≤1) (b32 : t32.hi≤1) : False := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h28 h29 h30 h31 h32
  have a28 : v28=9 := by omega
  have a29 : v29=9 := by omega
  have a30 : v30=18 := by omega
  have one30 : s30.hi=1 := by omega
  have a31 : v31=18 := by omega
  have onec : c=1 := by omega
  have a32 : v32=17+t31.hi := by omega
  omega

theorem patched_fifth_forces_low30
    (B : Branches) (p q r s t : Profile) (x y z w : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r)
    (hfourth : Link r z s) (hfifth : Link s w t)
    (ht : ∀ i : Time, Valid i.val (t i)) (j : Epoch) :
    (p (at80 j ⟨30,by omega⟩)).hi=0 := by
  by_cases hz : (p (at80 j ⟨30,by omega⟩)).hi=0
  · exact hz
  · have bp30 := (hsecond (at80 j ⟨30,by omega⟩)).1.2.1
    have hone : (p (at80 j ⟨30,by omega⟩)).hi=1 := by omega
    exfalso
    have hr : ∀ i : Time, Valid i.val (r i) := fun i => (hfourth i).1
    have hs : ∀ i : Time, Valid i.val (s i) := fun i => (hfifth i).1
    obtain ⟨hq34,er30,er32,_,_,az30,_,az32,es28,es29,es31⟩ :=
      patched_fourth_high30 B p q r s x y z hfirst hsecond hthird hfourth hs j hone
    obtain ⟨_,_,_,_,_,_,_,_,_,_,rh33,rl33⟩ :=
      patched_high30_middle B p q r x y hfirst hsecond hthird hr j hone
    have bc := (hsecond (at80 j ⟨38,by omega⟩)).1.2.1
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
    have hphase33 : ((⟨33,by omega⟩ : Fin 80).val%4)=1 := by
      change (33 : Nat) % 4 = 1
      decide +kernel
    have f30:=high30ObstructionLinkAt _ _ _ hfourth j ⟨30,by omega⟩ ⟨31,by omega⟩ (by rfl)
    simp only [hphase30] at f30
    have f32:=high30ObstructionLinkAt _ _ _ hfourth j ⟨32,by omega⟩ ⟨33,by omega⟩ (by rfl)
    simp only [hphase32] at f32
    have f33:=high30ObstructionLinkAt _ _ _ hfourth j ⟨33,by omega⟩ ⟨34,by omega⟩ (by rfl)
    simp only [hphase33] at f33
    have dr33 : (r (at80 j ⟨33,by omega⟩)).delay=0 := by
      have hd:=f33.1
      simp [Valid,Legal,clock] at hd
      omega
    have er33 : r (at80 j ⟨33,by omega⟩)=(⟨1,0,0⟩ : Port) :=
      high30ObstructionPortEq _ 1 0 0 rl33 (by omega) dr33
    have bs30 := (hs (at80 j ⟨30,by omega⟩)).2.1
    have bs32 := (hs (at80 j ⟨32,by omega⟩)).2.1
    rw [er30,az30] at f30
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f30
    have ls30 : (s (at80 j ⟨30,by omega⟩)).lo=1 := by omega
    have ds30 : (s (at80 j ⟨30,by omega⟩)).delay=
        8+(s (at80 j ⟨30,by omega⟩)).hi := by omega
    rw [er32,az32] at f32
    rw [er33] at f33
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f32 f33
    have ls32 : (s (at80 j ⟨32,by omega⟩)).lo=1 := by omega
    have ds32 : (s (at80 j ⟨32,by omega⟩)).delay+
        (s (at80 j ⟨32,by omega⟩)).hi+
        (p (at80 j ⟨38,by omega⟩)).hi≤4 := by omega
    have g28:=high30ObstructionLinkAt _ _ _ hfifth j ⟨28,by omega⟩ ⟨29,by omega⟩ (by rfl)
    simp only [hphase28] at g28
    have g29:=high30ObstructionLinkAt _ _ _ hfifth j ⟨29,by omega⟩ ⟨30,by omega⟩ (by rfl)
    simp only [hphase29] at g29
    have g30:=high30ObstructionLinkAt _ _ _ hfifth j ⟨30,by omega⟩ ⟨31,by omega⟩ (by rfl)
    simp only [hphase30] at g30
    have g31:=high30ObstructionLinkAt _ _ _ hfifth j ⟨31,by omega⟩ ⟨32,by omega⟩ (by rfl)
    simp only [hphase31] at g31
    have g32:=high30ObstructionLinkAt _ _ _ hfifth j ⟨32,by omega⟩ ⟨33,by omega⟩ (by rfl)
    simp only [hphase32] at g32
    rw [es28] at g28
    rw [es29] at g29
    rw [es31] at g31
    exact fifth_local_contradiction
      (c := (p (at80 j ⟨38,by omega⟩)).hi)
      (l30 := ls30) (d30 := ds30) (l32 := ls32) (d32 := ds32)
      (h28 := g28) (h29 := g29) (h30 := g30) (h31 := g31) (h32 := g32)
      (b28 := (ht (at80 j ⟨28,by omega⟩)).2.1)
      (b29 := (ht (at80 j ⟨29,by omega⟩)).2.1)
      (b30 := (ht (at80 j ⟨30,by omega⟩)).2.1)
      (b31 := (ht (at80 j ⟨31,by omega⟩)).2.1)
      (b32 := (ht (at80 j ⟨32,by omega⟩)).2.1)

theorem donor_six_links_low30
    (x y z w v u : Column) (p q r s t a : Profile)
    (h0 : Link (donorProfile 0) x p)
    (h1 : Link p y q) (h2 : Link q z r)
    (h3 : Link r w s) (h4 : Link s v t) (h5 : Link t u a) :
    ∀ j : Epoch, (p (at80 j ⟨30,by omega⟩)).hi=0 := by
  obtain ⟨B,hx,_,_⟩ := donor_three_links_first_carries x y z p q r h0 h1 h2
  have hf : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p := by
    simpa only [hx] using h0
  intro j
  exact patched_fifth_forces_low30 B p q r s t y z w v hf h1 h2 h3 h4
    (fun i => (h5 i).1) j

end Rec0Rotation.CompactDonorHigh30Obstruction

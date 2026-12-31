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

private theorem fifth_prefix_scalar
    (t28 t29 : Port) (v28 v29 v30 : Nat)
    (h28 : Step 0 (⟨1,0,0⟩ : Port) v28 v29 t28)
    (h29 : Step 1 (⟨0,0,0⟩ : Port) v29 v30 t29)
    (b28 : t28.hi≤1) (b29 : t29.hi≤1) :
    v30=18 := by
  have high28:=h28.2.2.2.2.1
  have emit28:=h28.2.2.2.2.2.1
  have bind28:=h28.2.2.2.2.2.2
  have high29:=h29.2.2.2.2.1
  have emit29:=h29.2.2.2.2.2.1
  change (v28+t28.hi)/10=0 at high28
  change (v28+1)%10=0 at emit28
  change (v28+t28.hi)%10+t28.delay=v29 at bind28
  change (v29+t29.hi)/10=0 at high29
  change (v29+0)%10+(v29+t29.hi)%10=v30 at emit29
  clear h28 h29
  have a28 : v28=9 := by omega
  have zero28 : t28.hi=0 := by omega
  have a29 : v29=9 := by omega
  have zero29 : t29.hi=0 := by omega
  omega

private theorem fifth_middle_scalar
    (c : Nat) (s30 t30 t31 : Port) (v31 v32 : Nat)
    (l30 : s30.lo=1) (d30 : s30.delay=8+s30.hi)
    (h30 : Step 2 s30 18 v31 t30)
    (h31 : Step 3 (⟨1,c,0⟩ : Port) v31 v32 t31)
    (b30 : t30.hi≤1) (b31 : t31.hi≤1) :
    c=1 ∧ 17≤v32 := by
  have high30:=h30.2.2.2.2.1
  have emit30:=h30.2.2.2.2.2.1
  have high31:=h31.2.2.2.2.1
  have emit31:=h31.2.2.2.2.2.1
  change (18+t30.hi)/10=s30.hi at high30
  change (18+s30.lo)%10+s30.delay=v31 at emit30
  change (v31+t31.hi)/10=c at high31
  change (v31+1)%10+(v31+t31.hi)%10=v32 at emit31
  clear h30 h31
  have one30 : s30.hi=1 := by omega
  have a31 : v31=18 := by omega
  have onec : c=1 := by omega
  exact ⟨onec,by omega⟩

private theorem fifth_exit_scalar
    (c : Nat) (s32 t32 : Port) (v32 v33 : Nat)
    (onec : c=1) (lower32 : 17≤v32)
    (l32 : s32.lo=1) (d32 : s32.delay+s32.hi+c≤4)
    (h32 : Step 0 s32 v32 v33 t32) (b32 : t32.hi≤1) : False := by
  have upper32:=h32.2.1
  have high32:=h32.2.2.2.2.1
  have emit32:=h32.2.2.2.2.2.1
  change (v32+t32.hi)/10=s32.hi at high32
  change (v32+s32.lo)%10=s32.delay at emit32
  clear h32
  have one32 : s32.hi=1 := by omega
  have lowerDelay : 8≤s32.delay := by omega
  omega

private theorem fourth_scalar_bounds
    (c : Nat) (s30 s32 s33 : Port) (z31 z33 z34 : Nat)
    (bc : c≤1)
    (f30 : Step 2 (⟨1,1,8⟩ : Port) 18 z31 s30)
    (f32 : Step 0 (⟨0,1,5+c⟩ : Port) (15+c) z33 s32)
    (f33 : Step 1 (⟨1,0,0⟩ : Port) z33 z34 s33)
    (b30 : s30.hi≤1) (b32 : s32.hi≤1) :
    s30.lo=1 ∧ s30.delay=8+s30.hi ∧
    s32.lo=1 ∧ s32.delay+s32.hi+c≤4 := by
  have low30:=f30.2.2.2.1
  have bind30:=f30.2.2.2.2.2.2
  have low32:=f32.2.2.2.1
  have bind32:=f32.2.2.2.2.2.2
  have high33:=f33.2.2.2.2.1
  change 1=s30.lo at low30
  change s30.delay=(18+s30.hi)%10 at bind30
  change (15+c)/10=s32.lo at low32
  change (15+c+s32.hi)%10+s32.delay=z33 at bind32
  change (z33+s33.hi)/10=0 at high33
  clear f30 f32 f33
  have ds30 : s30.delay=8+s30.hi := by omega
  have ls32 : s32.lo=1 := by omega
  have upper33 : z33≤9 := by omega
  have ds32 : s32.delay+s32.hi+c≤4 := by omega
  exact ⟨low30.symm,ds30,ls32,ds32⟩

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
  have a30 : v30=18 :=
    fifth_prefix_scalar (h28 := h28) (h29 := h29) (b28 := b28) (b29 := b29)
  have h30' : Step 2 s30 18 v31 t30 := by
    simpa only [a30] using h30
  obtain ⟨onec,lower32⟩:=fifth_middle_scalar
    (l30 := l30) (d30 := d30) (h30 := h30') (h31 := h31)
    (b30 := b30) (b31 := b31)
  exact fifth_exit_scalar (onec := onec) (lower32 := lower32)
    (l32 := l32) (d32 := d32) (h32 := h32) (b32 := b32)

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
    have dr33 : (r (at80 j ⟨33,by omega⟩)).delay=0 :=
      f33.1.2.2.2 (by rfl)
    have er33 : r (at80 j ⟨33,by omega⟩)=(⟨1,0,0⟩ : Port) :=
      high30ObstructionPortEq _ 1 0 0 rl33 (rh33.trans hq34) dr33
    have bs30 := (hs (at80 j ⟨30,by omega⟩)).2.1
    have bs32 := (hs (at80 j ⟨32,by omega⟩)).2.1
    rw [er30,az30] at f30
    rw [er32,az32] at f32
    rw [er33] at f33
    obtain ⟨ls30,ds30,ls32,ds32⟩:=fourth_scalar_bounds
      (bc := bc) (f30 := f30) (f32 := f32) (f33 := f33)
      (b30 := bs30) (b32 := bs32)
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

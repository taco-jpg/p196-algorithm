import CompactDonorSecondWindow2632
import Lean.PrivateName

/-! The actual second-target carry at phase28 is forced by a further
valid Link, retaining both cases of the first-target phase30 high bit. -/
namespace Rec0Rotation.CompactDonorThirdCarry2632
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorFirstCarryRestrictions
open Rec0Rotation.CompactDonorSecondWindow2632
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

macro "thirdPortEq" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorFirstCarryRestrictions
    `Rec0Rotation.CompactDonorFirstCarryRestrictions.port_eq))

macro "thirdLinkAt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorFirstCarryRestrictions
    `Rec0Rotation.CompactDonorFirstCarryRestrictions.link_at))

private theorem local_zero30
    (q26 q28 r26 r27 r28 : Port) (z26 z27 z28 z29 : Nat)
    (l26 : q26.lo=0) (d26 : q26.delay=5+q26.hi)
    (l28 : q28.lo=0) (d28 : q28.delay+q28.hi=4)
    (h26 : Step 2 q26 z26 z27 r26)
    (h27 : Step 3 (⟨1,0,0⟩ : Port) z27 z28 r27)
    (h28 : Step 0 q28 z28 z29 r28)
    (v26 : r26.hi≤1) (v27 : r27.hi≤1) (v28 : r28.hi≤1) :
    q28=(⟨0,1,3⟩ : Port) ∧ z26=1+9*q26.hi ∧
    z27=6 ∧ z28=13 ∧ r27=(⟨0,0,0⟩ : Port) ∧
    r26.lo=q26.hi ∧ r26.delay+q26.hi=1+r26.hi := by
  have b26:=h26.1.2.1
  have b28:=h28.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h26 h27 h28
  have one28 : q28.hi=1 := by
    by_cases ho : q28.hi=1
    · exact ho
    have zero28 : q28.hi=0 := by omega
    have a28 : z28=4 := by omega
    have a27 : z27=1 := by omega
    omega
  have a28 : z28=13 := by omega
  have a27 : z27=6 := by omega
  have a26 : z26=1+9*q26.hi := by omega
  have eq28 : q28=(⟨0,1,3⟩ : Port) :=
    thirdPortEq q28 0 1 3 l28 one28 (by omega)
  have eq27 : r27=(⟨0,0,0⟩ : Port) :=
    thirdPortEq r27 0 0 0 (by omega) (by omega) (by omega)
  exact ⟨eq28,a26,a27,a28,eq27,by omega,by omega⟩

theorem patched_third_second_carry28
    (B : Branches) (p q r : Profile) (x y : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r)
    (hr : ∀ i : Time, Valid i.val (r i)) (j : Epoch) :
    q (at80 j ⟨28,by omega⟩)=
      (⟨0,1,3+5*(p (at80 j ⟨30,by omega⟩)).hi⟩ : Port) ∧
    y (at80 j ⟨28,by omega⟩)=13+5*(p (at80 j ⟨30,by omega⟩)).hi := by
  by_cases hz : (p (at80 j ⟨30,by omega⟩)).hi=0
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,l26,d26,e27,l28,d28,_,_,_,_,_⟩ :=
      patched_second_window B p q x hfirst hsecond (fun i => (hthird i).1) j
    have d28' : (q (at80 j ⟨28,by omega⟩)).delay+
        (q (at80 j ⟨28,by omega⟩)).hi=4 := by omega
    have hphase26 : ((⟨26,by omega⟩ : Fin 80).val%4)=2 := by
      change (26 : Nat) % 4 = 2
      decide +kernel
    have g26:=thirdLinkAt _ _ _ hthird j ⟨26,by omega⟩ ⟨27,by omega⟩ (by rfl)
    simp only [hphase26] at g26
    have hphase27 : ((⟨27,by omega⟩ : Fin 80).val%4)=3 := by
      change (27 : Nat) % 4 = 3
      decide +kernel
    have g27:=thirdLinkAt _ _ _ hthird j ⟨27,by omega⟩ ⟨28,by omega⟩ (by rfl)
    simp only [hphase27] at g27
    have hphase28 : ((⟨28,by omega⟩ : Fin 80).val%4)=0 := by
      change (28 : Nat) % 4 = 0
      decide +kernel
    have g28:=thirdLinkAt _ _ _ hthird j ⟨28,by omega⟩ ⟨29,by omega⟩ (by rfl)
    simp only [hphase28] at g28
    rw [e27] at g27
    obtain ⟨eq,_,_,hy,_⟩:=local_zero30
      (l26 := l26) (d26 := d26) (l28 := l28) (d28 := d28')
      (h26 := g26) (h27 := g27) (h28 := g28)
      (v26 := (hr (at80 j ⟨26,by omega⟩)).2.1)
      (v27 := (hr (at80 j ⟨27,by omega⟩)).2.1)
      (v28 := (hr (at80 j ⟨28,by omega⟩)).2.1)
    simpa only [hz, Nat.mul_zero, Nat.add_zero] using And.intro eq hy
  · have hb : (p (at80 j ⟨30,by omega⟩)).hi≤1 :=
      (hsecond (at80 j ⟨30,by omega⟩)).1.2.1
    have ho : (p (at80 j ⟨30,by omega⟩)).hi=1 := by omega
    obtain ⟨eq,_,_,hy,_⟩ :=
      patched_third_high30 B p q r x y hfirst hsecond hthird hr j ho
    simpa only [ho, Nat.mul_one, show (3 : Nat)+5=8 from rfl,
      show (13 : Nat)+5=18 from rfl] using And.intro eq hy

theorem donor_four_links_second_carry28
    (x y z w : Column) (p q r s : Profile)
    (h0 : Link (donorProfile 0) x p)
    (h1 : Link p y q) (h2 : Link q z r) (h3 : Link r w s) :
    ∃ B : Branches,
      x=patchedColumn (fun _ => 1) B (donorColumn 0) ∧
      patchedProfile (fun _ => 1) B p=p ∧
      ∀ j : Epoch,
        q (at80 j ⟨28,by omega⟩)=
          (⟨0,1,3+5*(p (at80 j ⟨30,by omega⟩)).hi⟩ : Port) ∧
        z (at80 j ⟨28,by omega⟩)=13+5*(p (at80 j ⟨30,by omega⟩)).hi := by
  obtain ⟨B,hx,hp,_⟩:=donor_three_links_first_carries x y z p q r h0 h1 h2
  have hf : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p := by
    simpa only [hx] using h0
  refine ⟨B,hx,hp,?_⟩
  intro j
  exact patched_third_second_carry28 B p q r y z hf h1 h2 (fun i => (h3 i).1) j

#print axioms patched_third_second_carry28
#print axioms donor_four_links_second_carry28
end Rec0Rotation.CompactDonorThirdCarry2632

import CompactDonorColumn
import Lean.PrivateName

/-! The A=0 donor excursion cannot support a second inward Link whose
phase27 target high carry is binary. Both actual inward profiles and
every later coefficient remain arbitrary. A third actual Link supplies
the required high bound. No donor table is recomputed. -/
namespace Rec0Rotation.CompactDonorABranchObstruction
open Agent120.Neutral LatticeBand P8UniversalPump W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

macro "donorAPhase" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.step_phase))
macro "donorAAt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorBranchPatch
    `Rec0Rotation.CompactDonorBranchPatch.donor_at))
macro "donorAPhaseAt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorBranchPatch
    `Rec0Rotation.CompactDonorBranchPatch.phase_at))
macro "donorAEpochAt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorBranchPatch
    `Rec0Rotation.CompactDonorBranchPatch.epoch_at))
macro "donorAZeroColumnAt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorColumn
    `Rec0Rotation.CompactDonorColumn.zero_column_at))
macro "donorAHeads" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactHeadFootprint
    `Rec0Rotation.CompactHeadFootprint.heads_all))
macro "donorAPort26" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactExceptionalFlagWindows
    `Rec0Rotation.CompactExceptionalFlagWindows.port_26))
macro "donorAPort27" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactExceptionalFlagWindows
    `Rec0Rotation.CompactExceptionalFlagWindows.port_27))
macro "donorAPort28" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactExceptionalFlagWindows
    `Rec0Rotation.CompactExceptionalFlagWindows.port_28))

private theorem link_at (p q : Profile) (x : Column) (h : Link p x q)
    (j : Epoch) (r s : Fin 80) (hrs : r.val+1=s.val) :
    Step (r.val%4) (p (at80 j r)) (x (at80 j r))
      (x (at80 j s)) (q (at80 j r)) := by
  have hj := j.isLt
  have hr := r.isLt
  have hs := s.isLt
  have ht : tick (at80 j r)=at80 j s := by
    apply Fin.ext
    dsimp only [tick,at80]
    omega
  have hm : (at80 j r).val%4=r.val%4 := by
    dsimp only [at80]
    omega
  have hz := (donorAPhase (at80 j r).val _ _ _ _).mp (h (at80 j r))
  simpa only [ht,hm] using hz

private theorem first_window_forced (p26 p27 p28 : Port)
    (h26 : Step 2 (⟨1,1,6⟩ : Port) 12 9 p26)
    (h27 : Step 3 (⟨0,1,0⟩ : Port) 9 9 p27)
    (h28 : Step 0 (⟨1,0,0⟩ : Port) 9 17 p28)
    (hp : p26.hi≤1) :
    p26.delay≤3 ∧ p27=(⟨0,1,0⟩ : Port) ∧
      p28=(⟨1,0,8⟩ : Port) := by
  rcases p26 with ⟨a,b,c⟩
  rcases p27 with ⟨d,e,f⟩
  rcases p28 with ⟨g,h,k⟩
  change b≤1 at hp
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h26 h27 h28
  have hc : c≤3 := by omega
  have hd : d=0 := by omega
  have he : e=1 := by omega
  have hf : f=0 := by omega
  have hg : g=1 := by omega
  have hh : h=0 := by omega
  have hk : k=8 := by omega
  refine ⟨hc,?_,?_⟩
  · cases hd
    cases he
    cases hf
    rfl
  · cases hg
    cases hh
    cases hk
    rfl

private theorem second_window_impossible
    (p26 q26 q27 q28 : Port) (x26 x27 x28 x29 : Nat)
    (hd : p26.delay≤3)
    (h26 : Step 2 p26 x26 x27 q26)
    (h27 : Step 3 (⟨0,1,0⟩ : Port) x27 x28 q27)
    (h28 : Step 0 (⟨1,0,8⟩ : Port) x28 x29 q28)
    (hh : q27.hi≤1) : False := by
  have hu : (x26+p26.lo)%10≤9 := by omega
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h26 h27 h28
  have hx28 : x28=7 := by omega
  have hx27 : x27=13 := by omega
  omega

/-- Only four consecutive first-column coefficients are fixed. Both
inward profiles are actual and arbitrary. The final profile's single
phase27 high bound is explicit; no final Valid premise is hidden. -/
theorem donor_a_zero_window_obstruction
    (j : Epoch) (p q : Profile) (x y : Column)
    (hfirst : Link donor x p) (hsecond : Link p y q)
    (hx26 : x (at80 j ⟨26,by omega⟩)=12)
    (hx27 : x (at80 j ⟨27,by omega⟩)=9)
    (hx28 : x (at80 j ⟨28,by omega⟩)=9)
    (hx29 : x (at80 j ⟨29,by omega⟩)=17)
    (hhi : (q (at80 j ⟨27,by omega⟩)).hi≤1) : False := by
  have hd26 : donor (at80 j ⟨26,by omega⟩)=(⟨1,1,6⟩ : Port) :=
    (donorAAt j ⟨26,by omega⟩).trans donorAPort26
  have hd27 : donor (at80 j ⟨27,by omega⟩)=(⟨0,1,0⟩ : Port) :=
    (donorAAt j ⟨27,by omega⟩).trans donorAPort27
  have hd28 : donor (at80 j ⟨28,by omega⟩)=(⟨1,0,0⟩ : Port) :=
    (donorAAt j ⟨28,by omega⟩).trans donorAPort28
  have hphase26 : ((⟨26,by omega⟩ : Fin 80).val%4)=2 := by
    change (26 : Nat) % 4 = 2
    decide +kernel
  have hphase27 : ((⟨27,by omega⟩ : Fin 80).val%4)=3 := by
    change (27 : Nat) % 4 = 3
    decide +kernel
  have hphase28 : ((⟨28,by omega⟩ : Fin 80).val%4)=0 := by
    change (28 : Nat) % 4 = 0
    decide +kernel
  have hf26 := link_at donor p x hfirst j ⟨26,by omega⟩ ⟨27,by omega⟩ (by rfl)
  have hf27 := link_at donor p x hfirst j ⟨27,by omega⟩ ⟨28,by omega⟩ (by rfl)
  have hf28 := link_at donor p x hfirst j ⟨28,by omega⟩ ⟨29,by omega⟩ (by rfl)
  simp only [hphase26,hphase27,hphase28] at hf26 hf27 hf28
  rw [hd26,hx26,hx27] at hf26
  rw [hd27,hx27,hx28] at hf27
  rw [hd28,hx28,hx29] at hf28
  have hp26 : (p (at80 j ⟨26,by omega⟩)).hi≤1 :=
    (hsecond (at80 j ⟨26,by omega⟩)).1.2.1
  obtain ⟨hd,hp27,hp28⟩ := first_window_forced _ _ _ hf26 hf27 hf28 hp26
  have hs26 := link_at p q y hsecond j ⟨26,by omega⟩ ⟨27,by omega⟩ (by rfl)
  have hs27 := link_at p q y hsecond j ⟨27,by omega⟩ ⟨28,by omega⟩ (by rfl)
  have hs28 := link_at p q y hsecond j ⟨28,by omega⟩ ⟨29,by omega⟩ (by rfl)
  simp only [hphase26,hphase27,hphase28] at hs26 hs27 hs28
  rw [hp27] at hs27
  rw [hp28] at hs28
  exact second_window_impossible _ _ _ _ _ _ _ _ hd hs26 hs27 hs28 hhi

private theorem original_28_29 (j : Epoch) :
    donorColumn 0 (at80 j ⟨28,by omega⟩)=9 ∧
      donorColumn 0 (at80 j ⟨29,by omega⟩)=17 := by
  have h28 := (donorAHeads ⟨6,by omega⟩).2.2.2
  have h29 := (donorAHeads ⟨7,by omega⟩).1
  change digitAt (run periodicDonor (28%8)) (place (28/8+1) (28%8))=9 at h28
  change digitAt (run periodicDonor (29%8)) (place (29/8+1) (29%8))=17 at h29
  exact ⟨(donorAZeroColumnAt j ⟨28,by omega⟩).trans h28,
    (donorAZeroColumnAt j ⟨29,by omega⟩).trans h29⟩

private theorem patched_at (A B : Branches) (j : Epoch) (r : Fin 80) :
    patchedColumn A B (donorColumn 0) (at80 j r)=
      if r.val=25 then 6+2*(A j).val
      else if r.val=26 then 12+5*(A j).val
      else if r.val=27 then 9+5*(A j).val
      else if r.val=45 then 4+5*(B j).val
      else donorColumn 0 (at80 j r) := by
  simp only [patchedColumn,donorAPhaseAt,donorAEpochAt]

private theorem patched_a_zero_window (A B : Branches) (j : Epoch)
    (ha : A j=0) :
    patchedColumn A B (donorColumn 0) (at80 j ⟨26,by omega⟩)=12 ∧
    patchedColumn A B (donorColumn 0) (at80 j ⟨27,by omega⟩)=9 ∧
    patchedColumn A B (donorColumn 0) (at80 j ⟨28,by omega⟩)=9 ∧
    patchedColumn A B (donorColumn 0) (at80 j ⟨29,by omega⟩)=17 := by
  obtain ⟨h28,h29⟩ := original_28_29 j
  refine ⟨?_,?_,?_,?_⟩
  · rw [patched_at]
    simp [ha]
  · rw [patched_at]
    simp [ha]
  · rw [patched_at]
    simpa using h28
  · rw [patched_at]
    simpa using h29

/-- The first target remains arbitrary, B is unrestricted, and each A bit
is forced separately by the SAME actual second Link. -/
theorem patched_second_requires_a_one
    (A B : Branches) (p q : Profile) (x : Column)
    (hfirst : Link donor (patchedColumn A B (donorColumn 0)) p)
    (hsecond : Link p x q)
    (hhi : ∀ j : Epoch, (q (at80 j ⟨27,by omega⟩)).hi≤1) :
    ∀ j : Epoch, A j=1 := by
  intro j
  have hb := (A j).isLt
  have hc : (A j).val=0 ∨ (A j).val=1 := by omega
  rcases hc with hc|hc
  · have ha : A j=0 := by
      apply Fin.ext
      exact hc
    obtain ⟨h26,h27,h28,h29⟩ := patched_a_zero_window A B j ha
    exact False.elim (donor_a_zero_window_obstruction j p q
      (patchedColumn A B (donorColumn 0)) x hfirst hsecond
      h26 h27 h28 h29 (hhi j))
  · apply Fin.ext
    exact hc

/-- A third SAME inward Link supplies the final high bound. Its target
and both later columns remain arbitrary. -/
theorem patched_third_requires_a_one
    (A B : Branches) (p q r : Profile) (x y : Column)
    (hfirst : Link donor (patchedColumn A B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r) :
    ∀ j : Epoch, A j=1 :=
  patched_second_requires_a_one A B p q x hfirst hsecond
    (fun j => (hthird (at80 j ⟨27,by omega⟩)).1.2.1)

#print axioms donor_a_zero_window_obstruction
#print axioms patched_second_requires_a_one
#print axioms patched_third_requires_a_one
end Rec0Rotation.CompactDonorABranchObstruction

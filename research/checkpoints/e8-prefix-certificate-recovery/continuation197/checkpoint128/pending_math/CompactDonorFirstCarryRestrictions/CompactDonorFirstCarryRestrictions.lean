import CompactDonorFirstColumnThreeLinks
import Lean.PrivateName

/-! Necessary full-port constraints for the SAME actual first target.
The first column is the universal A=1 family. The first target and all
later columns/targets remain arbitrary. The next actual Link supplies
first-target validity; final target-high bounds are retained explicitly
or obtained from a third actual Link. No donor table is evaluated. -/
namespace Rec0Rotation.CompactDonorFirstCarryRestrictions
open Agent120.Neutral LatticeBand P8UniversalPump W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorFirstColumnThreeLinks
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

macro "carryOriginalPhase" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.step_phase))
macro "carryDonorAt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorBranchPatch
    `Rec0Rotation.CompactDonorBranchPatch.donor_at))
macro "carryPhaseAt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorBranchPatch
    `Rec0Rotation.CompactDonorBranchPatch.phase_at))
macro "carryEpochAt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorBranchPatch
    `Rec0Rotation.CompactDonorBranchPatch.epoch_at))
macro "carryZeroColumnAt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorColumn
    `Rec0Rotation.CompactDonorColumn.zero_column_at))
macro "carryHeads" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactHeadFootprint
    `Rec0Rotation.CompactHeadFootprint.heads_all))
macro "carryDonorHead" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactHeadFootprint
    `Rec0Rotation.CompactHeadFootprint.donorHead))
macro "carryPorts" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactHeadFootprint
    `Rec0Rotation.CompactHeadFootprint.ports_all))
macro "carryPort28" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactExceptionalFlagWindows
    `Rec0Rotation.CompactExceptionalFlagWindows.port_28))

private theorem port_eq (p : Port) (a b c : Nat)
    (hl : p.lo=a) (hh : p.hi=b) (hd : p.delay=c) :
    p=(⟨a,b,c⟩ : Port) := by
  cases p
  cases hl
  cases hh
  cases hd
  rfl

private theorem local_target26
    (s24 s26 p24 p25 p26 p27 p28 q24 q25 q26 q27 q28 : Port)
    (a24 a25 a26 a27 a28 a29 : Nat)
    (f24 : Step 0 s24 14 8 p24)
    (f25 : Step 1 (⟨0,0,0⟩ : Port) 8 17 p25)
    (f26 : Step 2 s26 17 14 p26)
    (f27 : Step 3 (⟨0,1,0⟩ : Port) 14 9 p27)
    (f28 : Step 0 (⟨1,0,0⟩ : Port) 9 17 p28)
    (h24 : Step 0 p24 a24 a25 q24)
    (h25 : Step 1 p25 a25 a26 q25)
    (h26 : Step 2 p26 a26 a27 q26)
    (h27 : Step 3 p27 a27 a28 q27)
    (h28 : Step 0 p28 a28 a29 q28)
    (v24h : q24.hi≤1) (v24d : q24.delay≤9) (v25 : q25.hi≤1) (v26 : q26.hi≤1)
    (v27 : q27.hi≤1) (v28 : q28.hi≤1) :
    p26=(⟨1,0,7⟩ : Port) := by
  have b24:=h24.1.2.1
  have b25:=h25.1.2.1
  have b26:=h26.1.2.1
  have b27:=h27.1.2.1
  have b28:=h28.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f24 f25 f26 f27 f28
  have l24 : p24.lo=1 := by omega
  have d24 : p24.delay+p24.hi=4 := by omega
  have l25 : p25.lo=0 := by omega
  have b25' : p25.hi=1 := by omega
  have l26 : p26.lo=1 := by omega
  have d26 : p26.delay=7+p26.hi := by omega
  have l27 : p27.lo=1 := by omega
  have b27' : p27.hi=1 := by omega
  have l28 : p28.lo=1 := by omega
  have b28' : p28.hi=0 := by omega
  have d28 : p28.delay=8 := by omega
  clear f24 f25 f26 f27 f28
  have z26 : p26.hi=0 := by
    by_cases hz : p26.hi=0
    · exact hz
    have o26 : p26.hi=1 := by omega
    have x28 : a28=7 := by
      have h:=h28
      simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h
      omega
    have x27 : a27=13 := by
      have h:=h27
      simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h
      omega
    have x26 : a26=14 := by
      have h:=h26
      simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h
      omega
    have x25 : a25=17 := by
      have h:=h25
      simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h
      omega
    have u25 : a25≤13 := by
      have h:=h24
      simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h
      by_cases hz24 : p24.hi=0
      · have hd24 : p24.delay=4 := by omega
        have x24 : a24=3 := by omega
        omega
      · have ho24 : p24.hi=1 := by omega
        have hd24 : p24.delay=3 := by omega
        have x24 : a24=12 := by omega
        omega
    omega
  exact port_eq p26 1 0 7 l26 z26 (by omega)

private theorem local_target32
    (s30 s32 p28 p29 p30 p31 p32 q28 q29 q30 q31 q32 : Port)
    (a28 a29 a30 a31 a32 a33 : Nat)
    (f28 : Step 0 (⟨1,0,0⟩ : Port) 9 17 p28)
    (f29 : Step 1 (⟨0,1,0⟩ : Port) 17 15 p29)
    (f30 : Step 2 s30 15 8 p30)
    (f31 : Step 3 (⟨1,0,0⟩ : Port) 8 18 p31)
    (f32 : Step 0 s32 18 10 p32)
    (h28 : Step 0 p28 a28 a29 q28)
    (h29 : Step 1 p29 a29 a30 q29)
    (h30 : Step 2 p30 a30 a31 q30)
    (h31 : Step 3 p31 a31 a32 q31)
    (h32 : Step 0 p32 a32 a33 q32)
    (v28h : q28.hi≤1) (v28d : q28.delay≤9) (v29 : q29.hi≤1) (v30 : q30.hi≤1)
    (v31 : q31.hi≤1) (v32 : q32.hi≤1) :
    p32=(⟨1,0,2⟩ : Port) := by
  have b28:=h28.1.2.1
  have b29:=h29.1.2.1
  have b30:=h30.1.2.1
  have b31:=h31.1.2.1
  have b32:=h32.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f28 f29 f30 f31 f32
  have l28 : p28.lo=1 := by omega
  have b28' : p28.hi=0 := by omega
  have d28 : p28.delay=8 := by omega
  have l29 : p29.lo=1 := by omega
  have b29' : p29.hi=1 := by omega
  have l30 : p30.lo=1 := by omega
  have d30 : p30.delay=5+p30.hi := by omega
  have l31 : p31.lo=0 := by omega
  have b31' : p31.hi=1 := by omega
  have l32 : p32.lo=1 := by omega
  have d32 : p32.delay+p32.hi=2 := by omega
  clear f28 f29 f30 f31 f32
  have z32 : p32.hi=0 := by
    by_cases hz : p32.hi=0
    · exact hz
    have o32 : p32.hi=1 := by omega
    have x32 : a32=10 := by
      have h:=h32
      simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h
      omega
    have x31 : a31=15 := by
      have h:=h31
      simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h
      omega
    have o30 : p30.hi=1 := by
      have h:=h30
      have hu : (a30+p30.lo)%10≤9 := by omega
      simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h
      omega
    have x30 : a30=18 := by
      have h:=h30
      simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h
      omega
    have x29 : a29=18 := by
      have h:=h29
      simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h
      omega
    have u29 : a29≤17 := by
      have h:=h28
      simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h
      omega
    omega
  exact port_eq p32 1 0 2 l32 z32 (by omega)

private theorem local_target44
    (s42 s44 p42 p43 p44 q42 q43 q44 : Port)
    (a42 a43 a44 a45 : Nat)
    (f42 : Step 2 s42 4 11 p42)
    (f43 : Step 3 (⟨0,1,0⟩ : Port) 11 3 p43)
    (f44 : Step 0 s44 3 9 p44)
    (h42 : Step 2 p42 a42 a43 q42)
    (h43 : Step 3 p43 a43 a44 q43)
    (h44 : Step 0 p44 a44 a45 q44)
    (v43 : q43.hi≤1) (v44 : q44.hi≤1) :
    p44=(⟨0,0,6⟩ : Port) := by
  have b42 := h42.1.2.1
  have b44 := h44.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f42 f43 f44
  have d42 : p42.delay=4+p42.hi := by omega
  have l43 : p43.lo=1 := by omega
  have b43 : p43.hi=1 := by omega
  have l44 : p44.lo=0 := by omega
  have d44 : p44.delay+p44.hi=6 := by omega
  clear f42 f43 f44
  have z44 : p44.hi=0 := by
    by_cases hz : p44.hi=0
    · exact hz
    have o44 : p44.hi=1 := by omega
    have x44 : a44=15 := by
      have h := h44
      simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h
      omega
    have x43 : a43=17 := by
      have h := h43
      simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h
      omega
    have u43 : a43≤14 := by
      have h := h42
      have hu : (a42+p42.lo)%10≤9 := by omega
      simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h
      omega
    omega
  exact port_eq p44 0 0 6 l44 z44 (by omega)

private theorem link_at (p q : Profile) (x : Column) (h : Link p x q)
    (j : Epoch) (r s : Fin 80) (hrs : r.val+1=s.val) :
    Step (r.val%4) (p (at80 j r)) (x (at80 j r))
      (x (at80 j s)) (q (at80 j r)) := by
  have hj:=j.isLt
  have hr:=r.isLt
  have hs:=s.isLt
  have ht : tick (at80 j r)=at80 j s := by
    apply Fin.ext
    dsimp only [tick,at80]
    omega
  have hm : (at80 j r).val%4=r.val%4 := by
    dsimp only [at80]
    omega
  have hz:=(carryOriginalPhase (at80 j r).val _ _ _ _).mp (h (at80 j r))
  simpa only [ht,hm] using hz

private theorem first_coefficients (B : Branches) (j : Epoch) (r : Fin 80) :
    patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j r) =
      if r.val=25 then 8
      else if r.val=26 then 17
      else if r.val=27 then 14
      else if r.val=45 then 4+5*(B j).val
      else carryDonorHead r.val := by
  have hz:=carryZeroColumnAt j r
  change donorColumn 0 (at80 j r)=carryDonorHead r.val at hz
  simp [patchedColumn,carryPhaseAt,carryEpochAt,hz]

private theorem donor_at (j : Epoch) (r : Fin 80) :
    donorProfile 0 (at80 j r)=donorPort 0 r.val :=
  carryDonorAt j r

private theorem first_port_values (j : Epoch) :
    donorProfile 0 (at80 j ⟨25,by omega⟩)=(⟨0,0,0⟩ : Port) ∧
    donorProfile 0 (at80 j ⟨27,by omega⟩)=(⟨0,1,0⟩ : Port) ∧
    donorProfile 0 (at80 j ⟨28,by omega⟩)=(⟨1,0,0⟩ : Port) ∧
    donorProfile 0 (at80 j ⟨29,by omega⟩)=(⟨0,1,0⟩ : Port) ∧
    donorProfile 0 (at80 j ⟨31,by omega⟩)=(⟨1,0,0⟩ : Port) ∧
    donorProfile 0 (at80 j ⟨43,by omega⟩)=(⟨0,1,0⟩ : Port) := by
  have v6 : (⟨6,by omega⟩ : Fin 20).val=6 := rfl
  have v7 : (⟨7,by omega⟩ : Fin 20).val=7 := rfl
  have v10 : (⟨10,by omega⟩ : Fin 20).val=10 := rfl
  simp only [donor_at]
  refine ⟨?_,?_,carryPort28,?_,?_,?_⟩
  · simpa [firstBlockData,firstHeadLo1,firstHeadHi1,v6,v7,v10] using
      (carryPorts (⟨6,by omega⟩ : Fin 20)).1
  · simpa [firstBlockData,firstHeadLo3,firstHeadHi3,v6,v7,v10] using
      (carryPorts (⟨6,by omega⟩ : Fin 20)).2.2
  · simpa [firstBlockData,firstHeadLo1,firstHeadHi1,v6,v7,v10] using
      (carryPorts (⟨7,by omega⟩ : Fin 20)).1
  · simpa [firstBlockData,firstHeadLo3,firstHeadHi3,v6,v7,v10] using
      (carryPorts (⟨7,by omega⟩ : Fin 20)).2.2
  · simpa [firstBlockData,firstHeadLo3,firstHeadHi3,v6,v7,v10] using
      (carryPorts (⟨10,by omega⟩ : Fin 20)).2.2

private theorem first_values (B : Branches) (j : Epoch) :
    patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j ⟨24,by omega⟩)=14 ∧
    patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j ⟨25,by omega⟩)=8 ∧
    patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j ⟨26,by omega⟩)=17 ∧
    patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j ⟨27,by omega⟩)=14 ∧
    patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j ⟨28,by omega⟩)=9 ∧
    patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j ⟨29,by omega⟩)=17 ∧
    patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j ⟨30,by omega⟩)=15 ∧
    patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j ⟨31,by omega⟩)=8 ∧
    patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j ⟨32,by omega⟩)=18 ∧
    patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j ⟨33,by omega⟩)=10 ∧
    patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j ⟨42,by omega⟩)=4 ∧
    patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j ⟨43,by omega⟩)=11 ∧
    patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j ⟨44,by omega⟩)=3 ∧
    patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j ⟨45,by omega⟩)=4+5*(B j).val := by
  have k5 : (⟨5,by omega⟩ : Fin 20).val=5 := rfl
  have k6 : (⟨6,by omega⟩ : Fin 20).val=6 := rfl
  have k7 : (⟨7,by omega⟩ : Fin 20).val=7 := rfl
  have k8 : (⟨8,by omega⟩ : Fin 20).val=8 := rfl
  have k10 : (⟨10,by omega⟩ : Fin 20).val=10 := rfl
  have h24 : carryDonorHead 24=14 := by
    simpa [firstBlockData,firstHeadW,k5,k6,k7,k8,k10] using
      (carryHeads (⟨5,by omega⟩ : Fin 20)).2.2.2
  have h28 : carryDonorHead 28=9 := by
    simpa [firstBlockData,firstHeadW,k5,k6,k7,k8,k10] using
      (carryHeads (⟨6,by omega⟩ : Fin 20)).2.2.2
  have h29 : carryDonorHead 29=17 := by
    simpa [firstBlockData,firstHeadX,k5,k6,k7,k8,k10] using
      (carryHeads (⟨7,by omega⟩ : Fin 20)).1
  have h30 : carryDonorHead 30=15 := by
    simpa [firstBlockData,firstHeadY,k5,k6,k7,k8,k10] using
      (carryHeads (⟨7,by omega⟩ : Fin 20)).2.1
  have h31 : carryDonorHead 31=8 := by
    simpa [firstBlockData,firstHeadZ,k5,k6,k7,k8,k10] using
      (carryHeads (⟨7,by omega⟩ : Fin 20)).2.2.1
  have h32 : carryDonorHead 32=18 := by
    simpa [firstBlockData,firstHeadW,k5,k6,k7,k8,k10] using
      (carryHeads (⟨7,by omega⟩ : Fin 20)).2.2.2
  have h33 : carryDonorHead 33=10 := by
    simpa [firstBlockData,firstHeadX,k5,k6,k7,k8,k10] using
      (carryHeads (⟨8,by omega⟩ : Fin 20)).1
  have h42 : carryDonorHead 42=4 := by
    simpa [firstBlockData,firstHeadY,k5,k6,k7,k8,k10] using
      (carryHeads (⟨10,by omega⟩ : Fin 20)).2.1
  have h43 : carryDonorHead 43=11 := by
    simpa [firstBlockData,firstHeadZ,k5,k6,k7,k8,k10] using
      (carryHeads (⟨10,by omega⟩ : Fin 20)).2.2.1
  have h44 : carryDonorHead 44=3 := by
    simpa [firstBlockData,firstHeadW,k5,k6,k7,k8,k10] using
      (carryHeads (⟨10,by omega⟩ : Fin 20)).2.2.2
  have v24 : (⟨24,by omega⟩ : Fin 80).val=24 := rfl
  have v25 : (⟨25,by omega⟩ : Fin 80).val=25 := rfl
  have v26 : (⟨26,by omega⟩ : Fin 80).val=26 := rfl
  have v27 : (⟨27,by omega⟩ : Fin 80).val=27 := rfl
  have v28 : (⟨28,by omega⟩ : Fin 80).val=28 := rfl
  have v29 : (⟨29,by omega⟩ : Fin 80).val=29 := rfl
  have v30 : (⟨30,by omega⟩ : Fin 80).val=30 := rfl
  have v31 : (⟨31,by omega⟩ : Fin 80).val=31 := rfl
  have v32 : (⟨32,by omega⟩ : Fin 80).val=32 := rfl
  have v33 : (⟨33,by omega⟩ : Fin 80).val=33 := rfl
  have v42 : (⟨42,by omega⟩ : Fin 80).val=42 := rfl
  have v43 : (⟨43,by omega⟩ : Fin 80).val=43 := rfl
  have v44 : (⟨44,by omega⟩ : Fin 80).val=44 := rfl
  have v45 : (⟨45,by omega⟩ : Fin 80).val=45 := rfl
  simp [first_coefficients,v24,v25,v26,v27,v28,v29,v30,v31,v32,v33,v42,v43,v44,v45,
    h24,h28,h29,h30,h31,h32,h33,h42,h43,h44]

/-- Necessary first-target fields for the actual two-Link chain. The
high and delay bounds used at the deleting seams belong to the supplied
final target q, not to an assumed selected continuation. -/
theorem patched_second_first_carries
    (B : Branches) (p q : Profile) (x : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hq : ∀ i : Time, Valid i.val (q i)) :
    ∀ j : Epoch,
      p (at80 j ⟨26,by omega⟩)=(⟨1,0,7⟩ : Port) ∧
      p (at80 j ⟨32,by omega⟩)=(⟨1,0,2⟩ : Port) ∧
      (B j=1 → p (at80 j ⟨44,by omega⟩)=(⟨0,0,6⟩ : Port)) := by
  intro j
  rcases first_values B j with ⟨c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c42,c43,c44,c45⟩
  rcases first_port_values j with ⟨s25,s27,s28,s29,s31,s43⟩
  have hphase24 : ((⟨24,by omega⟩ : Fin 80).val%4)=0 := by
    change (24 : Nat) % 4 = 0
    decide +kernel
  have hphase25 : ((⟨25,by omega⟩ : Fin 80).val%4)=1 := by
    change (25 : Nat) % 4 = 1
    decide +kernel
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
  have hphase42 : ((⟨42,by omega⟩ : Fin 80).val%4)=2 := by
    change (42 : Nat) % 4 = 2
    decide +kernel
  have hphase43 : ((⟨43,by omega⟩ : Fin 80).val%4)=3 := by
    change (43 : Nat) % 4 = 3
    decide +kernel
  have hphase44 : ((⟨44,by omega⟩ : Fin 80).val%4)=0 := by
    change (44 : Nat) % 4 = 0
    decide +kernel
  have f24:=link_at _ _ _ hfirst j ⟨24,by omega⟩ ⟨25,by omega⟩ (by rfl)
  simp only [hphase24] at f24
  simp only [c24,c25] at f24
  have f25:=link_at _ _ _ hfirst j ⟨25,by omega⟩ ⟨26,by omega⟩ (by rfl)
  simp only [hphase25] at f25
  simp only [c25,c26,s25] at f25
  have f26:=link_at _ _ _ hfirst j ⟨26,by omega⟩ ⟨27,by omega⟩ (by rfl)
  simp only [hphase26] at f26
  simp only [c26,c27] at f26
  have f27:=link_at _ _ _ hfirst j ⟨27,by omega⟩ ⟨28,by omega⟩ (by rfl)
  simp only [hphase27] at f27
  simp only [c27,c28,s27] at f27
  have f28:=link_at _ _ _ hfirst j ⟨28,by omega⟩ ⟨29,by omega⟩ (by rfl)
  simp only [hphase28] at f28
  simp only [c28,c29,s28] at f28
  have f29:=link_at _ _ _ hfirst j ⟨29,by omega⟩ ⟨30,by omega⟩ (by rfl)
  simp only [hphase29] at f29
  simp only [c29,c30,s29] at f29
  have f30:=link_at _ _ _ hfirst j ⟨30,by omega⟩ ⟨31,by omega⟩ (by rfl)
  simp only [hphase30] at f30
  simp only [c30,c31] at f30
  have f31:=link_at _ _ _ hfirst j ⟨31,by omega⟩ ⟨32,by omega⟩ (by rfl)
  simp only [hphase31] at f31
  simp only [c31,c32,s31] at f31
  have f32:=link_at _ _ _ hfirst j ⟨32,by omega⟩ ⟨33,by omega⟩ (by rfl)
  simp only [hphase32] at f32
  simp only [c32,c33] at f32
  have f42:=link_at _ _ _ hfirst j ⟨42,by omega⟩ ⟨43,by omega⟩ (by rfl)
  simp only [hphase42] at f42
  simp only [c42,c43] at f42
  have f43:=link_at _ _ _ hfirst j ⟨43,by omega⟩ ⟨44,by omega⟩ (by rfl)
  simp only [hphase43] at f43
  simp only [c43,c44,s43] at f43
  have g24:=link_at _ _ _ hsecond j ⟨24,by omega⟩ ⟨25,by omega⟩ (by rfl)
  simp only [hphase24] at g24
  have g25:=link_at _ _ _ hsecond j ⟨25,by omega⟩ ⟨26,by omega⟩ (by rfl)
  simp only [hphase25] at g25
  have g26:=link_at _ _ _ hsecond j ⟨26,by omega⟩ ⟨27,by omega⟩ (by rfl)
  simp only [hphase26] at g26
  have g27:=link_at _ _ _ hsecond j ⟨27,by omega⟩ ⟨28,by omega⟩ (by rfl)
  simp only [hphase27] at g27
  have g28:=link_at _ _ _ hsecond j ⟨28,by omega⟩ ⟨29,by omega⟩ (by rfl)
  simp only [hphase28] at g28
  have g29:=link_at _ _ _ hsecond j ⟨29,by omega⟩ ⟨30,by omega⟩ (by rfl)
  simp only [hphase29] at g29
  have g30:=link_at _ _ _ hsecond j ⟨30,by omega⟩ ⟨31,by omega⟩ (by rfl)
  simp only [hphase30] at g30
  have g31:=link_at _ _ _ hsecond j ⟨31,by omega⟩ ⟨32,by omega⟩ (by rfl)
  simp only [hphase31] at g31
  have g32:=link_at _ _ _ hsecond j ⟨32,by omega⟩ ⟨33,by omega⟩ (by rfl)
  simp only [hphase32] at g32
  have g42:=link_at _ _ _ hsecond j ⟨42,by omega⟩ ⟨43,by omega⟩ (by rfl)
  simp only [hphase42] at g42
  have g43:=link_at _ _ _ hsecond j ⟨43,by omega⟩ ⟨44,by omega⟩ (by rfl)
  simp only [hphase43] at g43
  have g44:=link_at _ _ _ hsecond j ⟨44,by omega⟩ ⟨45,by omega⟩ (by rfl)
  simp only [hphase44] at g44
  refine ⟨?_,?_,?_⟩
  · exact local_target26
      (f24 := f24)
      (f25 := f25)
      (f26 := f26)
      (f27 := f27)
      (f28 := f28)
      (h24 := g24)
      (h25 := g25)
      (h26 := g26)
      (h27 := g27)
      (h28 := g28)
      (v24h := (hq (at80 j ⟨24,by omega⟩)).2.1) (v24d := (hq (at80 j ⟨24,by omega⟩)).2.2.1)
      (v25 := (hq (at80 j ⟨25,by omega⟩)).2.1)
      (v26 := (hq (at80 j ⟨26,by omega⟩)).2.1)
      (v27 := (hq (at80 j ⟨27,by omega⟩)).2.1)
      (v28 := (hq (at80 j ⟨28,by omega⟩)).2.1)
  · exact local_target32
      (f28 := f28)
      (f29 := f29)
      (f30 := f30)
      (f31 := f31)
      (f32 := f32)
      (h28 := g28)
      (h29 := g29)
      (h30 := g30)
      (h31 := g31)
      (h32 := g32)
      (v28h := (hq (at80 j ⟨28,by omega⟩)).2.1) (v28d := (hq (at80 j ⟨28,by omega⟩)).2.2.1)
      (v29 := (hq (at80 j ⟨29,by omega⟩)).2.1)
      (v30 := (hq (at80 j ⟨30,by omega⟩)).2.1)
      (v31 := (hq (at80 j ⟨31,by omega⟩)).2.1)
      (v32 := (hq (at80 j ⟨32,by omega⟩)).2.1)
  · intro hB
    have c45' : patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j ⟨45,by omega⟩)=9 := by
      simpa [hB] using c45
    have f44:=link_at _ _ _ hfirst j ⟨44,by omega⟩ ⟨45,by omega⟩ (by rfl)
    simp only [hphase44] at f44
    simp only [c44,c45'] at f44
    exact local_target44 (f42 := f42) (f43 := f43) (f44 := f44)
      (h42 := g42) (h43 := g43) (h44 := g44)
      (v43 := (hq (at80 j ⟨43,by omega⟩)).2.1) (v44 := (hq (at80 j ⟨44,by omega⟩)).2.1)

/-- A third SAME Link supplies the required final target validity. -/
theorem patched_third_first_carries
    (B : Branches) (p q r : Profile) (x y : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r) :
    ∀ j : Epoch,
      p (at80 j ⟨26,by omega⟩)=(⟨1,0,7⟩ : Port) ∧
      p (at80 j ⟨32,by omega⟩)=(⟨1,0,2⟩ : Port) ∧
      (B j=1 → p (at80 j ⟨44,by omega⟩)=(⟨0,0,6⟩ : Port)) :=
  patched_second_first_carries B p q x hfirst hsecond (fun i => (hthird i).1)

/-- Universal first-target restrictions for any actual three-Link chain
from the unchanged donor. The supplied first profile is retained. -/
theorem donor_three_links_first_carries
    (x y z : Column) (p q r : Profile)
    (h0 : Link (donorProfile 0) x p)
    (h1 : Link p y q) (h2 : Link q z r) :
    ∃ B : Branches,
      x=patchedColumn (fun _ => 1) B (donorColumn 0) ∧
      patchedProfile (fun _ => 1) B p=p ∧
      ∀ j : Epoch,
        p (at80 j ⟨26,by omega⟩)=(⟨1,0,7⟩ : Port) ∧
        p (at80 j ⟨32,by omega⟩)=(⟨1,0,2⟩ : Port) ∧
        (B j=1 → p (at80 j ⟨44,by omega⟩)=(⟨0,0,6⟩ : Port)) := by
  obtain ⟨B,hx,hp⟩:=donor_three_links_first_column x y z p q r h0 h1 h2
  have hf : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p := by
    simpa only [hx] using h0
  exact ⟨B,hx,hp,patched_third_first_carries B p q r y z hf h1 h2⟩

#print axioms patched_second_first_carries
#print axioms patched_third_first_carries
#print axioms donor_three_links_first_carries
end Rec0Rotation.CompactDonorFirstCarryRestrictions

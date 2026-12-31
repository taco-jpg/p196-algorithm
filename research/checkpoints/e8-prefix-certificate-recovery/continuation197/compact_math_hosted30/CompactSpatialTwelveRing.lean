import CompactRootPredecessor
import Lean.PrivateName

/-! Literal twelve-time, four-spatial-column ring for ORIGINAL Step.
Historical CSV cycle0 rows occur at phases5,9,1. No census is rerun.
A cyclic Link ring supplies neither a finite center nor a donor edge. -/
namespace Rec0Rotation.CompactSpatialTwelveRing
open W20Spatial W20ScalarT240
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "twelveRingStepPhase" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.step_phase))

abbrev Phase12 := Fin 12
abbrev Site4 := Fin 4
def nextSite (j : Site4) : Site4 := ⟨(j.val+1)%4,by omega⟩
def prevSite (j : Site4) : Site4 := ⟨(j.val+3)%4,by omega⟩
def nextPhase (t : Phase12) : Phase12 := ⟨(t.val+1)%12,by omega⟩
def row4 (a b c d : Nat) (j : Site4) : Nat :=
  match j.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d
def ringRow (t : Phase12) : Site4 → Nat :=
  match t.val with
  | 0 => row4 4 4 12 12
  | 1 => row4 8 7 6 7
  | 2 => row4 16 14 12 14
  | 3 => row4 12 12 8 8
  | 4 => row4 5 5 17 17
  | 5 => row4 10 13 16 13
  | 6 => row4 2 8 14 8
  | 7 => row4 10 10 13 13
  | 8 => row4 2 2 8 8
  | 9 => row4 4 10 16 10
  | 10 => row4 10 1 14 1
  | _ => row4 2 2 6 6
def ringCarry (t : Phase12) (j : Site4) : Nat :=
  if 10 ≤ ringRow t j then 1 else 0
def ringPort (t : Phase12) (j : Site4) : Port :=
  ⟨ringCarry t (prevSite j),ringCarry t j,
    if t.val%4=0 then (ringRow t j+ringCarry t (prevSite j))%10
    else if t.val%4=2 then (ringRow t (prevSite j)+ringCarry t j)%10
    else 0⟩
def ringColumn (j : Site4) : Column :=
  fun i => ringRow ⟨i.val%12,by omega⟩ j
def ringProfile (j : Site4) : Profile :=
  fun i => ringPort ⟨i.val%12,by omega⟩ j
def mirrorSite (t : Phase12) (j : Site4) : Site4 :=
  ⟨((if t.val%4=0 ∨ t.val%4=3 then 1 else 0)+4-j.val)%4,by omega⟩

private theorem finite_ring_steps :
    ∀ t : Phase12, ∀ j : Site4,
      Step t.val (ringPort t j) (ringRow t j)
        (ringRow (nextPhase t) j) (ringPort t (nextSite j)) := by
  unfold Step Valid Legal Emit W20Spatial.Bind
  decide +kernel

/-- Actual temporal239→0, local11→0 and spatial3→0 seams. -/
theorem ring_links (j : Site4) :
    Link (ringProfile j) (ringColumn j) (ringProfile (nextSite j)) := by
  intro i
  let t : Phase12 := ⟨i.val%12,by omega⟩
  have hs := finite_ring_steps t j
  have hs' := (twelveRingStepPhase t.val (ringPort t j)
    (ringPort t (nextSite j)) (ringRow t j)
    (ringRow (nextPhase t) j)).mp hs
  have hm : (i.val%12)%4=i.val%4 := by omega
  have hn : ((i.val+1)%240)%12=(i.val%12+1)%12 := by omega
  apply (twelveRingStepPhase i.val _ _ _ _).mpr
  simpa only [ringProfile,ringColumn,W20Spatial.tick,t,nextPhase,hm,hn] using hs'

theorem ring_lap_values :
    ringColumn 0 (0 : Time)=4 ∧ ringColumn 0 (80 : Time)=2 ∧
    ringColumn 0 (160 : Time)=5 ∧
    ringProfile 0 (0 : Time)=⟨1,0,5⟩ ∧
    ringProfile 0 (80 : Time)=⟨0,0,2⟩ ∧
    ringProfile 0 (160 : Time)=⟨1,0,6⟩ := by
  decide +kernel

theorem ring_spatial_reflection :
    ∀ t : Phase12, ∀ j : Site4,
      ringRow t j = ringRow t (mirrorSite t j) := by
  decide +kernel

/-- Only retained coefficient rows, not historical bigint controls. -/
theorem ring_original_epoch_rows :
    ∀ j : Site4,
      ringRow 5 j=row4 10 13 16 13 j ∧
      ringRow 9 j=row4 4 10 16 10 j ∧
      ringRow 1 j=row4 8 7 6 7 j := by
  decide +kernel

#print axioms ring_links
#print axioms ring_lap_values
#print axioms ring_spatial_reflection
#print axioms ring_original_epoch_rows
end Rec0Rotation.CompactSpatialTwelveRing

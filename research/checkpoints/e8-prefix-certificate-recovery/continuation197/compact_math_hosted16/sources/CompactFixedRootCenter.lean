import CompactCheck

/-! A literal four-phase inner core for the fixed mixed root.
Only original compactStep and compactOK are used. The external port profile
is explicit; identifying an outer donor bridge remains a separate obligation. -/
namespace Rec0Rotation.CompactFixedRootCenter
open Agent120.Neutral LatticeBand P8UniversalPump

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def rootPort (t : Nat) : W20Spatial.Port :=
  match t%4 with
  | 0 => { lo := 1, hi := 0, delay := 1 }
  | 1 => { lo := 0, hi := 1, delay := 0 }
  | 2 => { lo := 1, hi := 0, delay := 9 }
  | _ => { lo := 0, hi := 1, delay := 0 }

def centerRow (t : Nat) : List Nat :=
  match t%4 with
  | 0 => [0,9,16,9,0]
  | 1 => [10,6,6,10]
  | 2 => [0,13,13,0]
  | _ => [10,4,8,4,10]

private theorem four_steps :
    ∀ i : Fin 4,
      compactOK i.val (rootPort i.val) (centerRow i.val) = true ∧
      compactStep i.val (rootPort i.val) (centerRow i.val) =
        centerRow (i.val+1) := by
  decide +kernel

/-- The literal inner rows satisfy every original normalization exit,
deletion guard and successor equation under the stated root ports. -/
theorem root_center_step (t : Nat) :
    compactOK t (rootPort t) (centerRow t) = true ∧
    compactStep t (rootPort t) (centerRow t) = centerRow (t+1) := by
  have h := four_steps ⟨t%4, by omega⟩
  have htwo : (t%4)%2 = t%2 := by omega
  have hnext : (t%4+1)%4 = (t+1)%4 := by omega
  simpa only [compactOK, compactStep, rootPort, centerRow,
    Nat.mod_mod, htwo, hnext] using h

/-- Exact period four for both the supplied coefficients and their ports.
This does not identify the root ports with the original donor ports. -/
theorem root_center_period (t : Nat) :
    centerRow (t+4) = centerRow t ∧ rootPort (t+4) = rootPort t := by
  have he : (t+4)%4 = t%4 := by omega
  constructor
  · unfold centerRow
    rw [he]
  · unfold rootPort
    rw [he]

#print axioms root_center_step
#print axioms root_center_period
end Rec0Rotation.CompactFixedRootCenter

import P196.NeutralNineCap.EightBulkLocalColumns

/-! A phase-zero restriction on the SAME physical cap's first two cells.
The second-cell8,8 observation with first low inlet0 forces the original
head transition0,10 and the next second-cell low inlet1. Both carry scans
are those of the complete accepted rows; no independent inlet, D13
realization, hidden period, or all-row head premise is introduced.

EightBulkLocalColumns is an explicitly pending source dependency.
No claim of compilation or physical-cap exclusion is made here. -/
namespace NeutralNineCap.EightBulkMixedColumnBoundary

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingMixedBoundaryEdge" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.periodic_edge))
macro "existingMixedBoundaryWidth" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.periodic_width))
macro "existingMixedBoundaryPorts" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.port_facts))
macro "existingMixedBoundarySchedule" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.schedule_table))
macro "existingMixedBoundaryAppendGet" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.append_get_right))
macro "existingMixedBoundaryLowSucc" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.low_succ))
macro "existingMixedBoundaryHighSucc" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.high_succ))
macro "existingMixedBoundaryLowBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.low_bound))
macro "existingMixedBoundaryHighBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.high_bound))

/-- Cell0 is the cap head; cell1 is its second cell in the SAME row. -/
def capCell (k : Nat) (R : Nat → List Nat) (i j : Nat) : Nat :=
  (periodicRow (304*k) R i).getD j 0

/-- Actual forward carry immediately before the second cap cell. -/
def secondLow (k : Nat) (R : Nat → List Nat) (i : Nat) : Nat :=
  lowAt (fullRow k R i) (rightFrameAt i).lowIn 9

private theorem cap_cell_readout (k : Nat) (R : Nat → List Nat) (i j : Nat) :
    cell (fullRow k R i) (8+j)=capCell k R i j := by
  have h := existingMixedBoundaryAppendGet (word i) (periodicRow (304*k) R i) j
  have hw : (word i).length=8 := (existingMixedBoundaryPorts i).1
  simpa only [hw,cell,fullRow,capCell] using h

private theorem crop_zero :
    (rightFrameAt 0).targetLeft.length=0 := by
  have hs := (existingMixedBoundarySchedule (show Fin 304 from ⟨0,by decide⟩)).2.1
  have hb := (existingMixedBoundarySchedule (show Fin 304 from ⟨0,by decide⟩)).2.2.2
  change (0:Nat)=(0+(tableFrame 0).targetLeft.length)%8 at hs
  change (tableFrame 0).targetLeft.length<2 at hb
  have hz : (tableFrame 0).targetLeft.length=0 := by omega
  simpa only [rightFrameAt,PeriodicCapGluing.rightFrame,List.length_replicate] using hz

private theorem first_word_low (k : Nat) (R : Nat → List Nat) :
    lowAt (fullRow k R 0) (rightFrameAt 0).lowIn 8=1 := by
  have h := ((existingMixedBoundaryPorts 0).2.2.2.2.1
    (show Fin 2 from ⟨1,by decide⟩)).1
  change exitCarry (word 0) 1=1
  exact h

private theorem last_word_cell (k : Nat) (R : Nat → List Nat) :
    cell (fullRow k R 0) 7=9 := by
  rfl

/-- The physical two-row implication. Width2 is included: the reverse
carry after the second cell may be the original exterior bit. -/
theorem double_second_eight_forces_head_and_low (k : Nat)
    (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hwidth : 2<=(R 0).length)
    (hy0 : capCell k R 0 1=8) (hy1 : capCell k R 1 1=8)
    (hl0 : secondLow k R 0=0) :
    capCell k R 0 0=0 ∧ capCell k R 1 0=10 ∧ secondLow k R 1=1 := by
  have hedge (i : Nat) : Accept (rightFrameAt i)
      (fullRow k R i) (fullRow k R (i+1)) :=
    existingMixedBoundaryEdge k R hk h i
  have hlen (i : Nat) : 10<=(fullRow k R i).length := by
    have hw : (word i).length=8 := (existingMixedBoundaryPorts i).1
    have hr := existingMixedBoundaryWidth k R hk h i
    simp only [fullRow,List.length_append,hw,hr]
    omega
  have hhi : (rightFrameAt 0).highIn<=1 := by
    exact (N76UniformCapGluing.table_shape 0 (by decide)).highIn

  have hb := existingMixedBoundaryHighBound (fullRow k R 0) (hedge 0).1
    (rightFrameAt 0).highIn 10 hhi
  have hycell : cell (fullRow k R 0) 9=8 := by
    exact (cap_cell_readout k R 0 1).trans hy0
  have hhigh9 := existingMixedBoundaryHighSucc (fullRow k R 0)
    (rightFrameAt 0).highIn 9 (by have hh := hlen 0; omega)
  change highAt (fullRow k R 0) (rightFrameAt 0).highIn 9=
    (cell (fullRow k R 0) 9+
      highAt (fullRow k R 0) (rightFrameAt 0).highIn 10)/10 at hhigh9
  have hcarry9 : highAt (fullRow k R 0) (rightFrameAt 0).highIn 9=0 := by
    rw [hycell] at hhigh9
    omega

  have hstep9 := right_cap_interior_step 0 9 (fullRow k R 0) (fullRow k R 1)
    (hedge 0) (by decide) (by have hh := hlen 0; omega)
    (by rw [crop_zero]; omega)
    (by rw [crop_zero]; have hh := hlen 1; omega)
  have hsecond :
      cell (fullRow k R 1) 9=
        (cell (fullRow k R 0) 9+secondLow k R 0)%10+
        (cell (fullRow k R 0) 8+
          highAt (fullRow k R 0) (rightFrameAt 0).highIn 9)%10 := by
    simpa only [crop_zero,Nat.sub_zero,Nat.zero_mod,ite_true,cell,secondLow] using hstep9
  rw [cap_cell_readout k R 1 1,cap_cell_readout k R 0 1,
    cap_cell_readout k R 0 0,hy0,hy1,hl0,hcarry9] at hsecond
  have hrem : capCell k R 0 0%10=0 := by omega

  have hlow9 := existingMixedBoundaryLowSucc (fullRow k R 0)
    (rightFrameAt 0).lowIn 8 (by have hh := hlen 0; omega)
  change secondLow k R 0=
    (cell (fullRow k R 0) 8+lowAt (fullRow k R 0) (rightFrameAt 0).lowIn 8)/10 at hlow9
  rw [hl0,cap_cell_readout k R 0 0,first_word_low k R] at hlow9
  have hx0 : capCell k R 0 0=0 := by omega

  have hhigh8 := existingMixedBoundaryHighSucc (fullRow k R 0)
    (rightFrameAt 0).highIn 8 (by have hh := hlen 0; omega)
  rw [cap_cell_readout k R 0 0,hx0,hcarry9] at hhigh8
  have hcarry8 : highAt (fullRow k R 0) (rightFrameAt 0).highIn 8=0 := by
    omega
  have hstep8 := right_cap_interior_step 0 8 (fullRow k R 0) (fullRow k R 1)
    (hedge 0) (by decide) (by have hh := hlen 0; omega)
    (by rw [crop_zero]; omega)
    (by rw [crop_zero]; have hh := hlen 1; omega)
  have hhead :
      cell (fullRow k R 1) 8=
        (cell (fullRow k R 0) 8+lowAt (fullRow k R 0) (rightFrameAt 0).lowIn 8)%10+
        (cell (fullRow k R 0) 7+highAt (fullRow k R 0) (rightFrameAt 0).highIn 8)%10 := by
    simpa only [crop_zero,Nat.sub_zero,Nat.zero_mod,ite_true,cell] using hstep8
  rw [cap_cell_readout k R 1 0,cap_cell_readout k R 0 0,hx0,
    first_word_low k R,last_word_cell k R,hcarry8] at hhead
  have hx1 : capCell k R 1 0=10 := by omega

  have hlowbound := existingMixedBoundaryLowBound (fullRow k R 1) (hedge 1).1
    (rightFrameAt 1).lowIn 8 (show (rightFrameAt 1).lowIn<=1 from low_in_le 1)
  have hlow := existingMixedBoundaryLowSucc (fullRow k R 1)
    (rightFrameAt 1).lowIn 8 (by have hh := hlen 1; omega)
  change secondLow k R 1=
    (cell (fullRow k R 1) 8+lowAt (fullRow k R 1) (rightFrameAt 1).lowIn 8)/10 at hlow
  rw [cap_cell_readout k R 1 0,hx1] at hlow
  have hl1 : secondLow k R 1=1 := by omega
  exact ⟨hx0,hx1,hl1⟩

/-- This excludes only the stated phase-zero mixed-coordinate prefix.
It is not an exclusion of the D13 relaxation cycle in its own model. -/
theorem no_double_second_eight_two_zero_lows (k : Nat)
    (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hwidth : 2<=(R 0).length)
    (hy0 : capCell k R 0 1=8) (hy1 : capCell k R 1 1=8)
    (hl0 : secondLow k R 0=0) (hl1 : secondLow k R 1=0) : False := by
  have hc := double_second_eight_forces_head_and_low k R hk h hwidth hy0 hy1 hl0
  omega

#print axioms double_second_eight_forces_head_and_low
#print axioms no_double_second_eight_two_zero_lows

end NeutralNineCap.EightBulkMixedColumnBoundary

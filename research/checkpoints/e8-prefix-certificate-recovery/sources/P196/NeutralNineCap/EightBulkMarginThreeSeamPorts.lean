import P196.NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions
import P196.NeutralNineCap.EightBulkLeftBoundaryCropClock

/-!
SOURCE ONLY, UNCOMPILED.
The same left crop seam and accepted first-cap range clamp the next
phase-seven low scan to zero. A supplied actual nine at raw index twelve,
with output eighteen at target eleven, then fixes the parity relation
between the first three phase-eight cap cells. Every scan below belongs
to the same complete return. Width five allows current index twelve
and its successor scan thirteen. No interval occurrence is supplied.
-/
namespace NeutralNineCap.EightBulkMarginThreeSeamPorts

open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkPhaseSevenLeftCropSeam
open NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions
open NeutralNineCap.EightBulkLeftBoundaryCropClock

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingMarginThreeHeadEquations" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions
    `NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions.actual_head_equations))
macro "existingMarginThreeSevenCell" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions
    `NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions.phase_seven_cell))
macro "existingMarginThreeLowBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.low_bound))

/-- No interval premise is needed for this further actual seam clamp. -/
theorem returning_phase_seven_second_cap_port_clamp
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 2≤(R 0).length) :
    1≤cell (fullRow k R 7) 9 ∧
      cell (fullRow k R 7) 9≤8 ∧
      lowAt (fullRow k R 7) (rightFrameAt 7).lowIn 10=0 ∧
      cell (fullRow k R 8) 8=
        2*cell (fullRow k R 7) 9+1+
          highAt (fullRow k R 7) (rightFrameAt 7).highIn 10 := by
  let A := fun u j => cell (fullRow k R u) j
  let L := fun u j => lowAt (fullRow k R u) (rightFrameAt u).lowIn j
  let H := fun u j => highAt (fullRow k R u) (rightFrameAt u).highIn j
  have head := existingMarginThreeHeadEquations k R hk h hw
  change 1≤A 7 9 ∧ A 7 9≤9 ∧ A 7 9+H 7 10≤9 ∧
    A 8 8=(A 7 9+1)%10+(A 7 9+H 7 10)%10 at head
  rcases head with ⟨ypos,yle,yh,edge⟩
  have range := (returning_phase_eight_first_cap_range k R hk h (by omega)).1
  change A 8 8≤7 ∨ (10≤A 8 8 ∧ A 8 8≤16) at range
  have y8 : A 7 9≤8 := by
    by_contra large
    have nine : A 7 9=9 := by omega
    have zero : H 7 10=0 := by omega
    rw [nine,zero] at edge
    omega
  have clamp := returning_phase_six_zero_first_cap k R hk h (by omega)
  have first7 : A 7 8=10 := clamp.2.1
  have low7 : L 7 8=0 := rfl
  have next_low := existingSeamHeadLowSucc (fullRow k R 7)
    (rightFrameAt 7).lowIn 8
    (by rw [existingSeamHeadLength k R hk h]; omega)
  change L 7 9=(A 7 8+L 7 8)/10 at next_low
  rw [first7,low7] at next_low
  have next_low_one : L 7 9=1 := next_low
  have low10 := existingSeamHeadLowSucc (fullRow k R 7)
    (rightFrameAt 7).lowIn 9
    (by rw [existingSeamHeadLength k R hk h]; omega)
  change L 7 10=(A 7 9+L 7 9)/10 at low10
  rw [next_low_one] at low10
  have low_zero : L 7 10=0 := by omega
  have ysmall : A 7 9+1<10 := by omega
  have yhsmall : A 7 9+H 7 10<10 := by omega
  rw [Nat.mod_eq_of_lt ysmall,Nat.mod_eq_of_lt yhsmall] at edge
  exact ⟨ypos,y8,low_zero,by omega⟩

/-- The two displayed bits are the same actual scan, not new parameters. -/
theorem returning_phase_eight_three_cell_correlated_ports
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 5≤(R 0).length)
    (hnine : cell (fullRow k R 7) 12=9)
    (hnext : cell (fullRow k R 8) 11=18) :
    1≤cell (fullRow k R 7) 9 ∧
      cell (fullRow k R 7) 9≤8 ∧
      highAt (fullRow k R 7) (rightFrameAt 7).highIn 10≤1 ∧
      lowAt (fullRow k R 7) (rightFrameAt 7).lowIn 10=0 ∧
      highAt (fullRow k R 7) (rightFrameAt 7).highIn 11=0 ∧
      lowAt (fullRow k R 7) (rightFrameAt 7).lowIn 11=
        highAt (fullRow k R 7) (rightFrameAt 7).highIn 10 ∧
      cell (fullRow k R 7) 11+
        highAt (fullRow k R 7) (rightFrameAt 7).highIn 10≤9 ∧
      cell (fullRow k R 8) 8=
        2*cell (fullRow k R 7) 9+1+
          highAt (fullRow k R 7) (rightFrameAt 7).highIn 10 ∧
      cell (fullRow k R 8) 9=2*(cell (fullRow k R 7) 10%10) ∧
      cell (fullRow k R 8) 10=
        2*cell (fullRow k R 7) 11+
          highAt (fullRow k R 7) (rightFrameAt 7).highIn 10 := by
  let A := fun u j => cell (fullRow k R u) j
  let L := fun u j => lowAt (fullRow k R u) (rightFrameAt u).lowIn j
  let H := fun u j => highAt (fullRow k R u) (rightFrameAt u).highIn j
  have low_bit (j : Nat) : L 7 j≤1 :=
    existingMarginThreeLowBound (fullRow k R 7)
      (existingSeamHeadEdge k R hk h 7).1 (rightFrameAt 7).lowIn j (by decide)
  have high_bit (j : Nat) : H 7 j≤1 :=
    existingSeamHeadHighBound (fullRow k R 7)
      (existingSeamHeadEdge k R hk h 7).1 (rightFrameAt 7).highIn j
      (existingSeamHeadFrameHigh 7)
  have low_step (j : Nat) (hj : j<8+(R 0).length) :
      L 7 (j+1)=(A 7 j+L 7 j)/10 :=
    existingSeamHeadLowSucc (fullRow k R 7) (rightFrameAt 7).lowIn j
      (by rw [existingSeamHeadLength k R hk h]; exact hj)
  have high_step (j : Nat) (hj : j<8+(R 0).length) :
      H 7 j=(A 7 j+H 7 (j+1))/10 :=
    existingSeamHeadHighSucc (fullRow k R 7) (rightFrameAt 7).highIn j
      (by rw [existingSeamHeadLength k R hk h]; exact hj)
  have head := returning_phase_seven_second_cap_port_clamp k R hk h (by omega)
  change 1≤A 7 9 ∧ A 7 9≤8 ∧ L 7 10=0 ∧
    A 8 8=2*A 7 9+1+H 7 10 at head
  rcases head with ⟨ypos,y8,low10,first⟩
  change A 7 12=9 at hnine
  change A 8 11=18 at hnext
  have output12 := existingMarginThreeSevenCell k R hk h 12 (by decide) (by omega)
  change A 8 11=(A 7 12+L 7 12)%10+(A 7 12+H 7 13)%10 at output12
  rw [hnine,hnext] at output12
  have end_pair : L 7 12=0 ∧ H 7 13=0 := by
    have lb := low_bit 12
    have hb := high_bit 13
    omega
  have high12 : H 7 12=0 := by
    have step := high_step 12 (by omega)
    rw [hnine,end_pair.2] at step
    exact step
  have low11 := low_step 11 (by omega)
  rw [end_pair.1] at low11
  have msmall : A 7 11+L 7 11≤9 := by omega
  have high11 : H 7 11=0 := by
    have step := high_step 11 (by omega)
    rw [high12,Nat.add_zero] at step
    omega
  have low_exit := low_step 10 (by omega)
  rw [low10,Nat.add_zero] at low_exit
  have high_exit := high_step 10 (by omega)
  rw [high11,Nat.add_zero] at high_exit
  have sync : L 7 11=H 7 10 := low_exit.trans high_exit.symm
  have cut_bound : A 7 11+H 7 10≤9 := by omega
  have output10 := existingMarginThreeSevenCell k R hk h 10 (by decide) (by omega)
  change A 8 9=(A 7 10+L 7 10)%10+(A 7 10+H 7 11)%10 at output10
  rw [low10,high11,Nat.add_zero] at output10
  have second : A 8 9=2*(A 7 10%10) := by omega
  have output11 := existingMarginThreeSevenCell k R hk h 11 (by decide) (by omega)
  change A 8 10=(A 7 11+L 7 11)%10+(A 7 11+H 7 12)%10 at output11
  rw [sync,high12,Nat.add_zero] at output11
  have left_small : A 7 11+H 7 10<10 := by omega
  have right_small : A 7 11<10 := by omega
  rw [Nat.mod_eq_of_lt left_small,Nat.mod_eq_of_lt right_small] at output11
  have third : A 8 10=2*A 7 11+H 7 10 := by omega
  exact ⟨ypos,y8,high_bit 10,low10,high11,sync,cut_bound,first,second,third⟩

/-- A supplied actual nine entry excludes every odd middle coefficient. -/
theorem returning_phase_eight_three_cell_parity_of_nine_entry
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 5≤(R 0).length)
    (hnine : cell (fullRow k R 7) 12=9)
    (hnext : cell (fullRow k R 8) 11=18) :
    cell (fullRow k R 8) 9%2=0 ∧
      (cell (fullRow k R 8) 8+cell (fullRow k R 8) 10)%2=1 := by
  rcases returning_phase_eight_three_cell_correlated_ports
    k R hk h hw hnine hnext with
    ⟨_ypos,_y8,_qbit,_low10,_high11,_sync,_bound,first,second,third⟩
  constructor <;> omega

#print axioms returning_phase_seven_second_cap_port_clamp
#print axioms returning_phase_eight_three_cell_correlated_ports
#print axioms returning_phase_eight_three_cell_parity_of_nine_entry
end NeutralNineCap.EightBulkMarginThreeSeamPorts

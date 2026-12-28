import P196.NeutralNineCap.EightBulkPhaseSevenLeftCropSeam

/-!
SOURCE ONLY, UNCOMPILED.
The same actual crop seam forces the early zero/ten first-cap profile.
Its original second-cell recurrences give a positive lower bound at
phase six and then phase eight. A supplied actual phase-seven nine entry
with zero low carry and phase-eight output eighteen additionally forces
an odd first phase-eight cap coefficient. No interval is supplied here.
-/
namespace NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions

open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkPhaseTwoSixLeftBoundaryPorts
open NeutralNineCap.EightBulkPhaseSevenLeftCropSeam

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingSeamHeadEdge" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.periodic_edge))
macro "existingSeamHeadLength" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseTwoSixLeftBoundaryPorts
    `NeutralNineCap.EightBulkPhaseTwoSixLeftBoundaryPorts.full_length))
macro "existingSeamHeadFrameHigh" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.frame_high_bound))
macro "existingSeamHeadCellBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.cell_bound))
macro "existingSeamHeadLowSucc" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.low_succ))
macro "existingSeamHeadHighSucc" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.high_succ))
macro "existingSeamHeadHighBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.high_bound))

private theorem early_second_scalar
    (z c x g q f Y v : Nat)
    (_hc : c≤1) (_hq : q≤1) (_hf : f≤1)
    (_hz : z+c≤9)
    (_hx : x=(z+1)%10+(z+c)%10)
    (_hg : g=(x+q)/10)
    (_hY : Y=x%10+g) (_hYf : Y+f≤9)
    (_hv : v=(Y+1)%10+(Y+f)%10) : 3≤v := by
  have zle : z≤9 := by omega
  have xpos : 1≤x := by
    by_cases nine : z=9
    · have c0 : c=0 := by omega
      omega
    · have z8 : z≤8 := by omega
      omega
  have xle : x≤18 := by omega
  have Ypos : 1≤Y := by
    by_cases small : x<10
    · rw [Nat.mod_eq_of_lt small] at _hY
      omega
    · have large : 10≤x := by omega
      have g1 : g=1 := by omega
      omega
  have Yle : Y≤9 := by omega
  by_cases nine : Y=9
  · have f0 : f=0 := by omega
    have v9 : v=9 := by omega
    omega
  · have Y8 : Y≤8 := by omega
    omega

private theorem uncropped_second
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 2≤(R 0).length) (u : Nat) (hu0 : 3≤u) (hu1 : u≤6) :
    cell (fullRow k R (u+1)) 9=
      if u%2=0 then
        (cell (fullRow k R u) 9+
          lowAt (fullRow k R u) (rightFrameAt u).lowIn 9)%10+
        (cell (fullRow k R u) 8+
          highAt (fullRow k R u) (rightFrameAt u).highIn 9)%10
      else
        (cell (fullRow k R u) 9+
          lowAt (fullRow k R u) (rightFrameAt u).lowIn 9)%10+
        (cell (fullRow k R u) 9+
          highAt (fullRow k R u) (rightFrameAt u).highIn 10)%10 := by
  have cases : u=3 ∨ u=4 ∨ u=5 ∨ u=6 := by omega
  have crop : (rightFrameAt u).targetLeft.length=0 := by
    rcases cases with rfl | rfl | rfl | rfl <;> rfl
  have edge := right_cap_interior_step u 9
    (fullRow k R u) (fullRow k R (u+1))
    (existingSeamHeadEdge k R hk h u)
    (by decide)
    (by rw [existingSeamHeadLength k R hk h]; omega)
    (by rw [crop]; decide)
    (by rw [crop,Nat.sub_zero,existingSeamHeadLength k R hk h]; omega)
  simpa only [cell,crop,Nat.sub_zero] using edge

private theorem phase_seven_cell
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (j : Nat) (hj0 : 9≤j) (hj1 : j<8+(R 0).length) :
    cell (fullRow k R 8) (j-1)=
      (cell (fullRow k R 7) j+
        lowAt (fullRow k R 7) (rightFrameAt 7).lowIn j)%10+
      (cell (fullRow k R 7) j+
        highAt (fullRow k R 7) (rightFrameAt 7).highIn (j+1))%10 := by
  have crop : (rightFrameAt 7).targetLeft.length=1 := rfl
  have parity : ¬7%2=0 := by decide
  have edge := right_cap_interior_step 7 j
    (fullRow k R 7) (fullRow k R 8) (existingSeamHeadEdge k R hk h 7)
    (by omega)
    (by rw [existingSeamHeadLength k R hk h]; exact hj1)
    (by rw [crop]; omega)
    (by rw [crop,existingSeamHeadLength k R hk h]; omega)
  simpa only [cell,crop,parity,ite_false] using edge

theorem returning_phase_six_second_cap_lower_bound
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 2≤(R 0).length) :
    3≤cell (fullRow k R 6) 9 := by
  let A := fun u j => cell (fullRow k R u) j
  let L := fun u j => lowAt (fullRow k R u) (rightFrameAt u).lowIn j
  let H := fun u j => highAt (fullRow k R u) (rightFrameAt u).highIn j
  have profile := returning_phase_two_seven_first_cap_zero_profile
    k R hk h (by omega)
  rcases profile with ⟨_a2,a3,a4,a5,_a6,_a7,h39,h59,_h79⟩
  change A 3 8=10 at a3
  change A 4 8=0 at a4
  change A 5 8=10 at a5
  change H 3 9=0 at h39
  change H 5 9=0 at h59
  have p3 : L 3 8=0 ∧ H 3 8=1 :=
    returning_phase_two_six_left_ports k R hk h 3 (by decide) (by decide)
  have p4 : L 4 8=1 ∧ H 4 8=0 :=
    returning_phase_two_six_left_ports k R hk h 4 (by decide) (by decide)
  have p5 : L 5 8=0 ∧ H 5 8=1 :=
    returning_phase_two_six_left_ports k R hk h 5 (by decide) (by decide)
  have low_step (u j : Nat) (hj : j<8+(R 0).length) :
      L u (j+1)=(A u j+L u j)/10 :=
    existingSeamHeadLowSucc (fullRow k R u) (rightFrameAt u).lowIn j
      (by rw [existingSeamHeadLength k R hk h]; exact hj)
  have high_step (u j : Nat) (hj : j<8+(R 0).length) :
      H u j=(A u j+H u (j+1))/10 :=
    existingSeamHeadHighSucc (fullRow k R u) (rightFrameAt u).highIn j
      (by rw [existingSeamHeadLength k R hk h]; exact hj)
  have bit (u j : Nat) : H u j≤1 :=
    existingSeamHeadHighBound (fullRow k R u)
      (existingSeamHeadEdge k R hk h u).1
      (rightFrameAt u).highIn j (existingSeamHeadFrameHigh u)
  have l39 : L 3 9=1 := by
    have step := low_step 3 8 (by omega)
    rw [p3.1] at step
    change L 3 9=(A 3 8+0)/10 at step
    omega
  have l49 : L 4 9=0 := by
    have step := low_step 4 8 (by omega)
    rw [p4.1] at step
    change L 4 9=(A 4 8+1)/10 at step
    omega
  have l59 : L 5 9=1 := by
    have step := low_step 5 8 (by omega)
    rw [p5.1] at step
    change L 5 9=(A 5 8+0)/10 at step
    omega
  have hz : A 3 9+H 3 10≤9 := by
    have step : H 3 9=(A 3 9+H 3 10)/10 :=
      high_step 3 9 (by omega)
    rw [h39] at step
    omega
  have hg : H 4 9=(A 4 9+H 4 10)/10 :=
    high_step 4 9 (by omega)
  have hYf : A 5 9+H 5 10≤9 := by
    have step : H 5 9=(A 5 9+H 5 10)/10 :=
      high_step 5 9 (by omega)
    rw [h59] at step
    omega
  have hx := uncropped_second k R hk h hw 3 (by decide) (by decide)
  change A 4 9=(A 3 9+L 3 9)%10+(A 3 9+H 3 10)%10 at hx
  rw [l39] at hx
  have hY := uncropped_second k R hk h hw 4 (by decide) (by decide)
  change A 5 9=(A 4 9+L 4 9)%10+(A 4 8+H 4 9)%10 at hY
  rw [l49,a4,Nat.add_zero,Nat.zero_add] at hY
  have hYbit : H 4 9<10 := by have hb := bit 4 9; omega
  rw [Nat.mod_eq_of_lt hYbit] at hY
  have hv := uncropped_second k R hk h hw 5 (by decide) (by decide)
  change A 6 9=(A 5 9+L 5 9)%10+(A 5 9+H 5 10)%10 at hv
  rw [l59] at hv
  exact early_second_scalar (A 3 9) (H 3 10) (A 4 9) (H 4 9)
    (H 4 10) (H 5 10) (A 5 9) (A 6 9)
    (bit 3 10) (bit 4 10) (bit 5 10) hz hx hg hY hYf hv

private theorem actual_head_equations
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 2≤(R 0).length) :
    1≤cell (fullRow k R 7) 9 ∧
      cell (fullRow k R 7) 9≤9 ∧
      cell (fullRow k R 7) 9+
        highAt (fullRow k R 7) (rightFrameAt 7).highIn 10≤9 ∧
      cell (fullRow k R 8) 8=
        (cell (fullRow k R 7) 9+1)%10+
        (cell (fullRow k R 7) 9+
          highAt (fullRow k R 7) (rightFrameAt 7).highIn 10)%10 := by
  let A := fun u j => cell (fullRow k R u) j
  let L := fun u j => lowAt (fullRow k R u) (rightFrameAt u).lowIn j
  let H := fun u j => highAt (fullRow k R u) (rightFrameAt u).highIn j
  have clamp := returning_phase_six_zero_first_cap k R hk h (by omega)
  change A 6 8=0 ∧ A 7 8=10 ∧ H 7 9=0 at clamp
  have ports : L 6 8=1 ∧ H 6 8=0 :=
    returning_phase_two_six_left_ports k R hk h 6 (by decide) (by decide)
  have low_step (u j : Nat) (hj : j<8+(R 0).length) :
      L u (j+1)=(A u j+L u j)/10 :=
    existingSeamHeadLowSucc (fullRow k R u) (rightFrameAt u).lowIn j
      (by rw [existingSeamHeadLength k R hk h]; exact hj)
  have high_step (u j : Nat) (hj : j<8+(R 0).length) :
      H u j=(A u j+H u (j+1))/10 :=
    existingSeamHeadHighSucc (fullRow k R u) (rightFrameAt u).highIn j
      (by rw [existingSeamHeadLength k R hk h]; exact hj)
  have bit (u j : Nat) : H u j≤1 :=
    existingSeamHeadHighBound (fullRow k R u)
      (existingSeamHeadEdge k R hk h u).1
      (rightFrameAt u).highIn j (existingSeamHeadFrameHigh u)
  have l69 : L 6 9=0 := by
    have step := low_step 6 8 (by omega)
    rw [ports.1] at step
    change L 6 9=(A 6 8+1)/10 at step
    rw [clamp.1] at step
    exact step
  have low7 : L 7 8=0 := rfl
  have l79 : L 7 9=1 := by
    have step := low_step 7 8 (by omega)
    rw [clamp.2.1,low7] at step
    exact step
  have vmin : 3≤A 6 9 := returning_phase_six_second_cap_lower_bound k R hk h hw
  have vmax : A 6 9≤18 :=
    existingSeamHeadCellBound (fullRow k R 6)
      (existingSeamHeadEdge k R hk h 6).1 9
  have h69 : H 6 9=(A 6 9+H 6 10)/10 :=
    high_step 6 9 (by omega)
  have tbit := bit 6 10
  have update := uncropped_second k R hk h hw 6 (by decide) (by decide)
  change A 7 9=(A 6 9+L 6 9)%10+(A 6 8+H 6 9)%10 at update
  rw [l69,clamp.1,Nat.add_zero,Nat.zero_add] at update
  have qsmall : H 6 9<10 := by have qb := bit 6 9; omega
  rw [Nat.mod_eq_of_lt qsmall] at update
  have ypos : 1≤A 7 9 := by
    by_cases small : A 6 9<10
    · rw [Nat.mod_eq_of_lt small] at update
      omega
    · have hpos : 1≤H 6 9 := by
        rw [h69]
        omega
      omega
  have yhsmall : A 7 9+H 7 10≤9 := by
    have step : H 7 9=(A 7 9+H 7 10)/10 :=
      high_step 7 9 (by omega)
    rw [clamp.2.2] at step
    omega
  have ysmall : A 7 9≤9 := by omega
  have edge := phase_seven_cell k R hk h 9 (by decide) (by omega)
  change A 8 8=(A 7 9+L 7 9)%10+(A 7 9+H 7 10)%10 at edge
  rw [l79] at edge
  exact ⟨ypos,ysmall,yhsmall,edge⟩

theorem returning_phase_eight_first_cap_lower_bound
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 2≤(R 0).length) :
    3≤cell (fullRow k R 8) 8 := by
  rcases actual_head_equations k R hk h hw with ⟨ypos,yle,yh,edge⟩
  by_cases nine : cell (fullRow k R 7) 9=9
  · omega
  · have y8 : cell (fullRow k R 7) 9≤8 := by omega
    omega

theorem returning_phase_eight_first_cap_odd_of_nine_entry
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length)
    (hnine : cell (fullRow k R 7) 11=9)
    (hlow : lowAt (fullRow k R 7) (rightFrameAt 7).lowIn 11=0)
    (hnext : cell (fullRow k R 8) 10=18) :
    cell (fullRow k R 8) 8%2=1 := by
  let A := fun u j => cell (fullRow k R u) j
  let L := fun u j => lowAt (fullRow k R u) (rightFrameAt u).lowIn j
  let H := fun u j => highAt (fullRow k R u) (rightFrameAt u).highIn j
  change A 7 11=9 at hnine
  change L 7 11=0 at hlow
  change A 8 10=18 at hnext
  change A 8 8%2=1
  have bit : H 7 12≤1 :=
    existingSeamHeadHighBound (fullRow k R 7)
      (existingSeamHeadEdge k R hk h 7).1
      (rightFrameAt 7).highIn 12 (existingSeamHeadFrameHigh 7)
  have update := phase_seven_cell k R hk h 11 (by decide) (by omega)
  change A 8 10=(A 7 11+L 7 11)%10+(A 7 11+H 7 12)%10 at update
  rw [hnine,hlow,hnext] at update
  have h712 : H 7 12=0 := by omega
  have h711 : H 7 11=0 := by
    have step : H 7 11=(A 7 11+H 7 12)/10 :=
      existingSeamHeadHighSucc (fullRow k R 7)
        (rightFrameAt 7).highIn 11
        (by rw [existingSeamHeadLength k R hk h]; omega)
    rw [hnine,h712] at step
    exact step
  have low10 : L 7 11=(A 7 10+L 7 10)/10 :=
    existingSeamHeadLowSucc (fullRow k R 7)
      (rightFrameAt 7).lowIn 10
      (by rw [existingSeamHeadLength k R hk h]; omega)
  rw [hlow] at low10
  have msmall : A 7 10≤9 := by omega
  have h710 : H 7 10=0 := by
    have step : H 7 10=(A 7 10+H 7 11)/10 :=
      existingSeamHeadHighSucc (fullRow k R 7)
        (rightFrameAt 7).highIn 10
        (by rw [existingSeamHeadLength k R hk h]; omega)
    rw [h711] at step
    omega
  rcases actual_head_equations k R hk h (by omega) with ⟨_ypos,yle,_yh,edge⟩
  change A 7 9≤9 at yle
  change A 8 8=(A 7 9+1)%10+(A 7 9+H 7 10)%10 at edge
  simp only [h710,Nat.add_zero] at edge
  by_cases nine : A 7 9=9
  · rw [nine] at edge
    change A 8 8=9 at edge
    rw [edge]
  · have y8 : A 7 9≤8 := by omega
    have ylt : A 7 9<10 := by omega
    have yplt : A 7 9+1<10 := by omega
    rw [Nat.mod_eq_of_lt yplt,Nat.mod_eq_of_lt ylt] at edge
    omega

#print axioms returning_phase_six_second_cap_lower_bound
#print axioms returning_phase_eight_first_cap_lower_bound
#print axioms returning_phase_eight_first_cap_odd_of_nine_entry
end NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions

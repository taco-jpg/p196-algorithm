import P196.NeutralNineCap.EightBulkPhaseTwoSixLeftBoundaryPorts

/-!
SOURCE ONLY, UNCOMPILED.
The exact LocalColumns rule requires a positive raw index, not a cap-only
index. At phase seven raw index eight, the one-cell crop lands at the
fixed phase-eight bulk index seven. This same-history seam forces the
first phase-six cap coefficient to zero for every positive cap width.
No supplied interval, parity choice, or independently selected scan is
used. The existing LEFT provider remains a source-only prerequisite.
-/
namespace NeutralNineCap.EightBulkPhaseSevenLeftCropSeam

open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkPhaseTwoSixLeftBoundaryPorts

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingCropSeamEdge" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.periodic_edge))
macro "existingCropSeamLength" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseTwoSixLeftBoundaryPorts
    `NeutralNineCap.EightBulkPhaseTwoSixLeftBoundaryPorts.full_length))
macro "existingCropSeamFrameHigh" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.frame_high_bound))
macro "existingCropSeamHighBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.high_bound))
macro "existingCropSeamHighSucc" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.high_succ))
macro "existingCropSeamAppendLeft" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.append_get_left))
macro "existingCropSeamPorts" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.port_facts))

private theorem phase_eight_bulk_seven (k : Nat) (R : Nat → List Nat) :
    cell (fullRow k R 8) 7=0 := by
  have hlen : (word 8).length=8 := (existingCropSeamPorts 8).1
  have ha := existingCropSeamAppendLeft (word 8) (periodicRow (304*k) R 8)
    7 (by omega)
  have hz : (word 8).getD 7 0=0 := rfl
  exact ha.trans hz

private theorem zero_bulk_seam_scalar (p a b : Nat)
    (_hp : p≤9) (_ha : a=9+(p+1)%10) (_hb : b≤1)
    (_hz : 0=a%10+(a+b)%10) :
    p=0 ∧ a=10 ∧ b=0 := by
  have arange : 9≤a ∧ a≤18 := by omega
  have azero : a%10=0 := by omega
  have aten : a=10 := by omega
  have pzero : p=0 := by omega
  have bzero : b=0 := by omega
  exact ⟨pzero,aten,bzero⟩

theorem returning_phase_seven_crop_seam
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 0<(R 0).length) :
    cell (fullRow k R 8) 7=0 ∧
      cell (fullRow k R 8) 7=
        (cell (fullRow k R 7) 8+
          lowAt (fullRow k R 7) (rightFrameAt 7).lowIn 8)%10+
        (cell (fullRow k R 7) 8+
          highAt (fullRow k R 7) (rightFrameAt 7).highIn 9)%10 := by
  have crop : (rightFrameAt 7).targetLeft.length=1 := rfl
  have parity : ¬7%2=0 := by decide
  have edge := right_cap_interior_step 7 8
    (fullRow k R 7) (fullRow k R 8) (existingCropSeamEdge k R hk h 7)
    (by decide)
    (by rw [existingCropSeamLength k R hk h]; omega)
    (by rw [crop]; decide)
    (by rw [crop,existingCropSeamLength k R hk h]; omega)
  refine ⟨phase_eight_bulk_seven k R,?_⟩
  simpa only [cell,crop,parity,ite_false] using edge

theorem returning_phase_six_zero_first_cap
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 0<(R 0).length) :
    cell (fullRow k R 6) 8=0 ∧
      cell (fullRow k R 7) 8=10 ∧
      highAt (fullRow k R 7) (rightFrameAt 7).highIn 9=0 := by
  have ports :
      lowAt (fullRow k R 6) (rightFrameAt 6).lowIn 8=1 ∧
      highAt (fullRow k R 6) (rightFrameAt 6).highIn 8=0 :=
    returning_phase_two_six_left_ports k R hk h 6 (by decide) (by decide)
  have high6 := existingCropSeamHighSucc (fullRow k R 6)
    (rightFrameAt 6).highIn 8
    (by rw [existingCropSeamLength k R hk h]; omega)
  rw [ports.2] at high6
  have pbound : cell (fullRow k R 6) 8≤9 := by omega
  have crop : (rightFrameAt 6).targetLeft.length=0 := rfl
  have parity : 6%2=0 := by decide
  have edge := right_cap_interior_step 6 8
    (fullRow k R 6) (fullRow k R 7) (existingCropSeamEdge k R hk h 6)
    (by decide)
    (by rw [existingCropSeamLength k R hk h]; omega)
    (by rw [crop]; decide)
    (by rw [crop,Nat.sub_zero,existingCropSeamLength k R hk h]; omega)
  have first :
      cell (fullRow k R 7) 8=
        (cell (fullRow k R 6) 8+
          lowAt (fullRow k R 6) (rightFrameAt 6).lowIn 8)%10+
        (cell (fullRow k R 6) 7+
          highAt (fullRow k R 6) (rightFrameAt 6).highIn 8)%10 := by
    simpa only [cell,crop,Nat.sub_zero,parity,ite_true] using edge
  have bulk : cell (fullRow k R 6) 7=9 := rfl
  rw [ports.1,ports.2,bulk] at first
  have first_form :
      cell (fullRow k R 7) 8=9+(cell (fullRow k R 6) 8+1)%10 := by omega
  have seam := returning_phase_seven_crop_seam k R hk h hw
  have low7 : lowAt (fullRow k R 7) (rightFrameAt 7).lowIn 8=0 := rfl
  have zero_sum :
      0=cell (fullRow k R 7) 8%10+
        (cell (fullRow k R 7) 8+
          highAt (fullRow k R 7) (rightFrameAt 7).highIn 9)%10 := by
    have equality := seam.2
    rw [seam.1,low7,Nat.add_zero] at equality
    exact equality
  have high7 : highAt (fullRow k R 7) (rightFrameAt 7).highIn 9≤1 :=
    existingCropSeamHighBound (fullRow k R 7)
      (existingCropSeamEdge k R hk h 7).1
      (rightFrameAt 7).highIn 9 (existingCropSeamFrameHigh 7)
  exact zero_bulk_seam_scalar
    (cell (fullRow k R 6) 8) (cell (fullRow k R 7) 8)
    (highAt (fullRow k R 7) (rightFrameAt 7).highIn 9)
    pbound first_form high7 zero_sum

theorem returning_phase_two_seven_first_cap_zero_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 0<(R 0).length) :
    cell (fullRow k R 2) 8=0 ∧
      cell (fullRow k R 3) 8=10 ∧
      cell (fullRow k R 4) 8=0 ∧
      cell (fullRow k R 5) 8=10 ∧
      cell (fullRow k R 6) 8=0 ∧
      cell (fullRow k R 7) 8=10 ∧
      highAt (fullRow k R 3) (rightFrameAt 3).highIn 9=0 ∧
      highAt (fullRow k R 5) (rightFrameAt 5).highIn 9=0 ∧
      highAt (fullRow k R 7) (rightFrameAt 7).highIn 9=0 := by
  have clamp := returning_phase_six_zero_first_cap k R hk h hw
  have profile := returning_phase_six_small_first_cap_profile
    k R hk h hw (by rw [clamp.1]; decide)
  simp only [clamp.1,Nat.zero_div,Nat.zero_mod,Nat.add_zero] at profile
  rcases profile with ⟨a2,a3,a4,a5,h3,h5⟩
  exact ⟨a2,a3,a4,a5,clamp.1,clamp.2.1,h3,h5,clamp.2.2⟩

#print axioms returning_phase_seven_crop_seam
#print axioms returning_phase_six_zero_first_cap
#print axioms returning_phase_two_seven_first_cap_zero_profile
end NeutralNineCap.EightBulkPhaseSevenLeftCropSeam

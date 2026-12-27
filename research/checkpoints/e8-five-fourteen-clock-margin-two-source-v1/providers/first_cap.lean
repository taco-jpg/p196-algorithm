import P196.NeutralNineCap.EightBulkPhaseTwoSixLeftBoundaryPorts

/-!
SOURCE ONLY, UNCOMPILED.

For one SAME positive 304*k return of width at least two, the actual
first phase-six cap coefficient is at most nine and is neither three
nor seven. The exclusion couples the first two cap cells through the
actual phase-two, phase-three, phase-four and phase-five scans.

This adds a consequence to the source-reviewed LEFT profile. It does
not assert interval occurrence, physical realization of a scalar
profile, or exclusion of every right-anchored interval with left margin
two. No accepted object is recompiled or replayed by this source unit.
-/
namespace NeutralNineCap.EightBulkPhaseSixFirstCapRestriction

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkPhaseTwoSixLeftBoundaryPorts

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingRestrictedHeadEdge" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.periodic_edge))
macro "existingRestrictedHeadLength" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseTwoSixLeftBoundaryPorts
    `NeutralNineCap.EightBulkPhaseTwoSixLeftBoundaryPorts.full_length))
macro "existingRestrictedHeadFrameHigh" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.frame_high_bound))
macro "existingRestrictedHeadHighBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.high_bound))
macro "existingRestrictedHeadLowSucc" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.low_succ))
macro "existingRestrictedHeadHighSucc" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.high_succ))

private theorem second_cell_update
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 2≤(R 0).length)
    (u : Nat) (hu : u=2 ∨ u=3 ∨ u=4) :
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
  have crop : (rightFrameAt u).targetLeft.length=0 := by
    rcases hu with rfl | rfl | rfl <;> rfl
  have edge := right_cap_interior_step u 9
    (fullRow k R u) (fullRow k R (u+1))
    (existingRestrictedHeadEdge k R hk h u) (by decide)
    (by rw [existingRestrictedHeadLength k R hk h]; omega)
    (by rw [crop]; omega)
    (by rw [crop,Nat.sub_zero,existingRestrictedHeadLength k R hk h]; omega)
  simpa only [cell,crop,Nat.sub_zero] using edge

/-- The reverse-three bit forces the second phase-three coefficient
into the narrow interval where the next even-four output cannot sustain
the prescribed reverse-five bit. All four reverse inlets below are the
ones attached by the actual caller. -/
private theorem second_cell_conflict
    (a b x2 x3 x4 x5 h2 h3 h4 h4next h5next : Nat)
    (ha : a≤1) (hb : b=2*a+1)
    (bh2 : h2≤1) (bh3 : h3≤1)
    (bh4next : h4next≤1) (bh5next : h5next≤1)
    (e2 : x3=x2%10+(a+h2)%10)
    (hi3 : 1=(x3+h3)/10)
    (e3 : x4=(x3+1)%10+(x3+h3)%10)
    (hi4 : h4=(x4+h4next)/10)
    (e4 : x5=x4%10+(b+h4)%10)
    (hi5 : 1=(x5+h5next)/10) : False := by
  have x3bound : x3≤10+a := by omega
  have x4bound : x4≤2+2*a := by omega
  have h4zero : h4=0 := by omega
  have x5bound : x5≤3+4*a := by omega
  omega

private theorem forbidden_first_cap
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 2≤(R 0).length)
    (hd : cell (fullRow k R 6) 8=3 ∨ cell (fullRow k R 6) 8=7) :
    False := by
  let A := fun u j => cell (fullRow k R u) j
  let L := fun u j => lowAt (fullRow k R u) (rightFrameAt u).lowIn j
  let H := fun u j => highAt (fullRow k R u) (rightFrameAt u).highIn j
  change A 6 8=3 ∨ A 6 8=7 at hd
  have small : cell (fullRow k R 6) 8≤8 := by
    change A 6 8≤8
    omega
  have profile := returning_phase_six_small_first_cap_profile
    k R hk h (by omega) small
  change A 2 8=A 6 8/4 ∧ A 3 8=10+A 6 8/4 ∧
    A 4 8=A 6 8/2 ∧ A 5 8=10+A 6 8/2 ∧
    H 3 9=(A 6 8/2)%2 ∧ H 5 9=A 6 8%2 at profile
  have a2bound : A 2 8≤1 := by omega
  have a3head : A 3 8=10+A 2 8 := by omega
  have a4head : A 4 8=2*A 2 8+1 := by omega
  have h39 : H 3 9=1 := by omega
  have h59 : H 5 9=1 := by omega
  have l28 : L 2 8=1 :=
    (returning_phase_two_six_left_ports k R hk h 2 (by decide) (by decide)).1
  have l38 : L 3 8=0 :=
    (returning_phase_two_six_left_ports k R hk h 3 (by decide) (by decide)).1
  have l48 : L 4 8=1 :=
    (returning_phase_two_six_left_ports k R hk h 4 (by decide) (by decide)).1
  have ls2 := existingRestrictedHeadLowSucc (fullRow k R 2)
    (rightFrameAt 2).lowIn 8
    (by rw [existingRestrictedHeadLength k R hk h]; omega)
  have ls3 := existingRestrictedHeadLowSucc (fullRow k R 3)
    (rightFrameAt 3).lowIn 8
    (by rw [existingRestrictedHeadLength k R hk h]; omega)
  have ls4 := existingRestrictedHeadLowSucc (fullRow k R 4)
    (rightFrameAt 4).lowIn 8
    (by rw [existingRestrictedHeadLength k R hk h]; omega)
  change L 2 9=(A 2 8+L 2 8)/10 at ls2
  change L 3 9=(A 3 8+L 3 8)/10 at ls3
  change L 4 9=(A 4 8+L 4 8)/10 at ls4
  have l29 : L 2 9=0 := by omega
  have l39 : L 3 9=1 := by omega
  have l49 : L 4 9=0 := by omega
  have e2 := second_cell_update k R hk h hw 2 (Or.inl rfl)
  have e3 := second_cell_update k R hk h hw 3 (Or.inr (Or.inl rfl))
  have e4 := second_cell_update k R hk h hw 4 (Or.inr (Or.inr rfl))
  change A 3 9=(A 2 9+L 2 9)%10+(A 2 8+H 2 9)%10 at e2
  change A 4 9=(A 3 9+L 3 9)%10+(A 3 9+H 3 10)%10 at e3
  change A 5 9=(A 4 9+L 4 9)%10+(A 4 8+H 4 9)%10 at e4
  rw [l29,Nat.add_zero] at e2
  rw [l39] at e3
  rw [l49,Nat.add_zero] at e4
  have hs3 := existingRestrictedHeadHighSucc (fullRow k R 3)
    (rightFrameAt 3).highIn 9
    (by rw [existingRestrictedHeadLength k R hk h]; omega)
  have hs4 := existingRestrictedHeadHighSucc (fullRow k R 4)
    (rightFrameAt 4).highIn 9
    (by rw [existingRestrictedHeadLength k R hk h]; omega)
  have hs5 := existingRestrictedHeadHighSucc (fullRow k R 5)
    (rightFrameAt 5).highIn 9
    (by rw [existingRestrictedHeadLength k R hk h]; omega)
  change H 3 9=(A 3 9+H 3 10)/10 at hs3
  change H 4 9=(A 4 9+H 4 10)/10 at hs4
  change H 5 9=(A 5 9+H 5 10)/10 at hs5
  rw [h39] at hs3
  rw [h59] at hs5
  have bit_bound (u j : Nat) : H u j≤1 :=
    existingRestrictedHeadHighBound (fullRow k R u)
      (existingRestrictedHeadEdge k R hk h u).1
      (rightFrameAt u).highIn j (existingRestrictedHeadFrameHigh u)
  exact second_cell_conflict (A 2 8) (A 4 8)
    (A 2 9) (A 3 9) (A 4 9) (A 5 9)
    (H 2 9) (H 3 10) (H 4 9) (H 4 10) (H 5 10)
    a2bound a4head (bit_bound 2 9) (bit_bound 3 10)
    (bit_bound 4 10) (bit_bound 5 10) e2 hs3 e3 hs4 e4 hs5

/-- An unconditional restriction on the first actual phase-six cap cell
of the SAME return. Width two is needed for the second actual cap cell;
no interval, alternating-residue, or occurrence hypothesis is supplied. -/
theorem returning_phase_six_first_cap_restricted
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 2≤(R 0).length) :
    cell (fullRow k R 6) 8≤9 ∧
    cell (fullRow k R 6) 8≠3 ∧ cell (fullRow k R 6) 8≠7 := by
  have ports := returning_phase_two_six_left_ports
    k R hk h 6 (by decide) (by decide)
  have h68 : highAt (fullRow k R 6) (rightFrameAt 6).highIn 8=0 := ports.2
  have scan := existingRestrictedHeadHighSucc (fullRow k R 6)
    (rightFrameAt 6).highIn 8
    (by rw [existingRestrictedHeadLength k R hk h]; omega)
  rw [h68] at scan
  refine ⟨by omega,?_,?_⟩
  · intro hthree
    exact forbidden_first_cap k R hk h hw (Or.inl hthree)
  · intro hseven
    exact forbidden_first_cap k R hk h hw (Or.inr hseven)

#print axioms returning_phase_six_first_cap_restricted

end NeutralNineCap.EightBulkPhaseSixFirstCapRestriction

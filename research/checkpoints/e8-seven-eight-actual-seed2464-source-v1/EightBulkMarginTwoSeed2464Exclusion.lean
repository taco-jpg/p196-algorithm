import P196.NeutralNineCap.EightBulkSevenEightPrefixExclusion
import P196.NeutralNineCap.EightBulkRightAnchoredMarginTwoEvenStates

/-!
SOURCE ONLY, UNCOMPILED.
The abstract code2464 is excluded only when attached to the SAME actual
right-anchored even interval with residue one. The original width,
anchor, parity, supplied eighteen run and actual seed equality remain
explicit. This does not invalidate any abstract pumping path.
-/
namespace NeutralNineCap.EightBulkMarginTwoSeed2464Exclusion

open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkFourEdgeLocalCycles
open NeutralNineCap.EightBulkAnchoredFourEdgeCertificates
open NeutralNineCap.EightBulkPhaseTwoSixLeftBoundaryPorts
open NeutralNineCap.EightBulkRightAnchoredMarginTwoEvenStates
open NeutralNineCap.EightBulkSevenEightPrefixExclusion

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingSeed2464SecondTrace" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkRightAnchoredMarginTwoEvenStates
    `NeutralNineCap.EightBulkRightAnchoredMarginTwoEvenStates.actual_second_trace))

private theorem actual_seed2464_prefix
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (n : Nat) (hn : 3≤n) (hanchor : 2+n+3=(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+2+i)=18)
    (heven : n%2=0)
    (hleading : cell (fullRow k R 8) 8=7 ∨ cell (fullRow k R 8) 8=15)
    (hresidue : cell (fullRow k R 6) 10%9=1)
    (hseed : actualFourEdgeState k R 2=decodeState 2464) :
    cell (fullRow k R 8) 8=7 ∧ cell (fullRow k R 8) 9=8 := by
  rcases returning_even_margin_two_prefix k R hk h n hn hanchor hrun heven hleading
    with ⟨d,_hd,hdres,prefix,_seed_membership⟩
  have hdone : d=1 := by omega
  rw [hdone] at prefix
  have p8 : cell (fullRow k R 6) 8≤8 := by
    rcases prefix with four | ⟨_one,a | b | c | e | f⟩ <;> omega
  have first := returning_phase_six_small_first_cap_profile k R hk h (by omega) p8
  have a20 : cell (fullRow k R 2) 8=0 := by
    have eqn := congrArg FourEdgeState.a2 hseed
    change cell (fullRow k R 2) 8=0 at eqn
    exact eqn
  have p0 : cell (fullRow k R 6) 8=0 := by
    have floor := first.1
    rcases prefix with four | ⟨_one,a | b | c | e | f⟩ <;> omega
  have z0 : cell (fullRow k R 3) 9=0 := by
    have eqn := congrArg FourEdgeState.a3 hseed
    change cell (fullRow k R 3) 9=0 at eqn
    exact eqn
  have c0 : highAt (fullRow k R 3) (rightFrameAt 3).highIn 10=0 := by
    have eqn := congrArg FourEdgeState.h3next hseed
    change highAt (fullRow k R 3) (rightFrameAt 3).highIn 10=0 at eqn
    exact eqn
  have g0 : highAt (fullRow k R 4) (rightFrameAt 4).highIn 9=0 := by
    have eqn := congrArg FourEdgeState.h4 hseed
    change highAt (fullRow k R 4) (rightFrameAt 4).highIn 9=0 at eqn
    exact eqn
  have f0 : highAt (fullRow k R 5) (rightFrameAt 5).highIn 10=0 := by
    have eqn := congrArg FourEdgeState.h5 hseed
    change highAt (fullRow k R 5) (rightFrameAt 5).highIn 10=0 at eqn
    exact eqn
  have second := existingSeed2464SecondTrace k R hk h (by omega) p8
  rcases second with ⟨_zb,_cb,_db,_fb,_h3,odd3,_h4,even4,_h5,odd5⟩
  have x1 : cell (fullRow k R 4) 9=1 := by
    rw [z0,c0] at odd3
    exact odd3
  have y1 : cell (fullRow k R 5) 9=1 := by
    rw [x1,p0,g0] at even4
    exact even4
  have v3 : cell (fullRow k R 6) 9=3 := by
    rw [y1,f0] at odd5
    exact odd5
  rcases prefix with four | ⟨_one,a | b | c | e | f⟩ <;>
    constructor <;> omega

/-- The complete original even-margin-two hypotheses are retained.
Only the actual residue-one code2464 arm is excluded. -/
theorem returning_even_margin_two_seed2464_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (n : Nat) (hn : 3≤n) (hanchor : 2+n+3=(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+2+i)=18)
    (heven : n%2=0)
    (hleading : cell (fullRow k R 8) 8=7 ∨ cell (fullRow k R 8) 8=15)
    (hresidue : cell (fullRow k R 6) 10%9=1)
    (hseed : actualFourEdgeState k R 2=decodeState 2464) : False := by
  have prefix := actual_seed2464_prefix k R hk h n hn hanchor hrun
    heven hleading hresidue hseed
  have first := hrun 0 (by omega)
  have second := hrun 1 (by omega)
  exact returning_phase_eight_seven_eight_eighteen_pair_impossible
    k R hk h (by omega) prefix.1 prefix.2 first second

#print axioms returning_even_margin_two_seed2464_impossible
end NeutralNineCap.EightBulkMarginTwoSeed2464Exclusion

import P196.NeutralNineCap.EightBulkMarginThreeSeamPorts
import P196.NeutralNineCap.EightBulkRightAnchoredEighteenProfile

/-!
SOURCE ONLY, UNCOMPILED.
For a supplied right-anchored eighteen interval beginning at cap index
three, the existing same-return predecessor fixes the actual raw twelve
entry. The new three-cell relation excludes odd second cap coefficients
and equal parity of the first and third. No interval is constructed.
-/
namespace NeutralNineCap.EightBulkRightAnchoredMarginThreeParity

open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkMarginThreeSeamPorts

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

theorem returning_margin_three_prefix_parity
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (n : Nat) (hn : 3≤n) (hanchor : 3+n+3=(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+3+i)=18) :
    cell (fullRow k R 8) 9%2=0 ∧
      (cell (fullRow k R 8) 8+cell (fullRow k R 8) 10)%2=1 := by
  have profile :=
    EightBulkRightAnchoredEighteenProfile.returning_right_anchored_eighteen_interval_profile
      k R hk h 3 n hn hanchor hrun
  have entry : cell (fullRow k R 7) 12=9 := by
    simpa only [Nat.add_zero] using profile.1 0 (by omega)
  have output : cell (fullRow k R 8) 11=18 := by
    simpa only [Nat.add_zero] using hrun 0 (by omega)
  exact returning_phase_eight_three_cell_parity_of_nine_entry
    k R hk h (by omega) entry output

#print axioms returning_margin_three_prefix_parity
end NeutralNineCap.EightBulkRightAnchoredMarginThreeParity

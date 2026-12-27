import P196.NeutralNineCap.EightBulkFiveFourteenClockExclusion
import P196.NeutralNineCap.EightBulkMarginTwoSeamResidualProfile

/-!
SOURCE ONLY, UNCOMPILED.
The exact remaining margin-two five/fourteen profile is incompatible
with the SAME later clock. Consequently a supplied right-anchored
eighteen interval of length at least three has left margin at least
three. The interval, anchor, positive return and common rows remain
explicit. No occurrence theorem or global return exclusion is supplied.
-/
namespace NeutralNineCap.EightBulkRightAnchoredMarginTwoSeamExclusion

open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkFiveFourteenClockExclusion
open NeutralNineCap.EightBulkMarginTwoSeamResidualProfile

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

theorem returning_margin_two_eighteen_interval_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (n : Nat) (hn : 3≤n) (hanchor : 2+n+3=(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+2+i)=18) : False := by
  have hw : 8≤(R 0).length := by omega
  have profile := returning_margin_two_seam_remaining_profile
    k R hk h n hn hanchor hrun
  have first : cell (fullRow k R 8) 10=18 := by
    simpa only [Nat.add_zero] using hrun 0 (by omega)
  have second : cell (fullRow k R 8) 11=18 := hrun 1 (by omega)
  exact returning_phase_eight_five_fourteen_eighteen_pair_impossible
    k R hk h (by omega) profile.1 profile.2.1 first second

theorem returning_right_anchored_eighteen_margin_at_least_three
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (r n : Nat) (hn : 3≤n) (hanchor : r+n+3=(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+r+i)=18) : 3≤r := by
  have partition := returning_right_anchored_seam_remaining_cases
    k R hk h r n hn hanchor hrun
  rcases partition with large | ⟨two,_profile⟩
  · exact large
  · subst r
    exact False.elim
      (returning_margin_two_eighteen_interval_impossible k R hk h n hn hanchor hrun)

#print axioms returning_margin_two_eighteen_interval_impossible
#print axioms returning_right_anchored_eighteen_margin_at_least_three
end NeutralNineCap.EightBulkRightAnchoredMarginTwoSeamExclusion

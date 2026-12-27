import P196.NeutralNineCap.EightBulkRightAnchoredMarginTwoFiveState
import P196.NeutralNineCap.EightBulkMarginTwoResidualCertificates

/-!
SOURCE ONLY, UNCOMPILED.
This composition retains one positive 304*k return and one supplied
right-anchored phase-eight interval at cap index two. The analytic
provider supplies the exact actual word; the separate finite certificate
excludes that word for every odd length at least three.
No interval occurrence or global return exclusion is asserted.
-/
namespace NeutralNineCap.EightBulkRightAnchoredMarginTwoExclusion

open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkRightAnchoredMarginTwoFiveState
open NeutralNineCap.EightBulkMarginTwoResidualCertificates

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

/-- The SAME return cannot supply this odd, right-anchored margin-two
interval together with either of the two specified leading cells. -/
theorem returning_odd_margin_two_seven_or_fifteen_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (n : Nat) (hn : 3≤n) (hanchor : 2+n+3=(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+2+i)=18)
    (hodd : n%2=1)
    (hleading : cell (fullRow k R 8) 8=7 ∨ cell (fullRow k R 8) 8=15) :
    False := by
  obtain ⟨hseed,hbounded,hsteps,hthree,hfour,hterminal⟩ :=
    returning_odd_margin_two_terminal_word k R hk h n hn hanchor hrun hodd hleading
  have seed : marginTwoState k R 0=residualSeed := by
    exact hseed.trans (by rfl)
  exact residual_odd_interval_path_impossible n hn hodd (marginTwoState k R)
    seed hbounded hsteps hthree hfour hterminal

end NeutralNineCap.EightBulkRightAnchoredMarginTwoExclusion

#print axioms NeutralNineCap.EightBulkRightAnchoredMarginTwoExclusion.returning_odd_margin_two_seven_or_fifteen_impossible

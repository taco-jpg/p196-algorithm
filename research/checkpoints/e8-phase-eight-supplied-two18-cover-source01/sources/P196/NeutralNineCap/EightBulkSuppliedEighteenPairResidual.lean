import P196.NeutralNineCap.EightBulkSuppliedEighteenPairCover
import P196.NeutralNineCap.EightBulkFifteenPrefixExclusion

/-!
SOURCE ONLY, UNCOMPILED.
This separate corollary uses the current LateFifteen source theorem to
remove the fifteen/sixteen arm of the supplied-eighteen-pair cover.
Its dependency on the pending LateFifteen source is explicit.
The remaining nine pairs are necessary alternatives, not constructions.
-/
namespace NeutralNineCap.EightBulkSuppliedEighteenPairResidual

open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkSuppliedEighteenPairCover
open NeutralNineCap.EightBulkFifteenPrefixExclusion

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

theorem returning_phase_eight_supplied_eighteen_pair_remaining_cases
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length)
    (hc : cell (fullRow k R 8) 10=18)
    (hd : cell (fullRow k R 8) 11=18) :
    (cell (fullRow k R 8) 8=5 ∧ cell (fullRow k R 8) 9=4) ∨
    (cell (fullRow k R 8) 8=5 ∧ cell (fullRow k R 8) 9=14) ∨
    (cell (fullRow k R 8) 8=7 ∧ cell (fullRow k R 8) 9=14) ∨
    (cell (fullRow k R 8) 8=10 ∧ cell (fullRow k R 8) 9=0) ∨
    (cell (fullRow k R 8) 8=10 ∧ cell (fullRow k R 8) 9=5) ∨
    (cell (fullRow k R 8) 8=10 ∧ cell (fullRow k R 8) 9=6) ∨
    (cell (fullRow k R 8) 8=11 ∧ cell (fullRow k R 8) 9=10) ∨
    (cell (fullRow k R 8) 8=14 ∧ cell (fullRow k R 8) 9=4) ∨
    (cell (fullRow k R 8) 8=16 ∧ cell (fullRow k R 8) 9=14) := by
  have cover := returning_phase_eight_supplied_eighteen_pair_cover k R hk h hw hc hd
  have excluded : ¬(cell (fullRow k R 8) 8=15 ∧ cell (fullRow k R 8) 9=16) := by
    intro pair
    exact returning_phase_eight_fifteen_six_sixteen_eighteen_pair_impossible
      k R hk h hw pair.1 (Or.inr pair.2) hc hd
  omega

end NeutralNineCap.EightBulkSuppliedEighteenPairResidual

#print axioms NeutralNineCap.EightBulkSuppliedEighteenPairResidual.returning_phase_eight_supplied_eighteen_pair_remaining_cases

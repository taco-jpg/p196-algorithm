import P196.Actual196SourceNineE8ThirdTwelveRestriction
import P196.Actual196C2BOneJZeroSeventhFifteenCertificate

/-!
An actual canonical row cannot have the single displayed seven-column prefix.
This is a direct consumer of the new complete finite certificate and the
accepted actual-orbit soundness theorem. No additional age hypothesis or
original FirstHitSegment entrance is assumed or claimed.
-/
namespace Actual196C2BOneJZeroSeventhFifteenObstruction

open Lychrel196 DecimalDigits SevenColumnProjection

set_option autoImplicit false
set_option Elab.async false

theorem actual_two_eight_seven_two_three_nine_fifteen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 7 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7 = [2,8,7,2,3,9,15]) : False := by
  exact Actual196SourceNineE8ThirdTwelveRestriction.seven_ancestor_dead_actual_impossible
    Actual196C2BOneJZeroSeventhFifteenCertificate.two_eight_seven_two_three_nine_fifteen_dead t L d hL hd hp

#print axioms actual_two_eight_seven_two_three_nine_fifteen_impossible

end Actual196C2BOneJZeroSeventhFifteenObstruction

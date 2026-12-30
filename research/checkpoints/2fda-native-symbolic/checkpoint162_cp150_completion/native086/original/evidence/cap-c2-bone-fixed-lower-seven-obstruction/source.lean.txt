import P196.Actual196SourceNineE8ThirdTwelveRestriction
import P196.Actual196C2BOneFixedLowerSevenCertificate

/-!
The new five-root certificate is interpreted by the already accepted
generic seven-column actual-soundness theorem from
6a3ccbe2f81cac61040c03c6022c23fad0b6043a. Its exact width-seven reflection
and SAME canonical predecessor arguments are reused as an accepted object.
No age premise or new actual entrance is added. The earlier local helper
draftfadba2b7 was unentered and remains preserved; no old proof is repeated.
Native verification of this new application has not started.
-/
namespace Actual196C2BOneFixedLowerSevenObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196C2BOneFixedLowerSevenCertificate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem actual_ten_four_seven_seven_nine_fourteen_seventh_impossible
    (t L v : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hlo : 4≤v) (hhi : v≤8)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7=[10,4,7,7,9,14,v]) : False :=
  Actual196SourceNineE8ThirdTwelveRestriction.seven_ancestor_dead_actual_impossible
    (fixed_lower_fourteen_seventh_roots_dead v hlo hhi) t L d hL hd hp

#print axioms actual_ten_four_seven_seven_nine_fourteen_seventh_impossible

end Actual196C2BOneFixedLowerSevenObstruction

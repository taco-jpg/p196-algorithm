import P196.Actual196TenNineSixGrowingMode
import P196.Actual196NineNineSixteenIncomingModes

/-!
Compose two same-witness actual predecessor restrictions.
No whole decimal196 resolution is claimed. Both imported new sources and this
composition remain pending independent review and strict Lean execution.
-/
namespace Actual196TenNineSixExclusion

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Agent124.FastPred
open Actual196TenNineSixGrowingMode
open Actual196NineNineSixteenIncomingModes

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- The forced growing source has an actual fourth coefficient at least three,
while the independent actual source restriction forces that coefficient zero. -/
theorem actual_ten_nine_six_impossible
    (t L r : Nat) (d : Nat → Nat)
    (ht : 6 ≤ t) (hL : 4 ≤ L) (hr : r < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [10,9,6,2+9*r]) : False := by
  obtain ⟨_hrone,e,K,he,_hwidth,_hcols,_ho,_hKeq,hK,u,hu,hs⟩ :=
    actual_ten_nine_six_growing_predecessor t L r d ht hL hr hd hp
  have hz := actual_nine_nine_sixteen_fourth_zero u (t-1) K e
    (by omega) hK he hs
  omega

#print axioms actual_ten_nine_six_impossible

end Actual196TenNineSixExclusion

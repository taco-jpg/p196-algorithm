import P196.Actual196TenTwoThirteenSixCertificate
import P196.Actual196SourceNineE8HighFourthObstruction

/-!
The actual consequence uses the already accepted six-column interpretation.
No age premise is added. The conditional fifth-zero correlation remains
explicit, and the original canonical witness is used unchanged.
The second result removes only the original third-coefficient bit.
-/
namespace Actual196TenTwoThirteenSixObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196TenTwoThirteenSixCertificate
open Actual196SourceNineE8HighFourthObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem actual_ten_two_thirteen_guarded_six_impossible
    (t L c d e : Nat) (z : Nat → Nat)
    (hL : 6≤L) (hc : c<2) (hd : d<2) (he : e<2)
    (hzero : d=0 → c=0 ∧ e=0)
    (hz : Canonical (orbit 196 t) z L)
    (hp : wordPrefix (columnSum z L) 6=[10,2,13,4+9*c,9+9*d,8+9*e]) :
    False := by
  exact six_ancestor_dead_actual_impossible
    (ten_two_thirteen_guarded_six_dead c d e hc hd he hzero)
    t L z hL hz hp

theorem actual_ten_two_guarded_second_bit_zero
    (t L b c d e : Nat) (z : Nat → Nat)
    (hL : 6≤L) (hb : b<2) (hc : c<2) (hd : d<2) (he : e<2)
    (hzero : d=0 → c=0 ∧ e=0)
    (hz : Canonical (orbit 196 t) z L)
    (hp : wordPrefix (columnSum z L) 6=[10,2,4+9*b,4+9*c,9+9*d,8+9*e]) :
    b=0 := by
  by_cases hb0 : b=0
  · exact hb0
  · have hb1 : b=1 := by omega
    have hrow : wordPrefix (columnSum z L) 6=[10,2,13,4+9*c,9+9*d,8+9*e] := by
      simpa only [hb1,Nat.reduceMul,Nat.reduceAdd] using hp
    exact False.elim
      (actual_ten_two_thirteen_guarded_six_impossible t L c d e z
        hL hc hd he hzero hz hrow)

#print axioms actual_ten_two_thirteen_guarded_six_impossible
#print axioms actual_ten_two_guarded_second_bit_zero

end Actual196TenTwoThirteenSixObstruction

import P196.Actual196TenTwoFourUpperFifthCertificate
import P196.Actual196SourceNineE8HighFourthObstruction

/-!
The actual-time theorem applies the ten-row certificate to the SAME canonical
row at width at least six. Its corollary removes only the original fifth bit one
from the displayed [10,2,4,4+9*c,9+9*d,8+9*e] family.
No incoming-I witness, sixth/seventh coefficient, or original first-hit entrance
is assumed or identified here. The fifth-bit-zero family remains.
-/
namespace Actual196TenTwoFourUpperFifthObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196SourceNineE8HighFourthObstruction
open Actual196TenTwoFourUpperFifthCertificate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem actual_ten_two_four_upper_fifth_impossible
    (t L c e : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hc : c<2) (he : e<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[10,2,4,4+9*c,18,8+9*e]) : False := by
  exact six_ancestor_dead_actual_impossible
    (ten_two_four_upper_fifth_dead c e hc he) t L d hL hd hp

theorem actual_ten_two_four_fifth_bit_zero
    (t L c d e : Nat) (p : Nat → Nat)
    (hL : 6≤L) (hc : c<2) (hd : d<2) (he : e<2)
    (hp : Canonical (orbit 196 t) p L)
    (hprefix : wordPrefix (columnSum p L) 6=[10,2,4,4+9*c,9+9*d,8+9*e]) :
    d=0 := by
  by_cases hzero : d=0
  · exact hzero
  · have hone : d=1 := by omega
    have hupper : wordPrefix (columnSum p L) 6=[10,2,4,4+9*c,18,8+9*e] := by
      simpa only [hone,Nat.reduceMul,Nat.reduceAdd] using hprefix
    exact False.elim (actual_ten_two_four_upper_fifth_impossible
      t L c e p hL hc he hp hupper)

#print axioms actual_ten_two_four_upper_fifth_impossible
#print axioms actual_ten_two_four_fifth_bit_zero

end Actual196TenTwoFourUpperFifthObstruction

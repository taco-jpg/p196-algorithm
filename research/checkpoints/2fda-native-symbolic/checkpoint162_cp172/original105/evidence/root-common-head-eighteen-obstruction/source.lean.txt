import P196.Actual196CommonHeadEighteenCertificate
import P196.Actual196SourceNineE8HighFourthObstruction

/-!
SOURCE_ONLY_NATIVE_PENDING.
The new finite correlated guard is lifted to the actual canonical 196 orbit.
In the first surviving common-source branch, a zero sixth bit therefore
forces the third and fifth bits to differ. Width, age, and mode assumptions
are not strengthened. This is a conditional actual-prefix restriction.
-/
namespace Actual196CommonHeadEighteenObstruction

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Actual196SourceNineE8HighFourthObstruction
open Actual196CommonHeadEighteenCertificate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem actual_correlated_head_eighteen_impossible
    (t L a b c : Nat) (digits : Nat → Nat)
    (ha : a<2) (hb : b<2) (hc : c<2)
    (hL : 6≤L) (hcan : Canonical (orbit 196 t) digits L)
    (hp : wordPrefix (columnSum digits L) 6=
      [18,3+9*a,7+9*b,5+9*c,1+9*b,1]) : False := by
  exact six_ancestor_dead_actual_impossible
    (head_eighteen_correlated_dead a b c ha hb hc) t L digits hL hcan hp

theorem actual_first_branch_ports
    (t L a b c d e : Nat) (digits : Nat → Nat)
    (ha : a<2) (hb : b<2) (hc : c<2) (hd : d<2) (he : e<2)
    (hL : 6≤L) (hcan : Canonical (orbit 196 t) digits L)
    (hp : wordPrefix (columnSum digits L) 6=
      [18,3+9*a,7+9*b,5+9*c,1+9*d,1+9*e]) :
    e=0 → b+d=1 := by
  have _he_preserved := he
  intro he0
  have hne : b≠d := by
    intro hsame
    have hp' : wordPrefix (columnSum digits L) 6=
        [18,3+9*a,7+9*b,5+9*c,1+9*b,1] := by
      simpa only [he0,←hsame,Nat.mul_zero,Nat.add_zero] using hp
    exact actual_correlated_head_eighteen_impossible
      t L a b c digits ha hb hc hL hcan hp'
  omega

#print axioms actual_correlated_head_eighteen_impossible
#print axioms actual_first_branch_ports

end Actual196CommonHeadEighteenObstruction

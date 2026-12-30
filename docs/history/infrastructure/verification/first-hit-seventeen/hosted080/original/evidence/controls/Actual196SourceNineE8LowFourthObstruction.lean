import P196.Actual196SourceNineE8HighFourthObstruction
import P196.Actual196SourceNineE8LowFourthCertificate

/-!
Both fourth values of the SAME low-pair E8 six-column root are excluded.
The generic actual predecessor/reflection bridge is imported unchanged.
The low and high certificates remain separate dependencies; no previous
canonical source or finite row decision is rebuilt in this adapter.
-/
namespace Actual196SourceNineE8LowFourthObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow Agent124.FastPred
open Actual196SourceNineE8HighFourthObstruction
open Actual196SourceNineE8LowFourthCertificate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem actual_eighteen_two_three_low_fourth_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[18,2,3,8,8,0]) : False := by
  exact six_ancestor_dead_actual_impossible
    low_fourth_ancestor_certificate t L d hL hd hp

theorem actual_eighteen_two_three_eight_zero_impossible
    (t L a : Nat) (d : Nat → Nat) (hL : 6≤L) (ha : a<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[18,2,3,8+9*a,8,0]) : False := by
  have hcases : a=0 ∨ a=1 := by omega
  rcases hcases with hzero | hone
  · have hlow : wordPrefix (columnSum d L) 6=[18,2,3,8,8,0] := by
      simpa only [hzero,Nat.mul_zero,Nat.add_zero] using hp
    exact actual_eighteen_two_three_low_fourth_impossible t L d hL hd hlow
  · have hhigh : wordPrefix (columnSum d L) 6=[18,2,3,17,8,0] := by
      simpa only [hone,Nat.mul_one,Nat.reduceAdd] using hp
    exact actual_eighteen_two_three_high_fourth_impossible t L d hL hd hhigh

#print axioms actual_eighteen_two_three_low_fourth_impossible
#print axioms actual_eighteen_two_three_eight_zero_impossible

end Actual196SourceNineE8LowFourthObstruction

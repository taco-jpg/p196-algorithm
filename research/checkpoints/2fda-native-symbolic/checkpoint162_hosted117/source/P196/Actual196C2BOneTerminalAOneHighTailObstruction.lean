import P196.Actual196C2BOneTerminalAOneHighTailCertificate
import P196.Actual196SourceNineE8HighFourthObstruction

/-!
The SAME actual 196 row cannot have all terminal a=1 inner bits and
the high-tail bit equal to one. All other cases remain outside this result.
-/
namespace Actual196C2BOneTerminalAOneHighTailObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196SourceNineE8HighFourthCertificate
open Actual196SourceNineE8HighFourthObstruction
open Actual196C2BOneTerminalAOneHighTailCertificate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem actual_terminal_aone_high_tail_impossible
    (t L v : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hv : v<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[10,12,13,9,14,11+v]) : False :=
  six_ancestor_dead_actual_impossible
    (terminal_aone_all_one_dead v hv) t L d hL hd hp

theorem actual_terminal_aone_inner_and_tail_bound
    (t L b c n k v : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hb : b<2) (hc : c<2) (hn : n<2)
    (hk : k<2) (hv : v<2) (hcb : c≤b) (hcn : c≤n)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[10,12,4+9*b,9*c,5+9*n,2+v+9*k]) :
    c+k≤1 := by
  by_cases hbound : c+k≤1
  · exact hbound
  · have hc1 : c=1 := by omega
    have hk1 : k=1 := by omega
    have hb1 : b=1 := by omega
    have hn1 : n=1 := by omega
    have hsum : 2+v+9=11+v := by omega
    have hroot : wordPrefix (columnSum d L) 6=[10,12,13,9,14,11+v] := by
      simpa only [hb1,hc1,hn1,hk1,Nat.mul_one,Nat.reduceAdd,hsum] using hp
    exact False.elim (actual_terminal_aone_high_tail_impossible t L v d hL hv hd hroot)

#print axioms Actual196C2BOneTerminalAOneHighTailObstruction.actual_terminal_aone_high_tail_impossible
#print axioms Actual196C2BOneTerminalAOneHighTailObstruction.actual_terminal_aone_inner_and_tail_bound

end Actual196C2BOneTerminalAOneHighTailObstruction

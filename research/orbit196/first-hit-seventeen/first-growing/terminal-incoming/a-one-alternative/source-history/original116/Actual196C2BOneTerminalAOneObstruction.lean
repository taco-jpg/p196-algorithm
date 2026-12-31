import P196.Actual196C2BOneTerminalAOneCertificate
import P196.Actual196SourceNineE8HighFourthObstruction

/-!
A terminal a=1 actual row cannot have b=1 and n=0. The proof retains
the SAME canonical orbit witness. The accepted six-column actual ancestry
result handles every age and width at least six, including boundary width.
This is one bit restriction, not an exclusion of the whole a=1 arm.
-/
namespace Actual196C2BOneTerminalAOneObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196SourceNineE8HighFourthCertificate
open Actual196SourceNineE8HighFourthObstruction
open Actual196C2BOneTerminalAOneCertificate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem actual_terminal_aone_second_bit_le_fifth
    (t L b c n k v : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hb : b<2) (hc : c<2) (hn : n<2)
    (hk : k<2) (hv : v<2) (hcn : c≤n)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[10,12,4+9*b,9*c,5+9*n,2+v+9*k]) :
    b≤n := by
  by_cases hbn : b≤n
  · exact hbn
  · have hb1 : b=1 := by omega
    have hn0 : n=0 := by omega
    have hc0 : c=0 := by omega
    have hroot : wordPrefix (columnSum d L) 6=[10,12,13,0,5,2+v+9*k] := by
      simpa only [hb1,hn0,hc0,Nat.mul_one,Nat.mul_zero,Nat.add_zero,Nat.reduceAdd] using hp
    exact False.elim (six_ancestor_dead_actual_impossible
      (terminal_aone_bone_nzero_dead k v hk hv) t L d hL hd hroot)

#print axioms Actual196C2BOneTerminalAOneObstruction.actual_terminal_aone_second_bit_le_fifth

end Actual196C2BOneTerminalAOneObstruction

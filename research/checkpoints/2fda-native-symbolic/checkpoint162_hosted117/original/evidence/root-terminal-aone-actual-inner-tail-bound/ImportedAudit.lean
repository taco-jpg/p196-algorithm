import P196.Actual196C2BOneTerminalAOneHighTailObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196SourceNineE8HighFourthCertificate
open Actual196SourceNineE8HighFourthObstruction
open Actual196C2BOneTerminalAOneHighTailCertificate
open Actual196C2BOneTerminalAOneHighTailObstruction

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (t L v : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hv : v<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[10,12,13,9,14,11+v]) : False :=
  @Actual196C2BOneTerminalAOneHighTailObstruction.actual_terminal_aone_high_tail_impossible t L v d hL hv hd hp

example
    (t L b c n k v : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hb : b<2) (hc : c<2) (hn : n<2)
    (hk : k<2) (hv : v<2) (hcb : c≤b) (hcn : c≤n)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[10,12,4+9*b,9*c,5+9*n,2+v+9*k]) :
    c+k≤1 :=
  @Actual196C2BOneTerminalAOneHighTailObstruction.actual_terminal_aone_inner_and_tail_bound t L b c n k v d hL hb hc hn hk hv hcb hcn hd hp

#check @Actual196C2BOneTerminalAOneHighTailObstruction.actual_terminal_aone_high_tail_impossible
#print axioms Actual196C2BOneTerminalAOneHighTailObstruction.actual_terminal_aone_high_tail_impossible
#check @Actual196C2BOneTerminalAOneHighTailObstruction.actual_terminal_aone_inner_and_tail_bound
#print axioms Actual196C2BOneTerminalAOneHighTailObstruction.actual_terminal_aone_inner_and_tail_bound

#check @Actual196C2BOneTerminalAOneHighTailObstruction.actual_terminal_aone_high_tail_impossible
#check @Actual196C2BOneTerminalAOneHighTailObstruction.actual_terminal_aone_inner_and_tail_bound

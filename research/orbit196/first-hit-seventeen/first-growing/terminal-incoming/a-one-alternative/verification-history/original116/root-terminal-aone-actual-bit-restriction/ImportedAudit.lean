import P196.Actual196C2BOneTerminalAOneObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196SourceNineE8HighFourthCertificate
open Actual196C2BOneTerminalAOneCertificate

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (t L b c n k v : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hb : b<2) (hc : c<2) (hn : n<2)
    (hk : k<2) (hv : v<2) (hcn : c≤n)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[10,12,4+9*b,9*c,5+9*n,2+v+9*k]) :
    b≤n :=
  Actual196C2BOneTerminalAOneObstruction.actual_terminal_aone_second_bit_le_fifth t L b c n k v d hL hb hc hn hk hv hcn hd hp

#check @Actual196C2BOneTerminalAOneObstruction.actual_terminal_aone_second_bit_le_fifth
#print axioms Actual196C2BOneTerminalAOneObstruction.actual_terminal_aone_second_bit_le_fifth

#check @Actual196C2BOneTerminalAOneObstruction.actual_terminal_aone_second_bit_le_fifth

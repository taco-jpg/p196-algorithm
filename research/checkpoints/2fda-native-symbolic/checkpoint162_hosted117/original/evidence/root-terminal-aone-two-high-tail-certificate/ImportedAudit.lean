import P196.Actual196C2BOneTerminalAOneHighTailCertificate

open SevenColumn Actual196SourceNineE8HighFourthCertificate
open Actual196C2BOneTerminalAOneHighTailCertificate

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example (v : Nat) (hv : v<2) :
    SixAncestorDead [10,12,13,9,14,11+v] :=
  @Actual196C2BOneTerminalAOneHighTailCertificate.terminal_aone_all_one_dead v hv

#check @Actual196C2BOneTerminalAOneHighTailCertificate.terminal_aone_all_one_dead
#print axioms Actual196C2BOneTerminalAOneHighTailCertificate.terminal_aone_all_one_dead

#check @Actual196C2BOneTerminalAOneHighTailCertificate.terminal_aone_all_one_dead

import P196.Actual196C2BOneTerminalAOneCertificate

open SevenColumn Actual196SourceNineE8HighFourthCertificate

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example (k v : Nat) (hk : k<2) (hv : v<2) :
    SixAncestorDead [10,12,13,0,5,2+v+9*k] :=
  Actual196C2BOneTerminalAOneCertificate.terminal_aone_bone_nzero_dead k v hk hv

#check @Actual196C2BOneTerminalAOneCertificate.terminal_aone_bone_nzero_dead
#print axioms Actual196C2BOneTerminalAOneCertificate.terminal_aone_bone_nzero_dead

#check @Actual196C2BOneTerminalAOneCertificate.terminal_aone_bone_nzero_dead

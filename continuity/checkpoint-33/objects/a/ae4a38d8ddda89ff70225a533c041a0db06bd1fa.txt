import P196.Actual196C2BOneTerminalAOneSavedRows03

open SevenColumn

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example :
    prefixPredecessors [3,12,13,4,4,4] = [[1,16,6,2,2,2],[12,18,4,0,4,0],[12,18,4,0,13,0],[12,18,4,0,13,9],[12,18,13,0,4,0],[12,18,13,0,13,0],[12,18,13,0,13,9],[12,18,13,9,13,0],[12,18,13,9,13,9]] ∧
    prefixPredecessors [3,12,13,9,3,14] = [[1,16,6,4,11,16]] :=
  Actual196C2BOneTerminalAOneSavedRows03.rows_00

#check @Actual196C2BOneTerminalAOneSavedRows03.rows_00
#print axioms Actual196C2BOneTerminalAOneSavedRows03.rows_00

#check @Actual196C2BOneTerminalAOneSavedRows03.rows_00

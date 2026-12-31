import P196.DigitCarry.TerminalSurvivingGrowthReturn

open DecimalDigits Lychrel196 FoldedDecimal PaperSaturatedReturn
open DecimalTwoClockParity DecimalThirdClockAncestry DecimalGrowthAncestry
open DecimalGrowth11Fibers DecimalFifthClockFibers DecimalEntireGrowth11Ancestry
open DecimalRemainingGrowth11Edge DecimalExampleFamilyExclusion

open DecimalPrefixCylinderAncestry DecimalTerminalPrefixCylinderAncestry
open DecimalTerminalNineGrowingCylinders DecimalTerminalSurvivingGrowthReturn

example (t J : Nat) (e : Nat → Nat)
    (ht : 20≤t) (he : Canonical (orbit 196 t) e J) :
    cols (columnSum e J) 0 5 ∉ [[3,14,2,9,12],[3,14,2,14,11],[16,1,5,4,0],[16,1,5,13,0],[16,1,5,13,9],[16,1,14,4,0],[16,1,14,13,0],[16,1,14,13,9],[16,10,5,4,0],[16,10,5,13,0],[16,10,5,13,9],[16,10,14,13,0],[16,10,14,13,9]] := by
  simpa only [badSecondPrefixes] using
    (DecimalTerminalSurvivingGrowthReturn.actual196_no_bad_second_prefix_late t J e ht he)

example (t J : Nat) (e : Nat → Nat)
    (ht : 20≤t) (he : Canonical (orbit 196 t) e J)
    (hp : cols (columnSum e J) 0 5 ∈ [[3,14,2,9,12],[3,14,2,14,11],[16,1,5,4,0],[16,1,5,13,0],[16,1,5,13,9],[16,1,14,4,0],[16,1,14,13,0],[16,1,14,13,9],[16,10,5,4,0],[16,10,5,13,0],[16,10,5,13,9],[16,10,14,4,0],[16,10,14,13,0],[16,10,14,13,9]]) :
    cols (columnSum e J) 0 5=[16,10,14,4,0] := by
  exact DecimalTerminalSurvivingGrowthReturn.actual196_late_second_prefix_unique t J e ht he hp

example (t J : Nat) (e : Nat → Nat)
    (ht : 22≤t) (he : Canonical (orbit 196 t) e J)
    (hp : cols (columnSum e J) 0 5=[14,16,12,18,9]) :
    ∃ d K, Canonical (orbit 196 (t-2)) d K ∧
      cols (columnSum d K) 0 5=[16,10,14,4,0] := by
  exact DecimalTerminalSurvivingGrowthReturn.actual196_surviving_growth_two_earlier t J e ht he hp

#print axioms DecimalTerminalSurvivingGrowthReturn.actual196_no_bad_second_prefix_late
#print axioms DecimalTerminalSurvivingGrowthReturn.actual196_late_second_prefix_unique
#print axioms DecimalTerminalSurvivingGrowthReturn.actual196_surviving_growth_two_earlier

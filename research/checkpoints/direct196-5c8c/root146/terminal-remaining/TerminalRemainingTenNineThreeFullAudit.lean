import P196.DigitCarry.TerminalRemainingTenNineThree

open DecimalDigits Lychrel196 FoldedDecimal PaperSaturatedReturn
open DecimalTwoClockParity DecimalThirdClockAncestry DecimalGrowthAncestry
open DecimalGrowth11Fibers DecimalFifthClockFibers DecimalEntireGrowth11Ancestry
open DecimalRemainingGrowth11Edge DecimalExampleFamilyExclusion
open DecimalPrefixCylinderAncestry DecimalTerminalPrefixCylinderAncestry
open DecimalTerminalNineGrowingCylinders DecimalTerminalSurvivingGrowthReturn
open DecimalTerminalRemainingTenNineThree

example (t J : Nat) (e : Nat → Nat)
    (ht : 42≤t) (he : Canonical (orbit 196 t) e J) :
    cols (columnSum e J) 0 5 ∉ [[10,9,3,4,0],[10,9,3,13,0]] := by
  simpa only [rejectedRemainingPrefixes] using
    (DecimalTerminalRemainingTenNineThree.actual196_no_rejected_remaining_prefix_late t J e ht he)

example (t J : Nat) (e : Nat → Nat)
    (ht : 42≤t) (he : Canonical (orbit 196 t) e J)
    (hp : cols (columnSum e J) 0 5 ∈ [[10,9,3,4,0],[10,9,3,13,0],[10,9,3,13,9]]) :
    cols (columnSum e J) 0 5=[10,9,3,13,9] := by
  exact DecimalTerminalRemainingTenNineThree.actual196_remaining_three_unique t J e ht he hp

example (t J : Nat) (e : Nat → Nat)
    (ht : 47≤t) (he : Canonical (orbit 196 t) e J)
    (hp : cols (columnSum e J) 0 5=[16,10,14,4,0]) :
    ∃ d K, Canonical (orbit 196 (t-5)) d K ∧
      cols (columnSum d K) 0 5=[10,9,3,13,9] := by
  exact DecimalTerminalRemainingTenNineThree.actual196_sixteen_ten_fourteen_five_earlier t J e ht he hp

example (t J : Nat) (e : Nat → Nat)
    (ht : 49≤t) (he : Canonical (orbit 196 t) e J)
    (hp : cols (columnSum e J) 0 5=[14,16,12,18,9]) :
    ∃ f W, Canonical (orbit 196 (t-7)) f W ∧
      cols (columnSum f W) 0 5=[10,9,3,13,9] := by
  exact DecimalTerminalRemainingTenNineThree.actual196_surviving_growth_seven_earlier t J e ht he hp

#print axioms DecimalTerminalRemainingTenNineThree.actual196_no_rejected_remaining_prefix_late
#print axioms DecimalTerminalRemainingTenNineThree.actual196_remaining_three_unique
#print axioms DecimalTerminalRemainingTenNineThree.actual196_sixteen_ten_fourteen_five_earlier
#print axioms DecimalTerminalRemainingTenNineThree.actual196_surviving_growth_seven_earlier

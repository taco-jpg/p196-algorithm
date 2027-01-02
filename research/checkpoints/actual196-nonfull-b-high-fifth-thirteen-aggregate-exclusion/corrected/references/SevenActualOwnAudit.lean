namespace NonfullBThirteenSevenTenthActualAncestryAudit

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge CarryHistory
open OverflowCarryNormalization SevenColumnProjection SevenColumn.Certificate Agent124.PrefixK
set_option autoImplicit false
set_option Elab.async false

example
    (t L a b c : Nat) (d : Nat → Nat)
    (late : 33≤t) (canonical : Canonical (orbit 196 t) d L)
    (choice : ((a=5 ∧ b=9 ∧ (c=1 ∨ c=2)) ∨
      ((a=5 ∨ a=14) ∧ b=18 ∧ (c=1 ∨ c=2 ∨ c=10 ∨ c=11))))
    (word : wordPrefix (columnSum d L) 10=[10,12,18,11,17,17,13,a,b,c]) : False :=
  P196.Actual196NongrowthAdjacency.NonfullBThirteenSevenTenthActualAncestry.actual_thirteen_seven_tenth_family_impossible t L a b c d late canonical choice word

#check P196.Actual196NongrowthAdjacency.NonfullBThirteenSevenTenthActualAncestry.actual_thirteen_seven_tenth_family_impossible
#print axioms P196.Actual196NongrowthAdjacency.NonfullBThirteenSevenTenthActualAncestry.actual_thirteen_seven_tenth_family_impossible

end NonfullBThirteenSevenTenthActualAncestryAudit

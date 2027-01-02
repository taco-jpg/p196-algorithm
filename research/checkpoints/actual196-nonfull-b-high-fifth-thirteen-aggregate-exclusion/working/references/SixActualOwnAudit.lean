namespace NonfullBThirteenFiveNineTenthActualAncestryAudit

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge CarryHistory
open OverflowCarryNormalization SevenColumnProjection SevenColumn.Certificate Agent124.PrefixK
set_option autoImplicit false
set_option Elab.async false

example
    (t L c : Nat) (d : Nat → Nat)
    (late : 33≤t) (canonical : Canonical (orbit 196 t) d L)
    (choice : c=14 ∨ c=15)
    (word : wordPrefix (columnSum d L) 10=[10,12,18,11,17,17,13,5,9,c]) : False :=
  P196.Actual196NongrowthAdjacency.NonfullBThirteenFiveNineTenthActualAncestry.actual_thirteen_five_nine_tenth_family_impossible t L c d late canonical choice word

#check P196.Actual196NongrowthAdjacency.NonfullBThirteenFiveNineTenthActualAncestry.actual_thirteen_five_nine_tenth_family_impossible
#print axioms P196.Actual196NongrowthAdjacency.NonfullBThirteenFiveNineTenthActualAncestry.actual_thirteen_five_nine_tenth_family_impossible

end NonfullBThirteenFiveNineTenthActualAncestryAudit

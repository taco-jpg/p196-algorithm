import P196.Actual196NongrowthAdjacency.NonfullBHighFifthFifteenImpossible

namespace NonfullBHighFifthFifteenImpossibleAudit
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open P196.Actual196NongrowthAdjacency.NonfullBSixthCoupling
open P196.Actual196NongrowthAdjacency.NonfullBLowOneFifthAncestry
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthFifteenImpossible

set_option autoImplicit false
set_option Elab.async false

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneFifthEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1)
    (qSeventeen : columnSum e9 J 5=17)
    (qFifteen : columnSum e9 J 6=15) : False := by
  exact supplied_nonfull_B_high_fifth_fifteen_impossible t L m J b j d e f g u v e6 e7 e8 e9 sixth earlier bOne jZero kOne qSeventeen qFifteen

#check supplied_nonfull_B_high_fifth_fifteen_impossible
#print axioms supplied_nonfull_B_high_fifth_fifteen_impossible
end NonfullBHighFifthFifteenImpossibleAudit

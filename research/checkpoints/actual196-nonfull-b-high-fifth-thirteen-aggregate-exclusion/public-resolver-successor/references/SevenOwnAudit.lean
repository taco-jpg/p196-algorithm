namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenSevenImpossible.FullAudit

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow
open P196.Actual196NongrowthAdjacency.NonfullBSixthCoupling
open P196.Actual196NongrowthAdjacency.NonfullBSeventhCoupling
open P196.Actual196NongrowthAdjacency.NonfullBLowOneFifthAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLowOneLargeEighteenAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLargeZeroBitHighReflected
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthSeventhForwardHistory
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthSevenForwardHistory
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenSevenNineImpossible
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeOneImpossible
open SevenColumn
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenSevenImpossible

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (largeRow : columnSum e9 J 1=12) (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1)
    (seven : columnSum f L 8=7)
    (thirteen : columnSum e9 J 6=13) :
    (EighthSevenForwardHistory t L m J b j d e f g u v e6 e7 e8 e9 ∧
      columnSum v (L-2) 8=0 ∧
      ((columnSum e9 J 6=13 ∧ columnSum v (L-2) 7=3) ∨
        (columnSum e9 J 6=14 ∧ columnSum v (L-2) 7=12))) ∧
    (((columnSum e9 J 7=5 ∧ columnSum e9 J 8=9 ∧
        (columnSum e9 J 9=1 ∨ columnSum e9 J 9=2)) ∨
      ((columnSum e9 J 7=5 ∨ columnSum e9 J 7=14) ∧
        columnSum e9 J 8=18 ∧
        (columnSum e9 J 9=1 ∨ columnSum e9 J 9=2 ∨
          columnSum e9 J 9=10 ∨ columnSum e9 J 9=11)))) ∧
    wordPrefix (columnSum e9 J) 10=
      [10,12,18,11,17,17,13,columnSum e9 J 7,columnSum e9 J 8,columnSum e9 J 9] ∧
    Canonical (orbit 196 (((t-5)-3)-1)) e9 J ∧
    33≤((t-5)-3)-1 :=
  P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenSevenImpossible.supplied_nonfull_B_high_fifth_thirteen_seven_source_family t L m J b j d e f g u v e6 e7 e8 e9 sixth earlier largeRow bOne jZero kOne seven thirteen

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenSevenImpossible.supplied_nonfull_B_high_fifth_thirteen_seven_source_family
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenSevenImpossible.supplied_nonfull_B_high_fifth_thirteen_seven_source_family

private theorem imported_thirteen_three_one_source_ports
    (Q7 Q8 low8 high7 high8 high9 low9 : Nat)
    (choices : (Q7=5 ∧ high7=0 ∧ low8=0) ∨
      (Q7=14 ∧ high7=1 ∧ low8=1))
    (qBound : Q8≤18) (h8Bit : high8≤1) (h9Bit : high9≤1)
    (reverse8 : high8=(Q8+high9)/10)
    (growth8 : 14=(Q8+low8)%10+(Q7+high8)%10)
    (nextLow : low9=(Q8+low8)/10) :
    (Q7=5 ∧ Q8=9 ∧ low9=0 ∧ high9=0) ∨
      ((Q7=5 ∨ Q7=14) ∧ Q8=18 ∧ low9=1) :=
  sevenThirteenOne[thirteen_three_one_source_ports] Q7 Q8 low8 high7 high8 high9 low9 choices qBound h8Bit h9Bit reverse8 growth8 nextLow

#check imported_thirteen_three_one_source_ports
#print axioms imported_thirteen_three_one_source_ports

private theorem imported_growing_source_balance (A B p a z r : Nat)
    (hB : 1 ≤ B) (hB8 : B ≤ 8)
    (hp : p < 2) (ha : a < 19) (hz : z < 2) (hr : r < 2)
    (hy : SevenColumn.carry (A+9*p) z = p)
    (hv : A+B = SevenColumn.lowDigit a p + SevenColumn.lowDigit (A+9*p) z)
    (hreverse : SevenColumn.carry a r = z) :
    a = B+9*z ∧ SevenColumn.carry a p = z :=
  Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance A B p a z r hB hB8 hp ha hz hr hy hv hreverse

#check imported_growing_source_balance
#print axioms imported_growing_source_balance

private theorem imported_ng_zero_zero_zero (x a b : Nat)
    (h : thirteenFourOriginal[NgCell] x 0 0 0 a b) : x=0 ∧ a=0 ∧ b=0 :=
  thirteenFourOriginal[ng_zero_zero_zero] x a b h

#check imported_ng_zero_zero_zero
#print axioms imported_ng_zero_zero_zero

private theorem imported_ng_zero_one_zero (x a b : Nat)
    (h : thirteenFourOriginal[NgCell] x 0 1 0 a b) : x=10 ∧ a=1 ∧ b=0 :=
  thirteenFourOriginal[ng_zero_one_zero] x a b h

#check imported_ng_zero_one_zero
#print axioms imported_ng_zero_one_zero

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenSevenImpossible.FullAudit

namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenSevenImpossible.ActualAttachmentAudit

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow
open P196.Actual196NongrowthAdjacency.NonfullBSixthCoupling
open P196.Actual196NongrowthAdjacency.NonfullBSeventhCoupling
open P196.Actual196NongrowthAdjacency.NonfullBLowOneFifthAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLowOneLargeEighteenAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLargeZeroBitHighReflected
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthSeventhForwardHistory
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthSevenForwardHistory
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenSevenNineImpossible
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeOneImpossible
open SevenColumn
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenSevenImpossible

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

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (largeRow : columnSum e9 J 1=12) (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1)
    (seven : columnSum f L 8=7)
    (thirteen : columnSum e9 J 6=13) : False :=
  P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenSevenImpossible.supplied_nonfull_B_high_fifth_thirteen_seven_impossible t L m J b j d e f g u v e6 e7 e8 e9 sixth earlier largeRow bOne jZero kOne seven thirteen

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenSevenImpossible.supplied_nonfull_B_high_fifth_thirteen_seven_impossible
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenSevenImpossible.supplied_nonfull_B_high_fifth_thirteen_seven_impossible

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenSevenImpossible.ActualAttachmentAudit

namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenSevenImpossible.DirectSeventhAudit

set_option autoImplicit false
set_option Elab.async false

private theorem imported_thirteen_three_seventh_ports
    (E F A Q el er fl fr al ar qh qn qNext : Nat)
    (first : thirteenFourOriginal[NgCell] E 1 0 3 el er)
    (second : thirteenFourOriginal[NgCell] F 0 0 E fl fr)
    (third : thirteenFourOriginal[NgCell] A 1 1 F al ar)
    (_qBound : Q≤18) (qhBit : qh≤1) (_qnBit : qn≤1)
    (qReverse : qh=(Q+qn)/10)
    (qNextLow : qNext=(Q+1)/10)
    (qGrow : A=(Q+1)%10+(13+qh)%10) :
    E=1 ∧ F=0 ∧ A=9 ∧ el=0 ∧ er=0 ∧ fl=0 ∧ fr=1 ∧ al=1 ∧ ar=1 ∧
    ((Q=5 ∧ qh=0 ∧ qNext=0) ∨ (Q=14 ∧ qh=1 ∧ qNext=1)) :=
  sevenThirteenEarlier[thirteen_three_seventh_ports] E F A Q el er fl fr al ar qh qn qNext first second third _qBound qhBit _qnBit qReverse qNextLow qGrow

example
    (E F A Q el er fl fr al ar qh qn qNext : Nat)
    (first : thirteenFourOriginal[NgCell] E 1 0 3 el er)
    (second : thirteenFourOriginal[NgCell] F 0 0 E fl fr)
    (third : thirteenFourOriginal[NgCell] A 1 1 F al ar)
    (_qBound : Q≤18) (qhBit : qh≤1) (_qnBit : qn≤1)
    (qReverse : qh=(Q+qn)/10)
    (qNextLow : qNext=(Q+1)/10)
    (qGrow : A=(Q+1)%10+(13+qh)%10) :
    E=1 ∧ F=0 ∧ A=9 ∧ el=0 ∧ er=0 ∧ fl=0 ∧ fr=1 ∧ al=1 ∧ ar=1 ∧
    ((Q=5 ∧ qh=0 ∧ qNext=0) ∨ (Q=14 ∧ qh=1 ∧ qNext=1)) :=
  @imported_thirteen_three_seventh_ports E F A Q el er fl fr al ar qh qn qNext first second third _qBound qhBit _qnBit qReverse qNextLow qGrow

#check imported_thirteen_three_seventh_ports
#print axioms imported_thirteen_three_seventh_ports

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenSevenImpossible.DirectSeventhAudit

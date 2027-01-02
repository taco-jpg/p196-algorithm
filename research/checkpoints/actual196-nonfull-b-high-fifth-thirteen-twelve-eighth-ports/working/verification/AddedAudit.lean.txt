namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenTwelveEighthPorts.FullAudit

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow
open P196.Actual196NongrowthAdjacency.NonfullBSixthCoupling
open P196.Actual196NongrowthAdjacency.NonfullBSeventhCoupling
open P196.Actual196NongrowthAdjacency.NonfullBLowOneFifthAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLowOneLargeEighteenAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLargeZeroBitHighReflected
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenThreeImpossible
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthFourProfile

open P196.Actual196NongrowthAdjacency.NonfullBHighFifthSeventhForwardHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

private theorem imported_thirteen_four_seventh_ports
    (E F A Q el er fl fr al ar qh qn qNext : Nat)
    (first : thirteenFourOriginal[NgCell] E 1 0 12 el er)
    (second : thirteenFourOriginal[NgCell] F 0 0 E fl fr)
    (third : thirteenFourOriginal[NgCell] A 1 1 F al ar)
    (_qBound : Q≤18) (qhBit : qh≤1) (_qnBit : qn≤1)
    (qReverse : qh=(Q+qn)/10)
    (qNextLow : qNext=(Q+1)/10)
    (qGrow : A=(Q+1)%10+(13+qh)%10) :
    E=5 ∧ F=2 ∧ A=10 ∧ el=0 ∧ er=1 ∧ fl=0 ∧ fr=1 ∧ al=1 ∧ ar=1 ∧
    ((Q=6 ∧ qh=0 ∧ qNext=0) ∨ (Q=15 ∧ qh=1 ∧ qNext=1)) := by
  exact thirteenPortsEarlier[thirteen_four_seventh_ports] E F A Q el er fl fr al ar qh qn qNext first second third _qBound qhBit _qnBit qReverse qNextLow qGrow

#check imported_thirteen_four_seventh_ports
#print axioms imported_thirteen_four_seventh_ports

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (largeRow : columnSum e9 J 1=12) (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1)
    (thirteen : columnSum e9 J 6=13) (twelve : columnSum v (L-2) 7=12) :
    columnSum e6 (L-2) 7=5 ∧ columnSum e7 (L-2) 7=2 ∧
    columnSum e8 (L-2) 7=10 ∧
    DecimalDigits.carry (columnSum e6 (L-2)) 8=0 ∧
    DecimalDigits.carry (columnSum e6 (L-2)) (L-2-8)=1 ∧
    DecimalDigits.carry (columnSum e7 (L-2)) 8=0 ∧
    DecimalDigits.carry (columnSum e7 (L-2)) (L-2-8)=1 ∧
    DecimalDigits.carry (columnSum e8 (L-2)) 8=1 ∧
    DecimalDigits.carry (columnSum e8 (L-2)) (L-2-8)=1 ∧
    ((columnSum e9 J 7=6 ∧
        DecimalDigits.carry (columnSum e9 J) (J-7)=0 ∧
        DecimalDigits.carry (columnSum e9 J) 8=0) ∨
      (columnSum e9 J 7=15 ∧
        DecimalDigits.carry (columnSum e9 J) (J-7)=1 ∧
        DecimalDigits.carry (columnSum e9 J) 8=1)) ∧
    columnSum e8 (L-2) 8≤16 := by
  exact P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenTwelveEighthPorts.supplied_nonfull_B_high_fifth_thirteen_twelve_eighth_source_ports t L m J b j d e f g u v e6 e7 e8 e9 sixth earlier largeRow bOne jZero kOne thirteen twelve

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenTwelveEighthPorts.supplied_nonfull_B_high_fifth_thirteen_twelve_eighth_source_ports
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenTwelveEighthPorts.supplied_nonfull_B_high_fifth_thirteen_twelve_eighth_source_ports

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenTwelveEighthPorts.FullAudit

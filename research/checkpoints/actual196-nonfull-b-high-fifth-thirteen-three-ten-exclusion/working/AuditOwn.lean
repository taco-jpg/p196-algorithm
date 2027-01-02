namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeTenImpossible.FullAudit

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

macro "thirteenThreeTenPrivate[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeTenImpossible
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeTenImpossible
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private theorem audited_thirteen_three_seventh_ports
    (E F A Q el er fl fr al ar qh qn qNext : Nat)
    (first : thirteenFourOriginal[NgCell] E 1 0 3 el er)
    (second : thirteenFourOriginal[NgCell] F 0 0 E fl fr)
    (third : thirteenFourOriginal[NgCell] A 1 1 F al ar)
    (_qBound : Q≤18) (qhBit : qh≤1) (_qnBit : qn≤1)
    (qReverse : qh=(Q+qn)/10)
    (qNextLow : qNext=(Q+1)/10)
    (qGrow : A=(Q+1)%10+(13+qh)%10) :
    E=1 ∧ F=0 ∧ A=9 ∧ el=0 ∧ er=0 ∧ fl=0 ∧ fr=1 ∧ al=1 ∧ ar=1 ∧
    ((Q=5 ∧ qh=0 ∧ qNext=0) ∨ (Q=14 ∧ qh=1 ∧ qNext=1)) := by
  exact thirteenThreeTenPrivate[thirteen_three_seventh_ports] E F A Q el er fl fr al ar qh qn qNext first second third _qBound qhBit _qnBit qReverse qNextLow qGrow

#check audited_thirteen_three_seventh_ports
#print axioms audited_thirteen_three_seventh_ports

private theorem audited_thirteen_three_ten_eighth_ports
    (E F A el er fl fr al ar : Nat)
    (first : thirteenFourOriginal[NgCell] E 0 0 10 el er)
    (second : thirteenFourOriginal[NgCell] F 0 1 E fl fr)
    (third : thirteenFourOriginal[NgCell] A 1 1 F al ar) :
    E=5 ∧ F=12 ∧ A=15 ∧ el=0 ∧ er=0 ∧ fl=1 ∧ fr=1 ∧ al=1 ∧ ar=1 := by
  exact thirteenThreeTenPrivate[thirteen_three_ten_eighth_ports] E F A el er fl fr al ar first second third

#check audited_thirteen_three_ten_eighth_ports
#print axioms audited_thirteen_three_ten_eighth_ports

private theorem audited_thirteen_three_fifteen_source_ports
    (Q7 Q8 low8 high7 high8 high9 : Nat)
    (choices : (Q7=5 ∧ high7=0 ∧ low8=0) ∨
      (Q7=14 ∧ high7=1 ∧ low8=1))
    (qBound : Q8≤18) (h8Bit : high8≤1) (h9Bit : high9≤1)
    (reverse8 : high8=(Q8+high9)/10)
    (growth8 : 15=(Q8+low8)%10+(Q7+high8)%10) :
    Q7=5 ∧ Q8=9 ∧ low8=0 ∧ high8=1 ∧ high9=1 := by
  exact thirteenThreeTenPrivate[thirteen_three_fifteen_source_ports] Q7 Q8 low8 high7 high8 high9 choices qBound h8Bit h9Bit reverse8 growth8

#check audited_thirteen_three_fifteen_source_ports
#print axioms audited_thirteen_three_fifteen_source_ports

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (largeRow : columnSum e9 J 1=12) (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1)
    (thirteen : columnSum e9 J 6=13) (three : columnSum v (L-2) 7=3)
    (ten : columnSum v (L-2) 8=10) : False := by
  exact P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeTenImpossible.supplied_nonfull_B_high_fifth_thirteen_three_ten_impossible t L m J b j d e f g u v e6 e7 e8 e9 sixth earlier largeRow bOne jZero kOne thirteen three ten

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeTenImpossible.supplied_nonfull_B_high_fifth_thirteen_three_ten_impossible
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeTenImpossible.supplied_nonfull_B_high_fifth_thirteen_three_ten_impossible

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeTenImpossible.FullAudit

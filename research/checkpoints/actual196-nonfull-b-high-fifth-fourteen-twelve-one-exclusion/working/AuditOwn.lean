namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveOneImpossible.FullAudit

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

macro "fourteenTwelveOnePrivate[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveOneImpossible
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveOneImpossible
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private theorem audited_fourteen_twelve_seventh_ports
    (E F A Q el er fl fr al ar qh qn qNext : Nat)
    (first : thirteenFourOriginal[NgCell] E 1 1 12 el er)
    (second : thirteenFourOriginal[NgCell] F 0 0 E fl fr)
    (third : thirteenFourOriginal[NgCell] A 1 1 F al ar)
    (_qBound : Q≤18) (qhBit : qh≤1) (_qnBit : qn≤1)
    (qReverse : qh=(Q+qn)/10)
    (qNextLow : qNext=(Q+1)/10)
    (qGrow : A=(Q+1)%10+(14+qh)%10) :
    E=15 ∧ F=7 ∧ A=13 ∧ el=1 ∧ er=1 ∧ fl=0 ∧ fr=1 ∧ al=1 ∧ ar=0 ∧
    ((Q=8 ∧ qh=0 ∧ qNext=0) ∨ (Q=17 ∧ qh=1 ∧ qNext=1)) := by
  exact fourteenTwelveOnePrivate[fourteen_twelve_seventh_ports] E F A Q el er fl fr al ar qh qn qNext first second third _qBound qhBit _qnBit qReverse qNextLow qGrow

#check audited_fourteen_twelve_seventh_ports
#print axioms audited_fourteen_twelve_seventh_ports

private theorem audited_fourteen_twelve_one_eighth_ports
    (E F A el er fl fr al ar : Nat)
    (first : thirteenFourOriginal[NgCell] E 1 1 1 el er)
    (second : thirteenFourOriginal[NgCell] F 0 1 E fl fr)
    (third : thirteenFourOriginal[NgCell] A 1 0 F al ar) :
    E=10 ∧ F=15 ∧ A=7 ∧ el=1 ∧ er=0 ∧ fl=1 ∧ fr=0 ∧ al=0 ∧ ar=0 := by
  exact fourteenTwelveOnePrivate[fourteen_twelve_one_eighth_ports] E F A el er fl fr al ar first second third

#check audited_fourteen_twelve_one_eighth_ports
#print axioms audited_fourteen_twelve_one_eighth_ports

private theorem audited_fourteen_twelve_seven_source_ports
    (Q7 Q8 low8 high7 high8 high9 : Nat)
    (choices : (Q7=8 ∧ high7=0 ∧ low8=0) ∨
      (Q7=17 ∧ high7=1 ∧ low8=1))
    (qBound : Q8≤18) (h8Bit : high8≤1) (h9Bit : high9≤1)
    (reverse8 : high8=(Q8+high9)/10)
    (growth8 : 7=(Q8+low8)%10+(Q7+high8)%10) :
    Q7=17 ∧ Q8=9 ∧ low8=1 ∧ high8=0 ∧ high9=0 := by
  exact fourteenTwelveOnePrivate[fourteen_twelve_seven_source_ports] Q7 Q8 low8 high7 high8 high9 choices qBound h8Bit h9Bit reverse8 growth8

#check audited_fourteen_twelve_seven_source_ports
#print axioms audited_fourteen_twelve_seven_source_ports

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (largeRow : columnSum e9 J 1=12) (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1)
    (fourteen : columnSum e9 J 6=14) (twelve : columnSum v (L-2) 7=12)
    (one : columnSum v (L-2) 8=1) : False := by
  exact P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveOneImpossible.supplied_nonfull_B_high_fifth_fourteen_twelve_one_impossible t L m J b j d e f g u v e6 e7 e8 e9 sixth earlier largeRow bOne jZero kOne fourteen twelve one

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveOneImpossible.supplied_nonfull_B_high_fifth_fourteen_twelve_one_impossible
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveOneImpossible.supplied_nonfull_B_high_fifth_fourteen_twelve_one_impossible

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveOneImpossible.FullAudit

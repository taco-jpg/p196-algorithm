namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveFifteenImpossible.FullAudit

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

open P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthNineTail

macro "fourteenFifteenPrivate[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveFifteenImpossible
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveFifteenImpossible
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private theorem imported_fourteen_twelve_seventh_ports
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
  exact fourteenFifteenEarlier[fourteen_twelve_seventh_ports] E F A Q el er fl fr al ar qh qn qNext first second third _qBound qhBit _qnBit qReverse qNextLow qGrow

#check imported_fourteen_twelve_seventh_ports
#print axioms imported_fourteen_twelve_seventh_ports

private theorem audited_fourteen_twelve_fifteen_eighth_ports
    (E F A el er fl fr al ar : Nat)
    (first : thirteenFourOriginal[NgCell] E 1 1 15 el er)
    (second : thirteenFourOriginal[NgCell] F 0 1 E fl fr)
    (third : thirteenFourOriginal[NgCell] A 1 0 F al ar) :
    E=17 ∧ F=18 ∧ A=8 ∧ el=1 ∧ er=0 ∧ fl=1 ∧ fr=1 ∧ al=0 ∧ ar=1 := by
  exact fourteenFifteenPrivate[fourteen_twelve_fifteen_eighth_ports] E F A el er fl fr al ar first second third

#check audited_fourteen_twelve_fifteen_eighth_ports
#print axioms audited_fourteen_twelve_fifteen_eighth_ports

private theorem audited_fourteen_eight_ninth_upper
    (Q7 Q8 Q9 low8 low9 high7 high8 high9 A9 : Nat)
    (choices : (Q7=8 ∧ high7=0 ∧ low8=0) ∨
      (Q7=17 ∧ high7=1 ∧ low8=1))
    (qBound : Q8≤18) (h8Bit : high8≤1) (h9Bit : high9≤1)
    (reverse8 : high8=(Q8+high9)/10)
    (growth8 : 8=(Q8+low8)%10+(Q7+high8)%10)
    (growth9 : A9=(Q9+low9)%10+(Q8+high9)%10) :
    A9≤10 := by
  exact fourteenFifteenPrivate[fourteen_eight_ninth_upper] Q7 Q8 Q9 low8 low9 high7 high8 high9 A9 choices qBound h8Bit h9Bit reverse8 growth8 growth9

#check audited_fourteen_eight_ninth_upper
#print axioms audited_fourteen_eight_ninth_upper

private theorem audited_fourteen_fifteen_ninth_small
    (E F A V el er fl fr al ar : Nat)
    (first : thirteenFourOriginal[NgCell] E 1 0 V el er)
    (second : thirteenFourOriginal[NgCell] F 1 1 E fl fr)
    (third : thirteenFourOriginal[NgCell] A 0 1 F al ar)
    (upper : A≤10) : V=1 ∨ V=2 := by
  exact fourteenFifteenPrivate[fourteen_fifteen_ninth_small] E F A V el er fl fr al ar first second third upper

#check audited_fourteen_fifteen_ninth_small
#print axioms audited_fourteen_fifteen_ninth_small

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (largeRow : columnSum e9 J 1=12) (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1)
    (fourteen : columnSum e9 J 6=14) (twelve : columnSum v (L-2) 7=12)
    (fifteen : columnSum v (L-2) 8=15) : False := by
  exact P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveFifteenImpossible.supplied_nonfull_B_high_fifth_fourteen_twelve_fifteen_impossible t L m J b j d e f g u v e6 e7 e8 e9 sixth earlier largeRow bOne jZero kOne fourteen twelve fifteen

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveFifteenImpossible.supplied_nonfull_B_high_fifth_fourteen_twelve_fifteen_impossible
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveFifteenImpossible.supplied_nonfull_B_high_fifth_fourteen_twelve_fifteen_impossible

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveFifteenImpossible.FullAudit

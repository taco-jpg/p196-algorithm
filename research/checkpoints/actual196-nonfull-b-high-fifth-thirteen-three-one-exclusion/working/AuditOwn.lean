namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeOneImpossible.FullAudit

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
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthSourceSixthRestriction
open P196.Actual196NongrowthAdjacency.NonfullBThirteenOneTenthActualAncestry

macro "thirteenOnePrivate[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeOneImpossible
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeOneImpossible
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private theorem audited_thirteen_three_one_source_ports
    (Q7 Q8 low8 high7 high8 high9 low9 : Nat)
    (choices : (Q7=5 ∧ high7=0 ∧ low8=0) ∨
      (Q7=14 ∧ high7=1 ∧ low8=1))
    (qBound : Q8≤18) (h8Bit : high8≤1) (h9Bit : high9≤1)
    (reverse8 : high8=(Q8+high9)/10)
    (growth8 : 14=(Q8+low8)%10+(Q7+high8)%10)
    (nextLow : low9=(Q8+low8)/10) :
    (Q7=5 ∧ Q8=9 ∧ low9=0 ∧ high9=0) ∨
      ((Q7=5 ∨ Q7=14) ∧ Q8=18 ∧ low9=1) := by
  exact thirteenOnePrivate[thirteen_three_one_source_ports] Q7 Q8 low8 high7 high8 high9 low9 choices qBound h8Bit h9Bit reverse8 growth8 nextLow

#check audited_thirteen_three_one_source_ports
#print axioms audited_thirteen_three_one_source_ports

private theorem audited_thirteen_three_one_ninth_flat_values
    (E F A V U G T el er fl fr al ar gl gr vh vn uh un : Nat)
    (first : thirteenFourOriginal[NgCell] E 0 1 V el er)
    (second : thirteenFourOriginal[NgCell] F 1 0 E fl fr)
    (third : thirteenFourOriginal[NgCell] A 1 1 F al ar)
    (outer : thirteenFourOriginal[NgCell] G 1 1 T gl gr)
    (vhBit : vh≤1) (vnBit : vn≤1) (uhBit : uh≤1) (unBit : un≤1)
    (vReverse : vh=(V+vn)/10)
    (uReverse : uh=(U+un)/10)
    (vGrow : U=V%10+(1+vh)%10)
    (uGrow : G=U%10+(4+uh)%10)
    (letters : T=4 ∨ T=7 ∨ T=9) : A=12 ∨ A=13 := by
  exact thirteenOnePrivate[thirteen_three_one_ninth_flat_values] E F A V U G T el er fl fr al ar gl gr vh vn uh un first second third outer vhBit vnBit uhBit unBit vReverse uReverse vGrow uGrow letters

#check audited_thirteen_three_one_ninth_flat_values
#print axioms audited_thirteen_three_one_ninth_flat_values

private theorem audited_thirteen_three_one_ninth_source_choices
    (Q7 Q8 Q9 low9 high9 qn A : Nat)
    (previous : (Q7=5 ∧ Q8=9 ∧ low9=0 ∧ high9=0) ∨
      ((Q7=5 ∨ Q7=14) ∧ Q8=18 ∧ low9=1))
    (qnBit : qn≤1) (highBit : high9≤1)
    (reverse9 : high9=(Q9+qn)/10)
    (growth9 : A=(Q9+low9)%10+(Q8+high9)%10)
    (values : A=12 ∨ A=13) :
    (Q7=5 ∧ Q8=9 ∧ (Q9=3 ∨ Q9=4)) ∨
      ((Q7=5 ∨ Q7=14) ∧ Q8=18 ∧ (Q9=3 ∨ Q9=4 ∨ Q9=12 ∨ Q9=13)) := by
  exact thirteenOnePrivate[thirteen_three_one_ninth_source_choices] Q7 Q8 Q9 low9 high9 qn A previous qnBit highBit reverse9 growth9 values

#check audited_thirteen_three_one_ninth_source_choices
#print axioms audited_thirteen_three_one_ninth_source_choices

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (largeRow : columnSum e9 J 1=12) (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1)
    (thirteen : columnSum e9 J 6=13) (three : columnSum v (L-2) 7=3)
    (one : columnSum v (L-2) 8=1) : False := by
  exact P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeOneImpossible.supplied_nonfull_B_high_fifth_thirteen_three_one_impossible t L m J b j d e f g u v e6 e7 e8 e9 sixth earlier largeRow bOne jZero kOne thirteen three one

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeOneImpossible.supplied_nonfull_B_high_fifth_thirteen_three_one_impossible
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeOneImpossible.supplied_nonfull_B_high_fifth_thirteen_three_one_impossible

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeOneImpossible.FullAudit

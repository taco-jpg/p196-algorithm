namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeSixImpossible.FullAudit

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
open P196.Actual196NongrowthAdjacency.NonfullBThirteenFiveNineTenthActualAncestry

macro "thirteenSixPrivate[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeSixImpossible
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeSixImpossible
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private theorem audited_thirteen_three_six_ninth_choice
    (Q E F A V U G T el er fl fr al ar gl gr vh vn un qn : Nat)
    (first : thirteenFourOriginal[NgCell] E 0 0 V el er)
    (second : thirteenFourOriginal[NgCell] F 1 1 E fl fr)
    (third : thirteenFourOriginal[NgCell] A 1 0 F al ar)
    (outer : thirteenFourOriginal[NgCell] G 0 1 T gl gr)
    (vhBit : vh≤1) (vnBit : vn≤1) (unBit : un≤1) (qnBit : qn≤1)
    (vReverse : vh=(V+vn)/10)
    (uReverse : 0=(U+un)/10)
    (qReverse : 1=(Q+qn)/10)
    (qGrow : A=Q%10)
    (vGrow : U=V%10+(6+vh)%10)
    (uGrow : G=(U+1)%10+9)
    (letters : T=4 ∨ T=7 ∨ T=9) : Q=14 ∨ Q=15 := by
  exact thirteenSixPrivate[thirteen_three_six_ninth_choice] Q E F A V U G T el er fl fr al ar gl gr vh vn un qn first second third outer vhBit vnBit unBit qnBit vReverse uReverse qReverse qGrow vGrow uGrow letters

#check audited_thirteen_three_six_ninth_choice
#print axioms audited_thirteen_three_six_ninth_choice

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (largeRow : columnSum e9 J 1=12) (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1)
    (thirteen : columnSum e9 J 6=13) (three : columnSum v (L-2) 7=3)
    (six : columnSum v (L-2) 8=6) : False := by
  exact P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeSixImpossible.supplied_nonfull_B_high_fifth_thirteen_three_six_impossible t L m J b j d e f g u v e6 e7 e8 e9 sixth earlier largeRow bOne jZero kOne thirteen three six

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeSixImpossible.supplied_nonfull_B_high_fifth_thirteen_three_six_impossible
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeSixImpossible.supplied_nonfull_B_high_fifth_thirteen_three_six_impossible

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeSixImpossible.FullAudit

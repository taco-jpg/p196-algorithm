namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenTwelveNineImpossible.FullAudit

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
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenTwelveEighthPorts

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

macro "thirteenNineOwn[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenTwelveNineImpossible
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenTwelveNineImpossible
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private theorem literal_twelve_nine_eighth_values
    (G U V gl gr un vh vn : Nat)
    (outer : thirteenFourOriginal[NgCell] G 0 1 9 gl gr)
    (uReverse : 0=(U+un)/10)
    (uGrow : G=(U+1)%10+9)
    (_vBound : V≤18) (vhBit : vh≤1) (_vnBit : vn≤1)
    (vReverse : vh=(V+vn)/10)
    (vGrow : U=(V+1)%10+(12+vh)%10) :
    V=1 ∨ V=6 ∨ V=10 ∨ V=15 := by
  exact thirteenNineOwn[twelve_nine_eighth_values] G U V gl gr un vh vn outer uReverse uGrow _vBound vhBit _vnBit vReverse vGrow

#check literal_twelve_nine_eighth_values
#print axioms literal_twelve_nine_eighth_values

private theorem literal_thirteen_twelve_nine_eighth_contradiction
    (E F A V el er fl fr al ar : Nat)
    (first : thirteenFourOriginal[NgCell] E 0 1 V el er)
    (second : thirteenFourOriginal[NgCell] F 0 1 E fl fr)
    (third : thirteenFourOriginal[NgCell] A 1 1 F al ar)
    (choices : V=1 ∨ V=6 ∨ V=10 ∨ V=15)
    (aUpper : A≤16) : False := by
  exact thirteenNineOwn[thirteen_twelve_nine_eighth_contradiction] E F A V el er fl fr al ar first second third choices aUpper

#check literal_thirteen_twelve_nine_eighth_contradiction
#print axioms literal_thirteen_twelve_nine_eighth_contradiction

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (largeRow : columnSum e9 J 1=12) (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1)
    (thirteen : columnSum e9 J 6=13) (twelve : columnSum v (L-2) 7=12)
    (nine : columnSum f L 8=9) : False := by
  exact P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenTwelveNineImpossible.supplied_nonfull_B_high_fifth_thirteen_twelve_nine_impossible t L m J b j d e f g u v e6 e7 e8 e9 sixth earlier largeRow bOne jZero kOne thirteen twelve nine

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenTwelveNineImpossible.supplied_nonfull_B_high_fifth_thirteen_twelve_nine_impossible
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenTwelveNineImpossible.supplied_nonfull_B_high_fifth_thirteen_twelve_nine_impossible

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenTwelveNineImpossible.FullAudit

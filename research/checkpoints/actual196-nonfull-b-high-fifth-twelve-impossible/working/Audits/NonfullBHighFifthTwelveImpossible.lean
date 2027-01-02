import P196.Actual196NongrowthAdjacency.NonfullBHighFifthTwelveImpossible
import Lean.PrivateName

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow
open P196.Actual196NongrowthAdjacency.NonfullBSixthCoupling
open P196.Actual196NongrowthAdjacency.NonfullBLowOneFifthAncestry
open P196.Actual196NongrowthAdjacency.NonfullBSeventhCoupling
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthSixthWindow
open P196.Actual196NongrowthAdjacency.NonfullBLowFifthSeventhNine

set_option autoImplicit false
set_option Elab.async false

namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthTwelveImpossible.Audit

macro "directTwelveOwn[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthTwelveImpossible
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthTwelveImpossible
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private theorem imported_grammar_after_nine_bounds
    (n : Nat) (z : List Nat)
    (member : z ∈ ZeroGapBSecond.language n ZeroGapBSecond.State.s10)
    (nine : z.getD 0 0=9) :
    4≤z.getD 1 0 ∧ z.getD 1 0≤9 := by
  exact directTwelveOwn[grammar_after_nine_bounds] n z member nine

#check imported_grammar_after_nine_bounds
#print axioms imported_grammar_after_nine_bounds

example
    (t L m : Nat) (d e f g u v : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (lowFifth : columnSum v (L-2) 4=
      1+9*DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) :
    4≤columnSum f L 7 ∧ columnSum f L 7≤9 := by
  exact P196.Actual196NongrowthAdjacency.NonfullBHighFifthTwelveImpossible.supplied_nonfull_B_low_fifth_eighth_bounds t L m d e f g u v sixth lowFifth

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthTwelveImpossible.supplied_nonfull_B_low_fifth_eighth_bounds
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthTwelveImpossible.supplied_nonfull_B_low_fifth_eighth_bounds

private theorem imported_twelve_first_ports
    (G U V E F gl gr el er fl fr al ar s un vn : Nat)
    (uBound : U≤18) (vBound : V≤18)
    (sBit : s≤1) (unBit : un≤1) (vnBit : vn≤1)
    (uReverse : 1=(U+un)/10) (vReverse : s=(V+vn)/10)
    (uEmission : G=U%10)
    (vEmission : U=(V+1)%10+(17+s)%10)
    (gCell : twelveOriginal[NgCell] G 1 0 9 gl gr)
    (first : twelveOriginal[NgCell] E 0 1 V el er)
    (second : twelveOriginal[NgCell] F 1 0 E fl fr)
    (third : twelveOriginal[NgCell] 11 1 1 F al ar) :
    G=9 ∧ U=9 ∧ V=1 ∧ E=10 ∧ F=4 ∧
    gl=1 ∧ gr=0 ∧ el=1 ∧ er=1 ∧ fl=0 ∧ fr=1 ∧
    al=1 ∧ ar=1 ∧ s=0 ∧ un=1 := by
  exact directTwelveOwn[twelve_first_ports] G U V E F gl gr el er fl fr al ar s un vn uBound vBound sBit unBit vnBit uReverse vReverse uEmission vEmission gCell first second third

#check imported_twelve_first_ports
#print axioms imported_twelve_first_ports

private theorem imported_twelve_second_large
    (T G U V E F A gl gr el er fl fr al ar s un vn : Nat)
    (tLower : 4≤T) (tUpper : T≤9)
    (uBound : U≤18) (vBound : V≤18)
    (sBit : s≤1) (unBit : un≤1) (vnBit : vn≤1)
    (uReverse : 1=(U+un)/10) (vReverse : s=(V+vn)/10)
    (uEmission : G=U%10)
    (vEmission : U=V%10+(1+s)%10)
    (gCell : twelveOriginal[NgCell] G 1 0 T gl gr)
    (first : twelveOriginal[NgCell] E 1 1 V el er)
    (second : twelveOriginal[NgCell] F 0 1 E fl fr)
    (third : twelveOriginal[NgCell] A 1 1 F al ar) :
    17≤A := by
  exact directTwelveOwn[twelve_second_large] T G U V E F A gl gr el er fl fr al ar s un vn tLower tUpper uBound vBound sBit unBit vnBit uReverse vReverse uEmission vEmission gCell first second third

#check imported_twelve_second_large
#print axioms imported_twelve_second_large

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneFifthEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1)
    (qSeventeen : columnSum e9 J 5=17)
    (qTwelve : columnSum e9 J 6=12) : False := by
  exact P196.Actual196NongrowthAdjacency.NonfullBHighFifthTwelveImpossible.supplied_nonfull_B_high_fifth_twelve_impossible t L m J b j d e f g u v e6 e7 e8 e9 sixth earlier bOne jZero kOne qSeventeen qTwelve

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthTwelveImpossible.supplied_nonfull_B_high_fifth_twelve_impossible
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthTwelveImpossible.supplied_nonfull_B_high_fifth_twelve_impossible

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthTwelveImpossible.Audit

import OneEightLow111FifteenThirteenMatchedAdvance

namespace P196.Research.OneEightLow111FifteenThirteenMatchedAdvanceLiteralAudit
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.OneEightLow111FifteenThirteenMatchedAdvance
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

theorem literal_same_fifteen_nine_next_thirteen_matched_advance
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j,j<W+1 → nextColumns P W j=U j) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (entry : (let T := nextColumns U L
  let R := nextColumns T L
  i<W ∧ (P (i)=6+9*carry P (W-(i)) ∧ carry P ((i)+1)=carry P (W-(i))) ∧ U i=15 ∧ T i=11 ∧ R i=4 ∧
    carry U i=0 ∧ carry T i=1 ∧ carry R i=1 ∧
    carry U (L-(i+1))=1 ∧ carry T (L-(i+1))=1 ∧
    carry R (L-(i+1))=0))
    (qThirteen : nextColumns (nextColumns (nextColumns U L) L) L (i+1)=13) :
    let T := nextColumns U L
    let R := nextColumns T L
    let Q := nextColumns R L
    (i+1<W ∧ (P (i+1)=9+9*carry P (W-(i+1)) ∧ carry P ((i+1)+1)=carry P (W-(i+1))) ∧
      U (i+1)=15 ∧ T (i+1)=12 ∧ R (i+1)=6 ∧ Q (i+1)=13 ∧
      carry U (i+1)=1 ∧ carry T (i+1)=1 ∧ carry R (i+1)=0 ∧
      carry U (L-(i+2))=1 ∧ carry T (L-(i+2))=1 ∧ carry R (L-(i+2))=1) ∧
    (i+2<W ∧ ∃ base, 7≤base ∧ base≤9 ∧ (P (i+2)=base+9*carry P (W-(i+2)) ∧ carry P ((i+2)+1)=carry P (W-(i+2))) ∧
      U (i+2)=9+base) ∧
    carry U (i+2)=1 ∧ carry T (i+2)=1 ∧ carry R (i+2)=0 ∧
    T (i+2)=(U (i+2)+1)%10+(U (i+2)+carry U (L-(i+3)))%10 ∧
    R (i+2)=(T (i+2)+1)%10+(T (i+2)+carry T (L-(i+3)))%10 ∧
    Q (i+2)=R (i+2)%10+(R (i+2)+carry R (L-(i+3)))%10 :=
  same_fifteen_nine_next_thirteen_matched_advance
    P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR entry qThirteen

#check literal_same_fifteen_nine_next_thirteen_matched_advance
#print axioms literal_same_fifteen_nine_next_thirteen_matched_advance

end P196.Research.OneEightLow111FifteenThirteenMatchedAdvanceLiteralAudit

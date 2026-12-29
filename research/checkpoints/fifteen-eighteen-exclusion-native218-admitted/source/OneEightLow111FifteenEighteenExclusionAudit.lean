import OneEightLow111FifteenEighteenExclusion

namespace P196.Research.OneEightLow111FifteenEighteenExclusionLiteralAudit
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.OneEightLow111FifteenEighteenExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

theorem literal_same_fifteen_nine_next_eighteen_impossible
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
    (qEighteen : nextColumns (nextColumns (nextColumns U L) L) L (i+1)=18) :
    False :=
  same_fifteen_nine_next_eighteen_impossible
    P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR entry qEighteen

#check literal_same_fifteen_nine_next_eighteen_impossible
#print axioms literal_same_fifteen_nine_next_eighteen_impossible

end P196.Research.OneEightLow111FifteenEighteenExclusionLiteralAudit

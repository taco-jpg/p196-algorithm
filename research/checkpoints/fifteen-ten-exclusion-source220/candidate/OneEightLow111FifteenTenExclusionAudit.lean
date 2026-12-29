import OneEightLow111FifteenTenExclusion

namespace P196.Research.OneEightLow111FifteenTenExclusionLiteralAudit
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.OneEightLow111FifteenTenExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

theorem literal_same_matched_six_fifteen_current_ten_impossible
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
  i<W ∧ (P i=6+9*carry P (W-i) ∧ carry P (i+1)=carry P (W-i)) ∧ U i=15 ∧
    carry U i=0 ∧ carry T i=1 ∧ carry R i=1))
    (qTen : nextColumns (nextColumns (nextColumns U L) L) L i=10) :
    False :=
  same_matched_six_fifteen_current_ten_impossible
    P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR entry qTen

#check literal_same_matched_six_fifteen_current_ten_impossible
#print axioms literal_same_matched_six_fifteen_current_ten_impossible

end P196.Research.OneEightLow111FifteenTenExclusionLiteralAudit

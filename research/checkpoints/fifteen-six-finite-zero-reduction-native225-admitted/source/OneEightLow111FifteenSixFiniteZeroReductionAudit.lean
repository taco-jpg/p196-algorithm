import OneEightLow111FifteenSixFiniteZeroReduction

namespace P196.Research.OneEightLow111FifteenSixFiniteZeroReductionLiteralAudit
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.OneEightLow111FifteenSixFiniteZeroReduction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem literal_same_matched_six_fifteen_current_six_finite_zero_reduction
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j,j<W+1 → nextColumns P W j=U j) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (entry : (i<W ∧ (P i = 6 + 9 * carry P (W-i) ∧ carry P (i+1) = carry P (W-i)) ∧ U i=15 ∧
    carry U i=0 ∧ carry (nextColumns U L) i=1 ∧ carry (nextColumns (nextColumns U L) L) i=1))
    (qSix : nextColumns (nextColumns (nextColumns U L) L) L i=6) :
    ((nextColumns U L) i=10 ∧ (nextColumns (nextColumns U L) L) i=2 ∧
    carry U (L-(i+1))=0 ∧ carry (nextColumns U L) (L-(i+1))=1 ∧ carry (nextColumns (nextColumns U L) L) (L-(i+1))=1 ∧
    (i+1)<W ∧ ∃ nextBase, nextBase≤2 ∧ (P (i+1) = nextBase + 9 * carry P (W-(i+1)) ∧ carry P ((i+1)+1) = carry P (W-(i+1))) ∧ U (i+1)=6+nextBase ∧
    carry U (i+1)=1 ∧ carry (nextColumns U L) (i+1)=1 ∧ carry (nextColumns (nextColumns U L) L) (i+1)=0 ∧
    (carry U (L-((i+1)+1)))≤1 ∧ (carry (nextColumns U L) (L-((i+1)+1)))≤1 ∧ (carry (nextColumns (nextColumns U L) L) (L-((i+1)+1)))≤1 ∧
    (nextColumns U L) (i+1)=(U (i+1)+1)%10+(U (i+1)+(carry U (L-((i+1)+1))))%10 ∧
    (nextColumns (nextColumns U L) L) (i+1)=((nextColumns U L) (i+1)+1)%10+((nextColumns U L) (i+1)+(carry (nextColumns U L) (L-((i+1)+1))))%10 ∧
    (nextColumns (nextColumns (nextColumns U L) L) L) (i+1)=(nextColumns (nextColumns U L) L) (i+1)%10+((nextColumns (nextColumns U L) L) (i+1)+(carry (nextColumns (nextColumns U L) L) (L-((i+1)+1))))%10 ∧
    (U (i+1)+(carry U (L-((i+1)+1))))/10=0 ∧ ((nextColumns U L) (i+1)+(carry (nextColumns U L) (L-((i+1)+1))))/10=1 ∧ ((nextColumns (nextColumns U L) L) (i+1)+(carry (nextColumns (nextColumns U L) L) (L-((i+1)+1))))/10=1 ∧
    (nextBase=0 →
      ((U (i+1)=6 ∧ (nextColumns U L) (i+1)=14 ∧ (nextColumns (nextColumns U L) L) (i+1)=10 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (i+1)=0 ∧ (carry U (L-((i+1)+1)))=1 ∧ (carry (nextColumns U L) (L-((i+1)+1)))=1 ∧ (carry (nextColumns (nextColumns U L) L) (L-((i+1)+1)))=0 ∧
        ((((i+1)+1)<W ∧ (P ((i+1)+1) = 9 + 9 * carry P (W-((i+1)+1)) ∧ carry P (((i+1)+1)+1) = carry P (W-((i+1)+1))) ∧ U ((i+1)+1)=9 ∧ (nextColumns U L) ((i+1)+1)=9 ∧ (nextColumns (nextColumns U L) L) ((i+1)+1)=0 ∧
    carry U ((i+1)+1)=0 ∧ carry (nextColumns U L) ((i+1)+1)=1 ∧ carry (nextColumns (nextColumns U L) L) ((i+1)+1)=1 ∧
    carry U (L-(((i+1)+1)+1))=1 ∧ carry (nextColumns U L) (L-(((i+1)+1)+1))=1) ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L) ((i+1)+1)=1 ∧ ((((i+1)+1)+1)<W ∧ ((P (((i+1)+1)+1) = 0 + 9 * carry P (W-(((i+1)+1)+1)) ∧ carry P ((((i+1)+1)+1)+1) = carry P (W-(((i+1)+1)+1))) ∨ (P (((i+1)+1)+1) = 9 + 9 * carry P (W-(((i+1)+1)+1)) ∧ carry P ((((i+1)+1)+1)+1) = carry P (W-(((i+1)+1)+1)))) ∧
  U (((i+1)+1)+1)=9 ∧ (nextColumns U L) (((i+1)+1)+1)=9 ∧ (nextColumns (nextColumns U L) L) (((i+1)+1)+1)=0 ∧
  carry U (((i+1)+1)+1)=0 ∧ carry (nextColumns U L) (((i+1)+1)+1)=1 ∧ carry (nextColumns (nextColumns U L) L) (((i+1)+1)+1)=0 ∧
  carry U (L-((((i+1)+1)+1)+1))=1 ∧ carry (nextColumns U L) (L-((((i+1)+1)+1)+1))=1 ∧
  (nextColumns (nextColumns (nextColumns U L) L) L) (((i+1)+1)+1)=carry (nextColumns (nextColumns U L) L) (L-((((i+1)+1)+1)+1)) ∧ carry (nextColumns (nextColumns U L) L) (L-((((i+1)+1)+1)+1))≤1) ∧
      (P (((i+1)+1)+1) = 0 + 9 * carry P (W-(((i+1)+1)+1)) ∧ carry P ((((i+1)+1)+1)+1) = carry P (W-(((i+1)+1)+1))) ∧ (∃ finish, (((i+1)+1)+1)≤finish ∧ finish+2<W ∧
    (∀ s, (((i+1)+1)+1)≤s → s≤finish → (s<W ∧ ((P s = 0 + 9 * carry P (W-s) ∧ carry P (s+1) = carry P (W-s)) ∨ (P s = 9 + 9 * carry P (W-s) ∧ carry P (s+1) = carry P (W-s))) ∧
  U s=9 ∧ (nextColumns U L) s=9 ∧ (nextColumns (nextColumns U L) L) s=0 ∧
  carry U s=0 ∧ carry (nextColumns U L) s=1 ∧ carry (nextColumns (nextColumns U L) L) s=0 ∧
  carry U (L-(s+1))=1 ∧ carry (nextColumns U L) (L-(s+1))=1 ∧
  (nextColumns (nextColumns (nextColumns U L) L) L) s=carry (nextColumns (nextColumns U L) L) (L-(s+1)) ∧ carry (nextColumns (nextColumns U L) L) (L-(s+1))≤1)) ∧
    (∀ s, (((i+1)+1)+1)≤s → s<finish → (((P s = 0 + 9 * carry P (W-s) ∧ carry P (s+1) = carry P (W-s)) ∧ (P (s+1) = 9 + 9 * carry P (W-(s+1)) ∧ carry P ((s+1)+1) = carry P (W-(s+1)))) ∨
  ((P s = 9 + 9 * carry P (W-s) ∧ carry P (s+1) = carry P (W-s)) ∧ (P (s+1) = 0 + 9 * carry P (W-(s+1)) ∧ carry P ((s+1)+1) = carry P (W-(s+1))))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L) s=0) ∧
    (P finish = 9 + 9 * carry P (W-finish) ∧ carry P (finish+1) = carry P (W-finish)) ∧ ((finish+1)+1<W ∧
  ∃ exitBase, 5≤exitBase ∧ exitBase≤9 ∧ (P (finish+1) = exitBase + 9 * carry P (W-(finish+1)) ∧ carry P ((finish+1)+1) = carry P (W-(finish+1))) ∧
    U (finish+1)=9+exitBase ∧
    carry U (finish+1)=0 ∧ carry (nextColumns U L) (finish+1)=1 ∧ carry (nextColumns (nextColumns U L) L) (finish+1)=0 ∧
    carry U (L-(finish+1))=1 ∧ carry (nextColumns U L) (L-(finish+1))=1 ∧
    (carry U (L-((finish+1)+1)))≤1 ∧ (carry (nextColumns U L) (L-((finish+1)+1)))≤1 ∧ (carry (nextColumns (nextColumns U L) L) (L-((finish+1)+1)))≤1 ∧
    (nextColumns U L) (finish+1)+20=2*U (finish+1)+(carry U (L-((finish+1)+1))) ∧
    (nextColumns (nextColumns U L) L) (finish+1)=((nextColumns U L) (finish+1)+1)%10+((nextColumns U L) (finish+1)+(carry (nextColumns U L) (L-((finish+1)+1))))%10 ∧
    (nextColumns (nextColumns (nextColumns U L) L) L) (finish+1)=(nextColumns (nextColumns U L) L) (finish+1)%10+((nextColumns (nextColumns U L) L) (finish+1)+(carry (nextColumns (nextColumns U L) L) (L-((finish+1)+1))))%10 ∧
    (U (finish+1)+(carry U (L-((finish+1)+1))))/10=1 ∧ ((nextColumns U L) (finish+1)+(carry (nextColumns U L) (L-((finish+1)+1))))/10=1) ∧
    (nextColumns (nextColumns (nextColumns U L) L) L) finish=((nextColumns (nextColumns U L) L) (finish+1)+carry (nextColumns (nextColumns U L) L) (L-((finish+1)+1)))/10)) ∨
     (((((i+1)+1)+1)+1<W ∧
  ∃ exitBase, 5≤exitBase ∧ exitBase≤9 ∧ (P (((i+1)+1)+1) = exitBase + 9 * carry P (W-(((i+1)+1)+1)) ∧ carry P ((((i+1)+1)+1)+1) = carry P (W-(((i+1)+1)+1))) ∧
    U (((i+1)+1)+1)=9+exitBase ∧
    carry U (((i+1)+1)+1)=0 ∧ carry (nextColumns U L) (((i+1)+1)+1)=1 ∧ carry (nextColumns (nextColumns U L) L) (((i+1)+1)+1)=0 ∧
    carry U (L-(((i+1)+1)+1))=1 ∧ carry (nextColumns U L) (L-(((i+1)+1)+1))=1 ∧
    (carry U (L-((((i+1)+1)+1)+1)))≤1 ∧ (carry (nextColumns U L) (L-((((i+1)+1)+1)+1)))≤1 ∧ (carry (nextColumns (nextColumns U L) L) (L-((((i+1)+1)+1)+1)))≤1 ∧
    (nextColumns U L) (((i+1)+1)+1)+20=2*U (((i+1)+1)+1)+(carry U (L-((((i+1)+1)+1)+1))) ∧
    (nextColumns (nextColumns U L) L) (((i+1)+1)+1)=((nextColumns U L) (((i+1)+1)+1)+1)%10+((nextColumns U L) (((i+1)+1)+1)+(carry (nextColumns U L) (L-((((i+1)+1)+1)+1))))%10 ∧
    (nextColumns (nextColumns (nextColumns U L) L) L) (((i+1)+1)+1)=(nextColumns (nextColumns U L) L) (((i+1)+1)+1)%10+((nextColumns (nextColumns U L) L) (((i+1)+1)+1)+(carry (nextColumns (nextColumns U L) L) (L-((((i+1)+1)+1)+1))))%10 ∧
    (U (((i+1)+1)+1)+(carry U (L-((((i+1)+1)+1)+1))))/10=1 ∧ ((nextColumns U L) (((i+1)+1)+1)+(carry (nextColumns U L) (L-((((i+1)+1)+1)+1))))/10=1) ∧
      (nextColumns (nextColumns (nextColumns U L) L) L) ((i+1)+1)=1+((nextColumns (nextColumns U L) L) (((i+1)+1)+1)+carry (nextColumns (nextColumns U L) L) (L-((((i+1)+1)+1)+1)))/10)))) ∨
       (U (i+1)=6 ∧ (nextColumns U L) (i+1)=14 ∧ (nextColumns (nextColumns U L) L) (i+1)=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (i+1)=9 ∧ (carry U (L-((i+1)+1)))=1 ∧ (carry (nextColumns U L) (L-((i+1)+1)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-((i+1)+1)))=1 ∧
        ((((i+1)+1)+1<W ∧ (P ((i+1)+1) = 9 + 9 * carry P (W-((i+1)+1)) ∧ carry P (((i+1)+1)+1) = carry P (W-((i+1)+1))) ∧
    U ((i+1)+1)=9 ∧ (nextColumns U L) ((i+1)+1)=9 ∧ (nextColumns (nextColumns U L) L) ((i+1)+1)=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) ((i+1)+1)=9 ∧
    carry U ((i+1)+1)=0 ∧ carry (nextColumns U L) ((i+1)+1)=1 ∧ carry (nextColumns (nextColumns U L) L) ((i+1)+1)=0 ∧
    carry U (L-(((i+1)+1)+1))=1 ∧ carry (nextColumns U L) (L-(((i+1)+1)+1))=0 ∧
    carry (nextColumns (nextColumns U L) L) (L-(((i+1)+1)+1))=1) ∧
        (∃ finish, ((i+1)+1)≤finish ∧ finish+2<W ∧
    (∀ s, ((i+1)+1)≤s → s≤finish → (s<W ∧ ((P s = 0 + 9 * carry P (W-s) ∧ carry P (s+1) = carry P (W-s)) ∨ (P s = 9 + 9 * carry P (W-s) ∧ carry P (s+1) = carry P (W-s))) ∧
    U s=9 ∧ (nextColumns U L) s=9 ∧ (nextColumns (nextColumns U L) L) s=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) s=9 ∧
    carry U s=0 ∧ carry (nextColumns U L) s=1 ∧ carry (nextColumns (nextColumns U L) L) s=0 ∧
    carry U (L-(s+1))=1 ∧ carry (nextColumns U L) (L-(s+1))=0 ∧
    carry (nextColumns (nextColumns U L) L) (L-(s+1))=1)) ∧
    (∀ s, ((i+1)+1)≤s → s<finish → (((P s = 0 + 9 * carry P (W-s) ∧ carry P (s+1) = carry P (W-s)) ∧ (P (s+1) = 9 + 9 * carry P (W-(s+1)) ∧ carry P ((s+1)+1) = carry P (W-(s+1)))) ∨
  ((P s = 9 + 9 * carry P (W-s) ∧ carry P (s+1) = carry P (W-s)) ∧ (P (s+1) = 0 + 9 * carry P (W-(s+1)) ∧ carry P ((s+1)+1) = carry P (W-(s+1)))))) ∧
    (P finish = 9 + 9 * carry P (W-finish) ∧ carry P (finish+1) = carry P (W-finish)) ∧ ((finish+1)+1<W ∧
    ∃ exitBase, 3≤exitBase ∧ exitBase≤5 ∧ (P (finish+1) = exitBase + 9 * carry P (W-(finish+1)) ∧ carry P ((finish+1)+1) = carry P (W-(finish+1))) ∧ U (finish+1)=9+exitBase ∧
    carry U (finish+1)=0 ∧ carry (nextColumns U L) (finish+1)=1 ∧ carry (nextColumns (nextColumns U L) L) (finish+1)=0 ∧
    carry U (L-(finish+1))=1 ∧ carry (nextColumns U L) (L-(finish+1))=0 ∧ carry (nextColumns (nextColumns U L) L) (L-(finish+1))=1 ∧
    (carry U (L-((finish+1)+1)))≤1 ∧ (carry (nextColumns U L) (L-((finish+1)+1)))≤1 ∧ (carry (nextColumns (nextColumns U L) L) (L-((finish+1)+1)))≤1 ∧
    (nextColumns U L) (finish+1)=U (finish+1)%10+(U (finish+1)+(carry U (L-((finish+1)+1))))%10 ∧
    (nextColumns (nextColumns U L) L) (finish+1)=((nextColumns U L) (finish+1)+1)%10+((nextColumns U L) (finish+1)+(carry (nextColumns U L) (L-((finish+1)+1))))%10 ∧
    (nextColumns (nextColumns (nextColumns U L) L) L) (finish+1)=(nextColumns (nextColumns U L) L) (finish+1)%10+((nextColumns (nextColumns U L) L) (finish+1)+(carry (nextColumns (nextColumns U L) L) (L-((finish+1)+1))))%10 ∧
    (U (finish+1)+(carry U (L-((finish+1)+1))))/10=1 ∧ ((nextColumns U L) (finish+1)+(carry (nextColumns U L) (L-((finish+1)+1))))/10=0 ∧ ((nextColumns (nextColumns U L) L) (finish+1)+(carry (nextColumns (nextColumns U L) L) (L-((finish+1)+1))))/10=1))))))) :=
  same_matched_six_fifteen_current_six_finite_zero_reduction
    P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR entry qSix

#check literal_same_matched_six_fifteen_current_six_finite_zero_reduction
#print axioms literal_same_matched_six_fifteen_current_six_finite_zero_reduction
end P196.Research.OneEightLow111FifteenSixFiniteZeroReductionLiteralAudit

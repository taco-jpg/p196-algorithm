import OneEightLow111MatchedEightSecondSuccessor

namespace P196.Research.OneEightLow111MatchedEightSecondSuccessorAudit
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.OneEightLow111MatchedEightSecondSuccessor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

theorem literal_same_matched_eight_nine_low011_second_support
    (P U : Nat → Nat)
    (W L i : Nat)
    (hP : Admissible W P)
    (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1)
    (hGrowP : carry P W=1)
    (hPU : ∀ s,s<W+1 → nextColumns P W s=U s)
    (hP0 : P 0=10)
    (hcU : carry U L=0)
    (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (state : (i<W ∧ (P i = 8 + 9 * carry P (W - i) ∧
  carry P (i + 1) = carry P (W - i)) ∧ U i=9 ∧ (nextColumns U L) i=9 ∧ (nextColumns (nextColumns U L) L) i=0 ∧
    carry U i=0 ∧ carry (nextColumns U L) i=1 ∧ carry (nextColumns (nextColumns U L) L) i=1)) :
    ((i<W ∧ (P i = 8 + 9 * carry P (W - i) ∧
  carry P (i + 1) = carry P (W - i)) ∧ U i=9 ∧ (nextColumns U L) i=9 ∧ (nextColumns (nextColumns U L) L) i=0 ∧
    carry U i=0 ∧ carry (nextColumns U L) i=1 ∧ carry (nextColumns (nextColumns U L) L) i=1) ∧ (i+1)<W ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L) i=1 ∨ (nextColumns (nextColumns (nextColumns U L) L) L) i=2) ∧ (carry U (i+1)=0 ∧ carry (nextColumns U L) (i+1)=1 ∧ carry (nextColumns (nextColumns U L) L) (i+1)=0 ∧
    (carry U (L-((i+1)+1)))≤1 ∧ (carry (nextColumns U L) (L-((i+1)+1)))≤1 ∧ (carry (nextColumns (nextColumns U L) L) (L-((i+1)+1)))≤1 ∧
    (nextColumns U L) (i+1)=U (i+1)%10+(U (i+1)+(carry U (L-((i+1)+1))))%10 ∧
    (nextColumns (nextColumns U L) L) (i+1)=((nextColumns U L) (i+1)+1)%10+((nextColumns U L) (i+1)+(carry (nextColumns U L) (L-((i+1)+1))))%10 ∧
    (nextColumns (nextColumns (nextColumns U L) L) L) (i+1)=(nextColumns (nextColumns U L) L) (i+1)%10+((nextColumns (nextColumns U L) L) (i+1)+(carry (nextColumns (nextColumns U L) L) (L-((i+1)+1))))%10 ∧
    (U (i+1)+(carry U (L-((i+1)+1))))/10=1 ∧ ((nextColumns U L) (i+1)+(carry (nextColumns U L) (L-((i+1)+1))))/10=1 ∧
    (nextColumns (nextColumns (nextColumns U L) L) L) i=1+((nextColumns (nextColumns U L) L) (i+1)+(carry (nextColumns (nextColumns U L) L) (L-((i+1)+1))))/10) ∧
    (((P (i+1) = 1 + 9 * carry P (W - (i+1)) ∧
  carry P ((i+1) + 1) = carry P (W - (i+1))) ∧ U (i+1)=9 ∧ (nextColumns U L) (i+1)=9 ∧ (nextColumns (nextColumns U L) L) (i+1)=0) ∨
     (∃ base,6≤base ∧ base≤9 ∧ (P (i+1) = base + 9 * carry P (W - (i+1)) ∧
  carry P ((i+1) + 1) = carry P (W - (i+1))) ∧ U (i+1)=8+base) ∨
     ((P (i+1) = 9 ∧ carry P ((i+1) + 1) = 0 ∧ carry P (W - (i+1)) = 1) ∧ U (i+1)=18)) ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L) i=2 →
      (((P (i+1) = 9 + 9 * carry P (W - (i+1)) ∧
  carry P ((i+1) + 1) = carry P (W - (i+1))) ∧ U (i+1)=17) ∨
       ((P (i+1) = 9 ∧ carry P ((i+1) + 1) = 0 ∧ carry P (W - (i+1)) = 1) ∧ U (i+1)=18)))) := by
  exact same_matched_eight_nine_low011_second_support P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR state

#check literal_same_matched_eight_nine_low011_second_support
#print axioms literal_same_matched_eight_nine_low011_second_support

theorem literal_same_small_low110_q8_two_successor_support
    (P U : Nat → Nat)
    (W L i : Nat)
    (hP : Admissible W P)
    (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1)
    (hGrowP : carry P W=1)
    (hPU : ∀ s,s<W+1 → nextColumns P W s=U s)
    (hP0 : P 0=10)
    (hcU : carry U L=0)
    (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (state : (∃ base,(i<W ∧ (base=1 ∨ base=2) ∧ (P i = base + 9 * carry P (W - i) ∧
  carry P (i + 1) = carry P (W - i)) ∧ U i=6+base ∧
    carry U i=1 ∧ carry (nextColumns U L) i=1 ∧ carry (nextColumns (nextColumns U L) L) i=0 ∧
    ((base=1 ∧ (((nextColumns (nextColumns (nextColumns U L) L) L) i)=3 ∨ ((nextColumns (nextColumns (nextColumns U L) L) L) i)=4 ∨ ((nextColumns (nextColumns (nextColumns U L) L) L) i)=5 ∨ ((nextColumns (nextColumns (nextColumns U L) L) L) i)=8)) ∨
  (base=2 ∧ (((nextColumns (nextColumns (nextColumns U L) L) L) i)=12 ∨ ((nextColumns (nextColumns (nextColumns U L) L) L) i)=13 ∨ ((nextColumns (nextColumns (nextColumns U L) L) L) i)=14))))))
    (qEight : nextColumns (nextColumns (nextColumns U L) L) L i=8) :
    (∃ base,(i<W ∧ (base=1 ∨ base=2) ∧ (P i = base + 9 * carry P (W - i) ∧
  carry P (i + 1) = carry P (W - i)) ∧ U i=6+base ∧
    carry U i=1 ∧ carry (nextColumns U L) i=1 ∧ carry (nextColumns (nextColumns U L) L) i=0 ∧
    ((base=1 ∧ (((nextColumns (nextColumns (nextColumns U L) L) L) i)=3 ∨ ((nextColumns (nextColumns (nextColumns U L) L) L) i)=4 ∨ ((nextColumns (nextColumns (nextColumns U L) L) L) i)=5 ∨ ((nextColumns (nextColumns (nextColumns U L) L) L) i)=8)) ∨
  (base=2 ∧ (((nextColumns (nextColumns (nextColumns U L) L) L) i)=12 ∨ ((nextColumns (nextColumns (nextColumns U L) L) L) i)=13 ∨ ((nextColumns (nextColumns (nextColumns U L) L) L) i)=14)))) ∧ (i+1)<W ∧
    (carry U (i+1)=0 ∧ carry (nextColumns U L) (i+1)=1 ∧ carry (nextColumns (nextColumns U L) L) (i+1)=1 ∧
    (carry U (L-((i+1)+1)))≤1 ∧ (carry (nextColumns U L) (L-((i+1)+1)))≤1 ∧ (carry (nextColumns (nextColumns U L) L) (L-((i+1)+1)))≤1 ∧
    (nextColumns U L) (i+1)=U (i+1)%10+(U (i+1)+(carry U (L-((i+1)+1))))%10 ∧
    (nextColumns (nextColumns U L) L) (i+1)=((nextColumns U L) (i+1)+1)%10+((nextColumns U L) (i+1)+(carry (nextColumns U L) (L-((i+1)+1))))%10 ∧
    (nextColumns (nextColumns (nextColumns U L) L) L) (i+1)=((nextColumns (nextColumns U L) L) (i+1)+1)%10+((nextColumns (nextColumns U L) L) (i+1)+(carry (nextColumns (nextColumns U L) L) (L-((i+1)+1))))%10 ∧
    carry U (L-(i+1))=(U (i+1)+(carry U (L-((i+1)+1))))/10 ∧
    carry (nextColumns U L) (L-(i+1))=((nextColumns U L) (i+1)+(carry (nextColumns U L) (L-((i+1)+1))))/10 ∧
    carry (nextColumns (nextColumns U L) L) (L-(i+1))=((nextColumns (nextColumns U L) L) (i+1)+(carry (nextColumns (nextColumns U L) L) (L-((i+1)+1))))/10) ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L) i=3 → (∃ returnedBase,1≤returnedBase ∧ returnedBase≤3 ∧
    (P (i+1) = returnedBase + 9 * carry P (W - (i+1)) ∧
  carry P ((i+1) + 1) = carry P (W - (i+1))) ∧ U (i+1)=base+returnedBase)) ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L) i=4 → (∃ returnedBase,3≤returnedBase ∧ returnedBase≤6 ∧
    (P (i+1) = returnedBase + 9 * carry P (W - (i+1)) ∧
  carry P ((i+1) + 1) = carry P (W - (i+1))) ∧ U (i+1)=base+returnedBase)) ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L) i=5 → (∃ returnedBase,6≤returnedBase ∧ returnedBase≤8 ∧
    (P (i+1) = returnedBase + 9 * carry P (W - (i+1)) ∧
  carry P ((i+1) + 1) = carry P (W - (i+1))) ∧ U (i+1)=base+returnedBase)) ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L) i=8 → (P (i+1) = 8 + 9 * carry P (W - (i+1)) ∧
  carry P ((i+1) + 1) = carry P (W - (i+1))) ∧ U (i+1)=9 ∧ (nextColumns U L) (i+1)=9 ∧ (nextColumns (nextColumns U L) L) (i+1)=0 ∧
      ((nextColumns (nextColumns (nextColumns U L) L) L) (i+1)=1 ∨ (nextColumns (nextColumns (nextColumns U L) L) L) (i+1)=2)) ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L) i=12 → (∃ returnedBase,2≤returnedBase ∧ returnedBase≤5 ∧
    (P (i+1) = returnedBase + 9 * carry P (W - (i+1)) ∧
  carry P ((i+1) + 1) = carry P (W - (i+1))) ∧ U (i+1)=base+returnedBase)) ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L) i=13 → (∃ returnedBase,5≤returnedBase ∧ returnedBase≤7 ∧
    (P (i+1) = returnedBase + 9 * carry P (W - (i+1)) ∧
  carry P ((i+1) + 1) = carry P (W - (i+1))) ∧ U (i+1)=base+returnedBase)) ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L) i=14 →
      ((∃ returnedBase,7≤returnedBase ∧ returnedBase≤9 ∧
        (P (i+1) = returnedBase + 9 * carry P (W - (i+1)) ∧
  carry P ((i+1) + 1) = carry P (W - (i+1))) ∧ U (i+1)=2+returnedBase) ∨
       ((P (i+1) = 9 ∧ carry P ((i+1) + 1) = 0 ∧ carry P (W - (i+1)) = 1) ∧ U (i+1)=12)))) ∧
      (((i+1)<W ∧ (P (i+1) = 8 + 9 * carry P (W - (i+1)) ∧
  carry P ((i+1) + 1) = carry P (W - (i+1))) ∧ U (i+1)=9 ∧ (nextColumns U L) (i+1)=9 ∧ (nextColumns (nextColumns U L) L) (i+1)=0 ∧
    carry U (i+1)=0 ∧ carry (nextColumns U L) (i+1)=1 ∧ carry (nextColumns (nextColumns U L) L) (i+1)=1) ∧ ((i+1)+1)<W ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L) (i+1)=1 ∨ (nextColumns (nextColumns (nextColumns U L) L) L) (i+1)=2) ∧ (carry U ((i+1)+1)=0 ∧ carry (nextColumns U L) ((i+1)+1)=1 ∧ carry (nextColumns (nextColumns U L) L) ((i+1)+1)=0 ∧
    (carry U (L-(((i+1)+1)+1)))≤1 ∧ (carry (nextColumns U L) (L-(((i+1)+1)+1)))≤1 ∧ (carry (nextColumns (nextColumns U L) L) (L-(((i+1)+1)+1)))≤1 ∧
    (nextColumns U L) ((i+1)+1)=U ((i+1)+1)%10+(U ((i+1)+1)+(carry U (L-(((i+1)+1)+1))))%10 ∧
    (nextColumns (nextColumns U L) L) ((i+1)+1)=((nextColumns U L) ((i+1)+1)+1)%10+((nextColumns U L) ((i+1)+1)+(carry (nextColumns U L) (L-(((i+1)+1)+1))))%10 ∧
    (nextColumns (nextColumns (nextColumns U L) L) L) ((i+1)+1)=(nextColumns (nextColumns U L) L) ((i+1)+1)%10+((nextColumns (nextColumns U L) L) ((i+1)+1)+(carry (nextColumns (nextColumns U L) L) (L-(((i+1)+1)+1))))%10 ∧
    (U ((i+1)+1)+(carry U (L-(((i+1)+1)+1))))/10=1 ∧ ((nextColumns U L) ((i+1)+1)+(carry (nextColumns U L) (L-(((i+1)+1)+1))))/10=1 ∧
    (nextColumns (nextColumns (nextColumns U L) L) L) (i+1)=1+((nextColumns (nextColumns U L) L) ((i+1)+1)+(carry (nextColumns (nextColumns U L) L) (L-(((i+1)+1)+1))))/10) ∧
    (((P ((i+1)+1) = 1 + 9 * carry P (W - ((i+1)+1)) ∧
  carry P (((i+1)+1) + 1) = carry P (W - ((i+1)+1))) ∧ U ((i+1)+1)=9 ∧ (nextColumns U L) ((i+1)+1)=9 ∧ (nextColumns (nextColumns U L) L) ((i+1)+1)=0) ∨
     (∃ base,6≤base ∧ base≤9 ∧ (P ((i+1)+1) = base + 9 * carry P (W - ((i+1)+1)) ∧
  carry P (((i+1)+1) + 1) = carry P (W - ((i+1)+1))) ∧ U ((i+1)+1)=8+base) ∨
     ((P ((i+1)+1) = 9 ∧ carry P (((i+1)+1) + 1) = 0 ∧ carry P (W - ((i+1)+1)) = 1) ∧ U ((i+1)+1)=18)) ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L) (i+1)=2 →
      (((P ((i+1)+1) = 9 + 9 * carry P (W - ((i+1)+1)) ∧
  carry P (((i+1)+1) + 1) = carry P (W - ((i+1)+1))) ∧ U ((i+1)+1)=17) ∨
       ((P ((i+1)+1) = 9 ∧ carry P (((i+1)+1) + 1) = 0 ∧ carry P (W - ((i+1)+1)) = 1) ∧ U ((i+1)+1)=18)))) := by
  exact same_small_low110_q8_two_successor_support P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR state qEight

#check literal_same_small_low110_q8_two_successor_support
#print axioms literal_same_small_low110_q8_two_successor_support

end P196.Research.OneEightLow111MatchedEightSecondSuccessorAudit

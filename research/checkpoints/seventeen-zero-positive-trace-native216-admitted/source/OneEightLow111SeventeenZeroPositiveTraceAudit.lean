import OneEightLow111SeventeenZeroPositiveTrace

namespace P196.Research.OneEightLow111SeventeenZeroPositiveTraceLiteralAudit
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

theorem literal_same_matched_zero_seven_positive_trace
    (P U : Nat → Nat) (W L j : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s,s<W+1 → nextColumns P W s=U s)
    (hP0 : P 0=10)
    (hcU : carry U L=0)
    (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (hj : j<W) (matched : (P j = 0 + 9 * carry P (W - j) ∧
  carry P (j + 1) = carry P (W - j))) (uSeven : U j=7)
    (ul : carry U j=1)
    (tl : carry (nextColumns U L) j=1)
    (rl : carry (nextColumns (nextColumns U L) L) j=0) :
    (j+1<W ∧
  carry U (j+1)=0 ∧ carry (nextColumns U L) (j+1)=1 ∧ carry (nextColumns (nextColumns U L) L) (j+1)=1 ∧
  (carry U (L-(j+1)))≤1 ∧ (carry (nextColumns U L) (L-(j+1)))≤1 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+1)))≤1 ∧
  (nextColumns U L) j=15+(carry U (L-(j+1))) ∧ (nextColumns (nextColumns U L) L) j=11+2*(carry U (L-(j+1)))+(carry (nextColumns U L) (L-(j+1))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L) j=2+4*(carry U (L-(j+1)))+2*(carry (nextColumns U L) (L-(j+1)))+(carry (nextColumns (nextColumns U L) L) (L-(j+1))) ∧
  2≤(nextColumns (nextColumns (nextColumns U L) L) L) j ∧ (nextColumns (nextColumns (nextColumns U L) L) L) j≤8 ∧ U (j+1)≤10 ∧
  ((∃ _bound_MatchedZeroSevenPorts_nextBase,_bound_MatchedZeroSevenPorts_nextBase≤9 ∧ (P (j+1) = _bound_MatchedZeroSevenPorts_nextBase + 9 * carry P (W - (j+1)) ∧
  carry P ((j+1) + 1) = carry P (W - (j+1))) ∧ U (j+1)=_bound_MatchedZeroSevenPorts_nextBase) ∨
   ((P (j+1) = 9 ∧ carry P ((j+1) + 1) = 0 ∧ carry P (W - (j+1)) = 1) ∧ U (j+1)=10)) ∧
  (∃ _bound_HeadTenPositiveFirstExit_finishIndex,j≤_bound_HeadTenPositiveFirstExit_finishIndex ∧ _bound_HeadTenPositiveFirstExit_finishIndex+1<W ∧ (∃ _bound_HeadTenPositiveExit_base,1≤_bound_HeadTenPositiveExit_base ∧ _bound_HeadTenPositiveExit_base≤9 ∧ (P (_bound_HeadTenPositiveFirstExit_finishIndex+1) = _bound_HeadTenPositiveExit_base + 9 * carry P (W - (_bound_HeadTenPositiveFirstExit_finishIndex+1)) ∧
  carry P ((_bound_HeadTenPositiveFirstExit_finishIndex+1) + 1) = carry P (W - (_bound_HeadTenPositiveFirstExit_finishIndex+1))) ∧
    (((P _bound_HeadTenPositiveFirstExit_finishIndex = 9 ∧ carry P (_bound_HeadTenPositiveFirstExit_finishIndex + 1) = 1 ∧ carry P (W - _bound_HeadTenPositiveFirstExit_finishIndex) = 0) ∧ _bound_HeadTenPositiveExit_base≤8 ∧ U (_bound_HeadTenPositiveFirstExit_finishIndex+1)=_bound_HeadTenPositiveExit_base+10) ∨
     ((P _bound_HeadTenPositiveFirstExit_finishIndex = 0 + 9 * carry P (W - _bound_HeadTenPositiveFirstExit_finishIndex) ∧
  carry P (_bound_HeadTenPositiveFirstExit_finishIndex + 1) = carry P (W - _bound_HeadTenPositiveFirstExit_finishIndex)) ∧ U (_bound_HeadTenPositiveFirstExit_finishIndex+1)=_bound_HeadTenPositiveExit_base) ∨
     ((P _bound_HeadTenPositiveFirstExit_finishIndex = 9 ∧ carry P (_bound_HeadTenPositiveFirstExit_finishIndex + 1) = 0 ∧ carry P (W - _bound_HeadTenPositiveFirstExit_finishIndex) = 1) ∧ U (_bound_HeadTenPositiveFirstExit_finishIndex+1)+1=_bound_HeadTenPositiveExit_base))) ∧
    (∀ _bound_HeadTenPositiveFirstExit_s,j≤_bound_HeadTenPositiveFirstExit_s → _bound_HeadTenPositiveFirstExit_s≤_bound_HeadTenPositiveFirstExit_finishIndex → ((P _bound_HeadTenPositiveFirstExit_s = 9 ∧ carry P (_bound_HeadTenPositiveFirstExit_s + 1) = 1 ∧ carry P (W - _bound_HeadTenPositiveFirstExit_s) = 0) ∨ (P _bound_HeadTenPositiveFirstExit_s = 0 + 9 * carry P (W - _bound_HeadTenPositiveFirstExit_s) ∧
  carry P (_bound_HeadTenPositiveFirstExit_s + 1) = carry P (W - _bound_HeadTenPositiveFirstExit_s)) ∨ (P _bound_HeadTenPositiveFirstExit_s = 9 ∧ carry P (_bound_HeadTenPositiveFirstExit_s + 1) = 0 ∧ carry P (W - _bound_HeadTenPositiveFirstExit_s) = 1))) ∧
    (∀ _bound_HeadTenPositiveFirstExit_s,j≤_bound_HeadTenPositiveFirstExit_s → _bound_HeadTenPositiveFirstExit_s<_bound_HeadTenPositiveFirstExit_finishIndex → (((P _bound_HeadTenPositiveFirstExit_s = 9 ∧ carry P (_bound_HeadTenPositiveFirstExit_s + 1) = 1 ∧ carry P (W - _bound_HeadTenPositiveFirstExit_s) = 0) ∧ (P (_bound_HeadTenPositiveFirstExit_s+1) = 9 ∧ carry P ((_bound_HeadTenPositiveFirstExit_s+1) + 1) = 1 ∧ carry P (W - (_bound_HeadTenPositiveFirstExit_s+1)) = 0) ∧ U (_bound_HeadTenPositiveFirstExit_s+1)=9) ∨
  ((P _bound_HeadTenPositiveFirstExit_s = 9 ∧ carry P (_bound_HeadTenPositiveFirstExit_s + 1) = 1 ∧ carry P (W - _bound_HeadTenPositiveFirstExit_s) = 0) ∧ (P (_bound_HeadTenPositiveFirstExit_s+1) = 0 + 9 * carry P (W - (_bound_HeadTenPositiveFirstExit_s+1)) ∧
  carry P ((_bound_HeadTenPositiveFirstExit_s+1) + 1) = carry P (W - (_bound_HeadTenPositiveFirstExit_s+1))) ∧ U (_bound_HeadTenPositiveFirstExit_s+1)=10) ∨
  ((P _bound_HeadTenPositiveFirstExit_s = 0 + 9 * carry P (W - _bound_HeadTenPositiveFirstExit_s) ∧
  carry P (_bound_HeadTenPositiveFirstExit_s + 1) = carry P (W - _bound_HeadTenPositiveFirstExit_s)) ∧ (P (_bound_HeadTenPositiveFirstExit_s+1) = 0 + 9 * carry P (W - (_bound_HeadTenPositiveFirstExit_s+1)) ∧
  carry P ((_bound_HeadTenPositiveFirstExit_s+1) + 1) = carry P (W - (_bound_HeadTenPositiveFirstExit_s+1))) ∧ U (_bound_HeadTenPositiveFirstExit_s+1)=0) ∨
  ((P _bound_HeadTenPositiveFirstExit_s = 0 + 9 * carry P (W - _bound_HeadTenPositiveFirstExit_s) ∧
  carry P (_bound_HeadTenPositiveFirstExit_s + 1) = carry P (W - _bound_HeadTenPositiveFirstExit_s)) ∧ (P (_bound_HeadTenPositiveFirstExit_s+1) = 9 ∧ carry P ((_bound_HeadTenPositiveFirstExit_s+1) + 1) = 0 ∧ carry P (W - (_bound_HeadTenPositiveFirstExit_s+1)) = 1) ∧ U (_bound_HeadTenPositiveFirstExit_s+1)=10) ∨
  ((P _bound_HeadTenPositiveFirstExit_s = 9 ∧ carry P (_bound_HeadTenPositiveFirstExit_s + 1) = 0 ∧ carry P (W - _bound_HeadTenPositiveFirstExit_s) = 1) ∧ (P (_bound_HeadTenPositiveFirstExit_s+1) = 9 ∧ carry P ((_bound_HeadTenPositiveFirstExit_s+1) + 1) = 0 ∧ carry P (W - (_bound_HeadTenPositiveFirstExit_s+1)) = 1) ∧ U (_bound_HeadTenPositiveFirstExit_s+1)=9))))) ∧ (∃ finishIndex base,j≤finishIndex ∧ finishIndex+1<W ∧
    1≤base ∧ base≤9 ∧ (P (finishIndex+1) = base + 9 * carry P (W - (finishIndex+1)) ∧
  carry P ((finishIndex+1) + 1) = carry P (W - (finishIndex+1))) ∧
    (∀ s,j≤s → s≤finishIndex → ((P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∨ (P s = 0 + 9 * carry P (W - s) ∧
  carry P (s + 1) = carry P (W - s)) ∨ (P s = 9 ∧ carry P (s + 1) = 0 ∧ carry P (W - s) = 1))) ∧
    (∀ s,j≤s → s<finishIndex → (((P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ (P (s+1) = 9 ∧ carry P ((s+1) + 1) = 1 ∧ carry P (W - (s+1)) = 0) ∧ U (s+1)=9) ∨
  ((P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ (P (s+1) = 0 + 9 * carry P (W - (s+1)) ∧
  carry P ((s+1) + 1) = carry P (W - (s+1))) ∧ U (s+1)=10) ∨
  ((P s = 0 + 9 * carry P (W - s) ∧
  carry P (s + 1) = carry P (W - s)) ∧ (P (s+1) = 0 + 9 * carry P (W - (s+1)) ∧
  carry P ((s+1) + 1) = carry P (W - (s+1))) ∧ U (s+1)=0) ∨
  ((P s = 0 + 9 * carry P (W - s) ∧
  carry P (s + 1) = carry P (W - s)) ∧ (P (s+1) = 9 ∧ carry P ((s+1) + 1) = 0 ∧ carry P (W - (s+1)) = 1) ∧ U (s+1)=10) ∨
  ((P s = 9 ∧ carry P (s + 1) = 0 ∧ carry P (W - s) = 1) ∧ (P (s+1) = 9 ∧ carry P ((s+1) + 1) = 0 ∧ carry P (W - (s+1)) = 1) ∧ U (s+1)=9))) ∧
    (∀ s,j≤s → s≤finishIndex → (((P s = 0 + 9 * carry P (W - s) ∧
  carry P (s + 1) = carry P (W - s)) ∧ carry U (s+1)=0) ∨
  ((P s = 9 ∧ carry P (s + 1) = 0 ∧ carry P (W - s) = 1) ∧ carry U (s+1)=1))) ∧
    (((P finishIndex = 0 + 9 * carry P (W - finishIndex) ∧
  carry P (finishIndex + 1) = carry P (W - finishIndex)) ∧ U (finishIndex+1)=base ∧
        carry U (finishIndex+1)=0) ∨
     ((P finishIndex = 9 ∧ carry P (finishIndex + 1) = 0 ∧ carry P (W - finishIndex) = 1) ∧ U (finishIndex+1)+1=base ∧
        carry U (finishIndex+1)=1)) ∧
    U (finishIndex+1)+carry U (finishIndex+1)=base ∧
    U (finishIndex+1)≤9 ∧ carry U ((finishIndex+1)+1)=0) := by
  exact P196.Research.OneEightLow111SeventeenZeroPositiveTrace.same_matched_zero_seven_positive_trace
    P U W L j hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR hj matched uSeven ul tl rl

#check literal_same_matched_zero_seven_positive_trace
#print axioms literal_same_matched_zero_seven_positive_trace

theorem literal_same_seventeen_zero_positive_trace
    (P U : Nat → Nat) (W L k : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s,s<W+1 → nextColumns P W s=U s)
    (hP0 : P 0=10)
    (hcU : carry U L=0)
    (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (hk : k<W) (entry : ((P k = 7 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ U k=17 ∧
  carry U k=0 ∧ carry (nextColumns U L) k=0 ∧
  carry (nextColumns (nextColumns U L) L) k=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-k)=1 ∧
  ¬(carry U (L-(k+1))=1 ∧ carry (nextColumns U L) (L-(k+1))=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(k+1))=1))) :
    (k+1<W ∧ U (k+1)≤16 ∧
  ((∃ _bound_SeventeenZeroSuccessor_nextBase,_bound_SeventeenZeroSuccessor_nextBase≤9 ∧ (P (k+1) = _bound_SeventeenZeroSuccessor_nextBase + 9 * carry P (W - (k+1)) ∧
  carry P ((k+1) + 1) = carry P (W - (k+1))) ∧
      U (k+1)=7+_bound_SeventeenZeroSuccessor_nextBase) ∨
   (nextColumns U L k=14 ∧
    nextColumns (nextColumns U L) L k=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L k=9 ∧
    (P (k+1) = 9 ∧ carry P ((k+1) + 1) = 1 ∧ carry P (W - (k+1)) = 0) ∧ U (k+1)=6 ∧
    (∃ laterExit laterBase,(k+1)<laterExit ∧ laterExit<W ∧ laterBase≤8 ∧
    (P laterExit = laterBase + 9 * carry P (W - laterExit) ∧
  carry P (laterExit + 1) = carry P (W - laterExit)) ∧ U laterExit=laterBase+10 ∧
    (∀ s,(k+1)≤s → s<laterExit →
      (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ ((k+1)<s → U s=9)))))) ∧
    ((P (k+1) = 0 + 9 * carry P (W - (k+1)) ∧
  carry P ((k+1) + 1) = carry P (W - (k+1))) →
      (U (k+1)=7 ∧ (nextColumns U L) k=14 ∧ (nextColumns (nextColumns U L) L) k=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) k=9 ∧
  carry U (k+1)=1 ∧ carry (nextColumns U L) (k+1)=1 ∧ carry (nextColumns (nextColumns U L) L) (k+1)=0 ∧
  carry U (L-(k+1))=0 ∧ carry (nextColumns U L) (L-(k+1))=1 ∧ carry (nextColumns (nextColumns U L) L) (L-(k+1))=1 ∧
  ((k+1)+1<W ∧
  carry U ((k+1)+1)=0 ∧ carry (nextColumns U L) ((k+1)+1)=1 ∧ carry (nextColumns (nextColumns U L) L) ((k+1)+1)=1 ∧
  (carry U (L-((k+1)+1)))≤1 ∧ (carry (nextColumns U L) (L-((k+1)+1)))≤1 ∧ (carry (nextColumns (nextColumns U L) L) (L-((k+1)+1)))≤1 ∧
  (nextColumns U L) (k+1)=15+(carry U (L-((k+1)+1))) ∧ (nextColumns (nextColumns U L) L) (k+1)=11+2*(carry U (L-((k+1)+1)))+(carry (nextColumns U L) (L-((k+1)+1))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (k+1)=2+4*(carry U (L-((k+1)+1)))+2*(carry (nextColumns U L) (L-((k+1)+1)))+(carry (nextColumns (nextColumns U L) L) (L-((k+1)+1))) ∧
  2≤(nextColumns (nextColumns (nextColumns U L) L) L) (k+1) ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (k+1)≤8 ∧ U ((k+1)+1)≤10 ∧
  ((∃ _bound_MatchedZeroSevenPorts_nextBase,_bound_MatchedZeroSevenPorts_nextBase≤9 ∧ (P ((k+1)+1) = _bound_MatchedZeroSevenPorts_nextBase + 9 * carry P (W - ((k+1)+1)) ∧
  carry P (((k+1)+1) + 1) = carry P (W - ((k+1)+1))) ∧ U ((k+1)+1)=_bound_MatchedZeroSevenPorts_nextBase) ∨
   ((P ((k+1)+1) = 9 ∧ carry P (((k+1)+1) + 1) = 0 ∧ carry P (W - ((k+1)+1)) = 1) ∧ U ((k+1)+1)=10)) ∧
  (∃ _bound_HeadTenPositiveFirstExit_finishIndex,(k+1)≤_bound_HeadTenPositiveFirstExit_finishIndex ∧ _bound_HeadTenPositiveFirstExit_finishIndex+1<W ∧ (∃ _bound_HeadTenPositiveExit_base,1≤_bound_HeadTenPositiveExit_base ∧ _bound_HeadTenPositiveExit_base≤9 ∧ (P (_bound_HeadTenPositiveFirstExit_finishIndex+1) = _bound_HeadTenPositiveExit_base + 9 * carry P (W - (_bound_HeadTenPositiveFirstExit_finishIndex+1)) ∧
  carry P ((_bound_HeadTenPositiveFirstExit_finishIndex+1) + 1) = carry P (W - (_bound_HeadTenPositiveFirstExit_finishIndex+1))) ∧
    (((P _bound_HeadTenPositiveFirstExit_finishIndex = 9 ∧ carry P (_bound_HeadTenPositiveFirstExit_finishIndex + 1) = 1 ∧ carry P (W - _bound_HeadTenPositiveFirstExit_finishIndex) = 0) ∧ _bound_HeadTenPositiveExit_base≤8 ∧ U (_bound_HeadTenPositiveFirstExit_finishIndex+1)=_bound_HeadTenPositiveExit_base+10) ∨
     ((P _bound_HeadTenPositiveFirstExit_finishIndex = 0 + 9 * carry P (W - _bound_HeadTenPositiveFirstExit_finishIndex) ∧
  carry P (_bound_HeadTenPositiveFirstExit_finishIndex + 1) = carry P (W - _bound_HeadTenPositiveFirstExit_finishIndex)) ∧ U (_bound_HeadTenPositiveFirstExit_finishIndex+1)=_bound_HeadTenPositiveExit_base) ∨
     ((P _bound_HeadTenPositiveFirstExit_finishIndex = 9 ∧ carry P (_bound_HeadTenPositiveFirstExit_finishIndex + 1) = 0 ∧ carry P (W - _bound_HeadTenPositiveFirstExit_finishIndex) = 1) ∧ U (_bound_HeadTenPositiveFirstExit_finishIndex+1)+1=_bound_HeadTenPositiveExit_base))) ∧
    (∀ _bound_HeadTenPositiveFirstExit_s,(k+1)≤_bound_HeadTenPositiveFirstExit_s → _bound_HeadTenPositiveFirstExit_s≤_bound_HeadTenPositiveFirstExit_finishIndex → ((P _bound_HeadTenPositiveFirstExit_s = 9 ∧ carry P (_bound_HeadTenPositiveFirstExit_s + 1) = 1 ∧ carry P (W - _bound_HeadTenPositiveFirstExit_s) = 0) ∨ (P _bound_HeadTenPositiveFirstExit_s = 0 + 9 * carry P (W - _bound_HeadTenPositiveFirstExit_s) ∧
  carry P (_bound_HeadTenPositiveFirstExit_s + 1) = carry P (W - _bound_HeadTenPositiveFirstExit_s)) ∨ (P _bound_HeadTenPositiveFirstExit_s = 9 ∧ carry P (_bound_HeadTenPositiveFirstExit_s + 1) = 0 ∧ carry P (W - _bound_HeadTenPositiveFirstExit_s) = 1))) ∧
    (∀ _bound_HeadTenPositiveFirstExit_s,(k+1)≤_bound_HeadTenPositiveFirstExit_s → _bound_HeadTenPositiveFirstExit_s<_bound_HeadTenPositiveFirstExit_finishIndex → (((P _bound_HeadTenPositiveFirstExit_s = 9 ∧ carry P (_bound_HeadTenPositiveFirstExit_s + 1) = 1 ∧ carry P (W - _bound_HeadTenPositiveFirstExit_s) = 0) ∧ (P (_bound_HeadTenPositiveFirstExit_s+1) = 9 ∧ carry P ((_bound_HeadTenPositiveFirstExit_s+1) + 1) = 1 ∧ carry P (W - (_bound_HeadTenPositiveFirstExit_s+1)) = 0) ∧ U (_bound_HeadTenPositiveFirstExit_s+1)=9) ∨
  ((P _bound_HeadTenPositiveFirstExit_s = 9 ∧ carry P (_bound_HeadTenPositiveFirstExit_s + 1) = 1 ∧ carry P (W - _bound_HeadTenPositiveFirstExit_s) = 0) ∧ (P (_bound_HeadTenPositiveFirstExit_s+1) = 0 + 9 * carry P (W - (_bound_HeadTenPositiveFirstExit_s+1)) ∧
  carry P ((_bound_HeadTenPositiveFirstExit_s+1) + 1) = carry P (W - (_bound_HeadTenPositiveFirstExit_s+1))) ∧ U (_bound_HeadTenPositiveFirstExit_s+1)=10) ∨
  ((P _bound_HeadTenPositiveFirstExit_s = 0 + 9 * carry P (W - _bound_HeadTenPositiveFirstExit_s) ∧
  carry P (_bound_HeadTenPositiveFirstExit_s + 1) = carry P (W - _bound_HeadTenPositiveFirstExit_s)) ∧ (P (_bound_HeadTenPositiveFirstExit_s+1) = 0 + 9 * carry P (W - (_bound_HeadTenPositiveFirstExit_s+1)) ∧
  carry P ((_bound_HeadTenPositiveFirstExit_s+1) + 1) = carry P (W - (_bound_HeadTenPositiveFirstExit_s+1))) ∧ U (_bound_HeadTenPositiveFirstExit_s+1)=0) ∨
  ((P _bound_HeadTenPositiveFirstExit_s = 0 + 9 * carry P (W - _bound_HeadTenPositiveFirstExit_s) ∧
  carry P (_bound_HeadTenPositiveFirstExit_s + 1) = carry P (W - _bound_HeadTenPositiveFirstExit_s)) ∧ (P (_bound_HeadTenPositiveFirstExit_s+1) = 9 ∧ carry P ((_bound_HeadTenPositiveFirstExit_s+1) + 1) = 0 ∧ carry P (W - (_bound_HeadTenPositiveFirstExit_s+1)) = 1) ∧ U (_bound_HeadTenPositiveFirstExit_s+1)=10) ∨
  ((P _bound_HeadTenPositiveFirstExit_s = 9 ∧ carry P (_bound_HeadTenPositiveFirstExit_s + 1) = 0 ∧ carry P (W - _bound_HeadTenPositiveFirstExit_s) = 1) ∧ (P (_bound_HeadTenPositiveFirstExit_s+1) = 9 ∧ carry P ((_bound_HeadTenPositiveFirstExit_s+1) + 1) = 0 ∧ carry P (W - (_bound_HeadTenPositiveFirstExit_s+1)) = 1) ∧ U (_bound_HeadTenPositiveFirstExit_s+1)=9)))))) ∧ (∃ finishIndex base,(k+1)≤finishIndex ∧ finishIndex+1<W ∧
    1≤base ∧ base≤9 ∧ (P (finishIndex+1) = base + 9 * carry P (W - (finishIndex+1)) ∧
  carry P ((finishIndex+1) + 1) = carry P (W - (finishIndex+1))) ∧
    (∀ s,(k+1)≤s → s≤finishIndex → ((P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∨ (P s = 0 + 9 * carry P (W - s) ∧
  carry P (s + 1) = carry P (W - s)) ∨ (P s = 9 ∧ carry P (s + 1) = 0 ∧ carry P (W - s) = 1))) ∧
    (∀ s,(k+1)≤s → s<finishIndex → (((P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ (P (s+1) = 9 ∧ carry P ((s+1) + 1) = 1 ∧ carry P (W - (s+1)) = 0) ∧ U (s+1)=9) ∨
  ((P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ (P (s+1) = 0 + 9 * carry P (W - (s+1)) ∧
  carry P ((s+1) + 1) = carry P (W - (s+1))) ∧ U (s+1)=10) ∨
  ((P s = 0 + 9 * carry P (W - s) ∧
  carry P (s + 1) = carry P (W - s)) ∧ (P (s+1) = 0 + 9 * carry P (W - (s+1)) ∧
  carry P ((s+1) + 1) = carry P (W - (s+1))) ∧ U (s+1)=0) ∨
  ((P s = 0 + 9 * carry P (W - s) ∧
  carry P (s + 1) = carry P (W - s)) ∧ (P (s+1) = 9 ∧ carry P ((s+1) + 1) = 0 ∧ carry P (W - (s+1)) = 1) ∧ U (s+1)=10) ∨
  ((P s = 9 ∧ carry P (s + 1) = 0 ∧ carry P (W - s) = 1) ∧ (P (s+1) = 9 ∧ carry P ((s+1) + 1) = 0 ∧ carry P (W - (s+1)) = 1) ∧ U (s+1)=9))) ∧
    (∀ s,(k+1)≤s → s≤finishIndex → (((P s = 0 + 9 * carry P (W - s) ∧
  carry P (s + 1) = carry P (W - s)) ∧ carry U (s+1)=0) ∨
  ((P s = 9 ∧ carry P (s + 1) = 0 ∧ carry P (W - s) = 1) ∧ carry U (s+1)=1))) ∧
    (((P finishIndex = 0 + 9 * carry P (W - finishIndex) ∧
  carry P (finishIndex + 1) = carry P (W - finishIndex)) ∧ U (finishIndex+1)=base ∧
        carry U (finishIndex+1)=0) ∨
     ((P finishIndex = 9 ∧ carry P (finishIndex + 1) = 0 ∧ carry P (W - finishIndex) = 1) ∧ U (finishIndex+1)+1=base ∧
        carry U (finishIndex+1)=1)) ∧
    U (finishIndex+1)+carry U (finishIndex+1)=base ∧
    U (finishIndex+1)≤9 ∧ carry U ((finishIndex+1)+1)=0)) := by
  exact P196.Research.OneEightLow111SeventeenZeroPositiveTrace.same_seventeen_zero_positive_trace
    P U W L k hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR hk entry

#check literal_same_seventeen_zero_positive_trace
#print axioms literal_same_seventeen_zero_positive_trace

end P196.Research.OneEightLow111SeventeenZeroPositiveTraceLiteralAudit

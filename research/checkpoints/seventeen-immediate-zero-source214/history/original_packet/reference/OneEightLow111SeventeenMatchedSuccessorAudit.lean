import OneEightLow111SeventeenMatchedSuccessor

namespace P196.Research.OneEightLow111SeventeenMatchedSuccessorLiteralAudit
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

theorem literal_same_seventeen_filtered_successor
    (P U : Nat → Nat) (W L k : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s, s<W+1 → nextColumns P W s=U s)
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
  ((∃ nextBase, nextBase≤9 ∧ (P (k+1) = nextBase + 9 * carry P (W - (k+1)) ∧
      carry P ((k+1) + 1) = carry P (W - (k+1))) ∧
      U (k+1)=7+nextBase) ∨
   (nextColumns U L k=14 ∧
    nextColumns (nextColumns U L) L k=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L k=9 ∧
    (P (k+1) = 9 ∧ carry P ((k+1) + 1) = 1 ∧ carry P (W - (k+1)) = 0) ∧ U (k+1)=6 ∧
    (∃ laterExit laterBase, (k+1)<laterExit ∧ laterExit<W ∧ laterBase≤8 ∧
      (P laterExit = laterBase + 9 * carry P (W - laterExit) ∧
      carry P (laterExit + 1) = carry P (W - laterExit)) ∧ U laterExit=laterBase+10 ∧
      (∀ s, (k+1)≤s → s<laterExit →
        (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ ((k+1)<s → U s=9)))))) := by
  exact P196.Research.OneEightLow111SeventeenMatchedSuccessor.same_seventeen_filtered_successor
    P U W L k hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR hk entry

#check literal_same_seventeen_filtered_successor
#print axioms literal_same_seventeen_filtered_successor
end P196.Research.OneEightLow111SeventeenMatchedSuccessorLiteralAudit

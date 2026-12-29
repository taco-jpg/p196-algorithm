import OneEightLow111SeventeenLowerPositiveReturn

namespace P196.Research.OneEightLow111SeventeenLowerPositiveReturnLiteralAudit
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

theorem literal_same_lower_six_return_refinement
    (P U : Nat → Nat) (W L j : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s, s<W+1 → nextColumns P W s=U s)
    (hP0 : P 0=10) (hcU : carry U L=0)
    (hcT : carry (nextColumns U L) L=0)
    (entry : ((P j = 9 ∧ carry P (j + 1) = 1 ∧ carry P (W - j) = 0) ∧ U j=6 ∧ carry U j=1 ∧
    carry (nextColumns U L) j=1 ∧
    carry (nextColumns (nextColumns U L) L) j=0 ∧
    carry (nextColumns (nextColumns U L) L) (L-j)=1))
    (returned : (∃ finish base, j<finish ∧ finish<W ∧ base≤8 ∧
      (P finish = base + 9 * carry P (W - finish) ∧ carry P (finish + 1) = carry P (W - finish)) ∧ U finish=base+10 ∧
      (∀ s, j≤s → s<finish →
        (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ (j<s → U s=9)))) :
    (∃ positiveExit positiveBase, (j<positiveExit ∧ positiveExit<W ∧ positiveBase≤8 ∧
      (P positiveExit = positiveBase + 9 * carry P (W - positiveExit) ∧ carry P (positiveExit + 1) = carry P (W - positiveExit)) ∧ U positiveExit=positiveBase+10 ∧
      (∀ s, j≤s → s<positiveExit →
        (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ (j<s → U s=9))) ∧
    2≤positiveBase ∧ positiveExit+1<W ∧
    (∀ n, j+1≤n → n≤positiveExit → (carry U n=0 ∧ carry (nextColumns U L) n=1 ∧
    (carry (nextColumns U L) (L-n)=1 ∨
      (carry (nextColumns U L) (L-n)=0 ∧
       carry (nextColumns (nextColumns U L) L) n=0 ∧
       carry (nextColumns (nextColumns U L) L) (L-n)=1))))) :=
  P196.Research.OneEightLow111SeventeenLowerPositiveReturn.same_lower_six_return_refinement
    P U W L j hP hU hT hR hLW hGrowP hPU hP0 hcU hcT entry returned

theorem literal_same_seventeen_lower_positive_successor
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
    ((k+1<W ∧ U (k+1)≤16 ∧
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
        (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ ((k+1)<s → U s=9)))))) ∧
    ((P (k+1) = 9 ∧ carry P ((k+1) + 1) = 1 ∧ carry P (W - (k+1)) = 0) → (∃ positiveExit positiveBase, ((k+1)<positiveExit ∧ positiveExit<W ∧ positiveBase≤8 ∧
      (P positiveExit = positiveBase + 9 * carry P (W - positiveExit) ∧ carry P (positiveExit + 1) = carry P (W - positiveExit)) ∧ U positiveExit=positiveBase+10 ∧
      (∀ s, (k+1)≤s → s<positiveExit →
        (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ ((k+1)<s → U s=9))) ∧
    2≤positiveBase ∧ positiveExit+1<W ∧
    (∀ n, (k+1)+1≤n → n≤positiveExit → (carry U n=0 ∧ carry (nextColumns U L) n=1 ∧
    (carry (nextColumns U L) (L-n)=1 ∨
      (carry (nextColumns U L) (L-n)=0 ∧
       carry (nextColumns (nextColumns U L) L) n=0 ∧
       carry (nextColumns (nextColumns U L) L) (L-n)=1))))))) :=
  P196.Research.OneEightLow111SeventeenLowerPositiveReturn.same_seventeen_lower_positive_successor
    P U W L k hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR hk entry

#check literal_same_lower_six_return_refinement
#print axioms literal_same_lower_six_return_refinement
#check literal_same_seventeen_lower_positive_successor
#print axioms literal_same_seventeen_lower_positive_successor
end P196.Research.OneEightLow111SeventeenLowerPositiveReturnLiteralAudit

import OneEightLow111OneFourOddReturn
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.OneEightLow111OneFourOddReturn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

theorem literal_same_upper_high_trq_finite_odd_return
    (P U : Nat → Nat) (W L k : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hQ : Admissible L (nextColumns (nextColumns (nextColumns U L) L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j, j<W+1 → nextColumns P W j=U j)
    (hP0 : P 0=10)
    (hcU : carry U L=0)
    (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (hk : k<W) (upper : P k=9 ∧ carry P (k+1)=0 ∧ carry P (W-k)=1)
    (hLowU : carry U (k+1)=1)
    (hLowT : carry (nextColumns U L) (k+1)=0)
    (hLowR : carry (nextColumns (nextColumns U L) L) (k+1)=0)
    (hBackT : carry (nextColumns U L) (L-(k+1))=1)
    (hBackR : carry (nextColumns (nextColumns U L) L) (L-(k+1))=1)
    (hBackQ : carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=1) :
    ∃ finish base, k≤finish ∧ finish+1<W ∧
    1≤base ∧ base≤9 ∧ (base=5 ∨ base=7 ∨ base=9) ∧
    (P (finish+1)=base+9*carry P (W-(finish+1)) ∧
      carry P ((finish+1)+1)=carry P (W-(finish+1))) ∧
    U (finish+1)+1=base ∧
    (∀ s, k≤s → s≤finish →
      (P s=9 ∧ carry P (s+1)=0 ∧ carry P (W-s)=1) ∧
      carry U (s+1)=1 ∧ carry (nextColumns U L) (s+1)=0 ∧
      carry (nextColumns (nextColumns U L) L) (s+1)=0 ∧
      carry (nextColumns U L) (L-(s+1))=1 ∧
      carry (nextColumns (nextColumns U L) L) (L-(s+1))=1 ∧
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(s+1))=1) := by
  exact same_upper_high_trq_finite_odd_return P U W L k hP hU hT hR hQ hLW hGrowP hPU hP0 hcU hcT hcR hk upper hLowU hLowT hLowR hBackT hBackR hBackQ

#check literal_same_upper_high_trq_finite_odd_return
#print axioms literal_same_upper_high_trq_finite_odd_return

theorem literal_same_low111_one_q_four_finite_odd_return
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hQ : Admissible L (nextColumns (nextColumns (nextColumns U L) L) L))
    (hB : Admissible (L+1)
      (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j, j<W+1 → nextColumns P W j=U j)
    (hP0 : P 0=10)
    (hcU : carry U L=0)
    (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (hcQ : carry (nextColumns (nextColumns (nextColumns U L) L) L) L=1)
    (hcB : carry
      (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)=0)
    (hcC : carry
      (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (L+1)=0)
    (hsmall : ∀ j, j<L+1 →
      nextColumns
        (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (L+1) j≤9)
    (hFuture : nextColumns (nextColumns (nextColumns U L) L) L i=9 ∧
      carry (nextColumns (nextColumns (nextColumns U L) L) L) i=1 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (i+1)=0 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (i+1)=0)
    (hExit : ((P i = 1 + 9 * carry P (W - i) ∧
  carry P (i + 1) = carry P (W - i)) ∧ U (i+1)≠9 ∧
  (i+2<W ∧
    (((U (i+1))=0 ∧ (nextColumns U L (i+1))=1+(carry U (L-(i+2))) ∧ (nextColumns (nextColumns U L) L (i+1))=3+2*(carry U (L-(i+2)))+(carry (nextColumns U L) (L-(i+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (i+1))=7+4*(carry U (L-(i+2)))+2*(carry (nextColumns U L) (L-(i+2)))+(carry (nextColumns (nextColumns U L) L) (L-(i+2)))) ∨
  ((U (i+1))=1 ∧ (carry U (L-(i+2)))=0 ∧ (nextColumns U L (i+1))=3 ∧ (nextColumns (nextColumns U L) L (i+1))=7+(carry (nextColumns U L) (L-(i+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (i+1))=15+2*(carry (nextColumns U L) (L-(i+2)))+(carry (nextColumns (nextColumns U L) L) (L-(i+2)))) ∨
  ((U (i+1))=1 ∧ (carry U (L-(i+2)))=1 ∧ (carry (nextColumns U L) (L-(i+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(i+2)))=0 ∧ (nextColumns U L (i+1))=4 ∧ (nextColumns (nextColumns U L) L (i+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (i+1))=9) ∨
  ((U (i+1))=4 ∧ (carry U (L-(i+2)))=0 ∧ (carry (nextColumns U L) (L-(i+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(i+2)))=0 ∧ (nextColumns U L (i+1))=9 ∧ (nextColumns (nextColumns U L) L (i+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (i+1))=9) ∨
  ((U (i+1))=9 ∧ (carry U (L-(i+2)))=0 ∧ (carry (nextColumns U L) (L-(i+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(i+2)))=0 ∧ (nextColumns U L (i+1))=9 ∧ (nextColumns (nextColumns U L) L (i+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (i+1))=9)) ∧
    (((U (i+1))=0 ∧ (P (i+1) = 9 ∧ carry P ((i+1) + 1) = 1 ∧ carry P (W - (i+1)) = 0)) ∨
  ((U (i+1))=1 ∧ (P (i+1) = 0 + 9 * carry P (W - (i+1)) ∧
  carry P ((i+1) + 1) = carry P (W - (i+1)))) ∨
  ((U (i+1))=4 ∧ (P (i+1) = 3 + 9 * carry P (W - (i+1)) ∧
  carry P ((i+1) + 1) = carry P (W - (i+1)))) ∨
  ((U (i+1))=9 ∧ (P (i+1) = 8 + 9 * carry P (W - (i+1)) ∧
  carry P ((i+1) + 1) = carry P (W - (i+1))))) ∧
    carry U (L-(i+2))≤1 ∧ carry (nextColumns U L) (L-(i+2))≤1 ∧ carry (nextColumns (nextColumns U L) L) (L-(i+2))≤1 ∧
    carry U (i+2)=(U (i+1)+1)/10 ∧
    carry (nextColumns U L) (i+2)=(nextColumns U L (i+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (i+2)=(nextColumns (nextColumns U L) L (i+1)+1)/10 ∧
    (U (i+1)=9 → (P (i+1) = 8 + 9 * carry P (W - (i+1)) ∧
  carry P ((i+1) + 1) = carry P (W - (i+1))) ∧ (U (i+1)=9 ∧ nextColumns U L (i+1)=9 ∧
  nextColumns (nextColumns U L) L (i+1)=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (i+1)=9) ∧
      carry U (i+2)=1 ∧ carry (nextColumns U L) (i+2)=1 ∧
      carry (nextColumns (nextColumns U L) L) (i+2)=1 ∧
      carry U (L-(i+2))=0 ∧ carry (nextColumns U L) (L-(i+2))=0 ∧ carry (nextColumns (nextColumns U L) L) (L-(i+2))=0)) ∧
  nextColumns (nextColumns (nextColumns U L) L) L (i+1)≠3 ∧ nextColumns (nextColumns (nextColumns U L) L) L (i+1)≠8 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (i+1)≠12 ∧ nextColumns (nextColumns (nextColumns U L) L) L (i+1)≠17 ∧
  (U (i+1)=0 ∨ U (i+1)=1 ∨ U (i+1)=4)))
    (hOne : U (i+1)=1)
    (hHigh : carry U (L-(i+2))=1) :
    nextColumns (nextColumns (nextColumns U L) L) L (i+2)=4 →
      ∃ finish base, (i+2)≤finish ∧ finish+1<W ∧
    1≤base ∧ base≤9 ∧ (base=5 ∨ base=7 ∨ base=9) ∧
    (P (finish+1)=base+9*carry P (W-(finish+1)) ∧
      carry P ((finish+1)+1)=carry P (W-(finish+1))) ∧
    U (finish+1)+1=base ∧
    (∀ s, (i+2)≤s → s≤finish →
      (P s=9 ∧ carry P (s+1)=0 ∧ carry P (W-s)=1) ∧
      carry U (s+1)=1 ∧ carry (nextColumns U L) (s+1)=0 ∧
      carry (nextColumns (nextColumns U L) L) (s+1)=0 ∧
      carry (nextColumns U L) (L-(s+1))=1 ∧
      carry (nextColumns (nextColumns U L) L) (L-(s+1))=1 ∧
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(s+1))=1) := by
  exact same_low111_one_q_four_finite_odd_return P U W L i hP hU hT hR hQ hB hLW hGrowP hPU hP0 hcU hcT hcR hcQ hcB hcC hsmall hFuture hExit hOne hHigh

#check literal_same_low111_one_q_four_finite_odd_return
#print axioms literal_same_low111_one_q_four_finite_odd_return

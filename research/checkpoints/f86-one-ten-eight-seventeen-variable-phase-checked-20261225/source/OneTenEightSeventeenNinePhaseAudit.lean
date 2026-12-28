import OneTenEightSeventeenNinePhase
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

theorem literal_same_one_ten_eight_seventeen_phase_step
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j, j<W+1 → nextColumns P W j=U j)
    (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (h : (i+1<W ∧
  ((P i=1 ∨ P i=10) ∨ (P i=8 ∨ P i=17)) ∧
  carry P (i+1)=P i/10 ∧ carry P (W-i)=P i/10 ∧
  carry U (i+1)=0 ∧
  carry (nextColumns U L) (i+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (i+1)=1 ∧
  carry U (L-(i+1))=1 ∧
  carry (nextColumns U L) (L-(i+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(i+1))=0)) :
    i+2<W ∧
    (U (i+1)=9 →
      ((i+1)+1<W ∧
  ((P (i+1)=1 ∨ P (i+1)=10) ∨ (P (i+1)=8 ∨ P (i+1)=17)) ∧
  carry P ((i+1)+1)=P (i+1)/10 ∧ carry P (W-(i+1))=P (i+1)/10 ∧
  carry U ((i+1)+1)=0 ∧
  carry (nextColumns U L) ((i+1)+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) ((i+1)+1)=1 ∧
  carry U (L-((i+1)+1))=1 ∧
  carry (nextColumns U L) (L-((i+1)+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-((i+1)+1))=0) ∧ (U (i+1)=9 ∧ nextColumns U L (i+1)=9 ∧
  nextColumns (nextColumns U L) L (i+1)=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (i+1)=9) ∧
      ((((P i)=1 ∨ (P i)=10) ∧ ((P (i+1))=8 ∨ (P (i+1))=17)) ∨
  (((P i)=8 ∨ (P i)=17) ∧ ((P (i+1))=1 ∨ (P (i+1))=10)))) := by
  exact P196.Research.OneTenEightSeventeenNinePhase.same_one_ten_eight_seventeen_phase_step
    P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR h

theorem literal_same_one_ten_eight_seventeen_first_exit
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j, j<W+1 → nextColumns P W j=U j)
    (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (h : (i+1<W ∧
  ((P i=1 ∨ P i=10) ∨ (P i=8 ∨ P i=17)) ∧
  carry P (i+1)=P i/10 ∧ carry P (W-i)=P i/10 ∧
  carry U (i+1)=0 ∧
  carry (nextColumns U L) (i+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (i+1)=1 ∧
  carry U (L-(i+1))=1 ∧
  carry (nextColumns U L) (L-(i+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(i+1))=0)) :
    ∃ j, i≤j ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, i≤k → k≤j → (k+1<W ∧
  ((P k=1 ∨ P k=10) ∨ (P k=8 ∨ P k=17)) ∧
  carry P (k+1)=P k/10 ∧ carry P (W-k)=P k/10 ∧
  carry U (k+1)=0 ∧
  carry (nextColumns U L) (k+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (k+1)=1 ∧
  carry U (L-(k+1))=1 ∧
  carry (nextColumns U L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=0)) ∧
      (∀ k, i<k → k≤j → (U k=9 ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9)) ∧
      (∀ k, i≤k → k<j → ((((P k)=1 ∨ (P k)=10) ∧ ((P (k+1))=8 ∨ (P (k+1))=17)) ∨
  (((P k)=8 ∨ (P k)=17) ∧ ((P (k+1))=1 ∨ (P (k+1))=10)))) := by
  exact P196.Research.OneTenEightSeventeenNinePhase.same_one_ten_eight_seventeen_first_exit
    P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR h

#print axioms literal_same_one_ten_eight_seventeen_phase_step
#print axioms literal_same_one_ten_eight_seventeen_first_exit

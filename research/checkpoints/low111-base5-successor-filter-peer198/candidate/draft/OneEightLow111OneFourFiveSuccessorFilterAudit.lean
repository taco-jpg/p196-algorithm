import OneEightLow111OneFourFiveSuccessorFilter
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.OneEightLow111OneFourFiveSuccessorFilter
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem literal_same_q4_five_filtered_existing_return_step
    (P U : Nat → Nat) (W L k finish base : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hQ : Admissible L (nextColumns (nextColumns (nextColumns U L) L) L))
    (hB : Admissible (L+1)
      (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j, j<W+1 → nextColumns P W j=U j) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (hcQ : carry (nextColumns (nextColumns (nextColumns U L) L) L) L=1)
    (hcB : carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)=0)
    (hcC : carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (L+1)=0)
    (hsmall : ∀ j, j<L+1 → nextColumns
      (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (L+1) j≤9)
    (profiles : finish+2<W ∧ P (finish+1)=base+9 ∧ carry P (finish+2)=1 ∧ carry P (W-(finish+1))=1 ∧
  carry U (finish+1)=1 ∧ carry (nextColumns U L) (finish+1)=0 ∧ carry (nextColumns (nextColumns U L) L) (finish+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns U L) L) L) (finish+1)=0 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(finish+1))=1 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (finish+1)=1 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (finish+1)=0 ∧
  ((base=5 ∧ U (finish+1)=4 ∧ (nextColumns U L) (finish+1)=9 ∧ (nextColumns (nextColumns U L) L) (finish+1)=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (finish+1)=9 ∧
    carry U (L-((finish+1)+1))=0 ∧ carry (nextColumns U L) (L-((finish+1)+1))=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-((finish+1)+1))=1 ∧
    ((finish=k ∧ (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (finish+1)=14 ∧ (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (finish+1)=9+carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-((finish+1)+1))) ∨
     (k<finish ∧ (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (finish+1)=9 ∧ (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (finish+1)=9 ∧
       carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-((finish+1)+1))=0 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) ((L+1)-((finish+1)+1))=1))) ∨
   (base=9 ∧ k<finish ∧ U (finish+1)=8 ∧ (nextColumns U L) (finish+1)=18 ∧ (nextColumns (nextColumns U L) L) (finish+1)=17 ∧
    carry U (L-((finish+1)+1))=1 ∧ carry (nextColumns U L) (L-((finish+1)+1))=1 ∧
    carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(finish+1))=0 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) ((L+1)-(finish+1))=1 ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L) (finish+1)=14 ∧ carry (nextColumns (nextColumns U L) L) (L-((finish+1)+1))=0 ∧ (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (finish+1)=4 ∧
        (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (finish+1)=9+carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-((finish+1)+1))) ∨
     ((nextColumns (nextColumns (nextColumns U L) L) L) (finish+1)=15 ∧ carry (nextColumns (nextColumns U L) L) (L-((finish+1)+1))=1 ∧ (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (finish+1)=5 ∧
        (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (finish+1)=11+carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-((finish+1)+1))))))) (five : base=5) :
    (let Q := nextColumns (nextColumns (nextColumns U L) L) L
  let B := nextColumns Q L
  let C := nextColumns B (L+1)
  ((((finish+1)+1)+1<W ∧ carry U ((finish+1)+1)=0 ∧ carry (nextColumns U L) ((finish+1)+1)=0 ∧
  carry (nextColumns (nextColumns U L) L) ((finish+1)+1)=0 ∧
  carry U (L-((finish+1)+1))=0 ∧ carry (nextColumns U L) (L-((finish+1)+1))=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-((finish+1)+1))=1 ∧
  (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let a := carry U (L-(((finish+1)+1)+1))
  let b := carry T (L-(((finish+1)+1)+1))
  let c := carry R (L-(((finish+1)+1)+1))
  (U ((finish+1)+1)=4 ∧ T ((finish+1)+1)=9 ∧ R ((finish+1)+1)=9 ∧ Q ((finish+1)+1)=9 ∧ a=1 ∧ b=1 ∧ c=1) ∨
  (U ((finish+1)+1)=7 ∧ T ((finish+1)+1)=14+a ∧ R ((finish+1)+1)=8+2*a+b ∧ Q ((finish+1)+1)=(8+2*a+b)%10+(8+2*a+b+c)%10) ∨
  (U ((finish+1)+1)=8 ∧ T ((finish+1)+1)=16+a ∧ R ((finish+1)+1)=12+2*a+b ∧ Q ((finish+1)+1)=4+4*a+2*b+c) ∨
  (U ((finish+1)+1)=9 ∧ T ((finish+1)+1)=18 ∧ R ((finish+1)+1)=16+b ∧ Q ((finish+1)+1)=12+2*b+c ∧ a=0)) ∧
  (((P ((finish+1)+1) = 9 ∧ carry P (((finish+1)+1) + 1) = 1 ∧ carry P (W - ((finish+1)+1)) = 0) ∧ U ((finish+1)+1)=4) ∨
    (∃ arrivalBase, (arrivalBase=2 ∨ arrivalBase=3 ∨ arrivalBase=4) ∧ (P ((finish+1)+1) = arrivalBase + 9 * carry P (W - ((finish+1)+1)) ∧
  carry P (((finish+1)+1) + 1) = carry P (W - ((finish+1)+1))) ∧ U ((finish+1)+1)=5+arrivalBase)) ∧
  (U ((finish+1)+1)=4 → (((finish+1)+1)+1<W ∧ (P ((finish+1)+1) = 9 ∧ carry P (((finish+1)+1) + 1) = 1 ∧ carry P (W - ((finish+1)+1)) = 0) ∧ ((U ((finish+1)+1)=4 ∨ U ((finish+1)+1)=9) ∧ nextColumns U L ((finish+1)+1)=9 ∧
  nextColumns (nextColumns U L) L ((finish+1)+1)=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L ((finish+1)+1)=9 ∧
  carry U ((finish+1)+1)=0 ∧ carry (nextColumns U L) ((finish+1)+1)=0 ∧
  carry (nextColumns (nextColumns U L) L) ((finish+1)+1)=0 ∧
  carry U (L-(((finish+1)+1)+1))=1 ∧ carry (nextColumns U L) (L-(((finish+1)+1)+1))=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-(((finish+1)+1)+1))=1)))) ∧
    (Q ((finish+1)+1)=9 → (Q ((finish+1)+1) = 9 ∧ carry Q ((finish+1)+1) = 0 ∧ carry Q (L - ((finish+1)+1)) = 1 ∧
  nextColumns Q L ((finish+1)+1) = 9 ∧ carry (nextColumns Q L) ((finish+1)+1) = 1 ∧
  carry (nextColumns (nextColumns Q L) (L + 1)) ((finish+1)+1) = 0))) ∧
  C (finish+1)=9 ∧ carry B ((L+1)-((finish+1)+1))=0 ∧ carry C ((L+1)-((finish+1)+1))=1 ∧
  carry Q ((finish+1)+1)=0 ∧ carry Q (L-((finish+1)+1))=1 ∧
  carry B ((finish+1)+1)=1 ∧ carry C ((finish+1)+1)=0 ∧
  ((Q ((finish+1)+1)=9 ∧ (Q ((finish+1)+1) = 9 ∧ carry Q ((finish+1)+1) = 0 ∧ carry Q (L - ((finish+1)+1)) = 1 ∧
  nextColumns Q L ((finish+1)+1) = 9 ∧ carry (nextColumns Q L) ((finish+1)+1) = 1 ∧
  carry (nextColumns (nextColumns Q L) (L + 1)) ((finish+1)+1) = 0)) ∨
    (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let B := nextColumns Q L
  let C := nextColumns B (L+1)
  (P ((finish+1)+1) = 4 + 9 * carry P (W - ((finish+1)+1)) ∧
  carry P (((finish+1)+1) + 1) = carry P (W - ((finish+1)+1))) ∧ U ((finish+1)+1)=9 ∧ T ((finish+1)+1)=18 ∧ R ((finish+1)+1)=17 ∧
  carry U (L-(((finish+1)+1)+1))=0 ∧ carry T (L-(((finish+1)+1)+1))=1 ∧
  ((Q ((finish+1)+1)=14 ∧ carry R (L-(((finish+1)+1)+1))=0 ∧ B ((finish+1)+1)=4 ∧
      C ((finish+1)+1)=9+carry B ((L+1)-(((finish+1)+1)+1))) ∨
   (Q ((finish+1)+1)=15 ∧ carry R (L-(((finish+1)+1)+1))=1 ∧ B ((finish+1)+1)=5 ∧
      C ((finish+1)+1)=11+carry B ((L+1)-(((finish+1)+1)+1)))) ∧
  carry U (((finish+1)+1)+1)=0 ∧ carry T (((finish+1)+1)+1)=1 ∧ carry R (((finish+1)+1)+1)=1 ∧
  carry Q (((finish+1)+1)+1)=1 ∧ carry B (((finish+1)+1)+1)=0))) := by
  exact same_q4_five_filtered_existing_return_step P U W L k finish base hP hU hT hR hQ hB hLW hGrowP hPU hP0 hcU hcT hcR hcQ hcB hcC hsmall profiles five

#check literal_same_q4_five_filtered_existing_return_step
#print axioms literal_same_q4_five_filtered_existing_return_step

theorem literal_same_low111_one_q_four_five_filtered_return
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
    ((nextColumns (nextColumns (nextColumns U L) L) L (i+2)=4 →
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
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(s+1))=1)) ∧
    (nextColumns (nextColumns (nextColumns U L) L) L (i+2)=4 →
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
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(s+1))=1) ∧
      (finish+2<W ∧ P (finish+1)=base+9 ∧ carry P (finish+2)=1 ∧ carry P (W-(finish+1))=1 ∧
  carry U (finish+1)=1 ∧ carry (nextColumns U L) (finish+1)=0 ∧ carry (nextColumns (nextColumns U L) L) (finish+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns U L) L) L) (finish+1)=0 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(finish+1))=1 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (finish+1)=1 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (finish+1)=0 ∧
  ((base=5 ∧ U (finish+1)=4 ∧ (nextColumns U L) (finish+1)=9 ∧ (nextColumns (nextColumns U L) L) (finish+1)=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (finish+1)=9 ∧
    carry U (L-((finish+1)+1))=0 ∧ carry (nextColumns U L) (L-((finish+1)+1))=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-((finish+1)+1))=1 ∧
    ((finish=(i+2) ∧ (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (finish+1)=14 ∧ (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (finish+1)=9+carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-((finish+1)+1))) ∨
     ((i+2)<finish ∧ (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (finish+1)=9 ∧ (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (finish+1)=9 ∧
       carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-((finish+1)+1))=0 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) ((L+1)-((finish+1)+1))=1))) ∨
   (base=9 ∧ (i+2)<finish ∧ U (finish+1)=8 ∧ (nextColumns U L) (finish+1)=18 ∧ (nextColumns (nextColumns U L) L) (finish+1)=17 ∧
    carry U (L-((finish+1)+1))=1 ∧ carry (nextColumns U L) (L-((finish+1)+1))=1 ∧
    carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(finish+1))=0 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) ((L+1)-(finish+1))=1 ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L) (finish+1)=14 ∧ carry (nextColumns (nextColumns U L) L) (L-((finish+1)+1))=0 ∧ (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (finish+1)=4 ∧
        (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (finish+1)=9+carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-((finish+1)+1))) ∨
     ((nextColumns (nextColumns (nextColumns U L) L) L) (finish+1)=15 ∧ carry (nextColumns (nextColumns U L) L) (L-((finish+1)+1))=1 ∧ (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (finish+1)=5 ∧
        (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (finish+1)=11+carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-((finish+1)+1))))))))) ∧
    (nextColumns (nextColumns (nextColumns U L) L) L (i+2)=4 →
      (∃ finish base, (i+2)≤finish ∧ finish+1<W ∧
    1≤base ∧ base≤9 ∧ (base=5 ∨ base=7 ∨ base=9) ∧
    (P (finish+1) = base + 9 * carry P (W - (finish+1)) ∧
  carry P ((finish+1) + 1) = carry P (W - (finish+1))) ∧ U (finish+1)+1=base ∧
    (∀ s, (i+2)≤s → s≤finish → ((P s = 9 ∧ carry P (s + 1) = 0 ∧ carry P (W - s) = 1) ∧ carry U (s+1)=1 ∧
  carry (nextColumns U L) (s+1)=0 ∧
  carry (nextColumns (nextColumns U L) L) (s+1)=0 ∧
  carry (nextColumns U L) (L-(s+1))=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-(s+1))=1 ∧
  carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(s+1))=1)) ∧
    (let n := finish+1
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let B := nextColumns Q L
  let C := nextColumns B (L+1)
  finish+2<W ∧ P n=base+9 ∧ carry P (finish+2)=1 ∧ carry P (W-n)=1 ∧
  carry U n=1 ∧ carry T n=0 ∧ carry R n=0 ∧
  carry Q n=0 ∧ carry Q (L-n)=1 ∧ carry B n=1 ∧ carry C n=0 ∧
  ((base=5 ∧ U n=4 ∧ T n=9 ∧ R n=9 ∧ Q n=9 ∧
    carry U (L-(n+1))=0 ∧ carry T (L-(n+1))=1 ∧
    carry R (L-(n+1))=1 ∧
    ((finish=(i+2) ∧ B n=14 ∧ C n=9+carry B ((L+1)-(n+1))) ∨
     ((i+2)<finish ∧ B n=9 ∧ C n=9 ∧
       carry B ((L+1)-(n+1))=0 ∧ carry C ((L+1)-(n+1))=1))) ∨
   (base=9 ∧ (i+2)<finish ∧ U n=8 ∧ T n=18 ∧ R n=17 ∧
    carry U (L-(n+1))=1 ∧ carry T (L-(n+1))=1 ∧
    carry B ((L+1)-n)=0 ∧ carry C ((L+1)-n)=1 ∧
    ((Q n=14 ∧ carry R (L-(n+1))=0 ∧ B n=4 ∧
        C n=9+carry B ((L+1)-(n+1))) ∨
     (Q n=15 ∧ carry R (L-(n+1))=1 ∧ B n=5 ∧
        C n=11+carry B ((L+1)-(n+1))))))) ∧
    (base=5 → (let Q := nextColumns (nextColumns (nextColumns U L) L) L
  let B := nextColumns Q L
  let C := nextColumns B (L+1)
  ((((finish+1)+1)+1<W ∧ carry U ((finish+1)+1)=0 ∧ carry (nextColumns U L) ((finish+1)+1)=0 ∧
  carry (nextColumns (nextColumns U L) L) ((finish+1)+1)=0 ∧
  carry U (L-((finish+1)+1))=0 ∧ carry (nextColumns U L) (L-((finish+1)+1))=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-((finish+1)+1))=1 ∧
  (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let a := carry U (L-(((finish+1)+1)+1))
  let b := carry T (L-(((finish+1)+1)+1))
  let c := carry R (L-(((finish+1)+1)+1))
  (U ((finish+1)+1)=4 ∧ T ((finish+1)+1)=9 ∧ R ((finish+1)+1)=9 ∧ Q ((finish+1)+1)=9 ∧ a=1 ∧ b=1 ∧ c=1) ∨
  (U ((finish+1)+1)=7 ∧ T ((finish+1)+1)=14+a ∧ R ((finish+1)+1)=8+2*a+b ∧ Q ((finish+1)+1)=(8+2*a+b)%10+(8+2*a+b+c)%10) ∨
  (U ((finish+1)+1)=8 ∧ T ((finish+1)+1)=16+a ∧ R ((finish+1)+1)=12+2*a+b ∧ Q ((finish+1)+1)=4+4*a+2*b+c) ∨
  (U ((finish+1)+1)=9 ∧ T ((finish+1)+1)=18 ∧ R ((finish+1)+1)=16+b ∧ Q ((finish+1)+1)=12+2*b+c ∧ a=0)) ∧
  (((P ((finish+1)+1) = 9 ∧ carry P (((finish+1)+1) + 1) = 1 ∧ carry P (W - ((finish+1)+1)) = 0) ∧ U ((finish+1)+1)=4) ∨
    (∃ arrivalBase, (arrivalBase=2 ∨ arrivalBase=3 ∨ arrivalBase=4) ∧ (P ((finish+1)+1) = arrivalBase + 9 * carry P (W - ((finish+1)+1)) ∧
  carry P (((finish+1)+1) + 1) = carry P (W - ((finish+1)+1))) ∧ U ((finish+1)+1)=5+arrivalBase)) ∧
  (U ((finish+1)+1)=4 → (((finish+1)+1)+1<W ∧ (P ((finish+1)+1) = 9 ∧ carry P (((finish+1)+1) + 1) = 1 ∧ carry P (W - ((finish+1)+1)) = 0) ∧ ((U ((finish+1)+1)=4 ∨ U ((finish+1)+1)=9) ∧ nextColumns U L ((finish+1)+1)=9 ∧
  nextColumns (nextColumns U L) L ((finish+1)+1)=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L ((finish+1)+1)=9 ∧
  carry U ((finish+1)+1)=0 ∧ carry (nextColumns U L) ((finish+1)+1)=0 ∧
  carry (nextColumns (nextColumns U L) L) ((finish+1)+1)=0 ∧
  carry U (L-(((finish+1)+1)+1))=1 ∧ carry (nextColumns U L) (L-(((finish+1)+1)+1))=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-(((finish+1)+1)+1))=1)))) ∧
    (Q ((finish+1)+1)=9 → (Q ((finish+1)+1) = 9 ∧ carry Q ((finish+1)+1) = 0 ∧ carry Q (L - ((finish+1)+1)) = 1 ∧
  nextColumns Q L ((finish+1)+1) = 9 ∧ carry (nextColumns Q L) ((finish+1)+1) = 1 ∧
  carry (nextColumns (nextColumns Q L) (L + 1)) ((finish+1)+1) = 0))) ∧
  C (finish+1)=9 ∧ carry B ((L+1)-((finish+1)+1))=0 ∧ carry C ((L+1)-((finish+1)+1))=1 ∧
  carry Q ((finish+1)+1)=0 ∧ carry Q (L-((finish+1)+1))=1 ∧
  carry B ((finish+1)+1)=1 ∧ carry C ((finish+1)+1)=0 ∧
  ((Q ((finish+1)+1)=9 ∧ (Q ((finish+1)+1) = 9 ∧ carry Q ((finish+1)+1) = 0 ∧ carry Q (L - ((finish+1)+1)) = 1 ∧
  nextColumns Q L ((finish+1)+1) = 9 ∧ carry (nextColumns Q L) ((finish+1)+1) = 1 ∧
  carry (nextColumns (nextColumns Q L) (L + 1)) ((finish+1)+1) = 0)) ∨
    (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let B := nextColumns Q L
  let C := nextColumns B (L+1)
  (P ((finish+1)+1) = 4 + 9 * carry P (W - ((finish+1)+1)) ∧
  carry P (((finish+1)+1) + 1) = carry P (W - ((finish+1)+1))) ∧ U ((finish+1)+1)=9 ∧ T ((finish+1)+1)=18 ∧ R ((finish+1)+1)=17 ∧
  carry U (L-(((finish+1)+1)+1))=0 ∧ carry T (L-(((finish+1)+1)+1))=1 ∧
  ((Q ((finish+1)+1)=14 ∧ carry R (L-(((finish+1)+1)+1))=0 ∧ B ((finish+1)+1)=4 ∧
      C ((finish+1)+1)=9+carry B ((L+1)-(((finish+1)+1)+1))) ∨
   (Q ((finish+1)+1)=15 ∧ carry R (L-(((finish+1)+1)+1))=1 ∧ B ((finish+1)+1)=5 ∧
      C ((finish+1)+1)=11+carry B ((L+1)-(((finish+1)+1)+1)))) ∧
  carry U (((finish+1)+1)+1)=0 ∧ carry T (((finish+1)+1)+1)=1 ∧ carry R (((finish+1)+1)+1)=1 ∧
  carry Q (((finish+1)+1)+1)=1 ∧ carry B (((finish+1)+1)+1)=0)))))) := by
  exact same_low111_one_q_four_five_filtered_return P U W L i hP hU hT hR hQ hB hLW hGrowP hPU hP0 hcU hcT hcR hcQ hcB hcC hsmall hFuture hExit hOne hHigh

#check literal_same_low111_one_q_four_five_filtered_return
#print axioms literal_same_low111_one_q_four_five_filtered_return


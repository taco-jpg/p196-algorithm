import OneEightLow111OneFourNineContinuation
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.OneEightLow111OneFourNineContinuation
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

theorem literal_high_endpoint_future_restrictions
    (q : Nat → Nat) (L n : Nat)
    (hq : Admissible L q)
    (hB : Admissible (L+1) (nextColumns q L))
    (hi : n+1<L) (hg : carry q L=1)
    (hB0 : carry (nextColumns q L) (L+1)=0)
    (hC0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hsmall : ∀ j, j<L+1 →
      nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) j≤9)
    (hCurrent : carry q n=0 ∧ nextColumns q L n=q n%10 ∧
      carry (nextColumns q L) n=1) :
    ¬ (
  ((q n) = 14 ∧ ((q (n+1)) = 3 ∨ (q (n+1)) = 8 ∨ (q (n+1)) = 12 ∨ (q (n+1)) = 17)) ∨
  ((q n) = 15 ∧ ((q (n+1)) = 2 ∨ (q (n+1)) = 7 ∨ (q (n+1)) = 11 ∨ (q (n+1)) = 16)) ∨
  ((q n) = 16 ∧ ((q (n+1)) = 1 ∨ (q (n+1)) = 6 ∨ (q (n+1)) = 10 ∨ (q (n+1)) = 15))) := by
  exact high_endpoint_future_restrictions q L n hq hB hi hg hB0 hC0 hsmall hCurrent

#check literal_high_endpoint_future_restrictions
#print axioms literal_high_endpoint_future_restrictions

theorem literal_same_q4_nine_existing_next_ports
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
        (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (finish+1)=11+carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-((finish+1)+1))))))) (nine : base=9) :
    (
  let n := finish+1
  let m := n+1
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let B := nextColumns Q L
  let C := nextColumns B (L+1)
  ∃ nextBase, nextBase≤9 ∧ (
  P m = nextBase + 9 * carry P (W - m) ∧
  carry P (m + 1) = carry P (W - m)) ∧ m+1<W ∧
    U m=9+nextBase ∧
    carry U m=0 ∧ carry T m=1 ∧ carry R m=1 ∧
    carry Q m=1 ∧ carry B m=0 ∧
    T m=U m%10+(U m+carry U (L-(m+1)))%10 ∧
    R m=(T m+1)%10+(T m+carry T (L-(m+1)))%10 ∧
    Q m=(R m+1)%10+(R m+carry R (L-(m+1)))%10 ∧
    B m=(Q m+1)%10+(Q n+carry Q (L-m))%10 ∧
    carry Q (L-m)=(Q m+carry Q (L-(m+1)))/10 ∧
    ¬ (
  ((Q n) = 14 ∧ ((Q m) = 3 ∨ (Q m) = 8 ∨ (Q m) = 12 ∨ (Q m) = 17)) ∨
  ((Q n) = 15 ∧ ((Q m) = 2 ∨ (Q m) = 7 ∨ (Q m) = 11 ∨ (Q m) = 16)) ∨
  ((Q n) = 16 ∧ ((Q m) = 1 ∨ (Q m) = 6 ∨ (Q m) = 10 ∨ (Q m) = 15))) ∧
    ((Q n=14 ∧ (U m=9 ∨ (14≤U m ∧ U m≤17)) ∧
      carry C m=carry B ((L+1)-m) ∧
      (U m=9 ∨ U m=14 →
        carry U (L-(m+1))=1 ∧ carry T (L-(m+1))=1 ∧
        T m=9 ∧ R m=0 ∧ Q m=1+carry R (L-(m+1)) ∧
        carry B ((L+1)-m)=0)) ∨
     (Q n=15 ∧ 17≤U m ∧ U m≤18 ∧ carry C m=1))) := by
  exact same_q4_nine_existing_next_ports P U W L k finish base hP hU hT hR hQ hB hLW hGrowP hPU hP0 hcU hcT hcR hcQ hcB hcC hsmall profiles nine

#check literal_same_q4_nine_existing_next_ports
#print axioms literal_same_q4_nine_existing_next_ports

theorem literal_same_low111_one_q_four_nine_continuation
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
      (
  ∃ finish base, (i+2)≤finish ∧ finish+1<W ∧
    1≤base ∧ base≤9 ∧ (base=5 ∨ base=7 ∨ base=9) ∧
    (
  P (finish+1) = base + 9 * carry P (W - (finish+1)) ∧
  carry P ((finish+1) + 1) = carry P (W - (finish+1))) ∧ U (finish+1)+1=base ∧
    (∀ s, (i+2)≤s → s≤finish → (
  (
  P s = 9 ∧ carry P (s + 1) = 0 ∧ carry P (W - s) = 1) ∧ carry U (s+1)=1 ∧
  carry (nextColumns U L) (s+1)=0 ∧
  carry (nextColumns (nextColumns U L) L) (s+1)=0 ∧
  carry (nextColumns U L) (L-(s+1))=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-(s+1))=1 ∧
  carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(s+1))=1)) ∧
    (
  let n := finish+1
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
    (base=9 → (
  let n := finish+1
  let m := n+1
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let B := nextColumns Q L
  let C := nextColumns B (L+1)
  ∃ nextBase, nextBase≤9 ∧ (
  P m = nextBase + 9 * carry P (W - m) ∧
  carry P (m + 1) = carry P (W - m)) ∧ m+1<W ∧
    U m=9+nextBase ∧
    carry U m=0 ∧ carry T m=1 ∧ carry R m=1 ∧
    carry Q m=1 ∧ carry B m=0 ∧
    T m=U m%10+(U m+carry U (L-(m+1)))%10 ∧
    R m=(T m+1)%10+(T m+carry T (L-(m+1)))%10 ∧
    Q m=(R m+1)%10+(R m+carry R (L-(m+1)))%10 ∧
    B m=(Q m+1)%10+(Q n+carry Q (L-m))%10 ∧
    carry Q (L-m)=(Q m+carry Q (L-(m+1)))/10 ∧
    ¬ (
  ((Q n) = 14 ∧ ((Q m) = 3 ∨ (Q m) = 8 ∨ (Q m) = 12 ∨ (Q m) = 17)) ∨
  ((Q n) = 15 ∧ ((Q m) = 2 ∨ (Q m) = 7 ∨ (Q m) = 11 ∨ (Q m) = 16)) ∨
  ((Q n) = 16 ∧ ((Q m) = 1 ∨ (Q m) = 6 ∨ (Q m) = 10 ∨ (Q m) = 15))) ∧
    ((Q n=14 ∧ (U m=9 ∨ (14≤U m ∧ U m≤17)) ∧
      carry C m=carry B ((L+1)-m) ∧
      (U m=9 ∨ U m=14 →
        carry U (L-(m+1))=1 ∧ carry T (L-(m+1))=1 ∧
        T m=9 ∧ R m=0 ∧ Q m=1+carry R (L-(m+1)) ∧
        carry B ((L+1)-m)=0)) ∨
     (Q n=15 ∧ 17≤U m ∧ U m≤18 ∧ carry C m=1)))))) := by
  exact same_low111_one_q_four_nine_continuation P U W L i hP hU hT hR hQ hB hLW hGrowP hPU hP0 hcU hcT hcR hcQ hcB hcC hsmall hFuture hExit hOne hHigh

#check literal_same_low111_one_q_four_nine_continuation
#print axioms literal_same_low111_one_q_four_nine_continuation


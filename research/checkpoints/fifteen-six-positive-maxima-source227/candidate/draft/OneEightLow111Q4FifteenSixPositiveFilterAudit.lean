import OneEightLow111Q4FifteenSixPositiveFilter

namespace P196.Research.OneEightLow111Q4FifteenSixPositiveFilterLiteralAudit
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.OneEightLow111Q4FifteenSixPositiveFilter
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

theorem literal_same_low111_one_q_four_fifteen_six_positive_filter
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
    (((((((((((nextColumns (nextColumns (nextColumns U L) L) L (i+2)=4 →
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
     (Q n=15 ∧ 17≤U m ∧ U m≤18 ∧ carry C m=1))))))) ∧
    (nextColumns (nextColumns (nextColumns U L) L) L (i+2)=4 →
    (∃ finish base, (i+2)≤finish ∧ finish+1<W ∧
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
     (Q n=15 ∧ 17≤U m ∧ U m≤18 ∧ carry C m=1)))) ∧
      (base=9 → U (finish+2)=15 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+2)=9 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+3)≠7)))) ∧
    (nextColumns (nextColumns (nextColumns U L) L) L (i+2)=4 →
      (∃ finish base, (i+2)≤finish ∧ finish+1<W ∧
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
     (Q n=15 ∧ 17≤U m ∧ U m≤18 ∧ carry C m=1)))) ∧
      (base=9 → U (finish+2)=15 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+2)=9 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+3)≠7) ∧
    (base=9 → U (finish+2)=15 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+2)=9 →
      ((nextColumns (nextColumns (nextColumns U L) L) L (finish+3)=9 →
        (let T := nextColumns U L
  let R := nextColumns T L
  (finish+3)<W ∧ (P ((finish+3))=9+9*carry P (W-((finish+3))) ∧ carry P (((finish+3))+1)=carry P (W-((finish+3)))) ∧ U (finish+3)=15 ∧ T (finish+3)=11 ∧ R (finish+3)=4 ∧
    carry U (finish+3)=1 ∧ carry T (finish+3)=1 ∧ carry R (finish+3)=0 ∧
    carry U (L-((finish+3)+1))=0 ∧ carry T (L-((finish+3)+1))=1 ∧
    carry R (L-((finish+3)+1))=1) ∧ finish+4<W ∧
          (P (finish+4)=9 ∧ carry P ((finish+4)+1)=1 ∧ carry P (W-(finish+4))=0) ∧ U (finish+4)=8 ∧
          (∃ lowerExitIndex lowerExitBase, (finish+4)<lowerExitIndex ∧ lowerExitIndex<W ∧ lowerExitBase≤8 ∧
    (P (lowerExitIndex)=lowerExitBase+9*carry P (W-(lowerExitIndex)) ∧ carry P ((lowerExitIndex)+1)=carry P (W-(lowerExitIndex))) ∧ U lowerExitIndex=lowerExitBase+10 ∧
    (∀ s, (finish+4)≤s → s<lowerExitIndex →
      (P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∧ ((finish+4)<s → U s=9)))) ∧
       (nextColumns (nextColumns (nextColumns U L) L) L (finish+3)=14 →
        (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  (let T := nextColumns U L
  let R := nextColumns T L
  ((finish+2)+1)<W ∧ (P (((finish+2)+1))=9 ∧ carry P ((((finish+2)+1))+1)=0 ∧ carry P (W-(((finish+2)+1)))=1) ∧
    carry U (((finish+2)+1)+1)=1 ∧ carry T (((finish+2)+1)+1)=1 ∧ carry R (((finish+2)+1)+1)=0 ∧
    carry U (L-(((finish+2)+1)+1))=0 ∧ carry T (L-(((finish+2)+1)+1))=0 ∧
    carry R (L-(((finish+2)+1)+1))=0) ∧
    U ((finish+2)+1)=16 ∧ T ((finish+2)+1)=13 ∧ R ((finish+2)+1)=7 ∧ Q ((finish+2)+1)=14 ∧
    ∃ returnIndex returnBase,
      (returnIndex=(finish+2)+2 ∨ returnIndex=(finish+2)+3) ∧ returnIndex<W ∧
      (returnBase=1 ∨ returnBase=2 ∨ returnBase=5) ∧
      (P (returnIndex)=returnBase+9*carry P (W-(returnIndex)) ∧ carry P ((returnIndex)+1)=carry P (W-(returnIndex))) ∧ U returnIndex+1=returnBase ∧
      (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  carry U returnIndex=1 ∧ carry T returnIndex=1 ∧ carry R returnIndex=0 ∧
    carry U (L-returnIndex)=0 ∧ carry T (L-returnIndex)=0 ∧ carry R (L-returnIndex)=0 ∧
    T returnIndex=(U returnIndex+1)%10+(U returnIndex+carry U (L-(returnIndex+1)))%10 ∧
    R returnIndex=(T returnIndex+1)%10+(T returnIndex+carry T (L-(returnIndex+1)))%10 ∧
    Q returnIndex=R returnIndex%10+(R returnIndex+carry R (L-(returnIndex+1)))%10 ∧
    (returnBase=5 → T returnIndex=9 ∧ R returnIndex=9 ∧ Q returnIndex=18 ∧
      carry U (L-(returnIndex+1))=0 ∧ carry T (L-(returnIndex+1))=0 ∧
      carry R (L-(returnIndex+1))=0)) ∧
      (∀ s,(finish+2)+1≤s → s<returnIndex → (let T := nextColumns U L
  let R := nextColumns T L
  s<W ∧ (P (s)=9 ∧ carry P ((s)+1)=0 ∧ carry P (W-(s))=1) ∧
    carry U (s+1)=1 ∧ carry T (s+1)=1 ∧ carry R (s+1)=0 ∧
    carry U (L-(s+1))=0 ∧ carry T (L-(s+1))=0 ∧
    carry R (L-(s+1))=0)) ∧
      (returnIndex=(finish+2)+3 → U ((finish+2)+2)=9 ∧ T ((finish+2)+2)=9 ∧
        R ((finish+2)+2)=9 ∧ Q ((finish+2)+2)=18)))))))) ∧
    (nextColumns (nextColumns (nextColumns U L) L) L (i+2)=4 →
      (∃ finish base, (i+2)≤finish ∧ finish+1<W ∧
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
     (Q n=15 ∧ 17≤U m ∧ U m≤18 ∧ carry C m=1)))) ∧
      (base=9 → U (finish+2)=15 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+2)=9 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+3)≠7) ∧
    (base=9 → U (finish+2)=15 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+2)=9 →
      ((nextColumns (nextColumns (nextColumns U L) L) L (finish+3)=9 →
        (let T := nextColumns U L
  let R := nextColumns T L
  (finish+3)<W ∧ (P ((finish+3))=9+9*carry P (W-((finish+3))) ∧ carry P (((finish+3))+1)=carry P (W-((finish+3)))) ∧ U (finish+3)=15 ∧ T (finish+3)=11 ∧ R (finish+3)=4 ∧
    carry U (finish+3)=1 ∧ carry T (finish+3)=1 ∧ carry R (finish+3)=0 ∧
    carry U (L-((finish+3)+1))=0 ∧ carry T (L-((finish+3)+1))=1 ∧
    carry R (L-((finish+3)+1))=1) ∧ finish+4<W ∧
          (P (finish+4)=9 ∧ carry P ((finish+4)+1)=1 ∧ carry P (W-(finish+4))=0) ∧ U (finish+4)=8 ∧
          (∃ lowerExitIndex lowerExitBase, (finish+4)<lowerExitIndex ∧ lowerExitIndex<W ∧ lowerExitBase≤8 ∧
    (P (lowerExitIndex)=lowerExitBase+9*carry P (W-(lowerExitIndex)) ∧ carry P ((lowerExitIndex)+1)=carry P (W-(lowerExitIndex))) ∧ U lowerExitIndex=lowerExitBase+10 ∧
    (∀ s, (finish+4)≤s → s<lowerExitIndex →
      (P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∧ ((finish+4)<s → U s=9)))) ∧
       (nextColumns (nextColumns (nextColumns U L) L) L (finish+3)=14 →
        (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  (let T := nextColumns U L
  let R := nextColumns T L
  ((finish+2)+1)<W ∧ (P (((finish+2)+1))=9 ∧ carry P ((((finish+2)+1))+1)=0 ∧ carry P (W-(((finish+2)+1)))=1) ∧
    carry U (((finish+2)+1)+1)=1 ∧ carry T (((finish+2)+1)+1)=1 ∧ carry R (((finish+2)+1)+1)=0 ∧
    carry U (L-(((finish+2)+1)+1))=0 ∧ carry T (L-(((finish+2)+1)+1))=0 ∧
    carry R (L-(((finish+2)+1)+1))=0) ∧
    U ((finish+2)+1)=16 ∧ T ((finish+2)+1)=13 ∧ R ((finish+2)+1)=7 ∧ Q ((finish+2)+1)=14 ∧
    ∃ returnIndex returnBase,
      (returnIndex=(finish+2)+2 ∨ returnIndex=(finish+2)+3) ∧ returnIndex<W ∧
      (returnBase=1 ∨ returnBase=2 ∨ returnBase=5) ∧
      (P (returnIndex)=returnBase+9*carry P (W-(returnIndex)) ∧ carry P ((returnIndex)+1)=carry P (W-(returnIndex))) ∧ U returnIndex+1=returnBase ∧
      (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  carry U returnIndex=1 ∧ carry T returnIndex=1 ∧ carry R returnIndex=0 ∧
    carry U (L-returnIndex)=0 ∧ carry T (L-returnIndex)=0 ∧ carry R (L-returnIndex)=0 ∧
    T returnIndex=(U returnIndex+1)%10+(U returnIndex+carry U (L-(returnIndex+1)))%10 ∧
    R returnIndex=(T returnIndex+1)%10+(T returnIndex+carry T (L-(returnIndex+1)))%10 ∧
    Q returnIndex=R returnIndex%10+(R returnIndex+carry R (L-(returnIndex+1)))%10 ∧
    (returnBase=5 → T returnIndex=9 ∧ R returnIndex=9 ∧ Q returnIndex=18 ∧
      carry U (L-(returnIndex+1))=0 ∧ carry T (L-(returnIndex+1))=0 ∧
      carry R (L-(returnIndex+1))=0)) ∧
      (∀ s,(finish+2)+1≤s → s<returnIndex → (let T := nextColumns U L
  let R := nextColumns T L
  s<W ∧ (P (s)=9 ∧ carry P ((s)+1)=0 ∧ carry P (W-(s))=1) ∧
    carry U (s+1)=1 ∧ carry T (s+1)=1 ∧ carry R (s+1)=0 ∧
    carry U (L-(s+1))=0 ∧ carry T (L-(s+1))=0 ∧
    carry R (L-(s+1))=0)) ∧
      (returnIndex=(finish+2)+3 → U ((finish+2)+2)=9 ∧ T ((finish+2)+2)=9 ∧
        R ((finish+2)+2)=9 ∧ Q ((finish+2)+2)=18))))) ∧
    (base=9 → U (finish+2)=15 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+2)=9 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+3)=15 →
      (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  (let T := nextColumns U L
  let R := nextColumns T L
  ((finish+2)+1)<W ∧ (P (((finish+2)+1))=9 ∧ carry P ((((finish+2)+1))+1)=0 ∧ carry P (W-(((finish+2)+1)))=1) ∧
    carry U (((finish+2)+1)+1)=1 ∧ carry T (((finish+2)+1)+1)=1 ∧ carry R (((finish+2)+1)+1)=0 ∧
    carry U (L-(((finish+2)+1)+1))=0 ∧ carry T (L-(((finish+2)+1)+1))=0 ∧
    carry R (L-(((finish+2)+1)+1))=1) ∧
    U ((finish+2)+1)=16 ∧ T ((finish+2)+1)=13 ∧ R ((finish+2)+1)=7 ∧ Q ((finish+2)+1)=15 ∧
    ∃ upperExit upperBase,
      (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  ((finish+2)+1)≤upperExit ∧ upperExit+1<W ∧ 1≤upperBase ∧ upperBase≤9 ∧
    (P (upperExit+1)=upperBase+9*carry P (W-(upperExit+1)) ∧ carry P ((upperExit+1)+1)=carry P (W-(upperExit+1))) ∧ (P (upperExit)=9 ∧ carry P ((upperExit)+1)=0 ∧ carry P (W-(upperExit))=1) ∧
    U (upperExit+1)+1=upperBase ∧
    (∀ s,((finish+2)+1)≤s → s≤upperExit → ((P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∨ (P (s)=0+9*carry P (W-(s)) ∧ carry P ((s)+1)=carry P (W-(s))) ∨ (P (s)=9 ∧ carry P ((s)+1)=0 ∧ carry P (W-(s))=1))) ∧
    (∀ s,((finish+2)+1)≤s → s<upperExit → (((P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∧ (P ((s+1))=9 ∧ carry P (((s+1))+1)=1 ∧ carry P (W-((s+1)))=0) ∧ U (s+1)=9) ∨
  ((P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∧ (P ((s+1))=0+9*carry P (W-((s+1))) ∧ carry P (((s+1))+1)=carry P (W-((s+1)))) ∧ U (s+1)=10) ∨
  ((P (s)=0+9*carry P (W-(s)) ∧ carry P ((s)+1)=carry P (W-(s))) ∧ (P ((s+1))=0+9*carry P (W-((s+1))) ∧ carry P (((s+1))+1)=carry P (W-((s+1)))) ∧ U (s+1)=0) ∨
  ((P (s)=0+9*carry P (W-(s)) ∧ carry P ((s)+1)=carry P (W-(s))) ∧ (P ((s+1))=9 ∧ carry P (((s+1))+1)=0 ∧ carry P (W-((s+1)))=1) ∧ U (s+1)=10) ∨
  ((P (s)=9 ∧ carry P ((s)+1)=0 ∧ carry P (W-(s))=1) ∧ (P ((s+1))=9 ∧ carry P (((s+1))+1)=0 ∧ carry P (W-((s+1)))=1) ∧ U (s+1)=9))) ∧
    (∀ s,((finish+2)+1)≤s → s≤upperExit → (let T := nextColumns U L
  let R := nextColumns T L
  s<W ∧ (P (s)=9 ∧ carry P ((s)+1)=0 ∧ carry P (W-(s))=1) ∧
    carry U (s+1)=1 ∧ carry T (s+1)=1 ∧ carry R (s+1)=0 ∧
    carry U (L-(s+1))=0 ∧ carry T (L-(s+1))=0 ∧
    carry R (L-(s+1))=1)) ∧
    (∀ s,((finish+2)+1)<s → s≤upperExit → U s=9 ∧ T s=9 ∧ R s=9 ∧ Q s=9) ∧
    (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  carry U (upperExit+1)=1 ∧ carry T (upperExit+1)=1 ∧ carry R (upperExit+1)=0 ∧
    carry U (L-(upperExit+1))=0 ∧ carry T (L-(upperExit+1))=0 ∧ carry R (L-(upperExit+1))=1 ∧
    T (upperExit+1)=(U (upperExit+1)+1)%10+(U (upperExit+1)+carry U (L-((upperExit+1)+1)))%10 ∧
    R (upperExit+1)=(T (upperExit+1)+1)%10+(T (upperExit+1)+carry T (L-((upperExit+1)+1)))%10 ∧
    Q (upperExit+1)=R (upperExit+1)%10+(R (upperExit+1)+carry R (L-((upperExit+1)+1)))%10 ∧
    (U (upperExit+1)=4 → T (upperExit+1)=9 ∧ R (upperExit+1)=9 ∧ Q (upperExit+1)=9 ∧
      carry U (L-((upperExit+1)+1))=0 ∧ carry T (L-((upperExit+1)+1))=0 ∧
      carry R (L-((upperExit+1)+1))=1)) ∧ upperExit+2<W) ∧
      ((upperBase=2 ∨ upperBase=3 ∨ upperBase=4) ∨
       (upperBase=5 ∧ (let T := nextColumns U L
  let R := nextColumns T L
  (upperExit+2)<W ∧ (P ((upperExit+2))=9 ∧ carry P (((upperExit+2))+1)=1 ∧ carry P (W-((upperExit+2)))=0) ∧
    carry U ((upperExit+2)+1)=0 ∧ carry T ((upperExit+2)+1)=1 ∧ carry R ((upperExit+2)+1)=0 ∧
    carry U (L-((upperExit+2)+1))=1 ∧ carry T (L-((upperExit+2)+1))=0 ∧
    carry R (L-((upperExit+2)+1))=1) ∧
        U (upperExit+2)=4 ∧ T (upperExit+2)=9 ∧
        R (upperExit+2)=9 ∧ Q (upperExit+2)=9 ∧
        ∃ lowerExit lowerBase,
          (lowerBase=2 ∨ lowerBase=3 ∨ lowerBase=4) ∧
          (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  (upperExit+2)<lowerExit ∧ lowerExit<W ∧ lowerBase≤8 ∧
    (P (lowerExit)=lowerBase+9*carry P (W-(lowerExit)) ∧ carry P ((lowerExit)+1)=carry P (W-(lowerExit))) ∧ U lowerExit=lowerBase+10 ∧
    (∀ s,(upperExit+2)≤s → s<lowerExit →
      (P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∧ ((upperExit+2)<s → U s=9)) ∧
    (∀ s,(upperExit+2)≤s → s<lowerExit → (let T := nextColumns U L
  let R := nextColumns T L
  s<W ∧ (P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∧
    carry U (s+1)=0 ∧ carry T (s+1)=1 ∧ carry R (s+1)=0 ∧
    carry U (L-(s+1))=1 ∧ carry T (L-(s+1))=0 ∧
    carry R (L-(s+1))=1)) ∧
    (∀ s,(upperExit+2)<s → s<lowerExit → U s=9 ∧ T s=9 ∧ R s=9 ∧ Q s=9) ∧
    (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  carry U lowerExit=0 ∧ carry T lowerExit=1 ∧ carry R lowerExit=0 ∧
    carry U (L-lowerExit)=1 ∧ carry T (L-lowerExit)=0 ∧ carry R (L-lowerExit)=1 ∧
    T lowerExit=U lowerExit%10+(U lowerExit+carry U (L-(lowerExit+1)))%10 ∧
    R lowerExit=(T lowerExit+1)%10+(T lowerExit+carry T (L-(lowerExit+1)))%10 ∧
    Q lowerExit=R lowerExit%10+(R lowerExit+carry R (L-(lowerExit+1)))%10) ∧ lowerExit+1<W)))))))) ∧
    (nextColumns (nextColumns (nextColumns U L) L) L (i+2)=4 →
      ((∃ finish base, (i+2)≤finish ∧ finish+1<W ∧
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
     (Q n=15 ∧ 17≤U m ∧ U m≤18 ∧ carry C m=1)))) ∧
      (base=9 → U (finish+2)=15 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+2)=9 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+3)≠7) ∧
    (base=9 → U (finish+2)=15 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+2)=9 →
      ((nextColumns (nextColumns (nextColumns U L) L) L (finish+3)=9 →
        (let T := nextColumns U L
  let R := nextColumns T L
  (finish+3)<W ∧ (P ((finish+3))=9+9*carry P (W-((finish+3))) ∧ carry P (((finish+3))+1)=carry P (W-((finish+3)))) ∧ U (finish+3)=15 ∧ T (finish+3)=11 ∧ R (finish+3)=4 ∧
    carry U (finish+3)=1 ∧ carry T (finish+3)=1 ∧ carry R (finish+3)=0 ∧
    carry U (L-((finish+3)+1))=0 ∧ carry T (L-((finish+3)+1))=1 ∧
    carry R (L-((finish+3)+1))=1) ∧ finish+4<W ∧
          (P (finish+4)=9 ∧ carry P ((finish+4)+1)=1 ∧ carry P (W-(finish+4))=0) ∧ U (finish+4)=8 ∧
          (∃ lowerExitIndex lowerExitBase, (finish+4)<lowerExitIndex ∧ lowerExitIndex<W ∧ lowerExitBase≤8 ∧
    (P (lowerExitIndex)=lowerExitBase+9*carry P (W-(lowerExitIndex)) ∧ carry P ((lowerExitIndex)+1)=carry P (W-(lowerExitIndex))) ∧ U lowerExitIndex=lowerExitBase+10 ∧
    (∀ s, (finish+4)≤s → s<lowerExitIndex →
      (P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∧ ((finish+4)<s → U s=9)))) ∧
       (nextColumns (nextColumns (nextColumns U L) L) L (finish+3)=14 →
        (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  (let T := nextColumns U L
  let R := nextColumns T L
  ((finish+2)+1)<W ∧ (P (((finish+2)+1))=9 ∧ carry P ((((finish+2)+1))+1)=0 ∧ carry P (W-(((finish+2)+1)))=1) ∧
    carry U (((finish+2)+1)+1)=1 ∧ carry T (((finish+2)+1)+1)=1 ∧ carry R (((finish+2)+1)+1)=0 ∧
    carry U (L-(((finish+2)+1)+1))=0 ∧ carry T (L-(((finish+2)+1)+1))=0 ∧
    carry R (L-(((finish+2)+1)+1))=0) ∧
    U ((finish+2)+1)=16 ∧ T ((finish+2)+1)=13 ∧ R ((finish+2)+1)=7 ∧ Q ((finish+2)+1)=14 ∧
    ∃ returnIndex returnBase,
      (returnIndex=(finish+2)+2 ∨ returnIndex=(finish+2)+3) ∧ returnIndex<W ∧
      (returnBase=1 ∨ returnBase=2 ∨ returnBase=5) ∧
      (P (returnIndex)=returnBase+9*carry P (W-(returnIndex)) ∧ carry P ((returnIndex)+1)=carry P (W-(returnIndex))) ∧ U returnIndex+1=returnBase ∧
      (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  carry U returnIndex=1 ∧ carry T returnIndex=1 ∧ carry R returnIndex=0 ∧
    carry U (L-returnIndex)=0 ∧ carry T (L-returnIndex)=0 ∧ carry R (L-returnIndex)=0 ∧
    T returnIndex=(U returnIndex+1)%10+(U returnIndex+carry U (L-(returnIndex+1)))%10 ∧
    R returnIndex=(T returnIndex+1)%10+(T returnIndex+carry T (L-(returnIndex+1)))%10 ∧
    Q returnIndex=R returnIndex%10+(R returnIndex+carry R (L-(returnIndex+1)))%10 ∧
    (returnBase=5 → T returnIndex=9 ∧ R returnIndex=9 ∧ Q returnIndex=18 ∧
      carry U (L-(returnIndex+1))=0 ∧ carry T (L-(returnIndex+1))=0 ∧
      carry R (L-(returnIndex+1))=0)) ∧
      (∀ s,(finish+2)+1≤s → s<returnIndex → (let T := nextColumns U L
  let R := nextColumns T L
  s<W ∧ (P (s)=9 ∧ carry P ((s)+1)=0 ∧ carry P (W-(s))=1) ∧
    carry U (s+1)=1 ∧ carry T (s+1)=1 ∧ carry R (s+1)=0 ∧
    carry U (L-(s+1))=0 ∧ carry T (L-(s+1))=0 ∧
    carry R (L-(s+1))=0)) ∧
      (returnIndex=(finish+2)+3 → U ((finish+2)+2)=9 ∧ T ((finish+2)+2)=9 ∧
        R ((finish+2)+2)=9 ∧ Q ((finish+2)+2)=18))))) ∧
    (base=9 → U (finish+2)=15 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+2)=9 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+3)=15 →
      (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  (let T := nextColumns U L
  let R := nextColumns T L
  ((finish+2)+1)<W ∧ (P (((finish+2)+1))=9 ∧ carry P ((((finish+2)+1))+1)=0 ∧ carry P (W-(((finish+2)+1)))=1) ∧
    carry U (((finish+2)+1)+1)=1 ∧ carry T (((finish+2)+1)+1)=1 ∧ carry R (((finish+2)+1)+1)=0 ∧
    carry U (L-(((finish+2)+1)+1))=0 ∧ carry T (L-(((finish+2)+1)+1))=0 ∧
    carry R (L-(((finish+2)+1)+1))=1) ∧
    U ((finish+2)+1)=16 ∧ T ((finish+2)+1)=13 ∧ R ((finish+2)+1)=7 ∧ Q ((finish+2)+1)=15 ∧
    ∃ upperExit upperBase,
      (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  ((finish+2)+1)≤upperExit ∧ upperExit+1<W ∧ 1≤upperBase ∧ upperBase≤9 ∧
    (P (upperExit+1)=upperBase+9*carry P (W-(upperExit+1)) ∧ carry P ((upperExit+1)+1)=carry P (W-(upperExit+1))) ∧ (P (upperExit)=9 ∧ carry P ((upperExit)+1)=0 ∧ carry P (W-(upperExit))=1) ∧
    U (upperExit+1)+1=upperBase ∧
    (∀ s,((finish+2)+1)≤s → s≤upperExit → ((P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∨ (P (s)=0+9*carry P (W-(s)) ∧ carry P ((s)+1)=carry P (W-(s))) ∨ (P (s)=9 ∧ carry P ((s)+1)=0 ∧ carry P (W-(s))=1))) ∧
    (∀ s,((finish+2)+1)≤s → s<upperExit → (((P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∧ (P ((s+1))=9 ∧ carry P (((s+1))+1)=1 ∧ carry P (W-((s+1)))=0) ∧ U (s+1)=9) ∨
  ((P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∧ (P ((s+1))=0+9*carry P (W-((s+1))) ∧ carry P (((s+1))+1)=carry P (W-((s+1)))) ∧ U (s+1)=10) ∨
  ((P (s)=0+9*carry P (W-(s)) ∧ carry P ((s)+1)=carry P (W-(s))) ∧ (P ((s+1))=0+9*carry P (W-((s+1))) ∧ carry P (((s+1))+1)=carry P (W-((s+1)))) ∧ U (s+1)=0) ∨
  ((P (s)=0+9*carry P (W-(s)) ∧ carry P ((s)+1)=carry P (W-(s))) ∧ (P ((s+1))=9 ∧ carry P (((s+1))+1)=0 ∧ carry P (W-((s+1)))=1) ∧ U (s+1)=10) ∨
  ((P (s)=9 ∧ carry P ((s)+1)=0 ∧ carry P (W-(s))=1) ∧ (P ((s+1))=9 ∧ carry P (((s+1))+1)=0 ∧ carry P (W-((s+1)))=1) ∧ U (s+1)=9))) ∧
    (∀ s,((finish+2)+1)≤s → s≤upperExit → (let T := nextColumns U L
  let R := nextColumns T L
  s<W ∧ (P (s)=9 ∧ carry P ((s)+1)=0 ∧ carry P (W-(s))=1) ∧
    carry U (s+1)=1 ∧ carry T (s+1)=1 ∧ carry R (s+1)=0 ∧
    carry U (L-(s+1))=0 ∧ carry T (L-(s+1))=0 ∧
    carry R (L-(s+1))=1)) ∧
    (∀ s,((finish+2)+1)<s → s≤upperExit → U s=9 ∧ T s=9 ∧ R s=9 ∧ Q s=9) ∧
    (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  carry U (upperExit+1)=1 ∧ carry T (upperExit+1)=1 ∧ carry R (upperExit+1)=0 ∧
    carry U (L-(upperExit+1))=0 ∧ carry T (L-(upperExit+1))=0 ∧ carry R (L-(upperExit+1))=1 ∧
    T (upperExit+1)=(U (upperExit+1)+1)%10+(U (upperExit+1)+carry U (L-((upperExit+1)+1)))%10 ∧
    R (upperExit+1)=(T (upperExit+1)+1)%10+(T (upperExit+1)+carry T (L-((upperExit+1)+1)))%10 ∧
    Q (upperExit+1)=R (upperExit+1)%10+(R (upperExit+1)+carry R (L-((upperExit+1)+1)))%10 ∧
    (U (upperExit+1)=4 → T (upperExit+1)=9 ∧ R (upperExit+1)=9 ∧ Q (upperExit+1)=9 ∧
      carry U (L-((upperExit+1)+1))=0 ∧ carry T (L-((upperExit+1)+1))=0 ∧
      carry R (L-((upperExit+1)+1))=1)) ∧ upperExit+2<W) ∧
      ((upperBase=2 ∨ upperBase=3 ∨ upperBase=4) ∨
       (upperBase=5 ∧ (let T := nextColumns U L
  let R := nextColumns T L
  (upperExit+2)<W ∧ (P ((upperExit+2))=9 ∧ carry P (((upperExit+2))+1)=1 ∧ carry P (W-((upperExit+2)))=0) ∧
    carry U ((upperExit+2)+1)=0 ∧ carry T ((upperExit+2)+1)=1 ∧ carry R ((upperExit+2)+1)=0 ∧
    carry U (L-((upperExit+2)+1))=1 ∧ carry T (L-((upperExit+2)+1))=0 ∧
    carry R (L-((upperExit+2)+1))=1) ∧
        U (upperExit+2)=4 ∧ T (upperExit+2)=9 ∧
        R (upperExit+2)=9 ∧ Q (upperExit+2)=9 ∧
        ∃ lowerExit lowerBase,
          (lowerBase=2 ∨ lowerBase=3 ∨ lowerBase=4) ∧
          (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  (upperExit+2)<lowerExit ∧ lowerExit<W ∧ lowerBase≤8 ∧
    (P (lowerExit)=lowerBase+9*carry P (W-(lowerExit)) ∧ carry P ((lowerExit)+1)=carry P (W-(lowerExit))) ∧ U lowerExit=lowerBase+10 ∧
    (∀ s,(upperExit+2)≤s → s<lowerExit →
      (P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∧ ((upperExit+2)<s → U s=9)) ∧
    (∀ s,(upperExit+2)≤s → s<lowerExit → (let T := nextColumns U L
  let R := nextColumns T L
  s<W ∧ (P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∧
    carry U (s+1)=0 ∧ carry T (s+1)=1 ∧ carry R (s+1)=0 ∧
    carry U (L-(s+1))=1 ∧ carry T (L-(s+1))=0 ∧
    carry R (L-(s+1))=1)) ∧
    (∀ s,(upperExit+2)<s → s<lowerExit → U s=9 ∧ T s=9 ∧ R s=9 ∧ Q s=9) ∧
    (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  carry U lowerExit=0 ∧ carry T lowerExit=1 ∧ carry R lowerExit=0 ∧
    carry U (L-lowerExit)=1 ∧ carry T (L-lowerExit)=0 ∧ carry R (L-lowerExit)=1 ∧
    T lowerExit=U lowerExit%10+(U lowerExit+carry U (L-(lowerExit+1)))%10 ∧
    R lowerExit=(T lowerExit+1)%10+(T lowerExit+carry T (L-(lowerExit+1)))%10 ∧
    Q lowerExit=R lowerExit%10+(R lowerExit+carry R (L-(lowerExit+1)))%10) ∧ lowerExit+1<W))))) ∧
    (base=9 → U (finish+2)=15 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+2)=9 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+3)≠18))))) ∧
    (nextColumns (nextColumns (nextColumns U L) L) L (i+2)=4 →
      (∃ finish base, (i+2)≤finish ∧ finish+1<W ∧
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
     (Q n=15 ∧ 17≤U m ∧ U m≤18 ∧ carry C m=1)))) ∧
      (base=9 → U (finish+2)=15 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+2)=9 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+3)≠7) ∧
    (base=9 → U (finish+2)=15 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+2)=9 →
      ((nextColumns (nextColumns (nextColumns U L) L) L (finish+3)=9 →
        (let T := nextColumns U L
  let R := nextColumns T L
  (finish+3)<W ∧ (P ((finish+3))=9+9*carry P (W-((finish+3))) ∧ carry P (((finish+3))+1)=carry P (W-((finish+3)))) ∧ U (finish+3)=15 ∧ T (finish+3)=11 ∧ R (finish+3)=4 ∧
    carry U (finish+3)=1 ∧ carry T (finish+3)=1 ∧ carry R (finish+3)=0 ∧
    carry U (L-((finish+3)+1))=0 ∧ carry T (L-((finish+3)+1))=1 ∧
    carry R (L-((finish+3)+1))=1) ∧ finish+4<W ∧
          (P (finish+4)=9 ∧ carry P ((finish+4)+1)=1 ∧ carry P (W-(finish+4))=0) ∧ U (finish+4)=8 ∧
          (∃ lowerExitIndex lowerExitBase, (finish+4)<lowerExitIndex ∧ lowerExitIndex<W ∧ lowerExitBase≤8 ∧
    (P (lowerExitIndex)=lowerExitBase+9*carry P (W-(lowerExitIndex)) ∧ carry P ((lowerExitIndex)+1)=carry P (W-(lowerExitIndex))) ∧ U lowerExitIndex=lowerExitBase+10 ∧
    (∀ s, (finish+4)≤s → s<lowerExitIndex →
      (P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∧ ((finish+4)<s → U s=9)))) ∧
       (nextColumns (nextColumns (nextColumns U L) L) L (finish+3)=14 →
        (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  (let T := nextColumns U L
  let R := nextColumns T L
  ((finish+2)+1)<W ∧ (P (((finish+2)+1))=9 ∧ carry P ((((finish+2)+1))+1)=0 ∧ carry P (W-(((finish+2)+1)))=1) ∧
    carry U (((finish+2)+1)+1)=1 ∧ carry T (((finish+2)+1)+1)=1 ∧ carry R (((finish+2)+1)+1)=0 ∧
    carry U (L-(((finish+2)+1)+1))=0 ∧ carry T (L-(((finish+2)+1)+1))=0 ∧
    carry R (L-(((finish+2)+1)+1))=0) ∧
    U ((finish+2)+1)=16 ∧ T ((finish+2)+1)=13 ∧ R ((finish+2)+1)=7 ∧ Q ((finish+2)+1)=14 ∧
    ∃ returnIndex returnBase,
      (returnIndex=(finish+2)+2 ∨ returnIndex=(finish+2)+3) ∧ returnIndex<W ∧
      (returnBase=1 ∨ returnBase=2 ∨ returnBase=5) ∧
      (P (returnIndex)=returnBase+9*carry P (W-(returnIndex)) ∧ carry P ((returnIndex)+1)=carry P (W-(returnIndex))) ∧ U returnIndex+1=returnBase ∧
      (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  carry U returnIndex=1 ∧ carry T returnIndex=1 ∧ carry R returnIndex=0 ∧
    carry U (L-returnIndex)=0 ∧ carry T (L-returnIndex)=0 ∧ carry R (L-returnIndex)=0 ∧
    T returnIndex=(U returnIndex+1)%10+(U returnIndex+carry U (L-(returnIndex+1)))%10 ∧
    R returnIndex=(T returnIndex+1)%10+(T returnIndex+carry T (L-(returnIndex+1)))%10 ∧
    Q returnIndex=R returnIndex%10+(R returnIndex+carry R (L-(returnIndex+1)))%10 ∧
    (returnBase=5 → T returnIndex=9 ∧ R returnIndex=9 ∧ Q returnIndex=18 ∧
      carry U (L-(returnIndex+1))=0 ∧ carry T (L-(returnIndex+1))=0 ∧
      carry R (L-(returnIndex+1))=0)) ∧
      (∀ s,(finish+2)+1≤s → s<returnIndex → (let T := nextColumns U L
  let R := nextColumns T L
  s<W ∧ (P (s)=9 ∧ carry P ((s)+1)=0 ∧ carry P (W-(s))=1) ∧
    carry U (s+1)=1 ∧ carry T (s+1)=1 ∧ carry R (s+1)=0 ∧
    carry U (L-(s+1))=0 ∧ carry T (L-(s+1))=0 ∧
    carry R (L-(s+1))=0)) ∧
      (returnIndex=(finish+2)+3 → U ((finish+2)+2)=9 ∧ T ((finish+2)+2)=9 ∧
        R ((finish+2)+2)=9 ∧ Q ((finish+2)+2)=18))))) ∧
    (base=9 → U (finish+2)=15 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+2)=9 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+3)=15 →
      (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  (let T := nextColumns U L
  let R := nextColumns T L
  ((finish+2)+1)<W ∧ (P (((finish+2)+1))=9 ∧ carry P ((((finish+2)+1))+1)=0 ∧ carry P (W-(((finish+2)+1)))=1) ∧
    carry U (((finish+2)+1)+1)=1 ∧ carry T (((finish+2)+1)+1)=1 ∧ carry R (((finish+2)+1)+1)=0 ∧
    carry U (L-(((finish+2)+1)+1))=0 ∧ carry T (L-(((finish+2)+1)+1))=0 ∧
    carry R (L-(((finish+2)+1)+1))=1) ∧
    U ((finish+2)+1)=16 ∧ T ((finish+2)+1)=13 ∧ R ((finish+2)+1)=7 ∧ Q ((finish+2)+1)=15 ∧
    ∃ upperExit upperBase,
      (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  ((finish+2)+1)≤upperExit ∧ upperExit+1<W ∧ 1≤upperBase ∧ upperBase≤9 ∧
    (P (upperExit+1)=upperBase+9*carry P (W-(upperExit+1)) ∧ carry P ((upperExit+1)+1)=carry P (W-(upperExit+1))) ∧ (P (upperExit)=9 ∧ carry P ((upperExit)+1)=0 ∧ carry P (W-(upperExit))=1) ∧
    U (upperExit+1)+1=upperBase ∧
    (∀ s,((finish+2)+1)≤s → s≤upperExit → ((P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∨ (P (s)=0+9*carry P (W-(s)) ∧ carry P ((s)+1)=carry P (W-(s))) ∨ (P (s)=9 ∧ carry P ((s)+1)=0 ∧ carry P (W-(s))=1))) ∧
    (∀ s,((finish+2)+1)≤s → s<upperExit → (((P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∧ (P ((s+1))=9 ∧ carry P (((s+1))+1)=1 ∧ carry P (W-((s+1)))=0) ∧ U (s+1)=9) ∨
  ((P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∧ (P ((s+1))=0+9*carry P (W-((s+1))) ∧ carry P (((s+1))+1)=carry P (W-((s+1)))) ∧ U (s+1)=10) ∨
  ((P (s)=0+9*carry P (W-(s)) ∧ carry P ((s)+1)=carry P (W-(s))) ∧ (P ((s+1))=0+9*carry P (W-((s+1))) ∧ carry P (((s+1))+1)=carry P (W-((s+1)))) ∧ U (s+1)=0) ∨
  ((P (s)=0+9*carry P (W-(s)) ∧ carry P ((s)+1)=carry P (W-(s))) ∧ (P ((s+1))=9 ∧ carry P (((s+1))+1)=0 ∧ carry P (W-((s+1)))=1) ∧ U (s+1)=10) ∨
  ((P (s)=9 ∧ carry P ((s)+1)=0 ∧ carry P (W-(s))=1) ∧ (P ((s+1))=9 ∧ carry P (((s+1))+1)=0 ∧ carry P (W-((s+1)))=1) ∧ U (s+1)=9))) ∧
    (∀ s,((finish+2)+1)≤s → s≤upperExit → (let T := nextColumns U L
  let R := nextColumns T L
  s<W ∧ (P (s)=9 ∧ carry P ((s)+1)=0 ∧ carry P (W-(s))=1) ∧
    carry U (s+1)=1 ∧ carry T (s+1)=1 ∧ carry R (s+1)=0 ∧
    carry U (L-(s+1))=0 ∧ carry T (L-(s+1))=0 ∧
    carry R (L-(s+1))=1)) ∧
    (∀ s,((finish+2)+1)<s → s≤upperExit → U s=9 ∧ T s=9 ∧ R s=9 ∧ Q s=9) ∧
    (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  carry U (upperExit+1)=1 ∧ carry T (upperExit+1)=1 ∧ carry R (upperExit+1)=0 ∧
    carry U (L-(upperExit+1))=0 ∧ carry T (L-(upperExit+1))=0 ∧ carry R (L-(upperExit+1))=1 ∧
    T (upperExit+1)=(U (upperExit+1)+1)%10+(U (upperExit+1)+carry U (L-((upperExit+1)+1)))%10 ∧
    R (upperExit+1)=(T (upperExit+1)+1)%10+(T (upperExit+1)+carry T (L-((upperExit+1)+1)))%10 ∧
    Q (upperExit+1)=R (upperExit+1)%10+(R (upperExit+1)+carry R (L-((upperExit+1)+1)))%10 ∧
    (U (upperExit+1)=4 → T (upperExit+1)=9 ∧ R (upperExit+1)=9 ∧ Q (upperExit+1)=9 ∧
      carry U (L-((upperExit+1)+1))=0 ∧ carry T (L-((upperExit+1)+1))=0 ∧
      carry R (L-((upperExit+1)+1))=1)) ∧ upperExit+2<W) ∧
      ((upperBase=2 ∨ upperBase=3 ∨ upperBase=4) ∨
       (upperBase=5 ∧ (let T := nextColumns U L
  let R := nextColumns T L
  (upperExit+2)<W ∧ (P ((upperExit+2))=9 ∧ carry P (((upperExit+2))+1)=1 ∧ carry P (W-((upperExit+2)))=0) ∧
    carry U ((upperExit+2)+1)=0 ∧ carry T ((upperExit+2)+1)=1 ∧ carry R ((upperExit+2)+1)=0 ∧
    carry U (L-((upperExit+2)+1))=1 ∧ carry T (L-((upperExit+2)+1))=0 ∧
    carry R (L-((upperExit+2)+1))=1) ∧
        U (upperExit+2)=4 ∧ T (upperExit+2)=9 ∧
        R (upperExit+2)=9 ∧ Q (upperExit+2)=9 ∧
        ∃ lowerExit lowerBase,
          (lowerBase=2 ∨ lowerBase=3 ∨ lowerBase=4) ∧
          (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  (upperExit+2)<lowerExit ∧ lowerExit<W ∧ lowerBase≤8 ∧
    (P (lowerExit)=lowerBase+9*carry P (W-(lowerExit)) ∧ carry P ((lowerExit)+1)=carry P (W-(lowerExit))) ∧ U lowerExit=lowerBase+10 ∧
    (∀ s,(upperExit+2)≤s → s<lowerExit →
      (P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∧ ((upperExit+2)<s → U s=9)) ∧
    (∀ s,(upperExit+2)≤s → s<lowerExit → (let T := nextColumns U L
  let R := nextColumns T L
  s<W ∧ (P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∧
    carry U (s+1)=0 ∧ carry T (s+1)=1 ∧ carry R (s+1)=0 ∧
    carry U (L-(s+1))=1 ∧ carry T (L-(s+1))=0 ∧
    carry R (L-(s+1))=1)) ∧
    (∀ s,(upperExit+2)<s → s<lowerExit → U s=9 ∧ T s=9 ∧ R s=9 ∧ Q s=9) ∧
    (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  carry U lowerExit=0 ∧ carry T lowerExit=1 ∧ carry R lowerExit=0 ∧
    carry U (L-lowerExit)=1 ∧ carry T (L-lowerExit)=0 ∧ carry R (L-lowerExit)=1 ∧
    T lowerExit=U lowerExit%10+(U lowerExit+carry U (L-(lowerExit+1)))%10 ∧
    R lowerExit=(T lowerExit+1)%10+(T lowerExit+carry T (L-(lowerExit+1)))%10 ∧
    Q lowerExit=R lowerExit%10+(R lowerExit+carry R (L-(lowerExit+1)))%10) ∧ lowerExit+1<W))))) ∧
    (base=9 → U (finish+2)=15 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+2)=9 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+3)≠18) ∧
    (base=9 → U (finish+2)=15 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+2)=9 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+3)=16 →
      (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  (let T := nextColumns U L
  let R := nextColumns T L
  ((finish+2)+1)<W ∧ (P (((finish+2)+1))=9 ∧ carry P ((((finish+2)+1))+1)=0 ∧ carry P (W-(((finish+2)+1)))=1) ∧
    carry U (((finish+2)+1)+1)=1 ∧ carry T (((finish+2)+1)+1)=1 ∧ carry R (((finish+2)+1)+1)=0 ∧
    carry U (L-(((finish+2)+1)+1))=0 ∧ carry T (L-(((finish+2)+1)+1))=1) ∧
    U ((finish+2)+1)=16 ∧ T ((finish+2)+1)=13 ∧ R ((finish+2)+1)=8 ∧ Q ((finish+2)+1)=16 ∧
    carry R (L-((finish+2)+2))=0 ∧
    ∃ runFinish runBase, (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  ((finish+2)+1)≤runFinish ∧ runFinish+1<W ∧ 1≤runBase ∧ runBase≤9 ∧
    (P (runFinish+1)=runBase+9*carry P (W-(runFinish+1)) ∧ carry P ((runFinish+1)+1)=carry P (W-(runFinish+1))) ∧ (P (runFinish)=9 ∧ carry P ((runFinish)+1)=0 ∧ carry P (W-(runFinish))=1) ∧
    U (runFinish+1)+1=runBase ∧
    (∀ s,((finish+2)+1)≤s → s≤runFinish → ((P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∨ (P (s)=0+9*carry P (W-(s)) ∧ carry P ((s)+1)=carry P (W-(s))) ∨ (P (s)=9 ∧ carry P ((s)+1)=0 ∧ carry P (W-(s))=1))) ∧
    (∀ s,((finish+2)+1)≤s → s<runFinish → (((P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∧ (P (s+1)=9 ∧ carry P ((s+1)+1)=1 ∧ carry P (W-(s+1))=0) ∧ U (s+1)=9) ∨
  ((P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∧ (P (s+1)=0+9*carry P (W-(s+1)) ∧ carry P ((s+1)+1)=carry P (W-(s+1))) ∧ U (s+1)=10) ∨
  ((P (s)=0+9*carry P (W-(s)) ∧ carry P ((s)+1)=carry P (W-(s))) ∧ (P (s+1)=0+9*carry P (W-(s+1)) ∧ carry P ((s+1)+1)=carry P (W-(s+1))) ∧ U (s+1)=0) ∨
  ((P (s)=0+9*carry P (W-(s)) ∧ carry P ((s)+1)=carry P (W-(s))) ∧ (P (s+1)=9 ∧ carry P ((s+1)+1)=0 ∧ carry P (W-(s+1))=1) ∧ U (s+1)=10) ∨
  ((P (s)=9 ∧ carry P ((s)+1)=0 ∧ carry P (W-(s))=1) ∧ (P (s+1)=9 ∧ carry P ((s+1)+1)=0 ∧ carry P (W-(s+1))=1) ∧ U (s+1)=9))) ∧
    (∀ s,((finish+2)+1)≤s → s≤runFinish → (let T := nextColumns U L
  let R := nextColumns T L
  s<W ∧ (P (s)=9 ∧ carry P ((s)+1)=0 ∧ carry P (W-(s))=1) ∧
    carry U (s+1)=1 ∧ carry T (s+1)=1 ∧ carry R (s+1)=0 ∧
    carry U (L-(s+1))=0 ∧ carry T (L-(s+1))=1)) ∧
    (∀ s,((finish+2)+1)<s → s≤runFinish →
      U s=9 ∧ T s=9 ∧ R s=0 ∧ Q s=carry R (L-(s+1))) ∧
    (∀ s,((finish+2)+1)≤s → s<runFinish → carry R (L-(s+1))=0) ∧
    (∀ s,((finish+2)+1)<s → s<runFinish → Q s=0) ∧
    (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  carry U (runFinish+1)=1 ∧ carry T (runFinish+1)=1 ∧ carry R (runFinish+1)=0 ∧
    carry U (L-(runFinish+1))=0 ∧ carry T (L-(runFinish+1))=1 ∧
    T (runFinish+1)=(U (runFinish+1)+1)%10+(U (runFinish+1)+carry U (L-((runFinish+1)+1)))%10 ∧
    R (runFinish+1)=(T (runFinish+1)+1)%10+(T (runFinish+1)+carry T (L-((runFinish+1)+1)))%10 ∧
    Q (runFinish+1)=R (runFinish+1)%10+(R (runFinish+1)+carry R (L-((runFinish+1)+1)))%10 ∧
    (carry R (L-(runFinish+1))=0 → runBase≤7) ∧
    (carry R (L-(runFinish+1))=1 → 7≤runBase)) ∧ runFinish+2<W) ∧
      (runBase=5 ∨ runBase=6 ∨ runBase=7 ∨ runBase=8 ∨ runBase=9)))))) ∧
    (nextColumns (nextColumns (nextColumns U L) L) L (i+2)=4 →
      (∃ finish base, (i+2)≤finish ∧ finish+1<W ∧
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
     (Q n=15 ∧ 17≤U m ∧ U m≤18 ∧ carry C m=1)))) ∧
      (base=9 → U (finish+2)=15 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+2)=9 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+3)≠7) ∧
    (base=9 → U (finish+2)=15 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+2)=9 →
      ((nextColumns (nextColumns (nextColumns U L) L) L (finish+3)=9 →
        (let T := nextColumns U L
  let R := nextColumns T L
  (finish+3)<W ∧ (P ((finish+3))=9+9*carry P (W-((finish+3))) ∧ carry P (((finish+3))+1)=carry P (W-((finish+3)))) ∧ U (finish+3)=15 ∧ T (finish+3)=11 ∧ R (finish+3)=4 ∧
    carry U (finish+3)=1 ∧ carry T (finish+3)=1 ∧ carry R (finish+3)=0 ∧
    carry U (L-((finish+3)+1))=0 ∧ carry T (L-((finish+3)+1))=1 ∧
    carry R (L-((finish+3)+1))=1) ∧ finish+4<W ∧
          (P (finish+4)=9 ∧ carry P ((finish+4)+1)=1 ∧ carry P (W-(finish+4))=0) ∧ U (finish+4)=8 ∧
          (∃ lowerExitIndex lowerExitBase, (finish+4)<lowerExitIndex ∧ lowerExitIndex<W ∧ lowerExitBase≤8 ∧
    (P (lowerExitIndex)=lowerExitBase+9*carry P (W-(lowerExitIndex)) ∧ carry P ((lowerExitIndex)+1)=carry P (W-(lowerExitIndex))) ∧ U lowerExitIndex=lowerExitBase+10 ∧
    (∀ s, (finish+4)≤s → s<lowerExitIndex →
      (P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∧ ((finish+4)<s → U s=9)))) ∧
       (nextColumns (nextColumns (nextColumns U L) L) L (finish+3)=14 →
        (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  (let T := nextColumns U L
  let R := nextColumns T L
  ((finish+2)+1)<W ∧ (P (((finish+2)+1))=9 ∧ carry P ((((finish+2)+1))+1)=0 ∧ carry P (W-(((finish+2)+1)))=1) ∧
    carry U (((finish+2)+1)+1)=1 ∧ carry T (((finish+2)+1)+1)=1 ∧ carry R (((finish+2)+1)+1)=0 ∧
    carry U (L-(((finish+2)+1)+1))=0 ∧ carry T (L-(((finish+2)+1)+1))=0 ∧
    carry R (L-(((finish+2)+1)+1))=0) ∧
    U ((finish+2)+1)=16 ∧ T ((finish+2)+1)=13 ∧ R ((finish+2)+1)=7 ∧ Q ((finish+2)+1)=14 ∧
    ∃ returnIndex returnBase,
      (returnIndex=(finish+2)+2 ∨ returnIndex=(finish+2)+3) ∧ returnIndex<W ∧
      (returnBase=1 ∨ returnBase=2 ∨ returnBase=5) ∧
      (P (returnIndex)=returnBase+9*carry P (W-(returnIndex)) ∧ carry P ((returnIndex)+1)=carry P (W-(returnIndex))) ∧ U returnIndex+1=returnBase ∧
      (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  carry U returnIndex=1 ∧ carry T returnIndex=1 ∧ carry R returnIndex=0 ∧
    carry U (L-returnIndex)=0 ∧ carry T (L-returnIndex)=0 ∧ carry R (L-returnIndex)=0 ∧
    T returnIndex=(U returnIndex+1)%10+(U returnIndex+carry U (L-(returnIndex+1)))%10 ∧
    R returnIndex=(T returnIndex+1)%10+(T returnIndex+carry T (L-(returnIndex+1)))%10 ∧
    Q returnIndex=R returnIndex%10+(R returnIndex+carry R (L-(returnIndex+1)))%10 ∧
    (returnBase=5 → T returnIndex=9 ∧ R returnIndex=9 ∧ Q returnIndex=18 ∧
      carry U (L-(returnIndex+1))=0 ∧ carry T (L-(returnIndex+1))=0 ∧
      carry R (L-(returnIndex+1))=0)) ∧
      (∀ s,(finish+2)+1≤s → s<returnIndex → (let T := nextColumns U L
  let R := nextColumns T L
  s<W ∧ (P (s)=9 ∧ carry P ((s)+1)=0 ∧ carry P (W-(s))=1) ∧
    carry U (s+1)=1 ∧ carry T (s+1)=1 ∧ carry R (s+1)=0 ∧
    carry U (L-(s+1))=0 ∧ carry T (L-(s+1))=0 ∧
    carry R (L-(s+1))=0)) ∧
      (returnIndex=(finish+2)+3 → U ((finish+2)+2)=9 ∧ T ((finish+2)+2)=9 ∧
        R ((finish+2)+2)=9 ∧ Q ((finish+2)+2)=18))))) ∧
    (base=9 → U (finish+2)=15 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+2)=9 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+3)=15 →
      (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  (let T := nextColumns U L
  let R := nextColumns T L
  ((finish+2)+1)<W ∧ (P (((finish+2)+1))=9 ∧ carry P ((((finish+2)+1))+1)=0 ∧ carry P (W-(((finish+2)+1)))=1) ∧
    carry U (((finish+2)+1)+1)=1 ∧ carry T (((finish+2)+1)+1)=1 ∧ carry R (((finish+2)+1)+1)=0 ∧
    carry U (L-(((finish+2)+1)+1))=0 ∧ carry T (L-(((finish+2)+1)+1))=0 ∧
    carry R (L-(((finish+2)+1)+1))=1) ∧
    U ((finish+2)+1)=16 ∧ T ((finish+2)+1)=13 ∧ R ((finish+2)+1)=7 ∧ Q ((finish+2)+1)=15 ∧
    ∃ upperExit upperBase,
      (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  ((finish+2)+1)≤upperExit ∧ upperExit+1<W ∧ 1≤upperBase ∧ upperBase≤9 ∧
    (P (upperExit+1)=upperBase+9*carry P (W-(upperExit+1)) ∧ carry P ((upperExit+1)+1)=carry P (W-(upperExit+1))) ∧ (P (upperExit)=9 ∧ carry P ((upperExit)+1)=0 ∧ carry P (W-(upperExit))=1) ∧
    U (upperExit+1)+1=upperBase ∧
    (∀ s,((finish+2)+1)≤s → s≤upperExit → ((P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∨ (P (s)=0+9*carry P (W-(s)) ∧ carry P ((s)+1)=carry P (W-(s))) ∨ (P (s)=9 ∧ carry P ((s)+1)=0 ∧ carry P (W-(s))=1))) ∧
    (∀ s,((finish+2)+1)≤s → s<upperExit → (((P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∧ (P ((s+1))=9 ∧ carry P (((s+1))+1)=1 ∧ carry P (W-((s+1)))=0) ∧ U (s+1)=9) ∨
  ((P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∧ (P ((s+1))=0+9*carry P (W-((s+1))) ∧ carry P (((s+1))+1)=carry P (W-((s+1)))) ∧ U (s+1)=10) ∨
  ((P (s)=0+9*carry P (W-(s)) ∧ carry P ((s)+1)=carry P (W-(s))) ∧ (P ((s+1))=0+9*carry P (W-((s+1))) ∧ carry P (((s+1))+1)=carry P (W-((s+1)))) ∧ U (s+1)=0) ∨
  ((P (s)=0+9*carry P (W-(s)) ∧ carry P ((s)+1)=carry P (W-(s))) ∧ (P ((s+1))=9 ∧ carry P (((s+1))+1)=0 ∧ carry P (W-((s+1)))=1) ∧ U (s+1)=10) ∨
  ((P (s)=9 ∧ carry P ((s)+1)=0 ∧ carry P (W-(s))=1) ∧ (P ((s+1))=9 ∧ carry P (((s+1))+1)=0 ∧ carry P (W-((s+1)))=1) ∧ U (s+1)=9))) ∧
    (∀ s,((finish+2)+1)≤s → s≤upperExit → (let T := nextColumns U L
  let R := nextColumns T L
  s<W ∧ (P (s)=9 ∧ carry P ((s)+1)=0 ∧ carry P (W-(s))=1) ∧
    carry U (s+1)=1 ∧ carry T (s+1)=1 ∧ carry R (s+1)=0 ∧
    carry U (L-(s+1))=0 ∧ carry T (L-(s+1))=0 ∧
    carry R (L-(s+1))=1)) ∧
    (∀ s,((finish+2)+1)<s → s≤upperExit → U s=9 ∧ T s=9 ∧ R s=9 ∧ Q s=9) ∧
    (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  carry U (upperExit+1)=1 ∧ carry T (upperExit+1)=1 ∧ carry R (upperExit+1)=0 ∧
    carry U (L-(upperExit+1))=0 ∧ carry T (L-(upperExit+1))=0 ∧ carry R (L-(upperExit+1))=1 ∧
    T (upperExit+1)=(U (upperExit+1)+1)%10+(U (upperExit+1)+carry U (L-((upperExit+1)+1)))%10 ∧
    R (upperExit+1)=(T (upperExit+1)+1)%10+(T (upperExit+1)+carry T (L-((upperExit+1)+1)))%10 ∧
    Q (upperExit+1)=R (upperExit+1)%10+(R (upperExit+1)+carry R (L-((upperExit+1)+1)))%10 ∧
    (U (upperExit+1)=4 → T (upperExit+1)=9 ∧ R (upperExit+1)=9 ∧ Q (upperExit+1)=9 ∧
      carry U (L-((upperExit+1)+1))=0 ∧ carry T (L-((upperExit+1)+1))=0 ∧
      carry R (L-((upperExit+1)+1))=1)) ∧ upperExit+2<W) ∧
      ((upperBase=2 ∨ upperBase=3 ∨ upperBase=4) ∨
       (upperBase=5 ∧ (let T := nextColumns U L
  let R := nextColumns T L
  (upperExit+2)<W ∧ (P ((upperExit+2))=9 ∧ carry P (((upperExit+2))+1)=1 ∧ carry P (W-((upperExit+2)))=0) ∧
    carry U ((upperExit+2)+1)=0 ∧ carry T ((upperExit+2)+1)=1 ∧ carry R ((upperExit+2)+1)=0 ∧
    carry U (L-((upperExit+2)+1))=1 ∧ carry T (L-((upperExit+2)+1))=0 ∧
    carry R (L-((upperExit+2)+1))=1) ∧
        U (upperExit+2)=4 ∧ T (upperExit+2)=9 ∧
        R (upperExit+2)=9 ∧ Q (upperExit+2)=9 ∧
        ∃ lowerExit lowerBase,
          (lowerBase=2 ∨ lowerBase=3 ∨ lowerBase=4) ∧
          (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  (upperExit+2)<lowerExit ∧ lowerExit<W ∧ lowerBase≤8 ∧
    (P (lowerExit)=lowerBase+9*carry P (W-(lowerExit)) ∧ carry P ((lowerExit)+1)=carry P (W-(lowerExit))) ∧ U lowerExit=lowerBase+10 ∧
    (∀ s,(upperExit+2)≤s → s<lowerExit →
      (P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∧ ((upperExit+2)<s → U s=9)) ∧
    (∀ s,(upperExit+2)≤s → s<lowerExit → (let T := nextColumns U L
  let R := nextColumns T L
  s<W ∧ (P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∧
    carry U (s+1)=0 ∧ carry T (s+1)=1 ∧ carry R (s+1)=0 ∧
    carry U (L-(s+1))=1 ∧ carry T (L-(s+1))=0 ∧
    carry R (L-(s+1))=1)) ∧
    (∀ s,(upperExit+2)<s → s<lowerExit → U s=9 ∧ T s=9 ∧ R s=9 ∧ Q s=9) ∧
    (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  carry U lowerExit=0 ∧ carry T lowerExit=1 ∧ carry R lowerExit=0 ∧
    carry U (L-lowerExit)=1 ∧ carry T (L-lowerExit)=0 ∧ carry R (L-lowerExit)=1 ∧
    T lowerExit=U lowerExit%10+(U lowerExit+carry U (L-(lowerExit+1)))%10 ∧
    R lowerExit=(T lowerExit+1)%10+(T lowerExit+carry T (L-(lowerExit+1)))%10 ∧
    Q lowerExit=R lowerExit%10+(R lowerExit+carry R (L-(lowerExit+1)))%10) ∧ lowerExit+1<W))))) ∧
    (base=9 → U (finish+2)=15 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+2)=9 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+3)≠18) ∧
    (base=9 → U (finish+2)=15 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+2)=9 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+3)=16 →
      (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  (let T := nextColumns U L
  let R := nextColumns T L
  ((finish+2)+1)<W ∧ (P (((finish+2)+1))=9 ∧ carry P ((((finish+2)+1))+1)=0 ∧ carry P (W-(((finish+2)+1)))=1) ∧
    carry U (((finish+2)+1)+1)=1 ∧ carry T (((finish+2)+1)+1)=1 ∧ carry R (((finish+2)+1)+1)=0 ∧
    carry U (L-(((finish+2)+1)+1))=0 ∧ carry T (L-(((finish+2)+1)+1))=1) ∧
    U ((finish+2)+1)=16 ∧ T ((finish+2)+1)=13 ∧ R ((finish+2)+1)=8 ∧ Q ((finish+2)+1)=16 ∧
    carry R (L-((finish+2)+2))=0 ∧
    ∃ runFinish runBase, (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  ((finish+2)+1)≤runFinish ∧ runFinish+1<W ∧ 1≤runBase ∧ runBase≤9 ∧
    (P (runFinish+1)=runBase+9*carry P (W-(runFinish+1)) ∧ carry P ((runFinish+1)+1)=carry P (W-(runFinish+1))) ∧ (P (runFinish)=9 ∧ carry P ((runFinish)+1)=0 ∧ carry P (W-(runFinish))=1) ∧
    U (runFinish+1)+1=runBase ∧
    (∀ s,((finish+2)+1)≤s → s≤runFinish → ((P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∨ (P (s)=0+9*carry P (W-(s)) ∧ carry P ((s)+1)=carry P (W-(s))) ∨ (P (s)=9 ∧ carry P ((s)+1)=0 ∧ carry P (W-(s))=1))) ∧
    (∀ s,((finish+2)+1)≤s → s<runFinish → (((P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∧ (P (s+1)=9 ∧ carry P ((s+1)+1)=1 ∧ carry P (W-(s+1))=0) ∧ U (s+1)=9) ∨
  ((P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∧ (P (s+1)=0+9*carry P (W-(s+1)) ∧ carry P ((s+1)+1)=carry P (W-(s+1))) ∧ U (s+1)=10) ∨
  ((P (s)=0+9*carry P (W-(s)) ∧ carry P ((s)+1)=carry P (W-(s))) ∧ (P (s+1)=0+9*carry P (W-(s+1)) ∧ carry P ((s+1)+1)=carry P (W-(s+1))) ∧ U (s+1)=0) ∨
  ((P (s)=0+9*carry P (W-(s)) ∧ carry P ((s)+1)=carry P (W-(s))) ∧ (P (s+1)=9 ∧ carry P ((s+1)+1)=0 ∧ carry P (W-(s+1))=1) ∧ U (s+1)=10) ∨
  ((P (s)=9 ∧ carry P ((s)+1)=0 ∧ carry P (W-(s))=1) ∧ (P (s+1)=9 ∧ carry P ((s+1)+1)=0 ∧ carry P (W-(s+1))=1) ∧ U (s+1)=9))) ∧
    (∀ s,((finish+2)+1)≤s → s≤runFinish → (let T := nextColumns U L
  let R := nextColumns T L
  s<W ∧ (P (s)=9 ∧ carry P ((s)+1)=0 ∧ carry P (W-(s))=1) ∧
    carry U (s+1)=1 ∧ carry T (s+1)=1 ∧ carry R (s+1)=0 ∧
    carry U (L-(s+1))=0 ∧ carry T (L-(s+1))=1)) ∧
    (∀ s,((finish+2)+1)<s → s≤runFinish →
      U s=9 ∧ T s=9 ∧ R s=0 ∧ Q s=carry R (L-(s+1))) ∧
    (∀ s,((finish+2)+1)≤s → s<runFinish → carry R (L-(s+1))=0) ∧
    (∀ s,((finish+2)+1)<s → s<runFinish → Q s=0) ∧
    (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  carry U (runFinish+1)=1 ∧ carry T (runFinish+1)=1 ∧ carry R (runFinish+1)=0 ∧
    carry U (L-(runFinish+1))=0 ∧ carry T (L-(runFinish+1))=1 ∧
    T (runFinish+1)=(U (runFinish+1)+1)%10+(U (runFinish+1)+carry U (L-((runFinish+1)+1)))%10 ∧
    R (runFinish+1)=(T (runFinish+1)+1)%10+(T (runFinish+1)+carry T (L-((runFinish+1)+1)))%10 ∧
    Q (runFinish+1)=R (runFinish+1)%10+(R (runFinish+1)+carry R (L-((runFinish+1)+1)))%10 ∧
    (carry R (L-(runFinish+1))=0 → runBase≤7) ∧
    (carry R (L-(runFinish+1))=1 → 7≤runBase)) ∧ runFinish+2<W) ∧
      (runBase=5 ∨ runBase=6 ∨ runBase=7 ∨ runBase=8 ∨ runBase=9))) ∧
    (base=9 → U (finish+2)=15 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+2)≠10)))) ∧
    (nextColumns (nextColumns (nextColumns U L) L) L (i+2)=4 →
      (∃ finish base, (i+2)≤finish ∧ finish+1<W ∧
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
     (Q n=15 ∧ 17≤U m ∧ U m≤18 ∧ carry C m=1)))) ∧
      (base=9 → U (finish+2)=15 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+2)=9 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+3)≠7) ∧
    (base=9 → U (finish+2)=15 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+2)=9 →
      ((nextColumns (nextColumns (nextColumns U L) L) L (finish+3)=9 →
        (let T := nextColumns U L
  let R := nextColumns T L
  (finish+3)<W ∧ (P ((finish+3))=9+9*carry P (W-((finish+3))) ∧ carry P (((finish+3))+1)=carry P (W-((finish+3)))) ∧ U (finish+3)=15 ∧ T (finish+3)=11 ∧ R (finish+3)=4 ∧
    carry U (finish+3)=1 ∧ carry T (finish+3)=1 ∧ carry R (finish+3)=0 ∧
    carry U (L-((finish+3)+1))=0 ∧ carry T (L-((finish+3)+1))=1 ∧
    carry R (L-((finish+3)+1))=1) ∧ finish+4<W ∧
          (P (finish+4)=9 ∧ carry P ((finish+4)+1)=1 ∧ carry P (W-(finish+4))=0) ∧ U (finish+4)=8 ∧
          (∃ lowerExitIndex lowerExitBase, (finish+4)<lowerExitIndex ∧ lowerExitIndex<W ∧ lowerExitBase≤8 ∧
    (P (lowerExitIndex)=lowerExitBase+9*carry P (W-(lowerExitIndex)) ∧ carry P ((lowerExitIndex)+1)=carry P (W-(lowerExitIndex))) ∧ U lowerExitIndex=lowerExitBase+10 ∧
    (∀ s, (finish+4)≤s → s<lowerExitIndex →
      (P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∧ ((finish+4)<s → U s=9)))) ∧
       (nextColumns (nextColumns (nextColumns U L) L) L (finish+3)=14 →
        (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  (let T := nextColumns U L
  let R := nextColumns T L
  ((finish+2)+1)<W ∧ (P (((finish+2)+1))=9 ∧ carry P ((((finish+2)+1))+1)=0 ∧ carry P (W-(((finish+2)+1)))=1) ∧
    carry U (((finish+2)+1)+1)=1 ∧ carry T (((finish+2)+1)+1)=1 ∧ carry R (((finish+2)+1)+1)=0 ∧
    carry U (L-(((finish+2)+1)+1))=0 ∧ carry T (L-(((finish+2)+1)+1))=0 ∧
    carry R (L-(((finish+2)+1)+1))=0) ∧
    U ((finish+2)+1)=16 ∧ T ((finish+2)+1)=13 ∧ R ((finish+2)+1)=7 ∧ Q ((finish+2)+1)=14 ∧
    ∃ returnIndex returnBase,
      (returnIndex=(finish+2)+2 ∨ returnIndex=(finish+2)+3) ∧ returnIndex<W ∧
      (returnBase=1 ∨ returnBase=2 ∨ returnBase=5) ∧
      (P (returnIndex)=returnBase+9*carry P (W-(returnIndex)) ∧ carry P ((returnIndex)+1)=carry P (W-(returnIndex))) ∧ U returnIndex+1=returnBase ∧
      (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  carry U returnIndex=1 ∧ carry T returnIndex=1 ∧ carry R returnIndex=0 ∧
    carry U (L-returnIndex)=0 ∧ carry T (L-returnIndex)=0 ∧ carry R (L-returnIndex)=0 ∧
    T returnIndex=(U returnIndex+1)%10+(U returnIndex+carry U (L-(returnIndex+1)))%10 ∧
    R returnIndex=(T returnIndex+1)%10+(T returnIndex+carry T (L-(returnIndex+1)))%10 ∧
    Q returnIndex=R returnIndex%10+(R returnIndex+carry R (L-(returnIndex+1)))%10 ∧
    (returnBase=5 → T returnIndex=9 ∧ R returnIndex=9 ∧ Q returnIndex=18 ∧
      carry U (L-(returnIndex+1))=0 ∧ carry T (L-(returnIndex+1))=0 ∧
      carry R (L-(returnIndex+1))=0)) ∧
      (∀ s,(finish+2)+1≤s → s<returnIndex → (let T := nextColumns U L
  let R := nextColumns T L
  s<W ∧ (P (s)=9 ∧ carry P ((s)+1)=0 ∧ carry P (W-(s))=1) ∧
    carry U (s+1)=1 ∧ carry T (s+1)=1 ∧ carry R (s+1)=0 ∧
    carry U (L-(s+1))=0 ∧ carry T (L-(s+1))=0 ∧
    carry R (L-(s+1))=0)) ∧
      (returnIndex=(finish+2)+3 → U ((finish+2)+2)=9 ∧ T ((finish+2)+2)=9 ∧
        R ((finish+2)+2)=9 ∧ Q ((finish+2)+2)=18))))) ∧
    (base=9 → U (finish+2)=15 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+2)=9 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+3)=15 →
      (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  (let T := nextColumns U L
  let R := nextColumns T L
  ((finish+2)+1)<W ∧ (P (((finish+2)+1))=9 ∧ carry P ((((finish+2)+1))+1)=0 ∧ carry P (W-(((finish+2)+1)))=1) ∧
    carry U (((finish+2)+1)+1)=1 ∧ carry T (((finish+2)+1)+1)=1 ∧ carry R (((finish+2)+1)+1)=0 ∧
    carry U (L-(((finish+2)+1)+1))=0 ∧ carry T (L-(((finish+2)+1)+1))=0 ∧
    carry R (L-(((finish+2)+1)+1))=1) ∧
    U ((finish+2)+1)=16 ∧ T ((finish+2)+1)=13 ∧ R ((finish+2)+1)=7 ∧ Q ((finish+2)+1)=15 ∧
    ∃ upperExit upperBase,
      (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  ((finish+2)+1)≤upperExit ∧ upperExit+1<W ∧ 1≤upperBase ∧ upperBase≤9 ∧
    (P (upperExit+1)=upperBase+9*carry P (W-(upperExit+1)) ∧ carry P ((upperExit+1)+1)=carry P (W-(upperExit+1))) ∧ (P (upperExit)=9 ∧ carry P ((upperExit)+1)=0 ∧ carry P (W-(upperExit))=1) ∧
    U (upperExit+1)+1=upperBase ∧
    (∀ s,((finish+2)+1)≤s → s≤upperExit → ((P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∨ (P (s)=0+9*carry P (W-(s)) ∧ carry P ((s)+1)=carry P (W-(s))) ∨ (P (s)=9 ∧ carry P ((s)+1)=0 ∧ carry P (W-(s))=1))) ∧
    (∀ s,((finish+2)+1)≤s → s<upperExit → (((P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∧ (P ((s+1))=9 ∧ carry P (((s+1))+1)=1 ∧ carry P (W-((s+1)))=0) ∧ U (s+1)=9) ∨
  ((P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∧ (P ((s+1))=0+9*carry P (W-((s+1))) ∧ carry P (((s+1))+1)=carry P (W-((s+1)))) ∧ U (s+1)=10) ∨
  ((P (s)=0+9*carry P (W-(s)) ∧ carry P ((s)+1)=carry P (W-(s))) ∧ (P ((s+1))=0+9*carry P (W-((s+1))) ∧ carry P (((s+1))+1)=carry P (W-((s+1)))) ∧ U (s+1)=0) ∨
  ((P (s)=0+9*carry P (W-(s)) ∧ carry P ((s)+1)=carry P (W-(s))) ∧ (P ((s+1))=9 ∧ carry P (((s+1))+1)=0 ∧ carry P (W-((s+1)))=1) ∧ U (s+1)=10) ∨
  ((P (s)=9 ∧ carry P ((s)+1)=0 ∧ carry P (W-(s))=1) ∧ (P ((s+1))=9 ∧ carry P (((s+1))+1)=0 ∧ carry P (W-((s+1)))=1) ∧ U (s+1)=9))) ∧
    (∀ s,((finish+2)+1)≤s → s≤upperExit → (let T := nextColumns U L
  let R := nextColumns T L
  s<W ∧ (P (s)=9 ∧ carry P ((s)+1)=0 ∧ carry P (W-(s))=1) ∧
    carry U (s+1)=1 ∧ carry T (s+1)=1 ∧ carry R (s+1)=0 ∧
    carry U (L-(s+1))=0 ∧ carry T (L-(s+1))=0 ∧
    carry R (L-(s+1))=1)) ∧
    (∀ s,((finish+2)+1)<s → s≤upperExit → U s=9 ∧ T s=9 ∧ R s=9 ∧ Q s=9) ∧
    (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  carry U (upperExit+1)=1 ∧ carry T (upperExit+1)=1 ∧ carry R (upperExit+1)=0 ∧
    carry U (L-(upperExit+1))=0 ∧ carry T (L-(upperExit+1))=0 ∧ carry R (L-(upperExit+1))=1 ∧
    T (upperExit+1)=(U (upperExit+1)+1)%10+(U (upperExit+1)+carry U (L-((upperExit+1)+1)))%10 ∧
    R (upperExit+1)=(T (upperExit+1)+1)%10+(T (upperExit+1)+carry T (L-((upperExit+1)+1)))%10 ∧
    Q (upperExit+1)=R (upperExit+1)%10+(R (upperExit+1)+carry R (L-((upperExit+1)+1)))%10 ∧
    (U (upperExit+1)=4 → T (upperExit+1)=9 ∧ R (upperExit+1)=9 ∧ Q (upperExit+1)=9 ∧
      carry U (L-((upperExit+1)+1))=0 ∧ carry T (L-((upperExit+1)+1))=0 ∧
      carry R (L-((upperExit+1)+1))=1)) ∧ upperExit+2<W) ∧
      ((upperBase=2 ∨ upperBase=3 ∨ upperBase=4) ∨
       (upperBase=5 ∧ (let T := nextColumns U L
  let R := nextColumns T L
  (upperExit+2)<W ∧ (P ((upperExit+2))=9 ∧ carry P (((upperExit+2))+1)=1 ∧ carry P (W-((upperExit+2)))=0) ∧
    carry U ((upperExit+2)+1)=0 ∧ carry T ((upperExit+2)+1)=1 ∧ carry R ((upperExit+2)+1)=0 ∧
    carry U (L-((upperExit+2)+1))=1 ∧ carry T (L-((upperExit+2)+1))=0 ∧
    carry R (L-((upperExit+2)+1))=1) ∧
        U (upperExit+2)=4 ∧ T (upperExit+2)=9 ∧
        R (upperExit+2)=9 ∧ Q (upperExit+2)=9 ∧
        ∃ lowerExit lowerBase,
          (lowerBase=2 ∨ lowerBase=3 ∨ lowerBase=4) ∧
          (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  (upperExit+2)<lowerExit ∧ lowerExit<W ∧ lowerBase≤8 ∧
    (P (lowerExit)=lowerBase+9*carry P (W-(lowerExit)) ∧ carry P ((lowerExit)+1)=carry P (W-(lowerExit))) ∧ U lowerExit=lowerBase+10 ∧
    (∀ s,(upperExit+2)≤s → s<lowerExit →
      (P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∧ ((upperExit+2)<s → U s=9)) ∧
    (∀ s,(upperExit+2)≤s → s<lowerExit → (let T := nextColumns U L
  let R := nextColumns T L
  s<W ∧ (P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∧
    carry U (s+1)=0 ∧ carry T (s+1)=1 ∧ carry R (s+1)=0 ∧
    carry U (L-(s+1))=1 ∧ carry T (L-(s+1))=0 ∧
    carry R (L-(s+1))=1)) ∧
    (∀ s,(upperExit+2)<s → s<lowerExit → U s=9 ∧ T s=9 ∧ R s=9 ∧ Q s=9) ∧
    (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  carry U lowerExit=0 ∧ carry T lowerExit=1 ∧ carry R lowerExit=0 ∧
    carry U (L-lowerExit)=1 ∧ carry T (L-lowerExit)=0 ∧ carry R (L-lowerExit)=1 ∧
    T lowerExit=U lowerExit%10+(U lowerExit+carry U (L-(lowerExit+1)))%10 ∧
    R lowerExit=(T lowerExit+1)%10+(T lowerExit+carry T (L-(lowerExit+1)))%10 ∧
    Q lowerExit=R lowerExit%10+(R lowerExit+carry R (L-(lowerExit+1)))%10) ∧ lowerExit+1<W))))) ∧
    (base=9 → U (finish+2)=15 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+2)=9 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+3)≠18) ∧
    (base=9 → U (finish+2)=15 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+2)=9 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+3)=16 →
      (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  (let T := nextColumns U L
  let R := nextColumns T L
  ((finish+2)+1)<W ∧ (P (((finish+2)+1))=9 ∧ carry P ((((finish+2)+1))+1)=0 ∧ carry P (W-(((finish+2)+1)))=1) ∧
    carry U (((finish+2)+1)+1)=1 ∧ carry T (((finish+2)+1)+1)=1 ∧ carry R (((finish+2)+1)+1)=0 ∧
    carry U (L-(((finish+2)+1)+1))=0 ∧ carry T (L-(((finish+2)+1)+1))=1) ∧
    U ((finish+2)+1)=16 ∧ T ((finish+2)+1)=13 ∧ R ((finish+2)+1)=8 ∧ Q ((finish+2)+1)=16 ∧
    carry R (L-((finish+2)+2))=0 ∧
    ∃ runFinish runBase, (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  ((finish+2)+1)≤runFinish ∧ runFinish+1<W ∧ 1≤runBase ∧ runBase≤9 ∧
    (P (runFinish+1)=runBase+9*carry P (W-(runFinish+1)) ∧ carry P ((runFinish+1)+1)=carry P (W-(runFinish+1))) ∧ (P (runFinish)=9 ∧ carry P ((runFinish)+1)=0 ∧ carry P (W-(runFinish))=1) ∧
    U (runFinish+1)+1=runBase ∧
    (∀ s,((finish+2)+1)≤s → s≤runFinish → ((P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∨ (P (s)=0+9*carry P (W-(s)) ∧ carry P ((s)+1)=carry P (W-(s))) ∨ (P (s)=9 ∧ carry P ((s)+1)=0 ∧ carry P (W-(s))=1))) ∧
    (∀ s,((finish+2)+1)≤s → s<runFinish → (((P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∧ (P (s+1)=9 ∧ carry P ((s+1)+1)=1 ∧ carry P (W-(s+1))=0) ∧ U (s+1)=9) ∨
  ((P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∧ (P (s+1)=0+9*carry P (W-(s+1)) ∧ carry P ((s+1)+1)=carry P (W-(s+1))) ∧ U (s+1)=10) ∨
  ((P (s)=0+9*carry P (W-(s)) ∧ carry P ((s)+1)=carry P (W-(s))) ∧ (P (s+1)=0+9*carry P (W-(s+1)) ∧ carry P ((s+1)+1)=carry P (W-(s+1))) ∧ U (s+1)=0) ∨
  ((P (s)=0+9*carry P (W-(s)) ∧ carry P ((s)+1)=carry P (W-(s))) ∧ (P (s+1)=9 ∧ carry P ((s+1)+1)=0 ∧ carry P (W-(s+1))=1) ∧ U (s+1)=10) ∨
  ((P (s)=9 ∧ carry P ((s)+1)=0 ∧ carry P (W-(s))=1) ∧ (P (s+1)=9 ∧ carry P ((s+1)+1)=0 ∧ carry P (W-(s+1))=1) ∧ U (s+1)=9))) ∧
    (∀ s,((finish+2)+1)≤s → s≤runFinish → (let T := nextColumns U L
  let R := nextColumns T L
  s<W ∧ (P (s)=9 ∧ carry P ((s)+1)=0 ∧ carry P (W-(s))=1) ∧
    carry U (s+1)=1 ∧ carry T (s+1)=1 ∧ carry R (s+1)=0 ∧
    carry U (L-(s+1))=0 ∧ carry T (L-(s+1))=1)) ∧
    (∀ s,((finish+2)+1)<s → s≤runFinish →
      U s=9 ∧ T s=9 ∧ R s=0 ∧ Q s=carry R (L-(s+1))) ∧
    (∀ s,((finish+2)+1)≤s → s<runFinish → carry R (L-(s+1))=0) ∧
    (∀ s,((finish+2)+1)<s → s<runFinish → Q s=0) ∧
    (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  carry U (runFinish+1)=1 ∧ carry T (runFinish+1)=1 ∧ carry R (runFinish+1)=0 ∧
    carry U (L-(runFinish+1))=0 ∧ carry T (L-(runFinish+1))=1 ∧
    T (runFinish+1)=(U (runFinish+1)+1)%10+(U (runFinish+1)+carry U (L-((runFinish+1)+1)))%10 ∧
    R (runFinish+1)=(T (runFinish+1)+1)%10+(T (runFinish+1)+carry T (L-((runFinish+1)+1)))%10 ∧
    Q (runFinish+1)=R (runFinish+1)%10+(R (runFinish+1)+carry R (L-((runFinish+1)+1)))%10 ∧
    (carry R (L-(runFinish+1))=0 → runBase≤7) ∧
    (carry R (L-(runFinish+1))=1 → 7≤runBase)) ∧ runFinish+2<W) ∧
      (runBase=5 ∨ runBase=6 ∨ runBase=7 ∨ runBase=8 ∨ runBase=9))) ∧
    (base=9 → U (finish+2)=15 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+2)≠10) ∧
    ((base = 9) →
    (((U (finish + 2)) = 15) →
    (((nextColumns (nextColumns (nextColumns U L) L) L (finish + 2)) = 6) →
    (((nextColumns U L (finish + 2)) = 10) ∧
    (((nextColumns (nextColumns U L) L (finish + 2)) = 2) ∧
    (((carry U (L - ((finish + 2) + 1))) = 0) ∧
    (((carry (nextColumns U L) (L - ((finish + 2) + 1))) = 1) ∧
    (((carry (nextColumns (nextColumns U L) L) (L - ((finish + 2) + 1))) = 1) ∧
    ((((finish + 2) + 1) < W) ∧
    (∃ literalQ6_27, ((literalQ6_27 ≤ 2) ∧
    ((((P ((finish + 2) + 1)) = (literalQ6_27 + (9 * (carry P (W - ((finish + 2) + 1)))))) ∧
    ((carry P (((finish + 2) + 1) + 1)) = (carry P (W - ((finish + 2) + 1))))) ∧
    (((U ((finish + 2) + 1)) = (6 + literalQ6_27)) ∧
    (((carry U ((finish + 2) + 1)) = 1) ∧
    (((carry (nextColumns U L) ((finish + 2) + 1)) = 1) ∧
    (((carry (nextColumns (nextColumns U L) L) ((finish + 2) + 1)) = 0) ∧
    (((carry U (L - (((finish + 2) + 1) + 1))) ≤ 1) ∧
    (((carry (nextColumns U L) (L - (((finish + 2) + 1) + 1))) ≤ 1) ∧
    (((carry (nextColumns (nextColumns U L) L) (L - (((finish + 2) + 1) + 1))) ≤ 1) ∧
    (((nextColumns U L ((finish + 2) + 1)) = ((((U ((finish + 2) + 1)) + 1) % 10) + (((U ((finish + 2) + 1)) + (carry U (L - (((finish + 2) + 1) + 1)))) % 10))) ∧
    (((nextColumns (nextColumns U L) L ((finish + 2) + 1)) = ((((nextColumns U L ((finish + 2) + 1)) + 1) % 10) + (((nextColumns U L ((finish + 2) + 1)) + (carry (nextColumns U L) (L - (((finish + 2) + 1) + 1)))) % 10))) ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) = (((nextColumns (nextColumns U L) L ((finish + 2) + 1)) % 10) + (((nextColumns (nextColumns U L) L ((finish + 2) + 1)) + (carry (nextColumns (nextColumns U L) L) (L - (((finish + 2) + 1) + 1)))) % 10))) ∧
    (((((U ((finish + 2) + 1)) + (carry U (L - (((finish + 2) + 1) + 1)))) / 10) = 0) ∧
    (((((nextColumns U L ((finish + 2) + 1)) + (carry (nextColumns U L) (L - (((finish + 2) + 1) + 1)))) / 10) = 1) ∧
    (((((nextColumns (nextColumns U L) L ((finish + 2) + 1)) + (carry (nextColumns (nextColumns U L) L) (L - (((finish + 2) + 1) + 1)))) / 10) = 1) ∧
    ((literalQ6_27 = 0) →
    ((((U ((finish + 2) + 1)) = 6) ∧
    (((nextColumns U L ((finish + 2) + 1)) = 14) ∧
    (((nextColumns (nextColumns U L) L ((finish + 2) + 1)) = 10) ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) = 0) ∧
    (((carry U (L - (((finish + 2) + 1) + 1))) = 1) ∧
    (((carry (nextColumns U L) (L - (((finish + 2) + 1) + 1))) = 1) ∧
    (((carry (nextColumns (nextColumns U L) L) (L - (((finish + 2) + 1) + 1))) = 0) ∧
    ((((((finish + 2) + 1) + 1) < W) ∧
    ((((P (((finish + 2) + 1) + 1)) = (9 + (9 * (carry P (W - (((finish + 2) + 1) + 1)))))) ∧
    ((carry P ((((finish + 2) + 1) + 1) + 1)) = (carry P (W - (((finish + 2) + 1) + 1))))) ∧
    (((U (((finish + 2) + 1) + 1)) = 9) ∧
    (((nextColumns U L (((finish + 2) + 1) + 1)) = 9) ∧
    (((nextColumns (nextColumns U L) L (((finish + 2) + 1) + 1)) = 0) ∧
    (((carry U (((finish + 2) + 1) + 1)) = 0) ∧
    (((carry (nextColumns U L) (((finish + 2) + 1) + 1)) = 1) ∧
    (((carry (nextColumns (nextColumns U L) L) (((finish + 2) + 1) + 1)) = 1) ∧
    (((carry U (L - ((((finish + 2) + 1) + 1) + 1))) = 1) ∧
    ((carry (nextColumns U L) (L - ((((finish + 2) + 1) + 1) + 1))) = 1)))))))))) ∧
    ((((nextColumns (nextColumns (nextColumns U L) L) L (((finish + 2) + 1) + 1)) = 1) ∧
    (((((((finish + 2) + 1) + 1) + 1) < W) ∧
    (((((P ((((finish + 2) + 1) + 1) + 1)) = (0 + (9 * (carry P (W - ((((finish + 2) + 1) + 1) + 1)))))) ∧
    ((carry P (((((finish + 2) + 1) + 1) + 1) + 1)) = (carry P (W - ((((finish + 2) + 1) + 1) + 1))))) ∨
    (((P ((((finish + 2) + 1) + 1) + 1)) = (9 + (9 * (carry P (W - ((((finish + 2) + 1) + 1) + 1)))))) ∧
    ((carry P (((((finish + 2) + 1) + 1) + 1) + 1)) = (carry P (W - ((((finish + 2) + 1) + 1) + 1)))))) ∧
    (((U ((((finish + 2) + 1) + 1) + 1)) = 9) ∧
    (((nextColumns U L ((((finish + 2) + 1) + 1) + 1)) = 9) ∧
    (((nextColumns (nextColumns U L) L ((((finish + 2) + 1) + 1) + 1)) = 0) ∧
    (((carry U ((((finish + 2) + 1) + 1) + 1)) = 0) ∧
    (((carry (nextColumns U L) ((((finish + 2) + 1) + 1) + 1)) = 1) ∧
    (((carry (nextColumns (nextColumns U L) L) ((((finish + 2) + 1) + 1) + 1)) = 0) ∧
    (((carry U (L - (((((finish + 2) + 1) + 1) + 1) + 1))) = 1) ∧
    (((carry (nextColumns U L) (L - (((((finish + 2) + 1) + 1) + 1) + 1))) = 1) ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L ((((finish + 2) + 1) + 1) + 1)) = (carry (nextColumns (nextColumns U L) L) (L - (((((finish + 2) + 1) + 1) + 1) + 1)))) ∧
    ((carry (nextColumns (nextColumns U L) L) (L - (((((finish + 2) + 1) + 1) + 1) + 1))) ≤ 1)))))))))))) ∧
    ((((P ((((finish + 2) + 1) + 1) + 1)) = (0 + (9 * (carry P (W - ((((finish + 2) + 1) + 1) + 1)))))) ∧
    ((carry P (((((finish + 2) + 1) + 1) + 1) + 1)) = (carry P (W - ((((finish + 2) + 1) + 1) + 1))))) ∧
    (∃ literalQ6_28, ((((((finish + 2) + 1) + 1) + 1) ≤ literalQ6_28) ∧
    (((literalQ6_28 + 2) < W) ∧
    ((∀ literalQ6_29, ((((((finish + 2) + 1) + 1) + 1) ≤ literalQ6_29) →
    ((literalQ6_29 ≤ literalQ6_28) →
    ((literalQ6_29 < W) ∧
    (((((P literalQ6_29) = (0 + (9 * (carry P (W - literalQ6_29))))) ∧
    ((carry P (literalQ6_29 + 1)) = (carry P (W - literalQ6_29)))) ∨
    (((P literalQ6_29) = (9 + (9 * (carry P (W - literalQ6_29))))) ∧
    ((carry P (literalQ6_29 + 1)) = (carry P (W - literalQ6_29))))) ∧
    (((U literalQ6_29) = 9) ∧
    (((nextColumns U L literalQ6_29) = 9) ∧
    (((nextColumns (nextColumns U L) L literalQ6_29) = 0) ∧
    (((carry U literalQ6_29) = 0) ∧
    (((carry (nextColumns U L) literalQ6_29) = 1) ∧
    (((carry (nextColumns (nextColumns U L) L) literalQ6_29) = 0) ∧
    (((carry U (L - (literalQ6_29 + 1))) = 1) ∧
    (((carry (nextColumns U L) (L - (literalQ6_29 + 1))) = 1) ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L literalQ6_29) = (carry (nextColumns (nextColumns U L) L) (L - (literalQ6_29 + 1)))) ∧
    ((carry (nextColumns (nextColumns U L) L) (L - (literalQ6_29 + 1))) ≤ 1))))))))))))))) ∧
    ((∀ literalQ6_30, ((((((finish + 2) + 1) + 1) + 1) ≤ literalQ6_30) →
    ((literalQ6_30 < literalQ6_28) →
    ((((((P literalQ6_30) = (0 + (9 * (carry P (W - literalQ6_30))))) ∧
    ((carry P (literalQ6_30 + 1)) = (carry P (W - literalQ6_30)))) ∧
    (((P (literalQ6_30 + 1)) = (9 + (9 * (carry P (W - (literalQ6_30 + 1)))))) ∧
    ((carry P ((literalQ6_30 + 1) + 1)) = (carry P (W - (literalQ6_30 + 1)))))) ∨
    ((((P literalQ6_30) = (9 + (9 * (carry P (W - literalQ6_30))))) ∧
    ((carry P (literalQ6_30 + 1)) = (carry P (W - literalQ6_30)))) ∧
    (((P (literalQ6_30 + 1)) = (0 + (9 * (carry P (W - (literalQ6_30 + 1)))))) ∧
    ((carry P ((literalQ6_30 + 1) + 1)) = (carry P (W - (literalQ6_30 + 1))))))) ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L literalQ6_30) = 0))))) ∧
    ((((P literalQ6_28) = (9 + (9 * (carry P (W - literalQ6_28))))) ∧
    ((carry P (literalQ6_28 + 1)) = (carry P (W - literalQ6_28)))) ∧
    (((((literalQ6_28 + 1) + 1) < W) ∧
    (∃ literalQ6_31, ((5 ≤ literalQ6_31) ∧
    ((literalQ6_31 ≤ 9) ∧
    ((((P (literalQ6_28 + 1)) = (literalQ6_31 + (9 * (carry P (W - (literalQ6_28 + 1)))))) ∧
    ((carry P ((literalQ6_28 + 1) + 1)) = (carry P (W - (literalQ6_28 + 1))))) ∧
    (((U (literalQ6_28 + 1)) = (9 + literalQ6_31)) ∧
    (((carry U (literalQ6_28 + 1)) = 0) ∧
    (((carry (nextColumns U L) (literalQ6_28 + 1)) = 1) ∧
    (((carry (nextColumns (nextColumns U L) L) (literalQ6_28 + 1)) = 0) ∧
    (((carry U (L - (literalQ6_28 + 1))) = 1) ∧
    (((carry (nextColumns U L) (L - (literalQ6_28 + 1))) = 1) ∧
    (((carry U (L - ((literalQ6_28 + 1) + 1))) ≤ 1) ∧
    (((carry (nextColumns U L) (L - ((literalQ6_28 + 1) + 1))) ≤ 1) ∧
    (((carry (nextColumns (nextColumns U L) L) (L - ((literalQ6_28 + 1) + 1))) ≤ 1) ∧
    ((((nextColumns U L (literalQ6_28 + 1)) + 20) = ((2 * (U (literalQ6_28 + 1))) + (carry U (L - ((literalQ6_28 + 1) + 1))))) ∧
    (((nextColumns (nextColumns U L) L (literalQ6_28 + 1)) = ((((nextColumns U L (literalQ6_28 + 1)) + 1) % 10) + (((nextColumns U L (literalQ6_28 + 1)) + (carry (nextColumns U L) (L - ((literalQ6_28 + 1) + 1)))) % 10))) ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L (literalQ6_28 + 1)) = (((nextColumns (nextColumns U L) L (literalQ6_28 + 1)) % 10) + (((nextColumns (nextColumns U L) L (literalQ6_28 + 1)) + (carry (nextColumns (nextColumns U L) L) (L - ((literalQ6_28 + 1) + 1)))) % 10))) ∧
    (((((U (literalQ6_28 + 1)) + (carry U (L - ((literalQ6_28 + 1) + 1)))) / 10) = 1) ∧
    ((((nextColumns U L (literalQ6_28 + 1)) + (carry (nextColumns U L) (L - ((literalQ6_28 + 1) + 1)))) / 10) = 1))))))))))))))))))) ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L literalQ6_28) = (((nextColumns (nextColumns U L) L (literalQ6_28 + 1)) + (carry (nextColumns (nextColumns U L) L) (L - ((literalQ6_28 + 1) + 1)))) / 10)))))))))))) ∨
    ((((((((finish + 2) + 1) + 1) + 1) + 1) < W) ∧
    (∃ literalQ6_32, ((5 ≤ literalQ6_32) ∧
    ((literalQ6_32 ≤ 9) ∧
    ((((P ((((finish + 2) + 1) + 1) + 1)) = (literalQ6_32 + (9 * (carry P (W - ((((finish + 2) + 1) + 1) + 1)))))) ∧
    ((carry P (((((finish + 2) + 1) + 1) + 1) + 1)) = (carry P (W - ((((finish + 2) + 1) + 1) + 1))))) ∧
    (((U ((((finish + 2) + 1) + 1) + 1)) = (9 + literalQ6_32)) ∧
    (((carry U ((((finish + 2) + 1) + 1) + 1)) = 0) ∧
    (((carry (nextColumns U L) ((((finish + 2) + 1) + 1) + 1)) = 1) ∧
    (((carry (nextColumns (nextColumns U L) L) ((((finish + 2) + 1) + 1) + 1)) = 0) ∧
    (((carry U (L - ((((finish + 2) + 1) + 1) + 1))) = 1) ∧
    (((carry (nextColumns U L) (L - ((((finish + 2) + 1) + 1) + 1))) = 1) ∧
    (((carry U (L - (((((finish + 2) + 1) + 1) + 1) + 1))) ≤ 1) ∧
    (((carry (nextColumns U L) (L - (((((finish + 2) + 1) + 1) + 1) + 1))) ≤ 1) ∧
    (((carry (nextColumns (nextColumns U L) L) (L - (((((finish + 2) + 1) + 1) + 1) + 1))) ≤ 1) ∧
    ((((nextColumns U L ((((finish + 2) + 1) + 1) + 1)) + 20) = ((2 * (U ((((finish + 2) + 1) + 1) + 1))) + (carry U (L - (((((finish + 2) + 1) + 1) + 1) + 1))))) ∧
    (((nextColumns (nextColumns U L) L ((((finish + 2) + 1) + 1) + 1)) = ((((nextColumns U L ((((finish + 2) + 1) + 1) + 1)) + 1) % 10) + (((nextColumns U L ((((finish + 2) + 1) + 1) + 1)) + (carry (nextColumns U L) (L - (((((finish + 2) + 1) + 1) + 1) + 1)))) % 10))) ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L ((((finish + 2) + 1) + 1) + 1)) = (((nextColumns (nextColumns U L) L ((((finish + 2) + 1) + 1) + 1)) % 10) + (((nextColumns (nextColumns U L) L ((((finish + 2) + 1) + 1) + 1)) + (carry (nextColumns (nextColumns U L) L) (L - (((((finish + 2) + 1) + 1) + 1) + 1)))) % 10))) ∧
    (((((U ((((finish + 2) + 1) + 1) + 1)) + (carry U (L - (((((finish + 2) + 1) + 1) + 1) + 1)))) / 10) = 1) ∧
    ((((nextColumns U L ((((finish + 2) + 1) + 1) + 1)) + (carry (nextColumns U L) (L - (((((finish + 2) + 1) + 1) + 1) + 1)))) / 10) = 1))))))))))))))))))) ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L (((finish + 2) + 1) + 1)) = (1 + (((nextColumns (nextColumns U L) L ((((finish + 2) + 1) + 1) + 1)) + (carry (nextColumns (nextColumns U L) L) (L - (((((finish + 2) + 1) + 1) + 1) + 1)))) / 10))))))))))))) ∨
    (((U ((finish + 2) + 1)) = 6) ∧
    (((nextColumns U L ((finish + 2) + 1)) = 14) ∧
    (((nextColumns (nextColumns U L) L ((finish + 2) + 1)) = 9) ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) = 9) ∧
    (((carry U (L - (((finish + 2) + 1) + 1))) = 1) ∧
    (((carry (nextColumns U L) (L - (((finish + 2) + 1) + 1))) = 0) ∧
    (((carry (nextColumns (nextColumns U L) L) (L - (((finish + 2) + 1) + 1))) = 1) ∧
    ((((((finish + 2) + 1) + 1) + 1) < W) ∧
    ((((P (((finish + 2) + 1) + 1)) = (9 + (9 * (carry P (W - (((finish + 2) + 1) + 1)))))) ∧
    ((carry P ((((finish + 2) + 1) + 1) + 1)) = (carry P (W - (((finish + 2) + 1) + 1))))) ∧
    (((U (((finish + 2) + 1) + 1)) = 9) ∧
    (((nextColumns U L (((finish + 2) + 1) + 1)) = 9) ∧
    (((nextColumns (nextColumns U L) L (((finish + 2) + 1) + 1)) = 9) ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L (((finish + 2) + 1) + 1)) = 9) ∧
    (((carry U (((finish + 2) + 1) + 1)) = 0) ∧
    (((carry (nextColumns U L) (((finish + 2) + 1) + 1)) = 1) ∧
    (((carry (nextColumns (nextColumns U L) L) (((finish + 2) + 1) + 1)) = 0) ∧
    (((carry U (L - ((((finish + 2) + 1) + 1) + 1))) = 1) ∧
    (((carry (nextColumns U L) (L - ((((finish + 2) + 1) + 1) + 1))) = 0) ∧
    ((carry (nextColumns (nextColumns U L) L) (L - ((((finish + 2) + 1) + 1) + 1))) = 1))))))))))))))))))))))))))))))))))))))))))))))))) ∧
    (nextColumns (nextColumns (nextColumns U L) L) L (i+2)=4 →
      (∃ finish base, ((i+2)≤finish ∧ finish+1<W ∧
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
     (Q n=15 ∧ 17≤U m ∧ U m≤18 ∧ carry C m=1)))) ∧
      (base=9 → U (finish+2)=15 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+2)=9 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+3)≠7) ∧
    (base=9 → U (finish+2)=15 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+2)=9 →
      ((nextColumns (nextColumns (nextColumns U L) L) L (finish+3)=9 →
        (let T := nextColumns U L
  let R := nextColumns T L
  (finish+3)<W ∧ (P ((finish+3))=9+9*carry P (W-((finish+3))) ∧ carry P (((finish+3))+1)=carry P (W-((finish+3)))) ∧ U (finish+3)=15 ∧ T (finish+3)=11 ∧ R (finish+3)=4 ∧
    carry U (finish+3)=1 ∧ carry T (finish+3)=1 ∧ carry R (finish+3)=0 ∧
    carry U (L-((finish+3)+1))=0 ∧ carry T (L-((finish+3)+1))=1 ∧
    carry R (L-((finish+3)+1))=1) ∧ finish+4<W ∧
          (P (finish+4)=9 ∧ carry P ((finish+4)+1)=1 ∧ carry P (W-(finish+4))=0) ∧ U (finish+4)=8 ∧
          (∃ lowerExitIndex lowerExitBase, (finish+4)<lowerExitIndex ∧ lowerExitIndex<W ∧ lowerExitBase≤8 ∧
    (P (lowerExitIndex)=lowerExitBase+9*carry P (W-(lowerExitIndex)) ∧ carry P ((lowerExitIndex)+1)=carry P (W-(lowerExitIndex))) ∧ U lowerExitIndex=lowerExitBase+10 ∧
    (∀ s, (finish+4)≤s → s<lowerExitIndex →
      (P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∧ ((finish+4)<s → U s=9)))) ∧
       (nextColumns (nextColumns (nextColumns U L) L) L (finish+3)=14 →
        (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  (let T := nextColumns U L
  let R := nextColumns T L
  ((finish+2)+1)<W ∧ (P (((finish+2)+1))=9 ∧ carry P ((((finish+2)+1))+1)=0 ∧ carry P (W-(((finish+2)+1)))=1) ∧
    carry U (((finish+2)+1)+1)=1 ∧ carry T (((finish+2)+1)+1)=1 ∧ carry R (((finish+2)+1)+1)=0 ∧
    carry U (L-(((finish+2)+1)+1))=0 ∧ carry T (L-(((finish+2)+1)+1))=0 ∧
    carry R (L-(((finish+2)+1)+1))=0) ∧
    U ((finish+2)+1)=16 ∧ T ((finish+2)+1)=13 ∧ R ((finish+2)+1)=7 ∧ Q ((finish+2)+1)=14 ∧
    ∃ returnIndex returnBase,
      (returnIndex=(finish+2)+2 ∨ returnIndex=(finish+2)+3) ∧ returnIndex<W ∧
      (returnBase=1 ∨ returnBase=2 ∨ returnBase=5) ∧
      (P (returnIndex)=returnBase+9*carry P (W-(returnIndex)) ∧ carry P ((returnIndex)+1)=carry P (W-(returnIndex))) ∧ U returnIndex+1=returnBase ∧
      (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  carry U returnIndex=1 ∧ carry T returnIndex=1 ∧ carry R returnIndex=0 ∧
    carry U (L-returnIndex)=0 ∧ carry T (L-returnIndex)=0 ∧ carry R (L-returnIndex)=0 ∧
    T returnIndex=(U returnIndex+1)%10+(U returnIndex+carry U (L-(returnIndex+1)))%10 ∧
    R returnIndex=(T returnIndex+1)%10+(T returnIndex+carry T (L-(returnIndex+1)))%10 ∧
    Q returnIndex=R returnIndex%10+(R returnIndex+carry R (L-(returnIndex+1)))%10 ∧
    (returnBase=5 → T returnIndex=9 ∧ R returnIndex=9 ∧ Q returnIndex=18 ∧
      carry U (L-(returnIndex+1))=0 ∧ carry T (L-(returnIndex+1))=0 ∧
      carry R (L-(returnIndex+1))=0)) ∧
      (∀ s,(finish+2)+1≤s → s<returnIndex → (let T := nextColumns U L
  let R := nextColumns T L
  s<W ∧ (P (s)=9 ∧ carry P ((s)+1)=0 ∧ carry P (W-(s))=1) ∧
    carry U (s+1)=1 ∧ carry T (s+1)=1 ∧ carry R (s+1)=0 ∧
    carry U (L-(s+1))=0 ∧ carry T (L-(s+1))=0 ∧
    carry R (L-(s+1))=0)) ∧
      (returnIndex=(finish+2)+3 → U ((finish+2)+2)=9 ∧ T ((finish+2)+2)=9 ∧
        R ((finish+2)+2)=9 ∧ Q ((finish+2)+2)=18))))) ∧
    (base=9 → U (finish+2)=15 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+2)=9 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+3)=15 →
      (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  (let T := nextColumns U L
  let R := nextColumns T L
  ((finish+2)+1)<W ∧ (P (((finish+2)+1))=9 ∧ carry P ((((finish+2)+1))+1)=0 ∧ carry P (W-(((finish+2)+1)))=1) ∧
    carry U (((finish+2)+1)+1)=1 ∧ carry T (((finish+2)+1)+1)=1 ∧ carry R (((finish+2)+1)+1)=0 ∧
    carry U (L-(((finish+2)+1)+1))=0 ∧ carry T (L-(((finish+2)+1)+1))=0 ∧
    carry R (L-(((finish+2)+1)+1))=1) ∧
    U ((finish+2)+1)=16 ∧ T ((finish+2)+1)=13 ∧ R ((finish+2)+1)=7 ∧ Q ((finish+2)+1)=15 ∧
    ∃ upperExit upperBase,
      (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  ((finish+2)+1)≤upperExit ∧ upperExit+1<W ∧ 1≤upperBase ∧ upperBase≤9 ∧
    (P (upperExit+1)=upperBase+9*carry P (W-(upperExit+1)) ∧ carry P ((upperExit+1)+1)=carry P (W-(upperExit+1))) ∧ (P (upperExit)=9 ∧ carry P ((upperExit)+1)=0 ∧ carry P (W-(upperExit))=1) ∧
    U (upperExit+1)+1=upperBase ∧
    (∀ s,((finish+2)+1)≤s → s≤upperExit → ((P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∨ (P (s)=0+9*carry P (W-(s)) ∧ carry P ((s)+1)=carry P (W-(s))) ∨ (P (s)=9 ∧ carry P ((s)+1)=0 ∧ carry P (W-(s))=1))) ∧
    (∀ s,((finish+2)+1)≤s → s<upperExit → (((P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∧ (P ((s+1))=9 ∧ carry P (((s+1))+1)=1 ∧ carry P (W-((s+1)))=0) ∧ U (s+1)=9) ∨
  ((P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∧ (P ((s+1))=0+9*carry P (W-((s+1))) ∧ carry P (((s+1))+1)=carry P (W-((s+1)))) ∧ U (s+1)=10) ∨
  ((P (s)=0+9*carry P (W-(s)) ∧ carry P ((s)+1)=carry P (W-(s))) ∧ (P ((s+1))=0+9*carry P (W-((s+1))) ∧ carry P (((s+1))+1)=carry P (W-((s+1)))) ∧ U (s+1)=0) ∨
  ((P (s)=0+9*carry P (W-(s)) ∧ carry P ((s)+1)=carry P (W-(s))) ∧ (P ((s+1))=9 ∧ carry P (((s+1))+1)=0 ∧ carry P (W-((s+1)))=1) ∧ U (s+1)=10) ∨
  ((P (s)=9 ∧ carry P ((s)+1)=0 ∧ carry P (W-(s))=1) ∧ (P ((s+1))=9 ∧ carry P (((s+1))+1)=0 ∧ carry P (W-((s+1)))=1) ∧ U (s+1)=9))) ∧
    (∀ s,((finish+2)+1)≤s → s≤upperExit → (let T := nextColumns U L
  let R := nextColumns T L
  s<W ∧ (P (s)=9 ∧ carry P ((s)+1)=0 ∧ carry P (W-(s))=1) ∧
    carry U (s+1)=1 ∧ carry T (s+1)=1 ∧ carry R (s+1)=0 ∧
    carry U (L-(s+1))=0 ∧ carry T (L-(s+1))=0 ∧
    carry R (L-(s+1))=1)) ∧
    (∀ s,((finish+2)+1)<s → s≤upperExit → U s=9 ∧ T s=9 ∧ R s=9 ∧ Q s=9) ∧
    (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  carry U (upperExit+1)=1 ∧ carry T (upperExit+1)=1 ∧ carry R (upperExit+1)=0 ∧
    carry U (L-(upperExit+1))=0 ∧ carry T (L-(upperExit+1))=0 ∧ carry R (L-(upperExit+1))=1 ∧
    T (upperExit+1)=(U (upperExit+1)+1)%10+(U (upperExit+1)+carry U (L-((upperExit+1)+1)))%10 ∧
    R (upperExit+1)=(T (upperExit+1)+1)%10+(T (upperExit+1)+carry T (L-((upperExit+1)+1)))%10 ∧
    Q (upperExit+1)=R (upperExit+1)%10+(R (upperExit+1)+carry R (L-((upperExit+1)+1)))%10 ∧
    (U (upperExit+1)=4 → T (upperExit+1)=9 ∧ R (upperExit+1)=9 ∧ Q (upperExit+1)=9 ∧
      carry U (L-((upperExit+1)+1))=0 ∧ carry T (L-((upperExit+1)+1))=0 ∧
      carry R (L-((upperExit+1)+1))=1)) ∧ upperExit+2<W) ∧
      ((upperBase=2 ∨ upperBase=3 ∨ upperBase=4) ∨
       (upperBase=5 ∧ (let T := nextColumns U L
  let R := nextColumns T L
  (upperExit+2)<W ∧ (P ((upperExit+2))=9 ∧ carry P (((upperExit+2))+1)=1 ∧ carry P (W-((upperExit+2)))=0) ∧
    carry U ((upperExit+2)+1)=0 ∧ carry T ((upperExit+2)+1)=1 ∧ carry R ((upperExit+2)+1)=0 ∧
    carry U (L-((upperExit+2)+1))=1 ∧ carry T (L-((upperExit+2)+1))=0 ∧
    carry R (L-((upperExit+2)+1))=1) ∧
        U (upperExit+2)=4 ∧ T (upperExit+2)=9 ∧
        R (upperExit+2)=9 ∧ Q (upperExit+2)=9 ∧
        ∃ lowerExit lowerBase,
          (lowerBase=2 ∨ lowerBase=3 ∨ lowerBase=4) ∧
          (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  (upperExit+2)<lowerExit ∧ lowerExit<W ∧ lowerBase≤8 ∧
    (P (lowerExit)=lowerBase+9*carry P (W-(lowerExit)) ∧ carry P ((lowerExit)+1)=carry P (W-(lowerExit))) ∧ U lowerExit=lowerBase+10 ∧
    (∀ s,(upperExit+2)≤s → s<lowerExit →
      (P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∧ ((upperExit+2)<s → U s=9)) ∧
    (∀ s,(upperExit+2)≤s → s<lowerExit → (let T := nextColumns U L
  let R := nextColumns T L
  s<W ∧ (P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∧
    carry U (s+1)=0 ∧ carry T (s+1)=1 ∧ carry R (s+1)=0 ∧
    carry U (L-(s+1))=1 ∧ carry T (L-(s+1))=0 ∧
    carry R (L-(s+1))=1)) ∧
    (∀ s,(upperExit+2)<s → s<lowerExit → U s=9 ∧ T s=9 ∧ R s=9 ∧ Q s=9) ∧
    (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  carry U lowerExit=0 ∧ carry T lowerExit=1 ∧ carry R lowerExit=0 ∧
    carry U (L-lowerExit)=1 ∧ carry T (L-lowerExit)=0 ∧ carry R (L-lowerExit)=1 ∧
    T lowerExit=U lowerExit%10+(U lowerExit+carry U (L-(lowerExit+1)))%10 ∧
    R lowerExit=(T lowerExit+1)%10+(T lowerExit+carry T (L-(lowerExit+1)))%10 ∧
    Q lowerExit=R lowerExit%10+(R lowerExit+carry R (L-(lowerExit+1)))%10) ∧ lowerExit+1<W))))) ∧
    (base=9 → U (finish+2)=15 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+2)=9 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+3)≠18) ∧
    (base=9 → U (finish+2)=15 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+2)=9 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+3)=16 →
      (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  (let T := nextColumns U L
  let R := nextColumns T L
  ((finish+2)+1)<W ∧ (P (((finish+2)+1))=9 ∧ carry P ((((finish+2)+1))+1)=0 ∧ carry P (W-(((finish+2)+1)))=1) ∧
    carry U (((finish+2)+1)+1)=1 ∧ carry T (((finish+2)+1)+1)=1 ∧ carry R (((finish+2)+1)+1)=0 ∧
    carry U (L-(((finish+2)+1)+1))=0 ∧ carry T (L-(((finish+2)+1)+1))=1) ∧
    U ((finish+2)+1)=16 ∧ T ((finish+2)+1)=13 ∧ R ((finish+2)+1)=8 ∧ Q ((finish+2)+1)=16 ∧
    carry R (L-((finish+2)+2))=0 ∧
    ∃ runFinish runBase, (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  ((finish+2)+1)≤runFinish ∧ runFinish+1<W ∧ 1≤runBase ∧ runBase≤9 ∧
    (P (runFinish+1)=runBase+9*carry P (W-(runFinish+1)) ∧ carry P ((runFinish+1)+1)=carry P (W-(runFinish+1))) ∧ (P (runFinish)=9 ∧ carry P ((runFinish)+1)=0 ∧ carry P (W-(runFinish))=1) ∧
    U (runFinish+1)+1=runBase ∧
    (∀ s,((finish+2)+1)≤s → s≤runFinish → ((P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∨ (P (s)=0+9*carry P (W-(s)) ∧ carry P ((s)+1)=carry P (W-(s))) ∨ (P (s)=9 ∧ carry P ((s)+1)=0 ∧ carry P (W-(s))=1))) ∧
    (∀ s,((finish+2)+1)≤s → s<runFinish → (((P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∧ (P (s+1)=9 ∧ carry P ((s+1)+1)=1 ∧ carry P (W-(s+1))=0) ∧ U (s+1)=9) ∨
  ((P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∧ (P (s+1)=0+9*carry P (W-(s+1)) ∧ carry P ((s+1)+1)=carry P (W-(s+1))) ∧ U (s+1)=10) ∨
  ((P (s)=0+9*carry P (W-(s)) ∧ carry P ((s)+1)=carry P (W-(s))) ∧ (P (s+1)=0+9*carry P (W-(s+1)) ∧ carry P ((s+1)+1)=carry P (W-(s+1))) ∧ U (s+1)=0) ∨
  ((P (s)=0+9*carry P (W-(s)) ∧ carry P ((s)+1)=carry P (W-(s))) ∧ (P (s+1)=9 ∧ carry P ((s+1)+1)=0 ∧ carry P (W-(s+1))=1) ∧ U (s+1)=10) ∨
  ((P (s)=9 ∧ carry P ((s)+1)=0 ∧ carry P (W-(s))=1) ∧ (P (s+1)=9 ∧ carry P ((s+1)+1)=0 ∧ carry P (W-(s+1))=1) ∧ U (s+1)=9))) ∧
    (∀ s,((finish+2)+1)≤s → s≤runFinish → (let T := nextColumns U L
  let R := nextColumns T L
  s<W ∧ (P (s)=9 ∧ carry P ((s)+1)=0 ∧ carry P (W-(s))=1) ∧
    carry U (s+1)=1 ∧ carry T (s+1)=1 ∧ carry R (s+1)=0 ∧
    carry U (L-(s+1))=0 ∧ carry T (L-(s+1))=1)) ∧
    (∀ s,((finish+2)+1)<s → s≤runFinish →
      U s=9 ∧ T s=9 ∧ R s=0 ∧ Q s=carry R (L-(s+1))) ∧
    (∀ s,((finish+2)+1)≤s → s<runFinish → carry R (L-(s+1))=0) ∧
    (∀ s,((finish+2)+1)<s → s<runFinish → Q s=0) ∧
    (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  carry U (runFinish+1)=1 ∧ carry T (runFinish+1)=1 ∧ carry R (runFinish+1)=0 ∧
    carry U (L-(runFinish+1))=0 ∧ carry T (L-(runFinish+1))=1 ∧
    T (runFinish+1)=(U (runFinish+1)+1)%10+(U (runFinish+1)+carry U (L-((runFinish+1)+1)))%10 ∧
    R (runFinish+1)=(T (runFinish+1)+1)%10+(T (runFinish+1)+carry T (L-((runFinish+1)+1)))%10 ∧
    Q (runFinish+1)=R (runFinish+1)%10+(R (runFinish+1)+carry R (L-((runFinish+1)+1)))%10 ∧
    (carry R (L-(runFinish+1))=0 → runBase≤7) ∧
    (carry R (L-(runFinish+1))=1 → 7≤runBase)) ∧ runFinish+2<W) ∧
      (runBase=5 ∨ runBase=6 ∨ runBase=7 ∨ runBase=8 ∨ runBase=9))) ∧
    (base=9 → U (finish+2)=15 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+2)≠10) ∧
    ((base = 9) →
    (((U (finish + 2)) = 15) →
    (((nextColumns (nextColumns (nextColumns U L) L) L (finish + 2)) = 6) →
    (((nextColumns U L (finish + 2)) = 10) ∧
    (((nextColumns (nextColumns U L) L (finish + 2)) = 2) ∧
    (((carry U (L - ((finish + 2) + 1))) = 0) ∧
    (((carry (nextColumns U L) (L - ((finish + 2) + 1))) = 1) ∧
    (((carry (nextColumns (nextColumns U L) L) (L - ((finish + 2) + 1))) = 1) ∧
    ((((finish + 2) + 1) < W) ∧
    (∃ literalQ6_27, ((literalQ6_27 ≤ 2) ∧
    ((((P ((finish + 2) + 1)) = (literalQ6_27 + (9 * (carry P (W - ((finish + 2) + 1)))))) ∧
    ((carry P (((finish + 2) + 1) + 1)) = (carry P (W - ((finish + 2) + 1))))) ∧
    (((U ((finish + 2) + 1)) = (6 + literalQ6_27)) ∧
    (((carry U ((finish + 2) + 1)) = 1) ∧
    (((carry (nextColumns U L) ((finish + 2) + 1)) = 1) ∧
    (((carry (nextColumns (nextColumns U L) L) ((finish + 2) + 1)) = 0) ∧
    (((carry U (L - (((finish + 2) + 1) + 1))) ≤ 1) ∧
    (((carry (nextColumns U L) (L - (((finish + 2) + 1) + 1))) ≤ 1) ∧
    (((carry (nextColumns (nextColumns U L) L) (L - (((finish + 2) + 1) + 1))) ≤ 1) ∧
    (((nextColumns U L ((finish + 2) + 1)) = ((((U ((finish + 2) + 1)) + 1) % 10) + (((U ((finish + 2) + 1)) + (carry U (L - (((finish + 2) + 1) + 1)))) % 10))) ∧
    (((nextColumns (nextColumns U L) L ((finish + 2) + 1)) = ((((nextColumns U L ((finish + 2) + 1)) + 1) % 10) + (((nextColumns U L ((finish + 2) + 1)) + (carry (nextColumns U L) (L - (((finish + 2) + 1) + 1)))) % 10))) ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) = (((nextColumns (nextColumns U L) L ((finish + 2) + 1)) % 10) + (((nextColumns (nextColumns U L) L ((finish + 2) + 1)) + (carry (nextColumns (nextColumns U L) L) (L - (((finish + 2) + 1) + 1)))) % 10))) ∧
    (((((U ((finish + 2) + 1)) + (carry U (L - (((finish + 2) + 1) + 1)))) / 10) = 0) ∧
    (((((nextColumns U L ((finish + 2) + 1)) + (carry (nextColumns U L) (L - (((finish + 2) + 1) + 1)))) / 10) = 1) ∧
    (((((nextColumns (nextColumns U L) L ((finish + 2) + 1)) + (carry (nextColumns (nextColumns U L) L) (L - (((finish + 2) + 1) + 1)))) / 10) = 1) ∧
    ((literalQ6_27 = 0) →
    ((((U ((finish + 2) + 1)) = 6) ∧
    (((nextColumns U L ((finish + 2) + 1)) = 14) ∧
    (((nextColumns (nextColumns U L) L ((finish + 2) + 1)) = 10) ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) = 0) ∧
    (((carry U (L - (((finish + 2) + 1) + 1))) = 1) ∧
    (((carry (nextColumns U L) (L - (((finish + 2) + 1) + 1))) = 1) ∧
    (((carry (nextColumns (nextColumns U L) L) (L - (((finish + 2) + 1) + 1))) = 0) ∧
    ((((((finish + 2) + 1) + 1) < W) ∧
    ((((P (((finish + 2) + 1) + 1)) = (9 + (9 * (carry P (W - (((finish + 2) + 1) + 1)))))) ∧
    ((carry P ((((finish + 2) + 1) + 1) + 1)) = (carry P (W - (((finish + 2) + 1) + 1))))) ∧
    (((U (((finish + 2) + 1) + 1)) = 9) ∧
    (((nextColumns U L (((finish + 2) + 1) + 1)) = 9) ∧
    (((nextColumns (nextColumns U L) L (((finish + 2) + 1) + 1)) = 0) ∧
    (((carry U (((finish + 2) + 1) + 1)) = 0) ∧
    (((carry (nextColumns U L) (((finish + 2) + 1) + 1)) = 1) ∧
    (((carry (nextColumns (nextColumns U L) L) (((finish + 2) + 1) + 1)) = 1) ∧
    (((carry U (L - ((((finish + 2) + 1) + 1) + 1))) = 1) ∧
    ((carry (nextColumns U L) (L - ((((finish + 2) + 1) + 1) + 1))) = 1)))))))))) ∧
    ((((nextColumns (nextColumns (nextColumns U L) L) L (((finish + 2) + 1) + 1)) = 1) ∧
    (((((((finish + 2) + 1) + 1) + 1) < W) ∧
    (((((P ((((finish + 2) + 1) + 1) + 1)) = (0 + (9 * (carry P (W - ((((finish + 2) + 1) + 1) + 1)))))) ∧
    ((carry P (((((finish + 2) + 1) + 1) + 1) + 1)) = (carry P (W - ((((finish + 2) + 1) + 1) + 1))))) ∨
    (((P ((((finish + 2) + 1) + 1) + 1)) = (9 + (9 * (carry P (W - ((((finish + 2) + 1) + 1) + 1)))))) ∧
    ((carry P (((((finish + 2) + 1) + 1) + 1) + 1)) = (carry P (W - ((((finish + 2) + 1) + 1) + 1)))))) ∧
    (((U ((((finish + 2) + 1) + 1) + 1)) = 9) ∧
    (((nextColumns U L ((((finish + 2) + 1) + 1) + 1)) = 9) ∧
    (((nextColumns (nextColumns U L) L ((((finish + 2) + 1) + 1) + 1)) = 0) ∧
    (((carry U ((((finish + 2) + 1) + 1) + 1)) = 0) ∧
    (((carry (nextColumns U L) ((((finish + 2) + 1) + 1) + 1)) = 1) ∧
    (((carry (nextColumns (nextColumns U L) L) ((((finish + 2) + 1) + 1) + 1)) = 0) ∧
    (((carry U (L - (((((finish + 2) + 1) + 1) + 1) + 1))) = 1) ∧
    (((carry (nextColumns U L) (L - (((((finish + 2) + 1) + 1) + 1) + 1))) = 1) ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L ((((finish + 2) + 1) + 1) + 1)) = (carry (nextColumns (nextColumns U L) L) (L - (((((finish + 2) + 1) + 1) + 1) + 1)))) ∧
    ((carry (nextColumns (nextColumns U L) L) (L - (((((finish + 2) + 1) + 1) + 1) + 1))) ≤ 1)))))))))))) ∧
    ((((P ((((finish + 2) + 1) + 1) + 1)) = (0 + (9 * (carry P (W - ((((finish + 2) + 1) + 1) + 1)))))) ∧
    ((carry P (((((finish + 2) + 1) + 1) + 1) + 1)) = (carry P (W - ((((finish + 2) + 1) + 1) + 1))))) ∧
    (∃ literalQ6_28, ((((((finish + 2) + 1) + 1) + 1) ≤ literalQ6_28) ∧
    (((literalQ6_28 + 2) < W) ∧
    ((∀ literalQ6_29, ((((((finish + 2) + 1) + 1) + 1) ≤ literalQ6_29) →
    ((literalQ6_29 ≤ literalQ6_28) →
    ((literalQ6_29 < W) ∧
    (((((P literalQ6_29) = (0 + (9 * (carry P (W - literalQ6_29))))) ∧
    ((carry P (literalQ6_29 + 1)) = (carry P (W - literalQ6_29)))) ∨
    (((P literalQ6_29) = (9 + (9 * (carry P (W - literalQ6_29))))) ∧
    ((carry P (literalQ6_29 + 1)) = (carry P (W - literalQ6_29))))) ∧
    (((U literalQ6_29) = 9) ∧
    (((nextColumns U L literalQ6_29) = 9) ∧
    (((nextColumns (nextColumns U L) L literalQ6_29) = 0) ∧
    (((carry U literalQ6_29) = 0) ∧
    (((carry (nextColumns U L) literalQ6_29) = 1) ∧
    (((carry (nextColumns (nextColumns U L) L) literalQ6_29) = 0) ∧
    (((carry U (L - (literalQ6_29 + 1))) = 1) ∧
    (((carry (nextColumns U L) (L - (literalQ6_29 + 1))) = 1) ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L literalQ6_29) = (carry (nextColumns (nextColumns U L) L) (L - (literalQ6_29 + 1)))) ∧
    ((carry (nextColumns (nextColumns U L) L) (L - (literalQ6_29 + 1))) ≤ 1))))))))))))))) ∧
    ((∀ literalQ6_30, ((((((finish + 2) + 1) + 1) + 1) ≤ literalQ6_30) →
    ((literalQ6_30 < literalQ6_28) →
    ((((((P literalQ6_30) = (0 + (9 * (carry P (W - literalQ6_30))))) ∧
    ((carry P (literalQ6_30 + 1)) = (carry P (W - literalQ6_30)))) ∧
    (((P (literalQ6_30 + 1)) = (9 + (9 * (carry P (W - (literalQ6_30 + 1)))))) ∧
    ((carry P ((literalQ6_30 + 1) + 1)) = (carry P (W - (literalQ6_30 + 1)))))) ∨
    ((((P literalQ6_30) = (9 + (9 * (carry P (W - literalQ6_30))))) ∧
    ((carry P (literalQ6_30 + 1)) = (carry P (W - literalQ6_30)))) ∧
    (((P (literalQ6_30 + 1)) = (0 + (9 * (carry P (W - (literalQ6_30 + 1)))))) ∧
    ((carry P ((literalQ6_30 + 1) + 1)) = (carry P (W - (literalQ6_30 + 1))))))) ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L literalQ6_30) = 0))))) ∧
    ((((P literalQ6_28) = (9 + (9 * (carry P (W - literalQ6_28))))) ∧
    ((carry P (literalQ6_28 + 1)) = (carry P (W - literalQ6_28)))) ∧
    (((((literalQ6_28 + 1) + 1) < W) ∧
    (∃ literalQ6_31, ((5 ≤ literalQ6_31) ∧
    ((literalQ6_31 ≤ 9) ∧
    ((((P (literalQ6_28 + 1)) = (literalQ6_31 + (9 * (carry P (W - (literalQ6_28 + 1)))))) ∧
    ((carry P ((literalQ6_28 + 1) + 1)) = (carry P (W - (literalQ6_28 + 1))))) ∧
    (((U (literalQ6_28 + 1)) = (9 + literalQ6_31)) ∧
    (((carry U (literalQ6_28 + 1)) = 0) ∧
    (((carry (nextColumns U L) (literalQ6_28 + 1)) = 1) ∧
    (((carry (nextColumns (nextColumns U L) L) (literalQ6_28 + 1)) = 0) ∧
    (((carry U (L - (literalQ6_28 + 1))) = 1) ∧
    (((carry (nextColumns U L) (L - (literalQ6_28 + 1))) = 1) ∧
    (((carry U (L - ((literalQ6_28 + 1) + 1))) ≤ 1) ∧
    (((carry (nextColumns U L) (L - ((literalQ6_28 + 1) + 1))) ≤ 1) ∧
    (((carry (nextColumns (nextColumns U L) L) (L - ((literalQ6_28 + 1) + 1))) ≤ 1) ∧
    ((((nextColumns U L (literalQ6_28 + 1)) + 20) = ((2 * (U (literalQ6_28 + 1))) + (carry U (L - ((literalQ6_28 + 1) + 1))))) ∧
    (((nextColumns (nextColumns U L) L (literalQ6_28 + 1)) = ((((nextColumns U L (literalQ6_28 + 1)) + 1) % 10) + (((nextColumns U L (literalQ6_28 + 1)) + (carry (nextColumns U L) (L - ((literalQ6_28 + 1) + 1)))) % 10))) ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L (literalQ6_28 + 1)) = (((nextColumns (nextColumns U L) L (literalQ6_28 + 1)) % 10) + (((nextColumns (nextColumns U L) L (literalQ6_28 + 1)) + (carry (nextColumns (nextColumns U L) L) (L - ((literalQ6_28 + 1) + 1)))) % 10))) ∧
    (((((U (literalQ6_28 + 1)) + (carry U (L - ((literalQ6_28 + 1) + 1)))) / 10) = 1) ∧
    ((((nextColumns U L (literalQ6_28 + 1)) + (carry (nextColumns U L) (L - ((literalQ6_28 + 1) + 1)))) / 10) = 1))))))))))))))))))) ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L literalQ6_28) = (((nextColumns (nextColumns U L) L (literalQ6_28 + 1)) + (carry (nextColumns (nextColumns U L) L) (L - ((literalQ6_28 + 1) + 1)))) / 10)))))))))))) ∨
    ((((((((finish + 2) + 1) + 1) + 1) + 1) < W) ∧
    (∃ literalQ6_32, ((5 ≤ literalQ6_32) ∧
    ((literalQ6_32 ≤ 9) ∧
    ((((P ((((finish + 2) + 1) + 1) + 1)) = (literalQ6_32 + (9 * (carry P (W - ((((finish + 2) + 1) + 1) + 1)))))) ∧
    ((carry P (((((finish + 2) + 1) + 1) + 1) + 1)) = (carry P (W - ((((finish + 2) + 1) + 1) + 1))))) ∧
    (((U ((((finish + 2) + 1) + 1) + 1)) = (9 + literalQ6_32)) ∧
    (((carry U ((((finish + 2) + 1) + 1) + 1)) = 0) ∧
    (((carry (nextColumns U L) ((((finish + 2) + 1) + 1) + 1)) = 1) ∧
    (((carry (nextColumns (nextColumns U L) L) ((((finish + 2) + 1) + 1) + 1)) = 0) ∧
    (((carry U (L - ((((finish + 2) + 1) + 1) + 1))) = 1) ∧
    (((carry (nextColumns U L) (L - ((((finish + 2) + 1) + 1) + 1))) = 1) ∧
    (((carry U (L - (((((finish + 2) + 1) + 1) + 1) + 1))) ≤ 1) ∧
    (((carry (nextColumns U L) (L - (((((finish + 2) + 1) + 1) + 1) + 1))) ≤ 1) ∧
    (((carry (nextColumns (nextColumns U L) L) (L - (((((finish + 2) + 1) + 1) + 1) + 1))) ≤ 1) ∧
    ((((nextColumns U L ((((finish + 2) + 1) + 1) + 1)) + 20) = ((2 * (U ((((finish + 2) + 1) + 1) + 1))) + (carry U (L - (((((finish + 2) + 1) + 1) + 1) + 1))))) ∧
    (((nextColumns (nextColumns U L) L ((((finish + 2) + 1) + 1) + 1)) = ((((nextColumns U L ((((finish + 2) + 1) + 1) + 1)) + 1) % 10) + (((nextColumns U L ((((finish + 2) + 1) + 1) + 1)) + (carry (nextColumns U L) (L - (((((finish + 2) + 1) + 1) + 1) + 1)))) % 10))) ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L ((((finish + 2) + 1) + 1) + 1)) = (((nextColumns (nextColumns U L) L ((((finish + 2) + 1) + 1) + 1)) % 10) + (((nextColumns (nextColumns U L) L ((((finish + 2) + 1) + 1) + 1)) + (carry (nextColumns (nextColumns U L) L) (L - (((((finish + 2) + 1) + 1) + 1) + 1)))) % 10))) ∧
    (((((U ((((finish + 2) + 1) + 1) + 1)) + (carry U (L - (((((finish + 2) + 1) + 1) + 1) + 1)))) / 10) = 1) ∧
    ((((nextColumns U L ((((finish + 2) + 1) + 1) + 1)) + (carry (nextColumns U L) (L - (((((finish + 2) + 1) + 1) + 1) + 1)))) / 10) = 1))))))))))))))))))) ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L (((finish + 2) + 1) + 1)) = (1 + (((nextColumns (nextColumns U L) L ((((finish + 2) + 1) + 1) + 1)) + (carry (nextColumns (nextColumns U L) L) (L - (((((finish + 2) + 1) + 1) + 1) + 1)))) / 10))))))))))))) ∨
    (((U ((finish + 2) + 1)) = 6) ∧
    (((nextColumns U L ((finish + 2) + 1)) = 14) ∧
    (((nextColumns (nextColumns U L) L ((finish + 2) + 1)) = 9) ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) = 9) ∧
    (((carry U (L - (((finish + 2) + 1) + 1))) = 1) ∧
    (((carry (nextColumns U L) (L - (((finish + 2) + 1) + 1))) = 0) ∧
    (((carry (nextColumns (nextColumns U L) L) (L - (((finish + 2) + 1) + 1))) = 1) ∧
    ((((((finish + 2) + 1) + 1) + 1) < W) ∧
    ((((P (((finish + 2) + 1) + 1)) = (9 + (9 * (carry P (W - (((finish + 2) + 1) + 1)))))) ∧
    ((carry P ((((finish + 2) + 1) + 1) + 1)) = (carry P (W - (((finish + 2) + 1) + 1))))) ∧
    (((U (((finish + 2) + 1) + 1)) = 9) ∧
    (((nextColumns U L (((finish + 2) + 1) + 1)) = 9) ∧
    (((nextColumns (nextColumns U L) L (((finish + 2) + 1) + 1)) = 9) ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L (((finish + 2) + 1) + 1)) = 9) ∧
    (((carry U (((finish + 2) + 1) + 1)) = 0) ∧
    (((carry (nextColumns U L) (((finish + 2) + 1) + 1)) = 1) ∧
    (((carry (nextColumns (nextColumns U L) L) (((finish + 2) + 1) + 1)) = 0) ∧
    (((carry U (L - ((((finish + 2) + 1) + 1) + 1))) = 1) ∧
    (((carry (nextColumns U L) (L - ((((finish + 2) + 1) + 1) + 1))) = 0) ∧
    ((carry (nextColumns (nextColumns U L) L) (L - ((((finish + 2) + 1) + 1) + 1))) = 1))))))))))))))))))))))))))))))))))))))))))))))) ∧
    ((base = 9) →
    (((U (finish + 2)) = 15) →
    (((nextColumns (nextColumns (nextColumns U L) L) L (finish + 2)) = 6) →
    ((((carry (nextColumns (nextColumns (nextColumns U L) L) L) ((finish + 2) + 1)) = 0) ∧
    (((carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((finish + 2) + 1)) = 1) ∧
    (((carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L + 1)) ((finish + 2) + 1)) = 0) ∧
    (((nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L ((finish + 2) + 1)) = (((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) % 10) + ((6 + (((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) + (carry (nextColumns (nextColumns (nextColumns U L) L) L) (L - (((finish + 2) + 1) + 1)))) / 10)) % 10))) ∧
    ((((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) ≠ 1) ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) ≠ 2) ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) ≠ 6) ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) ≠ 7) ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) ≠ 10) ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) ≠ 11) ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) ≠ 15) ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) ≠ 16)))))))) ∧
    ((((nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L ((finish + 2) + 1)) ≠ 7) ∧
    (((nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L ((finish + 2) + 1)) ≠ 8) ∧
    (((nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L ((finish + 2) + 1)) ≠ 12) ∧
    ((nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L ((finish + 2) + 1)) ≠ 13)))) ∧
    ((((nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L ((finish + 2) + 1)) = 9) ∨
    ((nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L ((finish + 2) + 1)) = 14)) →
    (((carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L + 1) - (((finish + 2) + 1) + 1))) = 1) ∨
    (((nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L + 1) ((finish + 2) + 1)) = 9) ∧
    ((carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L + 1)) ((L + 1) - (((finish + 2) + 1) + 1))) = 1)))))))))) ∧
    ((((U ((finish + 2) + 1)) = 7) →
    (((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) = 3) ∨
    (((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) = 4) ∨
    (((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) = 5) ∨
    (((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) = 8) ∨
    ((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) = 9)))))) ∧
    (((U ((finish + 2) + 1)) = 8) →
    (((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) = 12) ∨
    (((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) = 13) ∨
    (((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) = 14) ∨
    ((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) = 17))))))))))))) ∧
    (nextColumns (nextColumns (nextColumns U L) L) L (i+2)=4 →
      (∃ finish base, (((i+2)≤finish ∧ finish+1<W ∧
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
     (Q n=15 ∧ 17≤U m ∧ U m≤18 ∧ carry C m=1)))) ∧
      (base=9 → U (finish+2)=15 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+2)=9 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+3)≠7) ∧
    (base=9 → U (finish+2)=15 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+2)=9 →
      ((nextColumns (nextColumns (nextColumns U L) L) L (finish+3)=9 →
        (let T := nextColumns U L
  let R := nextColumns T L
  (finish+3)<W ∧ (P ((finish+3))=9+9*carry P (W-((finish+3))) ∧ carry P (((finish+3))+1)=carry P (W-((finish+3)))) ∧ U (finish+3)=15 ∧ T (finish+3)=11 ∧ R (finish+3)=4 ∧
    carry U (finish+3)=1 ∧ carry T (finish+3)=1 ∧ carry R (finish+3)=0 ∧
    carry U (L-((finish+3)+1))=0 ∧ carry T (L-((finish+3)+1))=1 ∧
    carry R (L-((finish+3)+1))=1) ∧ finish+4<W ∧
          (P (finish+4)=9 ∧ carry P ((finish+4)+1)=1 ∧ carry P (W-(finish+4))=0) ∧ U (finish+4)=8 ∧
          (∃ lowerExitIndex lowerExitBase, (finish+4)<lowerExitIndex ∧ lowerExitIndex<W ∧ lowerExitBase≤8 ∧
    (P (lowerExitIndex)=lowerExitBase+9*carry P (W-(lowerExitIndex)) ∧ carry P ((lowerExitIndex)+1)=carry P (W-(lowerExitIndex))) ∧ U lowerExitIndex=lowerExitBase+10 ∧
    (∀ s, (finish+4)≤s → s<lowerExitIndex →
      (P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∧ ((finish+4)<s → U s=9)))) ∧
       (nextColumns (nextColumns (nextColumns U L) L) L (finish+3)=14 →
        (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  (let T := nextColumns U L
  let R := nextColumns T L
  ((finish+2)+1)<W ∧ (P (((finish+2)+1))=9 ∧ carry P ((((finish+2)+1))+1)=0 ∧ carry P (W-(((finish+2)+1)))=1) ∧
    carry U (((finish+2)+1)+1)=1 ∧ carry T (((finish+2)+1)+1)=1 ∧ carry R (((finish+2)+1)+1)=0 ∧
    carry U (L-(((finish+2)+1)+1))=0 ∧ carry T (L-(((finish+2)+1)+1))=0 ∧
    carry R (L-(((finish+2)+1)+1))=0) ∧
    U ((finish+2)+1)=16 ∧ T ((finish+2)+1)=13 ∧ R ((finish+2)+1)=7 ∧ Q ((finish+2)+1)=14 ∧
    ∃ returnIndex returnBase,
      (returnIndex=(finish+2)+2 ∨ returnIndex=(finish+2)+3) ∧ returnIndex<W ∧
      (returnBase=1 ∨ returnBase=2 ∨ returnBase=5) ∧
      (P (returnIndex)=returnBase+9*carry P (W-(returnIndex)) ∧ carry P ((returnIndex)+1)=carry P (W-(returnIndex))) ∧ U returnIndex+1=returnBase ∧
      (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  carry U returnIndex=1 ∧ carry T returnIndex=1 ∧ carry R returnIndex=0 ∧
    carry U (L-returnIndex)=0 ∧ carry T (L-returnIndex)=0 ∧ carry R (L-returnIndex)=0 ∧
    T returnIndex=(U returnIndex+1)%10+(U returnIndex+carry U (L-(returnIndex+1)))%10 ∧
    R returnIndex=(T returnIndex+1)%10+(T returnIndex+carry T (L-(returnIndex+1)))%10 ∧
    Q returnIndex=R returnIndex%10+(R returnIndex+carry R (L-(returnIndex+1)))%10 ∧
    (returnBase=5 → T returnIndex=9 ∧ R returnIndex=9 ∧ Q returnIndex=18 ∧
      carry U (L-(returnIndex+1))=0 ∧ carry T (L-(returnIndex+1))=0 ∧
      carry R (L-(returnIndex+1))=0)) ∧
      (∀ s,(finish+2)+1≤s → s<returnIndex → (let T := nextColumns U L
  let R := nextColumns T L
  s<W ∧ (P (s)=9 ∧ carry P ((s)+1)=0 ∧ carry P (W-(s))=1) ∧
    carry U (s+1)=1 ∧ carry T (s+1)=1 ∧ carry R (s+1)=0 ∧
    carry U (L-(s+1))=0 ∧ carry T (L-(s+1))=0 ∧
    carry R (L-(s+1))=0)) ∧
      (returnIndex=(finish+2)+3 → U ((finish+2)+2)=9 ∧ T ((finish+2)+2)=9 ∧
        R ((finish+2)+2)=9 ∧ Q ((finish+2)+2)=18))))) ∧
    (base=9 → U (finish+2)=15 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+2)=9 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+3)=15 →
      (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  (let T := nextColumns U L
  let R := nextColumns T L
  ((finish+2)+1)<W ∧ (P (((finish+2)+1))=9 ∧ carry P ((((finish+2)+1))+1)=0 ∧ carry P (W-(((finish+2)+1)))=1) ∧
    carry U (((finish+2)+1)+1)=1 ∧ carry T (((finish+2)+1)+1)=1 ∧ carry R (((finish+2)+1)+1)=0 ∧
    carry U (L-(((finish+2)+1)+1))=0 ∧ carry T (L-(((finish+2)+1)+1))=0 ∧
    carry R (L-(((finish+2)+1)+1))=1) ∧
    U ((finish+2)+1)=16 ∧ T ((finish+2)+1)=13 ∧ R ((finish+2)+1)=7 ∧ Q ((finish+2)+1)=15 ∧
    ∃ upperExit upperBase,
      (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  ((finish+2)+1)≤upperExit ∧ upperExit+1<W ∧ 1≤upperBase ∧ upperBase≤9 ∧
    (P (upperExit+1)=upperBase+9*carry P (W-(upperExit+1)) ∧ carry P ((upperExit+1)+1)=carry P (W-(upperExit+1))) ∧ (P (upperExit)=9 ∧ carry P ((upperExit)+1)=0 ∧ carry P (W-(upperExit))=1) ∧
    U (upperExit+1)+1=upperBase ∧
    (∀ s,((finish+2)+1)≤s → s≤upperExit → ((P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∨ (P (s)=0+9*carry P (W-(s)) ∧ carry P ((s)+1)=carry P (W-(s))) ∨ (P (s)=9 ∧ carry P ((s)+1)=0 ∧ carry P (W-(s))=1))) ∧
    (∀ s,((finish+2)+1)≤s → s<upperExit → (((P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∧ (P ((s+1))=9 ∧ carry P (((s+1))+1)=1 ∧ carry P (W-((s+1)))=0) ∧ U (s+1)=9) ∨
  ((P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∧ (P ((s+1))=0+9*carry P (W-((s+1))) ∧ carry P (((s+1))+1)=carry P (W-((s+1)))) ∧ U (s+1)=10) ∨
  ((P (s)=0+9*carry P (W-(s)) ∧ carry P ((s)+1)=carry P (W-(s))) ∧ (P ((s+1))=0+9*carry P (W-((s+1))) ∧ carry P (((s+1))+1)=carry P (W-((s+1)))) ∧ U (s+1)=0) ∨
  ((P (s)=0+9*carry P (W-(s)) ∧ carry P ((s)+1)=carry P (W-(s))) ∧ (P ((s+1))=9 ∧ carry P (((s+1))+1)=0 ∧ carry P (W-((s+1)))=1) ∧ U (s+1)=10) ∨
  ((P (s)=9 ∧ carry P ((s)+1)=0 ∧ carry P (W-(s))=1) ∧ (P ((s+1))=9 ∧ carry P (((s+1))+1)=0 ∧ carry P (W-((s+1)))=1) ∧ U (s+1)=9))) ∧
    (∀ s,((finish+2)+1)≤s → s≤upperExit → (let T := nextColumns U L
  let R := nextColumns T L
  s<W ∧ (P (s)=9 ∧ carry P ((s)+1)=0 ∧ carry P (W-(s))=1) ∧
    carry U (s+1)=1 ∧ carry T (s+1)=1 ∧ carry R (s+1)=0 ∧
    carry U (L-(s+1))=0 ∧ carry T (L-(s+1))=0 ∧
    carry R (L-(s+1))=1)) ∧
    (∀ s,((finish+2)+1)<s → s≤upperExit → U s=9 ∧ T s=9 ∧ R s=9 ∧ Q s=9) ∧
    (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  carry U (upperExit+1)=1 ∧ carry T (upperExit+1)=1 ∧ carry R (upperExit+1)=0 ∧
    carry U (L-(upperExit+1))=0 ∧ carry T (L-(upperExit+1))=0 ∧ carry R (L-(upperExit+1))=1 ∧
    T (upperExit+1)=(U (upperExit+1)+1)%10+(U (upperExit+1)+carry U (L-((upperExit+1)+1)))%10 ∧
    R (upperExit+1)=(T (upperExit+1)+1)%10+(T (upperExit+1)+carry T (L-((upperExit+1)+1)))%10 ∧
    Q (upperExit+1)=R (upperExit+1)%10+(R (upperExit+1)+carry R (L-((upperExit+1)+1)))%10 ∧
    (U (upperExit+1)=4 → T (upperExit+1)=9 ∧ R (upperExit+1)=9 ∧ Q (upperExit+1)=9 ∧
      carry U (L-((upperExit+1)+1))=0 ∧ carry T (L-((upperExit+1)+1))=0 ∧
      carry R (L-((upperExit+1)+1))=1)) ∧ upperExit+2<W) ∧
      ((upperBase=2 ∨ upperBase=3 ∨ upperBase=4) ∨
       (upperBase=5 ∧ (let T := nextColumns U L
  let R := nextColumns T L
  (upperExit+2)<W ∧ (P ((upperExit+2))=9 ∧ carry P (((upperExit+2))+1)=1 ∧ carry P (W-((upperExit+2)))=0) ∧
    carry U ((upperExit+2)+1)=0 ∧ carry T ((upperExit+2)+1)=1 ∧ carry R ((upperExit+2)+1)=0 ∧
    carry U (L-((upperExit+2)+1))=1 ∧ carry T (L-((upperExit+2)+1))=0 ∧
    carry R (L-((upperExit+2)+1))=1) ∧
        U (upperExit+2)=4 ∧ T (upperExit+2)=9 ∧
        R (upperExit+2)=9 ∧ Q (upperExit+2)=9 ∧
        ∃ lowerExit lowerBase,
          (lowerBase=2 ∨ lowerBase=3 ∨ lowerBase=4) ∧
          (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  (upperExit+2)<lowerExit ∧ lowerExit<W ∧ lowerBase≤8 ∧
    (P (lowerExit)=lowerBase+9*carry P (W-(lowerExit)) ∧ carry P ((lowerExit)+1)=carry P (W-(lowerExit))) ∧ U lowerExit=lowerBase+10 ∧
    (∀ s,(upperExit+2)≤s → s<lowerExit →
      (P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∧ ((upperExit+2)<s → U s=9)) ∧
    (∀ s,(upperExit+2)≤s → s<lowerExit → (let T := nextColumns U L
  let R := nextColumns T L
  s<W ∧ (P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∧
    carry U (s+1)=0 ∧ carry T (s+1)=1 ∧ carry R (s+1)=0 ∧
    carry U (L-(s+1))=1 ∧ carry T (L-(s+1))=0 ∧
    carry R (L-(s+1))=1)) ∧
    (∀ s,(upperExit+2)<s → s<lowerExit → U s=9 ∧ T s=9 ∧ R s=9 ∧ Q s=9) ∧
    (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  carry U lowerExit=0 ∧ carry T lowerExit=1 ∧ carry R lowerExit=0 ∧
    carry U (L-lowerExit)=1 ∧ carry T (L-lowerExit)=0 ∧ carry R (L-lowerExit)=1 ∧
    T lowerExit=U lowerExit%10+(U lowerExit+carry U (L-(lowerExit+1)))%10 ∧
    R lowerExit=(T lowerExit+1)%10+(T lowerExit+carry T (L-(lowerExit+1)))%10 ∧
    Q lowerExit=R lowerExit%10+(R lowerExit+carry R (L-(lowerExit+1)))%10) ∧ lowerExit+1<W))))) ∧
    (base=9 → U (finish+2)=15 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+2)=9 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+3)≠18) ∧
    (base=9 → U (finish+2)=15 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+2)=9 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+3)=16 →
      (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  (let T := nextColumns U L
  let R := nextColumns T L
  ((finish+2)+1)<W ∧ (P (((finish+2)+1))=9 ∧ carry P ((((finish+2)+1))+1)=0 ∧ carry P (W-(((finish+2)+1)))=1) ∧
    carry U (((finish+2)+1)+1)=1 ∧ carry T (((finish+2)+1)+1)=1 ∧ carry R (((finish+2)+1)+1)=0 ∧
    carry U (L-(((finish+2)+1)+1))=0 ∧ carry T (L-(((finish+2)+1)+1))=1) ∧
    U ((finish+2)+1)=16 ∧ T ((finish+2)+1)=13 ∧ R ((finish+2)+1)=8 ∧ Q ((finish+2)+1)=16 ∧
    carry R (L-((finish+2)+2))=0 ∧
    ∃ runFinish runBase, (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  ((finish+2)+1)≤runFinish ∧ runFinish+1<W ∧ 1≤runBase ∧ runBase≤9 ∧
    (P (runFinish+1)=runBase+9*carry P (W-(runFinish+1)) ∧ carry P ((runFinish+1)+1)=carry P (W-(runFinish+1))) ∧ (P (runFinish)=9 ∧ carry P ((runFinish)+1)=0 ∧ carry P (W-(runFinish))=1) ∧
    U (runFinish+1)+1=runBase ∧
    (∀ s,((finish+2)+1)≤s → s≤runFinish → ((P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∨ (P (s)=0+9*carry P (W-(s)) ∧ carry P ((s)+1)=carry P (W-(s))) ∨ (P (s)=9 ∧ carry P ((s)+1)=0 ∧ carry P (W-(s))=1))) ∧
    (∀ s,((finish+2)+1)≤s → s<runFinish → (((P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∧ (P (s+1)=9 ∧ carry P ((s+1)+1)=1 ∧ carry P (W-(s+1))=0) ∧ U (s+1)=9) ∨
  ((P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∧ (P (s+1)=0+9*carry P (W-(s+1)) ∧ carry P ((s+1)+1)=carry P (W-(s+1))) ∧ U (s+1)=10) ∨
  ((P (s)=0+9*carry P (W-(s)) ∧ carry P ((s)+1)=carry P (W-(s))) ∧ (P (s+1)=0+9*carry P (W-(s+1)) ∧ carry P ((s+1)+1)=carry P (W-(s+1))) ∧ U (s+1)=0) ∨
  ((P (s)=0+9*carry P (W-(s)) ∧ carry P ((s)+1)=carry P (W-(s))) ∧ (P (s+1)=9 ∧ carry P ((s+1)+1)=0 ∧ carry P (W-(s+1))=1) ∧ U (s+1)=10) ∨
  ((P (s)=9 ∧ carry P ((s)+1)=0 ∧ carry P (W-(s))=1) ∧ (P (s+1)=9 ∧ carry P ((s+1)+1)=0 ∧ carry P (W-(s+1))=1) ∧ U (s+1)=9))) ∧
    (∀ s,((finish+2)+1)≤s → s≤runFinish → (let T := nextColumns U L
  let R := nextColumns T L
  s<W ∧ (P (s)=9 ∧ carry P ((s)+1)=0 ∧ carry P (W-(s))=1) ∧
    carry U (s+1)=1 ∧ carry T (s+1)=1 ∧ carry R (s+1)=0 ∧
    carry U (L-(s+1))=0 ∧ carry T (L-(s+1))=1)) ∧
    (∀ s,((finish+2)+1)<s → s≤runFinish →
      U s=9 ∧ T s=9 ∧ R s=0 ∧ Q s=carry R (L-(s+1))) ∧
    (∀ s,((finish+2)+1)≤s → s<runFinish → carry R (L-(s+1))=0) ∧
    (∀ s,((finish+2)+1)<s → s<runFinish → Q s=0) ∧
    (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  carry U (runFinish+1)=1 ∧ carry T (runFinish+1)=1 ∧ carry R (runFinish+1)=0 ∧
    carry U (L-(runFinish+1))=0 ∧ carry T (L-(runFinish+1))=1 ∧
    T (runFinish+1)=(U (runFinish+1)+1)%10+(U (runFinish+1)+carry U (L-((runFinish+1)+1)))%10 ∧
    R (runFinish+1)=(T (runFinish+1)+1)%10+(T (runFinish+1)+carry T (L-((runFinish+1)+1)))%10 ∧
    Q (runFinish+1)=R (runFinish+1)%10+(R (runFinish+1)+carry R (L-((runFinish+1)+1)))%10 ∧
    (carry R (L-(runFinish+1))=0 → runBase≤7) ∧
    (carry R (L-(runFinish+1))=1 → 7≤runBase)) ∧ runFinish+2<W) ∧
      (runBase=5 ∨ runBase=6 ∨ runBase=7 ∨ runBase=8 ∨ runBase=9))) ∧
    (base=9 → U (finish+2)=15 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+2)≠10) ∧
    ((base = 9) →
    (((U (finish + 2)) = 15) →
    (((nextColumns (nextColumns (nextColumns U L) L) L (finish + 2)) = 6) →
    (((nextColumns U L (finish + 2)) = 10) ∧
    (((nextColumns (nextColumns U L) L (finish + 2)) = 2) ∧
    (((carry U (L - ((finish + 2) + 1))) = 0) ∧
    (((carry (nextColumns U L) (L - ((finish + 2) + 1))) = 1) ∧
    (((carry (nextColumns (nextColumns U L) L) (L - ((finish + 2) + 1))) = 1) ∧
    ((((finish + 2) + 1) < W) ∧
    (∃ literalQ6_27, ((literalQ6_27 ≤ 2) ∧
    ((((P ((finish + 2) + 1)) = (literalQ6_27 + (9 * (carry P (W - ((finish + 2) + 1)))))) ∧
    ((carry P (((finish + 2) + 1) + 1)) = (carry P (W - ((finish + 2) + 1))))) ∧
    (((U ((finish + 2) + 1)) = (6 + literalQ6_27)) ∧
    (((carry U ((finish + 2) + 1)) = 1) ∧
    (((carry (nextColumns U L) ((finish + 2) + 1)) = 1) ∧
    (((carry (nextColumns (nextColumns U L) L) ((finish + 2) + 1)) = 0) ∧
    (((carry U (L - (((finish + 2) + 1) + 1))) ≤ 1) ∧
    (((carry (nextColumns U L) (L - (((finish + 2) + 1) + 1))) ≤ 1) ∧
    (((carry (nextColumns (nextColumns U L) L) (L - (((finish + 2) + 1) + 1))) ≤ 1) ∧
    (((nextColumns U L ((finish + 2) + 1)) = ((((U ((finish + 2) + 1)) + 1) % 10) + (((U ((finish + 2) + 1)) + (carry U (L - (((finish + 2) + 1) + 1)))) % 10))) ∧
    (((nextColumns (nextColumns U L) L ((finish + 2) + 1)) = ((((nextColumns U L ((finish + 2) + 1)) + 1) % 10) + (((nextColumns U L ((finish + 2) + 1)) + (carry (nextColumns U L) (L - (((finish + 2) + 1) + 1)))) % 10))) ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) = (((nextColumns (nextColumns U L) L ((finish + 2) + 1)) % 10) + (((nextColumns (nextColumns U L) L ((finish + 2) + 1)) + (carry (nextColumns (nextColumns U L) L) (L - (((finish + 2) + 1) + 1)))) % 10))) ∧
    (((((U ((finish + 2) + 1)) + (carry U (L - (((finish + 2) + 1) + 1)))) / 10) = 0) ∧
    (((((nextColumns U L ((finish + 2) + 1)) + (carry (nextColumns U L) (L - (((finish + 2) + 1) + 1)))) / 10) = 1) ∧
    (((((nextColumns (nextColumns U L) L ((finish + 2) + 1)) + (carry (nextColumns (nextColumns U L) L) (L - (((finish + 2) + 1) + 1)))) / 10) = 1) ∧
    ((literalQ6_27 = 0) →
    ((((U ((finish + 2) + 1)) = 6) ∧
    (((nextColumns U L ((finish + 2) + 1)) = 14) ∧
    (((nextColumns (nextColumns U L) L ((finish + 2) + 1)) = 10) ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) = 0) ∧
    (((carry U (L - (((finish + 2) + 1) + 1))) = 1) ∧
    (((carry (nextColumns U L) (L - (((finish + 2) + 1) + 1))) = 1) ∧
    (((carry (nextColumns (nextColumns U L) L) (L - (((finish + 2) + 1) + 1))) = 0) ∧
    ((((((finish + 2) + 1) + 1) < W) ∧
    ((((P (((finish + 2) + 1) + 1)) = (9 + (9 * (carry P (W - (((finish + 2) + 1) + 1)))))) ∧
    ((carry P ((((finish + 2) + 1) + 1) + 1)) = (carry P (W - (((finish + 2) + 1) + 1))))) ∧
    (((U (((finish + 2) + 1) + 1)) = 9) ∧
    (((nextColumns U L (((finish + 2) + 1) + 1)) = 9) ∧
    (((nextColumns (nextColumns U L) L (((finish + 2) + 1) + 1)) = 0) ∧
    (((carry U (((finish + 2) + 1) + 1)) = 0) ∧
    (((carry (nextColumns U L) (((finish + 2) + 1) + 1)) = 1) ∧
    (((carry (nextColumns (nextColumns U L) L) (((finish + 2) + 1) + 1)) = 1) ∧
    (((carry U (L - ((((finish + 2) + 1) + 1) + 1))) = 1) ∧
    ((carry (nextColumns U L) (L - ((((finish + 2) + 1) + 1) + 1))) = 1)))))))))) ∧
    ((((nextColumns (nextColumns (nextColumns U L) L) L (((finish + 2) + 1) + 1)) = 1) ∧
    (((((((finish + 2) + 1) + 1) + 1) < W) ∧
    (((((P ((((finish + 2) + 1) + 1) + 1)) = (0 + (9 * (carry P (W - ((((finish + 2) + 1) + 1) + 1)))))) ∧
    ((carry P (((((finish + 2) + 1) + 1) + 1) + 1)) = (carry P (W - ((((finish + 2) + 1) + 1) + 1))))) ∨
    (((P ((((finish + 2) + 1) + 1) + 1)) = (9 + (9 * (carry P (W - ((((finish + 2) + 1) + 1) + 1)))))) ∧
    ((carry P (((((finish + 2) + 1) + 1) + 1) + 1)) = (carry P (W - ((((finish + 2) + 1) + 1) + 1)))))) ∧
    (((U ((((finish + 2) + 1) + 1) + 1)) = 9) ∧
    (((nextColumns U L ((((finish + 2) + 1) + 1) + 1)) = 9) ∧
    (((nextColumns (nextColumns U L) L ((((finish + 2) + 1) + 1) + 1)) = 0) ∧
    (((carry U ((((finish + 2) + 1) + 1) + 1)) = 0) ∧
    (((carry (nextColumns U L) ((((finish + 2) + 1) + 1) + 1)) = 1) ∧
    (((carry (nextColumns (nextColumns U L) L) ((((finish + 2) + 1) + 1) + 1)) = 0) ∧
    (((carry U (L - (((((finish + 2) + 1) + 1) + 1) + 1))) = 1) ∧
    (((carry (nextColumns U L) (L - (((((finish + 2) + 1) + 1) + 1) + 1))) = 1) ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L ((((finish + 2) + 1) + 1) + 1)) = (carry (nextColumns (nextColumns U L) L) (L - (((((finish + 2) + 1) + 1) + 1) + 1)))) ∧
    ((carry (nextColumns (nextColumns U L) L) (L - (((((finish + 2) + 1) + 1) + 1) + 1))) ≤ 1)))))))))))) ∧
    ((((P ((((finish + 2) + 1) + 1) + 1)) = (0 + (9 * (carry P (W - ((((finish + 2) + 1) + 1) + 1)))))) ∧
    ((carry P (((((finish + 2) + 1) + 1) + 1) + 1)) = (carry P (W - ((((finish + 2) + 1) + 1) + 1))))) ∧
    (∃ literalQ6_28, ((((((finish + 2) + 1) + 1) + 1) ≤ literalQ6_28) ∧
    (((literalQ6_28 + 2) < W) ∧
    ((∀ literalQ6_29, ((((((finish + 2) + 1) + 1) + 1) ≤ literalQ6_29) →
    ((literalQ6_29 ≤ literalQ6_28) →
    ((literalQ6_29 < W) ∧
    (((((P literalQ6_29) = (0 + (9 * (carry P (W - literalQ6_29))))) ∧
    ((carry P (literalQ6_29 + 1)) = (carry P (W - literalQ6_29)))) ∨
    (((P literalQ6_29) = (9 + (9 * (carry P (W - literalQ6_29))))) ∧
    ((carry P (literalQ6_29 + 1)) = (carry P (W - literalQ6_29))))) ∧
    (((U literalQ6_29) = 9) ∧
    (((nextColumns U L literalQ6_29) = 9) ∧
    (((nextColumns (nextColumns U L) L literalQ6_29) = 0) ∧
    (((carry U literalQ6_29) = 0) ∧
    (((carry (nextColumns U L) literalQ6_29) = 1) ∧
    (((carry (nextColumns (nextColumns U L) L) literalQ6_29) = 0) ∧
    (((carry U (L - (literalQ6_29 + 1))) = 1) ∧
    (((carry (nextColumns U L) (L - (literalQ6_29 + 1))) = 1) ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L literalQ6_29) = (carry (nextColumns (nextColumns U L) L) (L - (literalQ6_29 + 1)))) ∧
    ((carry (nextColumns (nextColumns U L) L) (L - (literalQ6_29 + 1))) ≤ 1))))))))))))))) ∧
    ((∀ literalQ6_30, ((((((finish + 2) + 1) + 1) + 1) ≤ literalQ6_30) →
    ((literalQ6_30 < literalQ6_28) →
    ((((((P literalQ6_30) = (0 + (9 * (carry P (W - literalQ6_30))))) ∧
    ((carry P (literalQ6_30 + 1)) = (carry P (W - literalQ6_30)))) ∧
    (((P (literalQ6_30 + 1)) = (9 + (9 * (carry P (W - (literalQ6_30 + 1)))))) ∧
    ((carry P ((literalQ6_30 + 1) + 1)) = (carry P (W - (literalQ6_30 + 1)))))) ∨
    ((((P literalQ6_30) = (9 + (9 * (carry P (W - literalQ6_30))))) ∧
    ((carry P (literalQ6_30 + 1)) = (carry P (W - literalQ6_30)))) ∧
    (((P (literalQ6_30 + 1)) = (0 + (9 * (carry P (W - (literalQ6_30 + 1)))))) ∧
    ((carry P ((literalQ6_30 + 1) + 1)) = (carry P (W - (literalQ6_30 + 1))))))) ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L literalQ6_30) = 0))))) ∧
    ((((P literalQ6_28) = (9 + (9 * (carry P (W - literalQ6_28))))) ∧
    ((carry P (literalQ6_28 + 1)) = (carry P (W - literalQ6_28)))) ∧
    (((((literalQ6_28 + 1) + 1) < W) ∧
    (∃ literalQ6_31, ((5 ≤ literalQ6_31) ∧
    ((literalQ6_31 ≤ 9) ∧
    ((((P (literalQ6_28 + 1)) = (literalQ6_31 + (9 * (carry P (W - (literalQ6_28 + 1)))))) ∧
    ((carry P ((literalQ6_28 + 1) + 1)) = (carry P (W - (literalQ6_28 + 1))))) ∧
    (((U (literalQ6_28 + 1)) = (9 + literalQ6_31)) ∧
    (((carry U (literalQ6_28 + 1)) = 0) ∧
    (((carry (nextColumns U L) (literalQ6_28 + 1)) = 1) ∧
    (((carry (nextColumns (nextColumns U L) L) (literalQ6_28 + 1)) = 0) ∧
    (((carry U (L - (literalQ6_28 + 1))) = 1) ∧
    (((carry (nextColumns U L) (L - (literalQ6_28 + 1))) = 1) ∧
    (((carry U (L - ((literalQ6_28 + 1) + 1))) ≤ 1) ∧
    (((carry (nextColumns U L) (L - ((literalQ6_28 + 1) + 1))) ≤ 1) ∧
    (((carry (nextColumns (nextColumns U L) L) (L - ((literalQ6_28 + 1) + 1))) ≤ 1) ∧
    ((((nextColumns U L (literalQ6_28 + 1)) + 20) = ((2 * (U (literalQ6_28 + 1))) + (carry U (L - ((literalQ6_28 + 1) + 1))))) ∧
    (((nextColumns (nextColumns U L) L (literalQ6_28 + 1)) = ((((nextColumns U L (literalQ6_28 + 1)) + 1) % 10) + (((nextColumns U L (literalQ6_28 + 1)) + (carry (nextColumns U L) (L - ((literalQ6_28 + 1) + 1)))) % 10))) ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L (literalQ6_28 + 1)) = (((nextColumns (nextColumns U L) L (literalQ6_28 + 1)) % 10) + (((nextColumns (nextColumns U L) L (literalQ6_28 + 1)) + (carry (nextColumns (nextColumns U L) L) (L - ((literalQ6_28 + 1) + 1)))) % 10))) ∧
    (((((U (literalQ6_28 + 1)) + (carry U (L - ((literalQ6_28 + 1) + 1)))) / 10) = 1) ∧
    ((((nextColumns U L (literalQ6_28 + 1)) + (carry (nextColumns U L) (L - ((literalQ6_28 + 1) + 1)))) / 10) = 1))))))))))))))))))) ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L literalQ6_28) = (((nextColumns (nextColumns U L) L (literalQ6_28 + 1)) + (carry (nextColumns (nextColumns U L) L) (L - ((literalQ6_28 + 1) + 1)))) / 10)))))))))))) ∨
    ((((((((finish + 2) + 1) + 1) + 1) + 1) < W) ∧
    (∃ literalQ6_32, ((5 ≤ literalQ6_32) ∧
    ((literalQ6_32 ≤ 9) ∧
    ((((P ((((finish + 2) + 1) + 1) + 1)) = (literalQ6_32 + (9 * (carry P (W - ((((finish + 2) + 1) + 1) + 1)))))) ∧
    ((carry P (((((finish + 2) + 1) + 1) + 1) + 1)) = (carry P (W - ((((finish + 2) + 1) + 1) + 1))))) ∧
    (((U ((((finish + 2) + 1) + 1) + 1)) = (9 + literalQ6_32)) ∧
    (((carry U ((((finish + 2) + 1) + 1) + 1)) = 0) ∧
    (((carry (nextColumns U L) ((((finish + 2) + 1) + 1) + 1)) = 1) ∧
    (((carry (nextColumns (nextColumns U L) L) ((((finish + 2) + 1) + 1) + 1)) = 0) ∧
    (((carry U (L - ((((finish + 2) + 1) + 1) + 1))) = 1) ∧
    (((carry (nextColumns U L) (L - ((((finish + 2) + 1) + 1) + 1))) = 1) ∧
    (((carry U (L - (((((finish + 2) + 1) + 1) + 1) + 1))) ≤ 1) ∧
    (((carry (nextColumns U L) (L - (((((finish + 2) + 1) + 1) + 1) + 1))) ≤ 1) ∧
    (((carry (nextColumns (nextColumns U L) L) (L - (((((finish + 2) + 1) + 1) + 1) + 1))) ≤ 1) ∧
    ((((nextColumns U L ((((finish + 2) + 1) + 1) + 1)) + 20) = ((2 * (U ((((finish + 2) + 1) + 1) + 1))) + (carry U (L - (((((finish + 2) + 1) + 1) + 1) + 1))))) ∧
    (((nextColumns (nextColumns U L) L ((((finish + 2) + 1) + 1) + 1)) = ((((nextColumns U L ((((finish + 2) + 1) + 1) + 1)) + 1) % 10) + (((nextColumns U L ((((finish + 2) + 1) + 1) + 1)) + (carry (nextColumns U L) (L - (((((finish + 2) + 1) + 1) + 1) + 1)))) % 10))) ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L ((((finish + 2) + 1) + 1) + 1)) = (((nextColumns (nextColumns U L) L ((((finish + 2) + 1) + 1) + 1)) % 10) + (((nextColumns (nextColumns U L) L ((((finish + 2) + 1) + 1) + 1)) + (carry (nextColumns (nextColumns U L) L) (L - (((((finish + 2) + 1) + 1) + 1) + 1)))) % 10))) ∧
    (((((U ((((finish + 2) + 1) + 1) + 1)) + (carry U (L - (((((finish + 2) + 1) + 1) + 1) + 1)))) / 10) = 1) ∧
    ((((nextColumns U L ((((finish + 2) + 1) + 1) + 1)) + (carry (nextColumns U L) (L - (((((finish + 2) + 1) + 1) + 1) + 1)))) / 10) = 1))))))))))))))))))) ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L (((finish + 2) + 1) + 1)) = (1 + (((nextColumns (nextColumns U L) L ((((finish + 2) + 1) + 1) + 1)) + (carry (nextColumns (nextColumns U L) L) (L - (((((finish + 2) + 1) + 1) + 1) + 1)))) / 10))))))))))))) ∨
    (((U ((finish + 2) + 1)) = 6) ∧
    (((nextColumns U L ((finish + 2) + 1)) = 14) ∧
    (((nextColumns (nextColumns U L) L ((finish + 2) + 1)) = 9) ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) = 9) ∧
    (((carry U (L - (((finish + 2) + 1) + 1))) = 1) ∧
    (((carry (nextColumns U L) (L - (((finish + 2) + 1) + 1))) = 0) ∧
    (((carry (nextColumns (nextColumns U L) L) (L - (((finish + 2) + 1) + 1))) = 1) ∧
    ((((((finish + 2) + 1) + 1) + 1) < W) ∧
    ((((P (((finish + 2) + 1) + 1)) = (9 + (9 * (carry P (W - (((finish + 2) + 1) + 1)))))) ∧
    ((carry P ((((finish + 2) + 1) + 1) + 1)) = (carry P (W - (((finish + 2) + 1) + 1))))) ∧
    (((U (((finish + 2) + 1) + 1)) = 9) ∧
    (((nextColumns U L (((finish + 2) + 1) + 1)) = 9) ∧
    (((nextColumns (nextColumns U L) L (((finish + 2) + 1) + 1)) = 9) ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L (((finish + 2) + 1) + 1)) = 9) ∧
    (((carry U (((finish + 2) + 1) + 1)) = 0) ∧
    (((carry (nextColumns U L) (((finish + 2) + 1) + 1)) = 1) ∧
    (((carry (nextColumns (nextColumns U L) L) (((finish + 2) + 1) + 1)) = 0) ∧
    (((carry U (L - ((((finish + 2) + 1) + 1) + 1))) = 1) ∧
    (((carry (nextColumns U L) (L - ((((finish + 2) + 1) + 1) + 1))) = 0) ∧
    ((carry (nextColumns (nextColumns U L) L) (L - ((((finish + 2) + 1) + 1) + 1))) = 1))))))))))))))))))))))))))))))))))))))))))))))) ∧
    ((base = 9) →
    (((U (finish + 2)) = 15) →
    (((nextColumns (nextColumns (nextColumns U L) L) L (finish + 2)) = 6) →
    ((((carry (nextColumns (nextColumns (nextColumns U L) L) L) ((finish + 2) + 1)) = 0) ∧
    (((carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((finish + 2) + 1)) = 1) ∧
    (((carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L + 1)) ((finish + 2) + 1)) = 0) ∧
    (((nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L ((finish + 2) + 1)) = (((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) % 10) + ((6 + (((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) + (carry (nextColumns (nextColumns (nextColumns U L) L) L) (L - (((finish + 2) + 1) + 1)))) / 10)) % 10))) ∧
    ((((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) ≠ 1) ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) ≠ 2) ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) ≠ 6) ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) ≠ 7) ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) ≠ 10) ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) ≠ 11) ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) ≠ 15) ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) ≠ 16)))))))) ∧
    ((((nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L ((finish + 2) + 1)) ≠ 7) ∧
    (((nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L ((finish + 2) + 1)) ≠ 8) ∧
    (((nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L ((finish + 2) + 1)) ≠ 12) ∧
    ((nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L ((finish + 2) + 1)) ≠ 13)))) ∧
    ((((nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L ((finish + 2) + 1)) = 9) ∨
    ((nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L ((finish + 2) + 1)) = 14)) →
    (((carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L + 1) - (((finish + 2) + 1) + 1))) = 1) ∨
    (((nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L + 1) ((finish + 2) + 1)) = 9) ∧
    ((carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L + 1)) ((L + 1) - (((finish + 2) + 1) + 1))) = 1)))))))))) ∧
    ((((U ((finish + 2) + 1)) = 7) →
    (((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) = 3) ∨
    (((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) = 4) ∨
    (((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) = 5) ∨
    (((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) = 8) ∨
    ((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) = 9)))))) ∧
    (((U ((finish + 2) + 1)) = 8) →
    (((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) = 12) ∨
    (((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) = 13) ∨
    (((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) = 14) ∨
    ((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) = 17))))))))))) ∧
    ((base = 9) →
    (((U (finish + 2)) = 15) →
    (((nextColumns (nextColumns (nextColumns U L) L) L (finish + 2)) = 6) →
    (((((carry (nextColumns (nextColumns (nextColumns U L) L) L) ((finish + 2) + 1)) = 0) ∧
    (((carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((finish + 2) + 1)) = 1) ∧
    (((carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L + 1)) ((finish + 2) + 1)) = 0) ∧
    (((nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L ((finish + 2) + 1)) = (((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) % 10) + ((6 + (((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) + (carry (nextColumns (nextColumns (nextColumns U L) L) L) (L - (((finish + 2) + 1) + 1)))) / 10)) % 10))) ∧
    ((((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) ≠ 1) ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) ≠ 2) ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) ≠ 6) ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) ≠ 7) ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) ≠ 10) ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) ≠ 11) ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) ≠ 15) ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) ≠ 16)))))))) ∧
    ((((nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L ((finish + 2) + 1)) ≠ 7) ∧
    (((nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L ((finish + 2) + 1)) ≠ 8) ∧
    (((nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L ((finish + 2) + 1)) ≠ 12) ∧
    ((nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L ((finish + 2) + 1)) ≠ 13)))) ∧
    ((((nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L ((finish + 2) + 1)) = 9) ∨
    ((nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L ((finish + 2) + 1)) = 14)) →
    (((carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L + 1) - (((finish + 2) + 1) + 1))) = 1) ∨
    (((nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L + 1) ((finish + 2) + 1)) = 9) ∧
    ((carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L + 1)) ((L + 1) - (((finish + 2) + 1) + 1))) = 1)))))))))) ∧
    ((((U ((finish + 2) + 1)) = 7) →
    (((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) = 3) ∨
    (((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) = 4) ∨
    (((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) = 5) ∨
    (((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) = 8) ∨
    ((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) = 9)))))) ∧
    (((U ((finish + 2) + 1)) = 8) →
    (((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) = 12) ∨
    (((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) = 13) ∨
    (((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) = 14) ∨
    ((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) = 17))))))) ∧
    ((((U ((finish + 2) + 1)) = 7) →
    (((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) = 3) ∨
    (((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) = 4) ∨
    (((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) = 5) ∨
    ((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) = 8))))) ∧
    (((U ((finish + 2) + 1)) = 8) →
    (((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) = 12) ∨
    (((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) = 13) ∨
    ((nextColumns (nextColumns (nextColumns U L) L) L ((finish + 2) + 1)) = 14))))))))))) :=
  same_low111_one_q_four_fifteen_six_positive_filter
    P U W L i hP hU hT hR hQ hB hLW hGrowP hPU hP0 hcU hcT hcR hcQ hcB hcC hsmall hFuture hExit hOne hHigh

#check literal_same_low111_one_q_four_fifteen_six_positive_filter
#print axioms literal_same_low111_one_q_four_fifteen_six_positive_filter

end P196.Research.OneEightLow111Q4FifteenSixPositiveFilterLiteralAudit

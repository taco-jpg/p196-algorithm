import OneEightLow111SeventeenPositiveFilteredReturn

namespace P196.Research.OneEightLow111SeventeenPositiveFilteredReturnLiteralAudit
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

theorem literal_same_seventeen_positive_filtered_return
    (A P U : Nat → Nat) (V W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s, s<W+1 → nextColumns P W s=U s)
    (hP0 : P 0=10)
    (hcU : carry U L=0)
    (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (hReturn : (∃ finish base, (i+2<finish ∧ finish+1<W ∧ finish<V ∧
    (base=4 ∨ base=7 ∨ base=8) ∧
    (P finish = base + 9 * carry P (W - finish) ∧
  carry P (finish + 1) = carry P (W - finish)) ∧ P finish=base ∧
    carry P (finish+1)=0 ∧ carry P (W-finish)=0 ∧
    U finish=base+10 ∧
    (U finish=14 ∨ U finish=17 ∨ U finish=18) ∧
    (
  (U finish=9 ∨ U finish=14 ∨ U finish=17 ∨ U finish=18) ∧
  carry U finish=0 ∧ carry (nextColumns U L) finish=0 ∧
  carry (nextColumns (nextColumns U L) L) finish=0 ∧
  carry U (L-finish)=1 ∧ carry (nextColumns U L) (L-finish)=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-finish)=1 ∧
  nextColumns U L finish=U finish%10+(U finish+carry U (L-(finish+1)))%10 ∧
  nextColumns (nextColumns U L) L finish=
    nextColumns U L finish%10+
      (nextColumns U L finish+carry (nextColumns U L) (L-(finish+1)))%10 ∧
  nextColumns (nextColumns (nextColumns U L) L) L finish=
    nextColumns (nextColumns U L) L finish%10+
      (nextColumns (nextColumns U L) L finish+
        carry (nextColumns (nextColumns U L) L) (L-(finish+1)))%10 ∧
  ((U finish=9 ∨ U finish=14) →
    nextColumns U L finish=9 ∧ nextColumns (nextColumns U L) L finish=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L finish=9 ∧
    carry U (L-(finish+1))=1 ∧ carry (nextColumns U L) (L-(finish+1))=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(finish+1))=1)) ∧ ((∃ base, base ≤ 9 ∧ (A finish = base + 9 * carry A (V - finish) ∧
  carry A (finish + 1) = carry A (V - finish))) ∨ (A finish = 9 ∧ carry A (finish + 1) = 1 ∧ carry A (V - finish) = 0) ∨ (A finish = 9 ∧ carry A (finish + 1) = 0 ∧ carry A (V - finish) = 1)) ∧
    (
  carry (nextColumns (nextColumns (nextColumns U L) L) L) finish=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-finish)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L finish=((nextColumns (nextColumns (nextColumns U L) L) L) finish+1)%10+(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))))%10 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) finish=0 ∧
  ((finish=(i+2)+1 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) finish=1) ∨
   ((i+2)+1<finish ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) finish=1-(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))) ∧
      (nextColumns (nextColumns (nextColumns U L) L) L) finish≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) finish≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) finish≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) finish≠17)) ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) finish=9 → (
  (nextColumns (nextColumns (nextColumns U L) L) L) finish=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) finish=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-finish)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L finish=(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))))%10 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) finish=0 ∧
  ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2)))=0 → carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) finish=1)))) ∧
    (i+1<finish ∧ finish<W ∧ base≤8 ∧
      (P finish = base + 9 * carry P (W - finish) ∧
  carry P (finish + 1) = carry P (W - finish)) ∧ U finish=base+10 ∧
      (∀ s, i+1≤s → s<finish →
        (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ (i+1<s → U s=9))) ∧
    (∀ s, i+2≤s → s<finish →
      (
  s+1<W ∧ (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ (
  U s=9 ∧ nextColumns U L s=9 ∧
  nextColumns (nextColumns U L) L s=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L s=9 ∧
  carry U s=0 ∧ carry (nextColumns U L) s=0 ∧
  carry (nextColumns (nextColumns U L) L) s=0 ∧
  carry U (L-(s+1))=1 ∧ carry (nextColumns U L) (L-(s+1))=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-(s+1))=1)) ∧ ((∃ base, base ≤ 9 ∧ (A s = base + 9 * carry A (V - s) ∧
  carry A (s + 1) = carry A (V - s))) ∨ (A s = 9 ∧ carry A (s + 1) = 1 ∧ carry A (V - s) = 0) ∨ (A s = 9 ∧ carry A (s + 1) = 0 ∧ carry A (V - s) = 1)) ∧
      (i+2<s →
        (
  (nextColumns (nextColumns (nextColumns U L) L) L) s=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) s=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-s)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L s=(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))))%10 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) s=0 ∧
  ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2)))=0 → carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) s=1))))) ∧
    (
  (nextColumns (nextColumns (nextColumns U L) L) L finish≠3 ∧
    nextColumns (nextColumns (nextColumns U L) L) L finish≠8 ∧
    nextColumns (nextColumns (nextColumns U L) L) L finish≠12 ∧
    nextColumns (nextColumns (nextColumns U L) L) L finish≠17) ∧
  (
  (U finish=17 →
    ¬(carry U (L-(finish+1))=0 ∧ carry (nextColumns U L) (L-(finish+1))=0 ∧
      carry (nextColumns (nextColumns U L) L) (L-(finish+1))=1) ∧
    ¬(carry U (L-(finish+1))=1 ∧ carry (nextColumns U L) (L-(finish+1))=1 ∧
      carry (nextColumns (nextColumns U L) L) (L-(finish+1))=1)) ∧
  (U finish=18 →
    ¬(carry U (L-(finish+1))=1 ∧ carry (nextColumns U L) (L-(finish+1))=0 ∧
      carry (nextColumns (nextColumns U L) L) (L-(finish+1))=0)))))) :
    ∃ finish base, ((i+2<finish ∧ finish+1<W ∧ finish<V ∧
    (base=4 ∨ base=7 ∨ base=8) ∧
    (P finish = base + 9 * carry P (W - finish) ∧
  carry P (finish + 1) = carry P (W - finish)) ∧ P finish=base ∧
    carry P (finish+1)=0 ∧ carry P (W-finish)=0 ∧
    U finish=base+10 ∧
    (U finish=14 ∨ U finish=17 ∨ U finish=18) ∧
    (
  (U finish=9 ∨ U finish=14 ∨ U finish=17 ∨ U finish=18) ∧
  carry U finish=0 ∧ carry (nextColumns U L) finish=0 ∧
  carry (nextColumns (nextColumns U L) L) finish=0 ∧
  carry U (L-finish)=1 ∧ carry (nextColumns U L) (L-finish)=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-finish)=1 ∧
  nextColumns U L finish=U finish%10+(U finish+carry U (L-(finish+1)))%10 ∧
  nextColumns (nextColumns U L) L finish=
    nextColumns U L finish%10+
      (nextColumns U L finish+carry (nextColumns U L) (L-(finish+1)))%10 ∧
  nextColumns (nextColumns (nextColumns U L) L) L finish=
    nextColumns (nextColumns U L) L finish%10+
      (nextColumns (nextColumns U L) L finish+
        carry (nextColumns (nextColumns U L) L) (L-(finish+1)))%10 ∧
  ((U finish=9 ∨ U finish=14) →
    nextColumns U L finish=9 ∧ nextColumns (nextColumns U L) L finish=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L finish=9 ∧
    carry U (L-(finish+1))=1 ∧ carry (nextColumns U L) (L-(finish+1))=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(finish+1))=1)) ∧ ((∃ base, base ≤ 9 ∧ (A finish = base + 9 * carry A (V - finish) ∧
  carry A (finish + 1) = carry A (V - finish))) ∨ (A finish = 9 ∧ carry A (finish + 1) = 1 ∧ carry A (V - finish) = 0) ∨ (A finish = 9 ∧ carry A (finish + 1) = 0 ∧ carry A (V - finish) = 1)) ∧
    (
  carry (nextColumns (nextColumns (nextColumns U L) L) L) finish=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-finish)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L finish=((nextColumns (nextColumns (nextColumns U L) L) L) finish+1)%10+(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))))%10 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) finish=0 ∧
  ((finish=(i+2)+1 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) finish=1) ∨
   ((i+2)+1<finish ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) finish=1-(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))) ∧
      (nextColumns (nextColumns (nextColumns U L) L) L) finish≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) finish≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) finish≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) finish≠17)) ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) finish=9 → (
  (nextColumns (nextColumns (nextColumns U L) L) L) finish=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) finish=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-finish)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L finish=(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))))%10 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) finish=0 ∧
  ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2)))=0 → carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) finish=1)))) ∧
    (i+1<finish ∧ finish<W ∧ base≤8 ∧
      (P finish = base + 9 * carry P (W - finish) ∧
  carry P (finish + 1) = carry P (W - finish)) ∧ U finish=base+10 ∧
      (∀ s, i+1≤s → s<finish →
        (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ (i+1<s → U s=9))) ∧
    (∀ s, i+2≤s → s<finish →
      (
  s+1<W ∧ (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ (
  U s=9 ∧ nextColumns U L s=9 ∧
  nextColumns (nextColumns U L) L s=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L s=9 ∧
  carry U s=0 ∧ carry (nextColumns U L) s=0 ∧
  carry (nextColumns (nextColumns U L) L) s=0 ∧
  carry U (L-(s+1))=1 ∧ carry (nextColumns U L) (L-(s+1))=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-(s+1))=1)) ∧ ((∃ base, base ≤ 9 ∧ (A s = base + 9 * carry A (V - s) ∧
  carry A (s + 1) = carry A (V - s))) ∨ (A s = 9 ∧ carry A (s + 1) = 1 ∧ carry A (V - s) = 0) ∨ (A s = 9 ∧ carry A (s + 1) = 0 ∧ carry A (V - s) = 1)) ∧
      (i+2<s →
        (
  (nextColumns (nextColumns (nextColumns U L) L) L) s=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) s=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-s)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L s=(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))))%10 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) s=0 ∧
  ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2)))=0 → carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) s=1))))) ∧
    (
  (nextColumns (nextColumns (nextColumns U L) L) L finish≠3 ∧
    nextColumns (nextColumns (nextColumns U L) L) L finish≠8 ∧
    nextColumns (nextColumns (nextColumns U L) L) L finish≠12 ∧
    nextColumns (nextColumns (nextColumns U L) L) L finish≠17) ∧
  (
  (U finish=17 →
    ¬(carry U (L-(finish+1))=0 ∧ carry (nextColumns U L) (L-(finish+1))=0 ∧
      carry (nextColumns (nextColumns U L) L) (L-(finish+1))=1) ∧
    ¬(carry U (L-(finish+1))=1 ∧ carry (nextColumns U L) (L-(finish+1))=1 ∧
      carry (nextColumns (nextColumns U L) L) (L-(finish+1))=1)) ∧
  (U finish=18 →
    ¬(carry U (L-(finish+1))=1 ∧ carry (nextColumns U L) (L-(finish+1))=0 ∧
      carry (nextColumns (nextColumns U L) L) (L-(finish+1))=0))))) ∧
      (U finish=17 → ((finish+1<W ∧ U (finish+1)≤16 ∧
  ((∃ nextBase, nextBase≤9 ∧ (P (finish+1) = nextBase + 9 * carry P (W - (finish+1)) ∧
      carry P ((finish+1) + 1) = carry P (W - (finish+1))) ∧
      U (finish+1)=7+nextBase) ∨
   (nextColumns U L finish=14 ∧
    nextColumns (nextColumns U L) L finish=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L finish=9 ∧
    (P (finish+1) = 9 ∧ carry P ((finish+1) + 1) = 1 ∧ carry P (W - (finish+1)) = 0) ∧ U (finish+1)=6 ∧
    (∃ laterExit laterBase, (finish+1)<laterExit ∧ laterExit<W ∧ laterBase≤8 ∧
      (P laterExit = laterBase + 9 * carry P (W - laterExit) ∧
      carry P (laterExit + 1) = carry P (W - laterExit)) ∧ U laterExit=laterBase+10 ∧
      (∀ s, (finish+1)≤s → s<laterExit →
        (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ ((finish+1)<s → U s=9)))))) ∧
    ((P (finish+1) = 9 ∧ carry P ((finish+1) + 1) = 1 ∧ carry P (W - (finish+1)) = 0) → (∃ positiveExit positiveBase, ((finish+1)<positiveExit ∧ positiveExit<W ∧ positiveBase≤8 ∧
      (P positiveExit = positiveBase + 9 * carry P (W - positiveExit) ∧ carry P (positiveExit + 1) = carry P (W - positiveExit)) ∧ U positiveExit=positiveBase+10 ∧
      (∀ s, (finish+1)≤s → s<positiveExit →
        (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ ((finish+1)<s → U s=9))) ∧
    2≤positiveBase ∧ positiveExit+1<W ∧
    (∀ n, (finish+1)+1≤n → n≤positiveExit → (carry U n=0 ∧ carry (nextColumns U L) n=1 ∧
    (carry (nextColumns U L) (L-n)=1 ∨
      (carry (nextColumns U L) (L-n)=0 ∧
       carry (nextColumns (nextColumns U L) L) n=0 ∧
       carry (nextColumns (nextColumns U L) L) (L-n)=1)))))))) :=
  P196.Research.OneEightLow111SeventeenPositiveFilteredReturn.same_seventeen_positive_filtered_return
    A P U V W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR hReturn

#check literal_same_seventeen_positive_filtered_return
#print axioms literal_same_seventeen_positive_filtered_return
end P196.Research.OneEightLow111SeventeenPositiveFilteredReturnLiteralAudit

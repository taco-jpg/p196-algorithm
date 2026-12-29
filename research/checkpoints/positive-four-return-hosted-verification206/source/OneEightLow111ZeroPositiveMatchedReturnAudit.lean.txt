import OneEightLow111ZeroPositiveMatchedReturn

namespace P196.Research.OneEightLow111ZeroPositiveMatchedReturnLiteral
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.OneTenEightSeventeenNinePhase
open P196.Research.OneTenEightSeventeenFullPhase
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ActualAncestorPhaseClosure
open P196.Research.EightSeventeenExitPorts
open P196.Research.EightSeventeenFourteenMatchedReturn
open P196.Research.OneEightLow111Corridor
open P196.Research.OneEightLow111LowerReturn
open P196.Research.HeadTenTransientPositiveReturn
open P196.Research.HeadTenTransientReflectedCarries
open P196.Research.OneEightLow111ZeroNineFutureEntry
open P196.Research.OneEightLow111ZeroPositiveMatchedReturn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

theorem literal_same_canonical_nine_future_complete_step (q : Nat → Nat) (L i b : Nat)
    (hq : Admissible L q) (hB : Admissible (L+1) (nextColumns q L))
    (hi : i+1<L) (hg : carry q L=1)
    (hB0 : carry (nextColumns q L) (L+1)=0)
    (hC0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hsmall : ∀ j, j<L+1 →
      nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) j≤9)
    (hb : b≤1) (hqi : q i=9) (hql : carry q i=1)
    (hqh : carry q (L-i)=b) (hBi : nextColumns q L i=(9+b)%10)
    (hBl : carry (nextColumns q L) i=0)
    (hCl : b=0 → carry (nextColumns (nextColumns q L) (L+1)) i=1) :
    (q (i+1)≠3 ∧ q (i+1)≠8 ∧ q (i+1)≠12 ∧ q (i+1)≠17 ∧
    (q (i+1)=9 →
      carry q (i+1)=1 ∧ carry q (L-(i+1))=b ∧
      nextColumns q L (i+1)=(9+b)%10 ∧ carry (nextColumns q L) (i+1)=0 ∧
      carry (nextColumns (nextColumns q L) (L+1)) (i+1)=1-b)) ∧
    carry q (i+1)=1 ∧ carry q (L-(i+1))=b ∧
    nextColumns q L (i+1)=(q (i+1)+1)%10+(9+b)%10 ∧
    carry (nextColumns q L) (i+1)=0 ∧
    carry (nextColumns (nextColumns q L) (L+1)) (i+1)=1-b := by
  exact P196.Research.OneEightLow111ZeroPositiveMatchedReturn.same_canonical_nine_future_complete_step
    q L i b hq hB hi hg hB0 hC0 hsmall hb hqi hql hqh hBi hBl hCl

theorem literal_same_lower_nine_triple_transition
    (U : Nat → Nat) (L i : Nat)
    (hU : Admissible L U) (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hi : i+1<L) (hcU : carry U L=0)
    (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (state : (U i=9 ∧ nextColumns U L i=9 ∧
  nextColumns (nextColumns U L) L i=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L i=9 ∧
  carry U i=0 ∧ carry (nextColumns U L) i=0 ∧
  carry (nextColumns (nextColumns U L) L) i=0 ∧
  carry U (L-(i+1))=1 ∧ carry (nextColumns U L) (L-(i+1))=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-(i+1))=1)) : ((U (i+1)=9 ∨ U (i+1)=14 ∨ U (i+1)=17 ∨ U (i+1)=18) ∧
  carry U (i+1)=0 ∧ carry (nextColumns U L) (i+1)=0 ∧
  carry (nextColumns (nextColumns U L) L) (i+1)=0 ∧
  carry U (L-(i+1))=1 ∧ carry (nextColumns U L) (L-(i+1))=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-(i+1))=1 ∧
  nextColumns U L (i+1)=U (i+1)%10+(U (i+1)+carry U (L-((i+1)+1)))%10 ∧
  nextColumns (nextColumns U L) L (i+1)=
    nextColumns U L (i+1)%10+
      (nextColumns U L (i+1)+carry (nextColumns U L) (L-((i+1)+1)))%10 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (i+1)=
    nextColumns (nextColumns U L) L (i+1)%10+
      (nextColumns (nextColumns U L) L (i+1)+
        carry (nextColumns (nextColumns U L) L) (L-((i+1)+1)))%10 ∧
  ((U (i+1)=9 ∨ U (i+1)=14) →
    nextColumns U L (i+1)=9 ∧ nextColumns (nextColumns U L) L (i+1)=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L (i+1)=9 ∧
    carry U (L-((i+1)+1))=1 ∧ carry (nextColumns U L) (L-((i+1)+1))=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-((i+1)+1))=1)) := by
  exact P196.Research.OneEightLow111ZeroPositiveMatchedReturn.same_lower_nine_triple_transition
    U L i hU hT hR hi hcU hcT hcR state

theorem literal_same_lower_nine_first_positive_matched_return
    (A P U : Nat → Nat)
    (V W L i : Nat)
    (hA : Admissible V A)
    (hP : Admissible W P)
    (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hQ : Admissible L (nextColumns (nextColumns (nextColumns U L) L) L))
    (hB : Admissible (L+1)
      (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L))
    (hWV : W=V+1)
    (hLW : L=W+1)
    (hGrowA : carry A V=1)
    (hGrowP : carry P W=1)
    (hAP : ∀ k, k<V+1 → nextColumns A V k=P k)
    (hPU : ∀ k, k<W+1 → nextColumns P W k=U k)
    (hP0 : P 0=10)
    (hcU : carry U L=0)
    (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (hcQ : carry (nextColumns (nextColumns (nextColumns U L) L) L) L=1)
    (hcB : carry
      (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)=0)
    (hcC : carry
      (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (L+1)=0)
    (hsmall : ∀ k, k<L+1 →
      nextColumns
        (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (L+1) k≤9)
    (hPhase : ((∃ base, base ≤ 9 ∧ (A (i+2) = base + 9 * carry A (V - (i+2)) ∧
  carry A ((i+2) + 1) = carry A (V - (i+2)))) ∨ (A (i+2) = 9 ∧ carry A ((i+2) + 1) = 1 ∧ carry A (V - (i+2)) = 0) ∨ (A (i+2) = 9 ∧ carry A ((i+2) + 1) = 0 ∧ carry A (V - (i+2)) = 1)))
    (hEntry : ((i+2)+1<W ∧ (P (i+2) = 9 ∧ carry P ((i+2) + 1) = 1 ∧ carry P (W - (i+2)) = 0) ∧
  U (i+2)=9 ∧ nextColumns U L (i+2)=9 ∧
  nextColumns (nextColumns U L) L (i+2)=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (i+2)=9 ∧
  carry U (i+2)=0 ∧ carry (nextColumns U L) (i+2)=0 ∧
  carry (nextColumns (nextColumns U L) L) (i+2)=0 ∧
  carry U (L-((i+2)+1))=1 ∧ carry (nextColumns U L) (L-((i+2)+1))=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-((i+2)+1))=1 ∧
  carry (nextColumns (nextColumns (nextColumns U L) L) L) (i+2)=1 ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (i+2)=
    4+carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2)) ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (i+2)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (i+2)=1))
    (hReturn : (∃ finish base, (i+1)<finish ∧ finish<W ∧ base≤8 ∧
    (P finish = base + 9 * carry P (W - finish) ∧
  carry P (finish + 1) = carry P (W - finish)) ∧ U finish=base+10 ∧
    (∀ s, (i+1)≤s → s<finish →
      (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ ((i+1)<s → U s=9)))) :
    (∃ finish base, i+2<finish ∧ finish+1<W ∧ finish<V ∧
    (base=4 ∨ base=7 ∨ base=8) ∧
    (P finish = base + 9 * carry P (W - finish) ∧
  carry P (finish + 1) = carry P (W - finish)) ∧ P finish=base ∧
    carry P (finish+1)=0 ∧ carry P (W-finish)=0 ∧
    U finish=base+10 ∧
    (U finish=14 ∨ U finish=17 ∨ U finish=18) ∧
    ((U finish=9 ∨ U finish=14 ∨ U finish=17 ∨ U finish=18) ∧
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
    (carry (nextColumns (nextColumns (nextColumns U L) L) L) finish=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-finish)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L finish=((nextColumns (nextColumns (nextColumns U L) L) L) finish+1)%10+(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))))%10 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) finish=0 ∧
  ((finish=(i+2)+1 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) finish=1) ∨
   ((i+2)+1<finish ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) finish=1-(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))) ∧
      (nextColumns (nextColumns (nextColumns U L) L) L) finish≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) finish≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) finish≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) finish≠17)) ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) finish=9 → ((nextColumns (nextColumns (nextColumns U L) L) L) finish=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) finish=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-finish)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L finish=(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))))%10 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) finish=0 ∧
  ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2)))=0 → carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) finish=1)))) ∧
    (i+1<finish ∧ finish<W ∧ base≤8 ∧
      (P finish = base + 9 * carry P (W - finish) ∧
  carry P (finish + 1) = carry P (W - finish)) ∧ U finish=base+10 ∧
      (∀ s, i+1≤s → s<finish →
        (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ (i+1<s → U s=9))) ∧
    (∀ s, i+2≤s → s<finish →
      (s+1<W ∧ (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ (U s=9 ∧ nextColumns U L s=9 ∧
  nextColumns (nextColumns U L) L s=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L s=9 ∧
  carry U s=0 ∧ carry (nextColumns U L) s=0 ∧
  carry (nextColumns (nextColumns U L) L) s=0 ∧
  carry U (L-(s+1))=1 ∧ carry (nextColumns U L) (L-(s+1))=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-(s+1))=1)) ∧ ((∃ base, base ≤ 9 ∧ (A s = base + 9 * carry A (V - s) ∧
  carry A (s + 1) = carry A (V - s))) ∨ (A s = 9 ∧ carry A (s + 1) = 1 ∧ carry A (V - s) = 0) ∨ (A s = 9 ∧ carry A (s + 1) = 0 ∧ carry A (V - s) = 1)) ∧
      (i+2<s →
        ((nextColumns (nextColumns (nextColumns U L) L) L) s=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) s=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-s)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L s=(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))))%10 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) s=0 ∧
  ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2)))=0 → carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) s=1))))) := by
  exact P196.Research.OneEightLow111ZeroPositiveMatchedReturn.same_lower_nine_first_positive_matched_return
    A P U V W L i hA hP hU hT hR hQ hB hWV hLW hGrowA hGrowP hAP hPU hP0 hcU hcT hcR hcQ hcB hcC hsmall hPhase hEntry hReturn

theorem literal_same_complete_phase_b_zero_positive_matched_return
    (A P U : Nat → Nat) (V W L i : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hQ : Admissible L (nextColumns (nextColumns (nextColumns U L) L) L))
    (hB : Admissible (L+1)
      (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L))
    (hWV : W=V+1) (hLW : L=W+1)
    (hGrowA : carry A V=1) (hGrowP : carry P W=1)
    (hAP : ∀ k, k<V+1 → nextColumns A V k=P k)
    (hPU : ∀ k, k<W+1 → nextColumns P W k=U k)
    (hP0 : P 0=10)
    (hcU : carry U L=0)
    (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (hcQ : carry (nextColumns (nextColumns (nextColumns U L) L) L) L=1)
    (hcB : carry
      (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)=0)
    (hcC : carry
      (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (L+1)=0)
    (hsmall : ∀ k, k<L+1 →
      nextColumns
        (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (L+1) k≤9)
    (hPhase : ((∃ base, base≤9 ∧ (A i=base+9*carry A (V-i) ∧ carry A (i+1)=carry A (V-i))) ∨
  (A i=9 ∧ carry A (i+1)=1 ∧ carry A (V-i)=0) ∨
  (A i=9 ∧ carry A (i+1)=0 ∧ carry A (V-i)=1)))
    (hBoundary : (i+1<W ∧
  ((P i=1 ∨ P i=10) ∨ (P i=8 ∨ P i=17)) ∧
  carry P (i+1)=P i/10 ∧ carry P (W-i)=P i/10 ∧
  carry U (i+1)=0 ∧
  carry (nextColumns U L) (i+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (i+1)=1 ∧
  carry U (L-(i+1))=1 ∧
  carry (nextColumns U L) (L-(i+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(i+1))=0))
    (hFuture : ((nextColumns (nextColumns (nextColumns U L) L) L) i=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) i=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (i+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (i+1)=0)) :
    ((((((((∃ j, i≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, i≤k → k≤j →
        (k+1<W ∧
  ((P k=1 ∨ P k=10) ∨ (P k=8 ∨ P k=17)) ∧
  carry P (k+1)=P k/10 ∧ carry P (W-k)=P k/10 ∧
  carry U (k+1)=0 ∧
  carry (nextColumns U L) (k+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (k+1)=1 ∧
  carry U (L-(k+1))=1 ∧
  carry (nextColumns U L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) ∧ ((∃ base, base≤9 ∧ (A k=base+9*carry A (V-k) ∧ carry A (k+1)=carry A (V-k))) ∨
  (A k=9 ∧ carry A (k+1)=1 ∧ carry A (V-k)=0) ∨
  (A k=9 ∧ carry A (k+1)=0 ∧ carry A (V-k)=1)) ∧
        ((nextColumns (nextColumns (nextColumns U L) L) L) k=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) k=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (k+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (k+1)=0) ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+1))) ∧
      (∀ k, i<k → k≤j → (U k=9 ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9)) ∧
      (∀ k, i≤k → k<j → ((((P k)=1 ∨ (P k)=10) ∧ ((P (k+1))=8 ∨ (P (k+1))=17)) ∨
  (((P k)=8 ∨ (P k)=17) ∧ ((P (k+1))=1 ∨ (P (k+1))=10)))) ∧
      ((∃ base, base≤9 ∧ (A (j+1)=base+9*carry A (V-(j+1)) ∧ carry A ((j+1)+1)=carry A (V-(j+1)))) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=1 ∧ carry A (V-(j+1))=0) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=0 ∧ carry A (V-(j+1))=1)) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11)) ∧
    (∃ j, i≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, i≤k → k≤j →
        (k+1<W ∧
  ((P k=1 ∨ P k=10) ∨ (P k=8 ∨ P k=17)) ∧
  carry P (k+1)=P k/10 ∧ carry P (W-k)=P k/10 ∧
  carry U (k+1)=0 ∧
  carry (nextColumns U L) (k+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (k+1)=1 ∧
  carry U (L-(k+1))=1 ∧
  carry (nextColumns U L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) ∧ ((∃ base, base≤9 ∧ (A k=base+9*carry A (V-k) ∧ carry A (k+1)=carry A (V-k))) ∨
  (A k=9 ∧ carry A (k+1)=1 ∧ carry A (V-k)=0) ∨
  (A k=9 ∧ carry A (k+1)=0 ∧ carry A (V-k)=1)) ∧
        ((nextColumns (nextColumns (nextColumns U L) L) L) k=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) k=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (k+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (k+1)=0) ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+1))) ∧
      (∀ k, i<k → k≤j → (U k=9 ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9)) ∧
      (∀ k, i≤k → k<j → ((((P k)=1 ∨ (P k)=10) ∧ ((P (k+1))=8 ∨ (P (k+1))=17)) ∨
  (((P k)=8 ∨ (P k)=17) ∧ ((P (k+1))=1 ∨ (P (k+1))=10)))) ∧
      ((∃ base, base≤9 ∧ (A (j+1)=base+9*carry A (V-(j+1)) ∧ carry A ((j+1)+1)=carry A (V-(j+1)))) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=1 ∧ carry A (V-(j+1))=0) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=0 ∧ carry A (V-(j+1))=1)) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11) ∧
      ((P j=8 ∨ P j=17) →
      (j+2<W ∧
    (U (j+1)=10 ∨ U (j+1)=11 ∨ U (j+1)=12 ∨ U (j+1)=14) ∧
    ((P (j+1)+8=U (j+1) ∧ carry P (W-(j+1))=0 ∧ carry P (j+2)=0) ∨
     (P (j+1)=U (j+1)+1 ∧ carry P (W-(j+1))=1 ∧ carry P (j+2)=1)) ∧
    carry U (L-(j+2))≤1 ∧
    carry (nextColumns U L) (L-(j+2))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+2))≤1 ∧
    (((U (j+1))=10 ∧ (nextColumns U L (j+1))=(carry U (L-(j+2))) ∧ (nextColumns (nextColumns U L) L (j+1))=1+2*(carry U (L-(j+2)))+(carry (nextColumns U L) (L-(j+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=3+4*(carry U (L-(j+2)))+2*(carry (nextColumns U L) (L-(j+2)))+(carry (nextColumns (nextColumns U L) L) (L-(j+2)))) ∨
  ((U (j+1))=11 ∧ (nextColumns U L (j+1))=2+(carry U (L-(j+2))) ∧ (nextColumns (nextColumns U L) L (j+1))=5+2*(carry U (L-(j+2)))+(carry (nextColumns U L) (L-(j+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=11+4*(carry U (L-(j+2)))+2*(carry (nextColumns U L) (L-(j+2)))+(carry (nextColumns (nextColumns U L) L) (L-(j+2)))) ∨
  ((U (j+1))=12 ∧ (nextColumns U L (j+1))=4 ∧ (nextColumns (nextColumns U L) L (j+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=9 ∧ (carry U (L-(j+2)))=0 ∧ (carry (nextColumns U L) (L-(j+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+2)))=0) ∨
  ((U (j+1))=14 ∧ (nextColumns U L (j+1))=9 ∧ (nextColumns (nextColumns U L) L (j+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=9 ∧ (carry U (L-(j+2)))=1 ∧ (carry (nextColumns U L) (L-(j+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+2)))=0)) ∧
    carry U (j+2)=1 ∧
    carry (nextColumns U L) (j+2)=(nextColumns U L (j+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+2)=
      (nextColumns (nextColumns U L) L (j+1)+1)/10)))) ∧
    (∃ j, i≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, i≤k → k≤j →
        (k+1<W ∧
  ((P k=1 ∨ P k=10) ∨ (P k=8 ∨ P k=17)) ∧
  carry P (k+1)=P k/10 ∧ carry P (W-k)=P k/10 ∧
  carry U (k+1)=0 ∧
  carry (nextColumns U L) (k+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (k+1)=1 ∧
  carry U (L-(k+1))=1 ∧
  carry (nextColumns U L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) ∧ ((∃ base, base≤9 ∧ (A k=base+9*carry A (V-k) ∧ carry A (k+1)=carry A (V-k))) ∨
  (A k=9 ∧ carry A (k+1)=1 ∧ carry A (V-k)=0) ∨
  (A k=9 ∧ carry A (k+1)=0 ∧ carry A (V-k)=1)) ∧
        ((nextColumns (nextColumns (nextColumns U L) L) L) k=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) k=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (k+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (k+1)=0) ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+1))) ∧
      (∀ k, i<k → k≤j → (U k=9 ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9)) ∧
      (∀ k, i≤k → k<j → ((((P k)=1 ∨ (P k)=10) ∧ ((P (k+1))=8 ∨ (P (k+1))=17)) ∨
  (((P k)=8 ∨ (P k)=17) ∧ ((P (k+1))=1 ∨ (P (k+1))=10)))) ∧
      ((∃ base, base≤9 ∧ (A (j+1)=base+9*carry A (V-(j+1)) ∧ carry A ((j+1)+1)=carry A (V-(j+1)))) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=1 ∧ carry A (V-(j+1))=0) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=0 ∧ carry A (V-(j+1))=1)) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11) ∧
      ((P j=8 ∨ P j=17) →
      (j+2<W ∧
    (U (j+1)=10 ∨ U (j+1)=11 ∨ U (j+1)=12 ∨ U (j+1)=14) ∧
    ((P (j+1)+8=U (j+1) ∧ carry P (W-(j+1))=0 ∧ carry P (j+2)=0) ∨
     (P (j+1)=U (j+1)+1 ∧ carry P (W-(j+1))=1 ∧ carry P (j+2)=1)) ∧
    carry U (L-(j+2))≤1 ∧
    carry (nextColumns U L) (L-(j+2))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+2))≤1 ∧
    (((U (j+1))=10 ∧ (nextColumns U L (j+1))=(carry U (L-(j+2))) ∧ (nextColumns (nextColumns U L) L (j+1))=1+2*(carry U (L-(j+2)))+(carry (nextColumns U L) (L-(j+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=3+4*(carry U (L-(j+2)))+2*(carry (nextColumns U L) (L-(j+2)))+(carry (nextColumns (nextColumns U L) L) (L-(j+2)))) ∨
  ((U (j+1))=11 ∧ (nextColumns U L (j+1))=2+(carry U (L-(j+2))) ∧ (nextColumns (nextColumns U L) L (j+1))=5+2*(carry U (L-(j+2)))+(carry (nextColumns U L) (L-(j+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=11+4*(carry U (L-(j+2)))+2*(carry (nextColumns U L) (L-(j+2)))+(carry (nextColumns (nextColumns U L) L) (L-(j+2)))) ∨
  ((U (j+1))=12 ∧ (nextColumns U L (j+1))=4 ∧ (nextColumns (nextColumns U L) L (j+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=9 ∧ (carry U (L-(j+2)))=0 ∧ (carry (nextColumns U L) (L-(j+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+2)))=0) ∨
  ((U (j+1))=14 ∧ (nextColumns U L (j+1))=9 ∧ (nextColumns (nextColumns U L) L (j+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=9 ∧ (carry U (L-(j+2)))=1 ∧ (carry (nextColumns U L) (L-(j+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+2)))=0)) ∧
    carry U (j+2)=1 ∧
    carry (nextColumns U L) (j+2)=(nextColumns U L (j+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+2)=
      (nextColumns (nextColumns U L) L (j+1)+1)/10)) ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=1 ∧
    (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠17 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=9 →
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+2)=1 ∧
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1)) ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (j+2)=0 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (j+2)=0 ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=9 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=9 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2))=1 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) ((L+1)-(j+2))=1) ∨
       (carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=1 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=
          carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2)))))) ∧
      ((P j=8 ∨ P j=17) →
        (∃ base, (base=2 ∨ base=3 ∨ base=4 ∨ base=6) ∧
      U (j+1)=base+8 ∧ (P (j+1) = base + 9 * carry P (W - (j+1)) ∧
  carry P ((j+1) + 1) = carry P (W - (j+1))) ∧
      ((((P ((j+1) + 1)) + base = (U ((j+1) + 1)) + 9 * (carry P (W - ((j+1) + 1))) ∧ (carry P ((j+1) + 2)) = (carry P (W - ((j+1) + 1)))) ∨
  ((P ((j+1) + 1)) = 9 ∧ (carry P (W - (j+1))) = 1 ∧ (carry P (W - ((j+1) + 1))) = 0 ∧ (carry P (W - ((j+1) + 2))) = 0 ∧ (carry P ((j+1) + 2)) = 1 ∧ (U ((j+1) + 1)) + 1 = base) ∨
  ((P ((j+1) + 1)) = 9 ∧ (carry P (W - (j+1))) = 0 ∧ (carry P (W - ((j+1) + 1))) = 1 ∧ (carry P (W - ((j+1) + 2))) = 1 ∧ (carry P ((j+1) + 2)) = 0 ∧ (U ((j+1) + 1)) = base + 10)) ∧
    ((∃ nextBase, nextBase ≤ 9 ∧ (P ((j+1) + 1) = nextBase + 9 * carry P (W - ((j+1) + 1)) ∧
  carry P (((j+1) + 1) + 1) = carry P (W - ((j+1) + 1))) ∧ U ((j+1) + 1) = base + nextBase) ∨
     ((P ((j+1) + 1) = 9 ∧ carry P (((j+1) + 1) + 1) = 1 ∧ carry P (W - ((j+1) + 1)) = 0) ∧ U ((j+1) + 1) + 1 = base) ∨
     ((P ((j+1) + 1) = 9 ∧ carry P (((j+1) + 1) + 1) = 0 ∧ carry P (W - ((j+1) + 1)) = 1) ∧ U ((j+1) + 1) = base + 10))) ∧
      U ((j+1)+1)≤base+10))))) ∧
    (∃ j, (i≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, i≤k → k≤j →
        (k+1<W ∧
  ((P k=1 ∨ P k=10) ∨ (P k=8 ∨ P k=17)) ∧
  carry P (k+1)=P k/10 ∧ carry P (W-k)=P k/10 ∧
  carry U (k+1)=0 ∧
  carry (nextColumns U L) (k+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (k+1)=1 ∧
  carry U (L-(k+1))=1 ∧
  carry (nextColumns U L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) ∧ ((∃ base, base≤9 ∧ (A k=base+9*carry A (V-k) ∧ carry A (k+1)=carry A (V-k))) ∨
  (A k=9 ∧ carry A (k+1)=1 ∧ carry A (V-k)=0) ∨
  (A k=9 ∧ carry A (k+1)=0 ∧ carry A (V-k)=1)) ∧
        ((nextColumns (nextColumns (nextColumns U L) L) L) k=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) k=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (k+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (k+1)=0) ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+1))) ∧
      (∀ k, i<k → k≤j → (U k=9 ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9)) ∧
      (∀ k, i≤k → k<j → ((((P k)=1 ∨ (P k)=10) ∧ ((P (k+1))=8 ∨ (P (k+1))=17)) ∨
  (((P k)=8 ∨ (P k)=17) ∧ ((P (k+1))=1 ∨ (P (k+1))=10)))) ∧
      ((∃ base, base≤9 ∧ (A (j+1)=base+9*carry A (V-(j+1)) ∧ carry A ((j+1)+1)=carry A (V-(j+1)))) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=1 ∧ carry A (V-(j+1))=0) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=0 ∧ carry A (V-(j+1))=1)) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11) ∧
      ((P j=8 ∨ P j=17) →
      (j+2<W ∧
    (U (j+1)=10 ∨ U (j+1)=11 ∨ U (j+1)=12 ∨ U (j+1)=14) ∧
    ((P (j+1)+8=U (j+1) ∧ carry P (W-(j+1))=0 ∧ carry P (j+2)=0) ∨
     (P (j+1)=U (j+1)+1 ∧ carry P (W-(j+1))=1 ∧ carry P (j+2)=1)) ∧
    carry U (L-(j+2))≤1 ∧
    carry (nextColumns U L) (L-(j+2))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+2))≤1 ∧
    (((U (j+1))=10 ∧ (nextColumns U L (j+1))=(carry U (L-(j+2))) ∧ (nextColumns (nextColumns U L) L (j+1))=1+2*(carry U (L-(j+2)))+(carry (nextColumns U L) (L-(j+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=3+4*(carry U (L-(j+2)))+2*(carry (nextColumns U L) (L-(j+2)))+(carry (nextColumns (nextColumns U L) L) (L-(j+2)))) ∨
  ((U (j+1))=11 ∧ (nextColumns U L (j+1))=2+(carry U (L-(j+2))) ∧ (nextColumns (nextColumns U L) L (j+1))=5+2*(carry U (L-(j+2)))+(carry (nextColumns U L) (L-(j+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=11+4*(carry U (L-(j+2)))+2*(carry (nextColumns U L) (L-(j+2)))+(carry (nextColumns (nextColumns U L) L) (L-(j+2)))) ∨
  ((U (j+1))=12 ∧ (nextColumns U L (j+1))=4 ∧ (nextColumns (nextColumns U L) L (j+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=9 ∧ (carry U (L-(j+2)))=0 ∧ (carry (nextColumns U L) (L-(j+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+2)))=0) ∨
  ((U (j+1))=14 ∧ (nextColumns U L (j+1))=9 ∧ (nextColumns (nextColumns U L) L (j+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=9 ∧ (carry U (L-(j+2)))=1 ∧ (carry (nextColumns U L) (L-(j+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+2)))=0)) ∧
    carry U (j+2)=1 ∧
    carry (nextColumns U L) (j+2)=(nextColumns U L (j+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+2)=
      (nextColumns (nextColumns U L) L (j+1)+1)/10)) ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=1 ∧
    (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠17 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=9 →
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+2)=1 ∧
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1)) ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (j+2)=0 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (j+2)=0 ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=9 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=9 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2))=1 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) ((L+1)-(j+2))=1) ∨
       (carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=1 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=
          carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2)))))) ∧
      ((P j=8 ∨ P j=17) →
        (∃ base, (base=2 ∨ base=3 ∨ base=4 ∨ base=6) ∧
      U (j+1)=base+8 ∧ (P (j+1) = base + 9 * carry P (W - (j+1)) ∧
  carry P ((j+1) + 1) = carry P (W - (j+1))) ∧
      ((((P ((j+1) + 1)) + base = (U ((j+1) + 1)) + 9 * (carry P (W - ((j+1) + 1))) ∧ (carry P ((j+1) + 2)) = (carry P (W - ((j+1) + 1)))) ∨
  ((P ((j+1) + 1)) = 9 ∧ (carry P (W - (j+1))) = 1 ∧ (carry P (W - ((j+1) + 1))) = 0 ∧ (carry P (W - ((j+1) + 2))) = 0 ∧ (carry P ((j+1) + 2)) = 1 ∧ (U ((j+1) + 1)) + 1 = base) ∨
  ((P ((j+1) + 1)) = 9 ∧ (carry P (W - (j+1))) = 0 ∧ (carry P (W - ((j+1) + 1))) = 1 ∧ (carry P (W - ((j+1) + 2))) = 1 ∧ (carry P ((j+1) + 2)) = 0 ∧ (U ((j+1) + 1)) = base + 10)) ∧
    ((∃ nextBase, nextBase ≤ 9 ∧ (P ((j+1) + 1) = nextBase + 9 * carry P (W - ((j+1) + 1)) ∧
  carry P (((j+1) + 1) + 1) = carry P (W - ((j+1) + 1))) ∧ U ((j+1) + 1) = base + nextBase) ∨
     ((P ((j+1) + 1) = 9 ∧ carry P (((j+1) + 1) + 1) = 1 ∧ carry P (W - ((j+1) + 1)) = 0) ∧ U ((j+1) + 1) + 1 = base) ∨
     ((P ((j+1) + 1) = 9 ∧ carry P (((j+1) + 1) + 1) = 0 ∧ carry P (W - ((j+1) + 1)) = 1) ∧ U ((j+1) + 1) = base + 10))) ∧
      U ((j+1)+1)≤base+10)))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 →
        ((nextColumns (nextColumns (nextColumns U L) L) L (j+1)=9 ∧
    j+3<W ∧
    (((U (j+2))=9 ∧ (nextColumns U L (j+2))=0 ∧ (nextColumns (nextColumns U L) L (j+2))=1+(carry (nextColumns U L) (L-(j+3))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=3+2*(carry (nextColumns U L) (L-(j+3)))+(carry (nextColumns (nextColumns U L) L) (L-(j+3))) ∧ (carry U (L-(j+3)))=1) ∨
  ((U (j+2))=10 ∧ (nextColumns U L (j+2))=1+(carry U (L-(j+3))) ∧ (nextColumns (nextColumns U L) L (j+2))=3+2*(carry U (L-(j+3)))+(carry (nextColumns U L) (L-(j+3))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=7+4*(carry U (L-(j+3)))+2*(carry (nextColumns U L) (L-(j+3)))+(carry (nextColumns (nextColumns U L) L) (L-(j+3)))) ∨
  ((U (j+2))=11 ∧ (nextColumns U L (j+2))=3 ∧ (nextColumns (nextColumns U L) L (j+2))=7+(carry (nextColumns U L) (L-(j+3))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=15+2*(carry (nextColumns U L) (L-(j+3)))+(carry (nextColumns (nextColumns U L) L) (L-(j+3))) ∧ (carry U (L-(j+3)))=0) ∨
  ((U (j+2))=11 ∧ (nextColumns U L (j+2))=4 ∧ (nextColumns (nextColumns U L) L (j+2))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=9 ∧ (carry U (L-(j+3)))=1 ∧ (carry (nextColumns U L) (L-(j+3)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+3)))=0) ∨
  ((U (j+2))=14 ∧ (nextColumns U L (j+2))=9 ∧ (nextColumns (nextColumns U L) L (j+2))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=9 ∧ (carry U (L-(j+3)))=0 ∧ (carry (nextColumns U L) (L-(j+3)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+3)))=0)) ∧
    (∃ base, (base=3 ∨ base=4 ∨ base=5 ∨ base=8) ∧
      (P (j+2) = base + 9 * carry P (W - (j+2)) ∧
  carry P ((j+2) + 1) = carry P (W - (j+2))) ∧ U (j+2)=6+base) ∧
    carry U (L-(j+3))≤1 ∧
    carry (nextColumns U L) (L-(j+3))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+3))≤1 ∧
    carry U (j+3)=1 ∧
    carry (nextColumns U L) (j+3)=(nextColumns U L (j+2)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+3)=
      (nextColumns (nextColumns U L) L (j+2)+1)/10 ∧
    (U (j+2)=14 → ((j+2)+1<W ∧ U ((j+2)+1)=9 ∧
    nextColumns U L ((j+2)+1)=9 ∧
    nextColumns (nextColumns U L) L ((j+2)+1)=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L ((j+2)+1)=9 ∧
    (P ((j+2)+1) = 1 + 9 * carry P (W - ((j+2)+1)) ∧
  carry P (((j+2)+1) + 1) = carry P (W - ((j+2)+1))) ∧
    carry U ((j+2)+2)=1 ∧ carry (nextColumns U L) ((j+2)+2)=1 ∧
    carry (nextColumns (nextColumns U L) L) ((j+2)+2)=1 ∧
    carry U (L-((j+2)+2))=0 ∧ carry (nextColumns U L) (L-((j+2)+2))=0 ∧
    carry (nextColumns (nextColumns U L) L) (L-((j+2)+2))=0 ∧
    ((j+2)+2<W ∨ W=(j+2)+2) ∧
    (W=(j+2)+2 → P ((j+2)+1)=10)))) ∧
        (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=1 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠3 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠8 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠12 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠17 ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=9 →
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+2)=1 ∧
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+2))=carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1)) ∧
      carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((j+1)+2)=0 ∧
      carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((j+1)+2)=0 ∧
      ((carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=0 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=9 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=9 ∧
        carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))=1 ∧
        carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((L+1)-((j+1)+2))=1) ∨
       (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=1 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=0 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=
          carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2)))))))))) ∧
    (∃ j, ((i≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, i≤k → k≤j →
        (k+1<W ∧
  ((P k=1 ∨ P k=10) ∨ (P k=8 ∨ P k=17)) ∧
  carry P (k+1)=P k/10 ∧ carry P (W-k)=P k/10 ∧
  carry U (k+1)=0 ∧
  carry (nextColumns U L) (k+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (k+1)=1 ∧
  carry U (L-(k+1))=1 ∧
  carry (nextColumns U L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) ∧ ((∃ base, base≤9 ∧ (A k=base+9*carry A (V-k) ∧ carry A (k+1)=carry A (V-k))) ∨
  (A k=9 ∧ carry A (k+1)=1 ∧ carry A (V-k)=0) ∨
  (A k=9 ∧ carry A (k+1)=0 ∧ carry A (V-k)=1)) ∧
        ((nextColumns (nextColumns (nextColumns U L) L) L) k=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) k=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (k+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (k+1)=0) ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+1))) ∧
      (∀ k, i<k → k≤j → (U k=9 ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9)) ∧
      (∀ k, i≤k → k<j → ((((P k)=1 ∨ (P k)=10) ∧ ((P (k+1))=8 ∨ (P (k+1))=17)) ∨
  (((P k)=8 ∨ (P k)=17) ∧ ((P (k+1))=1 ∨ (P (k+1))=10)))) ∧
      ((∃ base, base≤9 ∧ (A (j+1)=base+9*carry A (V-(j+1)) ∧ carry A ((j+1)+1)=carry A (V-(j+1)))) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=1 ∧ carry A (V-(j+1))=0) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=0 ∧ carry A (V-(j+1))=1)) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11) ∧
      ((P j=8 ∨ P j=17) →
      (j+2<W ∧
    (U (j+1)=10 ∨ U (j+1)=11 ∨ U (j+1)=12 ∨ U (j+1)=14) ∧
    ((P (j+1)+8=U (j+1) ∧ carry P (W-(j+1))=0 ∧ carry P (j+2)=0) ∨
     (P (j+1)=U (j+1)+1 ∧ carry P (W-(j+1))=1 ∧ carry P (j+2)=1)) ∧
    carry U (L-(j+2))≤1 ∧
    carry (nextColumns U L) (L-(j+2))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+2))≤1 ∧
    (((U (j+1))=10 ∧ (nextColumns U L (j+1))=(carry U (L-(j+2))) ∧ (nextColumns (nextColumns U L) L (j+1))=1+2*(carry U (L-(j+2)))+(carry (nextColumns U L) (L-(j+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=3+4*(carry U (L-(j+2)))+2*(carry (nextColumns U L) (L-(j+2)))+(carry (nextColumns (nextColumns U L) L) (L-(j+2)))) ∨
  ((U (j+1))=11 ∧ (nextColumns U L (j+1))=2+(carry U (L-(j+2))) ∧ (nextColumns (nextColumns U L) L (j+1))=5+2*(carry U (L-(j+2)))+(carry (nextColumns U L) (L-(j+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=11+4*(carry U (L-(j+2)))+2*(carry (nextColumns U L) (L-(j+2)))+(carry (nextColumns (nextColumns U L) L) (L-(j+2)))) ∨
  ((U (j+1))=12 ∧ (nextColumns U L (j+1))=4 ∧ (nextColumns (nextColumns U L) L (j+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=9 ∧ (carry U (L-(j+2)))=0 ∧ (carry (nextColumns U L) (L-(j+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+2)))=0) ∨
  ((U (j+1))=14 ∧ (nextColumns U L (j+1))=9 ∧ (nextColumns (nextColumns U L) L (j+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=9 ∧ (carry U (L-(j+2)))=1 ∧ (carry (nextColumns U L) (L-(j+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+2)))=0)) ∧
    carry U (j+2)=1 ∧
    carry (nextColumns U L) (j+2)=(nextColumns U L (j+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+2)=
      (nextColumns (nextColumns U L) L (j+1)+1)/10)) ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=1 ∧
    (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠17 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=9 →
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+2)=1 ∧
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1)) ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (j+2)=0 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (j+2)=0 ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=9 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=9 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2))=1 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) ((L+1)-(j+2))=1) ∨
       (carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=1 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=
          carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2)))))) ∧
      ((P j=8 ∨ P j=17) →
        (∃ base, (base=2 ∨ base=3 ∨ base=4 ∨ base=6) ∧
      U (j+1)=base+8 ∧ (P (j+1) = base + 9 * carry P (W - (j+1)) ∧
  carry P ((j+1) + 1) = carry P (W - (j+1))) ∧
      ((((P ((j+1) + 1)) + base = (U ((j+1) + 1)) + 9 * (carry P (W - ((j+1) + 1))) ∧ (carry P ((j+1) + 2)) = (carry P (W - ((j+1) + 1)))) ∨
  ((P ((j+1) + 1)) = 9 ∧ (carry P (W - (j+1))) = 1 ∧ (carry P (W - ((j+1) + 1))) = 0 ∧ (carry P (W - ((j+1) + 2))) = 0 ∧ (carry P ((j+1) + 2)) = 1 ∧ (U ((j+1) + 1)) + 1 = base) ∨
  ((P ((j+1) + 1)) = 9 ∧ (carry P (W - (j+1))) = 0 ∧ (carry P (W - ((j+1) + 1))) = 1 ∧ (carry P (W - ((j+1) + 2))) = 1 ∧ (carry P ((j+1) + 2)) = 0 ∧ (U ((j+1) + 1)) = base + 10)) ∧
    ((∃ nextBase, nextBase ≤ 9 ∧ (P ((j+1) + 1) = nextBase + 9 * carry P (W - ((j+1) + 1)) ∧
  carry P (((j+1) + 1) + 1) = carry P (W - ((j+1) + 1))) ∧ U ((j+1) + 1) = base + nextBase) ∨
     ((P ((j+1) + 1) = 9 ∧ carry P (((j+1) + 1) + 1) = 1 ∧ carry P (W - ((j+1) + 1)) = 0) ∧ U ((j+1) + 1) + 1 = base) ∨
     ((P ((j+1) + 1) = 9 ∧ carry P (((j+1) + 1) + 1) = 0 ∧ carry P (W - ((j+1) + 1)) = 1) ∧ U ((j+1) + 1) = base + 10))) ∧
      U ((j+1)+1)≤base+10)))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 →
        ((nextColumns (nextColumns (nextColumns U L) L) L (j+1)=9 ∧
    j+3<W ∧
    (((U (j+2))=9 ∧ (nextColumns U L (j+2))=0 ∧ (nextColumns (nextColumns U L) L (j+2))=1+(carry (nextColumns U L) (L-(j+3))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=3+2*(carry (nextColumns U L) (L-(j+3)))+(carry (nextColumns (nextColumns U L) L) (L-(j+3))) ∧ (carry U (L-(j+3)))=1) ∨
  ((U (j+2))=10 ∧ (nextColumns U L (j+2))=1+(carry U (L-(j+3))) ∧ (nextColumns (nextColumns U L) L (j+2))=3+2*(carry U (L-(j+3)))+(carry (nextColumns U L) (L-(j+3))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=7+4*(carry U (L-(j+3)))+2*(carry (nextColumns U L) (L-(j+3)))+(carry (nextColumns (nextColumns U L) L) (L-(j+3)))) ∨
  ((U (j+2))=11 ∧ (nextColumns U L (j+2))=3 ∧ (nextColumns (nextColumns U L) L (j+2))=7+(carry (nextColumns U L) (L-(j+3))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=15+2*(carry (nextColumns U L) (L-(j+3)))+(carry (nextColumns (nextColumns U L) L) (L-(j+3))) ∧ (carry U (L-(j+3)))=0) ∨
  ((U (j+2))=11 ∧ (nextColumns U L (j+2))=4 ∧ (nextColumns (nextColumns U L) L (j+2))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=9 ∧ (carry U (L-(j+3)))=1 ∧ (carry (nextColumns U L) (L-(j+3)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+3)))=0) ∨
  ((U (j+2))=14 ∧ (nextColumns U L (j+2))=9 ∧ (nextColumns (nextColumns U L) L (j+2))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=9 ∧ (carry U (L-(j+3)))=0 ∧ (carry (nextColumns U L) (L-(j+3)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+3)))=0)) ∧
    (∃ base, (base=3 ∨ base=4 ∨ base=5 ∨ base=8) ∧
      (P (j+2) = base + 9 * carry P (W - (j+2)) ∧
  carry P ((j+2) + 1) = carry P (W - (j+2))) ∧ U (j+2)=6+base) ∧
    carry U (L-(j+3))≤1 ∧
    carry (nextColumns U L) (L-(j+3))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+3))≤1 ∧
    carry U (j+3)=1 ∧
    carry (nextColumns U L) (j+3)=(nextColumns U L (j+2)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+3)=
      (nextColumns (nextColumns U L) L (j+2)+1)/10 ∧
    (U (j+2)=14 → ((j+2)+1<W ∧ U ((j+2)+1)=9 ∧
    nextColumns U L ((j+2)+1)=9 ∧
    nextColumns (nextColumns U L) L ((j+2)+1)=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L ((j+2)+1)=9 ∧
    (P ((j+2)+1) = 1 + 9 * carry P (W - ((j+2)+1)) ∧
  carry P (((j+2)+1) + 1) = carry P (W - ((j+2)+1))) ∧
    carry U ((j+2)+2)=1 ∧ carry (nextColumns U L) ((j+2)+2)=1 ∧
    carry (nextColumns (nextColumns U L) L) ((j+2)+2)=1 ∧
    carry U (L-((j+2)+2))=0 ∧ carry (nextColumns U L) (L-((j+2)+2))=0 ∧
    carry (nextColumns (nextColumns U L) L) (L-((j+2)+2))=0 ∧
    ((j+2)+2<W ∨ W=(j+2)+2) ∧
    (W=(j+2)+2 → P ((j+2)+1)=10)))) ∧
        (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=1 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠3 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠8 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠12 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠17 ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=9 →
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+2)=1 ∧
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+2))=carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1)) ∧
      carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((j+1)+2)=0 ∧
      carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((j+1)+2)=0 ∧
      ((carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=0 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=9 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=9 ∧
        carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))=1 ∧
        carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((L+1)-((j+1)+2))=1) ∨
       (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=1 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=0 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=
          carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))))))))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 → j+4<W))) ∧
    (∃ j, (((i≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, i≤k → k≤j →
        (k+1<W ∧
  ((P k=1 ∨ P k=10) ∨ (P k=8 ∨ P k=17)) ∧
  carry P (k+1)=P k/10 ∧ carry P (W-k)=P k/10 ∧
  carry U (k+1)=0 ∧
  carry (nextColumns U L) (k+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (k+1)=1 ∧
  carry U (L-(k+1))=1 ∧
  carry (nextColumns U L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) ∧ ((∃ base, base≤9 ∧ (A k=base+9*carry A (V-k) ∧ carry A (k+1)=carry A (V-k))) ∨
  (A k=9 ∧ carry A (k+1)=1 ∧ carry A (V-k)=0) ∨
  (A k=9 ∧ carry A (k+1)=0 ∧ carry A (V-k)=1)) ∧
        ((nextColumns (nextColumns (nextColumns U L) L) L) k=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) k=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (k+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (k+1)=0) ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+1))) ∧
      (∀ k, i<k → k≤j → (U k=9 ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9)) ∧
      (∀ k, i≤k → k<j → ((((P k)=1 ∨ (P k)=10) ∧ ((P (k+1))=8 ∨ (P (k+1))=17)) ∨
  (((P k)=8 ∨ (P k)=17) ∧ ((P (k+1))=1 ∨ (P (k+1))=10)))) ∧
      ((∃ base, base≤9 ∧ (A (j+1)=base+9*carry A (V-(j+1)) ∧ carry A ((j+1)+1)=carry A (V-(j+1)))) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=1 ∧ carry A (V-(j+1))=0) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=0 ∧ carry A (V-(j+1))=1)) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11) ∧
      ((P j=8 ∨ P j=17) →
      (j+2<W ∧
    (U (j+1)=10 ∨ U (j+1)=11 ∨ U (j+1)=12 ∨ U (j+1)=14) ∧
    ((P (j+1)+8=U (j+1) ∧ carry P (W-(j+1))=0 ∧ carry P (j+2)=0) ∨
     (P (j+1)=U (j+1)+1 ∧ carry P (W-(j+1))=1 ∧ carry P (j+2)=1)) ∧
    carry U (L-(j+2))≤1 ∧
    carry (nextColumns U L) (L-(j+2))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+2))≤1 ∧
    (((U (j+1))=10 ∧ (nextColumns U L (j+1))=(carry U (L-(j+2))) ∧ (nextColumns (nextColumns U L) L (j+1))=1+2*(carry U (L-(j+2)))+(carry (nextColumns U L) (L-(j+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=3+4*(carry U (L-(j+2)))+2*(carry (nextColumns U L) (L-(j+2)))+(carry (nextColumns (nextColumns U L) L) (L-(j+2)))) ∨
  ((U (j+1))=11 ∧ (nextColumns U L (j+1))=2+(carry U (L-(j+2))) ∧ (nextColumns (nextColumns U L) L (j+1))=5+2*(carry U (L-(j+2)))+(carry (nextColumns U L) (L-(j+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=11+4*(carry U (L-(j+2)))+2*(carry (nextColumns U L) (L-(j+2)))+(carry (nextColumns (nextColumns U L) L) (L-(j+2)))) ∨
  ((U (j+1))=12 ∧ (nextColumns U L (j+1))=4 ∧ (nextColumns (nextColumns U L) L (j+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=9 ∧ (carry U (L-(j+2)))=0 ∧ (carry (nextColumns U L) (L-(j+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+2)))=0) ∨
  ((U (j+1))=14 ∧ (nextColumns U L (j+1))=9 ∧ (nextColumns (nextColumns U L) L (j+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=9 ∧ (carry U (L-(j+2)))=1 ∧ (carry (nextColumns U L) (L-(j+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+2)))=0)) ∧
    carry U (j+2)=1 ∧
    carry (nextColumns U L) (j+2)=(nextColumns U L (j+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+2)=
      (nextColumns (nextColumns U L) L (j+1)+1)/10)) ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=1 ∧
    (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠17 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=9 →
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+2)=1 ∧
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1)) ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (j+2)=0 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (j+2)=0 ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=9 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=9 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2))=1 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) ((L+1)-(j+2))=1) ∨
       (carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=1 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=
          carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2)))))) ∧
      ((P j=8 ∨ P j=17) →
        (∃ base, (base=2 ∨ base=3 ∨ base=4 ∨ base=6) ∧
      U (j+1)=base+8 ∧ (P (j+1) = base + 9 * carry P (W - (j+1)) ∧
  carry P ((j+1) + 1) = carry P (W - (j+1))) ∧
      ((((P ((j+1) + 1)) + base = (U ((j+1) + 1)) + 9 * (carry P (W - ((j+1) + 1))) ∧ (carry P ((j+1) + 2)) = (carry P (W - ((j+1) + 1)))) ∨
  ((P ((j+1) + 1)) = 9 ∧ (carry P (W - (j+1))) = 1 ∧ (carry P (W - ((j+1) + 1))) = 0 ∧ (carry P (W - ((j+1) + 2))) = 0 ∧ (carry P ((j+1) + 2)) = 1 ∧ (U ((j+1) + 1)) + 1 = base) ∨
  ((P ((j+1) + 1)) = 9 ∧ (carry P (W - (j+1))) = 0 ∧ (carry P (W - ((j+1) + 1))) = 1 ∧ (carry P (W - ((j+1) + 2))) = 1 ∧ (carry P ((j+1) + 2)) = 0 ∧ (U ((j+1) + 1)) = base + 10)) ∧
    ((∃ nextBase, nextBase ≤ 9 ∧ (P ((j+1) + 1) = nextBase + 9 * carry P (W - ((j+1) + 1)) ∧
  carry P (((j+1) + 1) + 1) = carry P (W - ((j+1) + 1))) ∧ U ((j+1) + 1) = base + nextBase) ∨
     ((P ((j+1) + 1) = 9 ∧ carry P (((j+1) + 1) + 1) = 1 ∧ carry P (W - ((j+1) + 1)) = 0) ∧ U ((j+1) + 1) + 1 = base) ∨
     ((P ((j+1) + 1) = 9 ∧ carry P (((j+1) + 1) + 1) = 0 ∧ carry P (W - ((j+1) + 1)) = 1) ∧ U ((j+1) + 1) = base + 10))) ∧
      U ((j+1)+1)≤base+10)))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 →
        ((nextColumns (nextColumns (nextColumns U L) L) L (j+1)=9 ∧
    j+3<W ∧
    (((U (j+2))=9 ∧ (nextColumns U L (j+2))=0 ∧ (nextColumns (nextColumns U L) L (j+2))=1+(carry (nextColumns U L) (L-(j+3))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=3+2*(carry (nextColumns U L) (L-(j+3)))+(carry (nextColumns (nextColumns U L) L) (L-(j+3))) ∧ (carry U (L-(j+3)))=1) ∨
  ((U (j+2))=10 ∧ (nextColumns U L (j+2))=1+(carry U (L-(j+3))) ∧ (nextColumns (nextColumns U L) L (j+2))=3+2*(carry U (L-(j+3)))+(carry (nextColumns U L) (L-(j+3))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=7+4*(carry U (L-(j+3)))+2*(carry (nextColumns U L) (L-(j+3)))+(carry (nextColumns (nextColumns U L) L) (L-(j+3)))) ∨
  ((U (j+2))=11 ∧ (nextColumns U L (j+2))=3 ∧ (nextColumns (nextColumns U L) L (j+2))=7+(carry (nextColumns U L) (L-(j+3))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=15+2*(carry (nextColumns U L) (L-(j+3)))+(carry (nextColumns (nextColumns U L) L) (L-(j+3))) ∧ (carry U (L-(j+3)))=0) ∨
  ((U (j+2))=11 ∧ (nextColumns U L (j+2))=4 ∧ (nextColumns (nextColumns U L) L (j+2))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=9 ∧ (carry U (L-(j+3)))=1 ∧ (carry (nextColumns U L) (L-(j+3)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+3)))=0) ∨
  ((U (j+2))=14 ∧ (nextColumns U L (j+2))=9 ∧ (nextColumns (nextColumns U L) L (j+2))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=9 ∧ (carry U (L-(j+3)))=0 ∧ (carry (nextColumns U L) (L-(j+3)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+3)))=0)) ∧
    (∃ base, (base=3 ∨ base=4 ∨ base=5 ∨ base=8) ∧
      (P (j+2) = base + 9 * carry P (W - (j+2)) ∧
  carry P ((j+2) + 1) = carry P (W - (j+2))) ∧ U (j+2)=6+base) ∧
    carry U (L-(j+3))≤1 ∧
    carry (nextColumns U L) (L-(j+3))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+3))≤1 ∧
    carry U (j+3)=1 ∧
    carry (nextColumns U L) (j+3)=(nextColumns U L (j+2)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+3)=
      (nextColumns (nextColumns U L) L (j+2)+1)/10 ∧
    (U (j+2)=14 → ((j+2)+1<W ∧ U ((j+2)+1)=9 ∧
    nextColumns U L ((j+2)+1)=9 ∧
    nextColumns (nextColumns U L) L ((j+2)+1)=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L ((j+2)+1)=9 ∧
    (P ((j+2)+1) = 1 + 9 * carry P (W - ((j+2)+1)) ∧
  carry P (((j+2)+1) + 1) = carry P (W - ((j+2)+1))) ∧
    carry U ((j+2)+2)=1 ∧ carry (nextColumns U L) ((j+2)+2)=1 ∧
    carry (nextColumns (nextColumns U L) L) ((j+2)+2)=1 ∧
    carry U (L-((j+2)+2))=0 ∧ carry (nextColumns U L) (L-((j+2)+2))=0 ∧
    carry (nextColumns (nextColumns U L) L) (L-((j+2)+2))=0 ∧
    ((j+2)+2<W ∨ W=(j+2)+2) ∧
    (W=(j+2)+2 → P ((j+2)+1)=10)))) ∧
        (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=1 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠3 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠8 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠12 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠17 ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=9 →
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+2)=1 ∧
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+2))=carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1)) ∧
      carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((j+1)+2)=0 ∧
      carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((j+1)+2)=0 ∧
      ((carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=0 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=9 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=9 ∧
        carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))=1 ∧
        carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((L+1)-((j+1)+2))=1) ∨
       (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=1 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=0 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=
          carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))))))))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 → j+4<W)) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 →
      ∃ exit, j+3≤exit ∧ exit+1<V ∧ exit+2<W ∧ U (exit+1)≠9 ∧
      ((P exit = 1 + 9 * carry P (W - exit) ∧
  carry P (exit + 1) = carry P (W - exit)) ∧ U (exit+1)≠9 ∧
  (exit+2<W ∧
    (((U (exit+1))=0 ∧ (nextColumns U L (exit+1))=1+(carry U (L-(exit+2))) ∧ (nextColumns (nextColumns U L) L (exit+1))=3+2*(carry U (L-(exit+2)))+(carry (nextColumns U L) (L-(exit+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=7+4*(carry U (L-(exit+2)))+2*(carry (nextColumns U L) (L-(exit+2)))+(carry (nextColumns (nextColumns U L) L) (L-(exit+2)))) ∨
  ((U (exit+1))=1 ∧ (carry U (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=3 ∧ (nextColumns (nextColumns U L) L (exit+1))=7+(carry (nextColumns U L) (L-(exit+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=15+2*(carry (nextColumns U L) (L-(exit+2)))+(carry (nextColumns (nextColumns U L) L) (L-(exit+2)))) ∨
  ((U (exit+1))=1 ∧ (carry U (L-(exit+2)))=1 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=4 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9) ∨
  ((U (exit+1))=4 ∧ (carry U (L-(exit+2)))=0 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=9 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9) ∨
  ((U (exit+1))=9 ∧ (carry U (L-(exit+2)))=0 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=9 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9)) ∧
    (((U (exit+1))=0 ∧ (P (exit+1) = 9 ∧ carry P ((exit+1) + 1) = 1 ∧ carry P (W - (exit+1)) = 0)) ∨
  ((U (exit+1))=1 ∧ (P (exit+1) = 0 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1)))) ∨
  ((U (exit+1))=4 ∧ (P (exit+1) = 3 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1)))) ∨
  ((U (exit+1))=9 ∧ (P (exit+1) = 8 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1))))) ∧
    carry U (L-(exit+2))≤1 ∧ carry (nextColumns U L) (L-(exit+2))≤1 ∧ carry (nextColumns (nextColumns U L) L) (L-(exit+2))≤1 ∧
    carry U (exit+2)=(U (exit+1)+1)/10 ∧
    carry (nextColumns U L) (exit+2)=(nextColumns U L (exit+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (exit+2)=(nextColumns (nextColumns U L) L (exit+1)+1)/10 ∧
    (U (exit+1)=9 → (P (exit+1) = 8 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1))) ∧ (U (exit+1)=9 ∧ nextColumns U L (exit+1)=9 ∧
  nextColumns (nextColumns U L) L (exit+1)=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)=9) ∧
      carry U (exit+2)=1 ∧ carry (nextColumns U L) (exit+2)=1 ∧
      carry (nextColumns (nextColumns U L) L) (exit+2)=1 ∧
      carry U (L-(exit+2))=0 ∧ carry (nextColumns U L) (L-(exit+2))=0 ∧ carry (nextColumns (nextColumns U L) L) (L-(exit+2))=0)) ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠3 ∧ nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠8 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠12 ∧ nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠17 ∧
  (U (exit+1)=0 ∨ U (exit+1)=1 ∨ U (exit+1)=4)) ∧ ((∃ base, base ≤ 9 ∧ (A (exit+1) = base + 9 * carry A (V - (exit+1)) ∧
  carry A ((exit+1) + 1) = carry A (V - (exit+1)))) ∨ (A (exit+1) = 9 ∧ carry A ((exit+1) + 1) = 1 ∧ carry A (V - (exit+1)) = 0) ∨ (A (exit+1) = 9 ∧ carry A ((exit+1) + 1) = 0 ∧ carry A (V - (exit+1)) = 1)) ∧
      (∀ k, j+3≤k → k≤exit →
        ((k<W ∧ ((P k = 1 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∨ (P k = 8 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k))) ∧ (U k=9 ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9) ∧
  carry U (k+1)=1 ∧ carry (nextColumns U L) (k+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (k+1)=1 ∧
  carry U (L-(k+1))=0 ∧ carry (nextColumns U L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) ∧ ((∃ base, base ≤ 9 ∧ (A k = base + 9 * carry A (V - k) ∧
  carry A (k + 1) = carry A (V - k))) ∨ (A k = 9 ∧ carry A (k + 1) = 1 ∧ carry A (V - k) = 0) ∨ (A k = 9 ∧ carry A (k + 1) = 0 ∧ carry A (V - k) = 1)) ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) k=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) k=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (k+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (k+1)=0)) ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+3+1))) ∧
      (∀ k, j+3≤k → k<exit → ((((P k = 1 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ (P (k+1) = 8 + 9 * carry P (W - (k+1)) ∧
  carry P ((k+1) + 1) = carry P (W - (k+1)))) ∨
  ((P k = 8 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ (P (k+1) = 1 + 9 * carry P (W - (k+1)) ∧
  carry P ((k+1) + 1) = carry P (W - (k+1))))) ∧
  carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))))))) ∧
    (∃ j, ((((i≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, i≤k → k≤j →
        (k+1<W ∧
  ((P k=1 ∨ P k=10) ∨ (P k=8 ∨ P k=17)) ∧
  carry P (k+1)=P k/10 ∧ carry P (W-k)=P k/10 ∧
  carry U (k+1)=0 ∧
  carry (nextColumns U L) (k+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (k+1)=1 ∧
  carry U (L-(k+1))=1 ∧
  carry (nextColumns U L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) ∧ ((∃ base, base≤9 ∧ (A k=base+9*carry A (V-k) ∧ carry A (k+1)=carry A (V-k))) ∨
  (A k=9 ∧ carry A (k+1)=1 ∧ carry A (V-k)=0) ∨
  (A k=9 ∧ carry A (k+1)=0 ∧ carry A (V-k)=1)) ∧
        ((nextColumns (nextColumns (nextColumns U L) L) L) k=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) k=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (k+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (k+1)=0) ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+1))) ∧
      (∀ k, i<k → k≤j → (U k=9 ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9)) ∧
      (∀ k, i≤k → k<j → ((((P k)=1 ∨ (P k)=10) ∧ ((P (k+1))=8 ∨ (P (k+1))=17)) ∨
  (((P k)=8 ∨ (P k)=17) ∧ ((P (k+1))=1 ∨ (P (k+1))=10)))) ∧
      ((∃ base, base≤9 ∧ (A (j+1)=base+9*carry A (V-(j+1)) ∧ carry A ((j+1)+1)=carry A (V-(j+1)))) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=1 ∧ carry A (V-(j+1))=0) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=0 ∧ carry A (V-(j+1))=1)) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11) ∧
      ((P j=8 ∨ P j=17) →
      (j+2<W ∧
    (U (j+1)=10 ∨ U (j+1)=11 ∨ U (j+1)=12 ∨ U (j+1)=14) ∧
    ((P (j+1)+8=U (j+1) ∧ carry P (W-(j+1))=0 ∧ carry P (j+2)=0) ∨
     (P (j+1)=U (j+1)+1 ∧ carry P (W-(j+1))=1 ∧ carry P (j+2)=1)) ∧
    carry U (L-(j+2))≤1 ∧
    carry (nextColumns U L) (L-(j+2))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+2))≤1 ∧
    (((U (j+1))=10 ∧ (nextColumns U L (j+1))=(carry U (L-(j+2))) ∧ (nextColumns (nextColumns U L) L (j+1))=1+2*(carry U (L-(j+2)))+(carry (nextColumns U L) (L-(j+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=3+4*(carry U (L-(j+2)))+2*(carry (nextColumns U L) (L-(j+2)))+(carry (nextColumns (nextColumns U L) L) (L-(j+2)))) ∨
  ((U (j+1))=11 ∧ (nextColumns U L (j+1))=2+(carry U (L-(j+2))) ∧ (nextColumns (nextColumns U L) L (j+1))=5+2*(carry U (L-(j+2)))+(carry (nextColumns U L) (L-(j+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=11+4*(carry U (L-(j+2)))+2*(carry (nextColumns U L) (L-(j+2)))+(carry (nextColumns (nextColumns U L) L) (L-(j+2)))) ∨
  ((U (j+1))=12 ∧ (nextColumns U L (j+1))=4 ∧ (nextColumns (nextColumns U L) L (j+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=9 ∧ (carry U (L-(j+2)))=0 ∧ (carry (nextColumns U L) (L-(j+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+2)))=0) ∨
  ((U (j+1))=14 ∧ (nextColumns U L (j+1))=9 ∧ (nextColumns (nextColumns U L) L (j+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=9 ∧ (carry U (L-(j+2)))=1 ∧ (carry (nextColumns U L) (L-(j+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+2)))=0)) ∧
    carry U (j+2)=1 ∧
    carry (nextColumns U L) (j+2)=(nextColumns U L (j+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+2)=
      (nextColumns (nextColumns U L) L (j+1)+1)/10)) ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=1 ∧
    (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠17 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=9 →
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+2)=1 ∧
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1)) ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (j+2)=0 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (j+2)=0 ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=9 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=9 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2))=1 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) ((L+1)-(j+2))=1) ∨
       (carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=1 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=
          carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2)))))) ∧
      ((P j=8 ∨ P j=17) →
        (∃ base, (base=2 ∨ base=3 ∨ base=4 ∨ base=6) ∧
      U (j+1)=base+8 ∧ (P (j+1) = base + 9 * carry P (W - (j+1)) ∧
  carry P ((j+1) + 1) = carry P (W - (j+1))) ∧
      ((((P ((j+1) + 1)) + base = (U ((j+1) + 1)) + 9 * (carry P (W - ((j+1) + 1))) ∧ (carry P ((j+1) + 2)) = (carry P (W - ((j+1) + 1)))) ∨
  ((P ((j+1) + 1)) = 9 ∧ (carry P (W - (j+1))) = 1 ∧ (carry P (W - ((j+1) + 1))) = 0 ∧ (carry P (W - ((j+1) + 2))) = 0 ∧ (carry P ((j+1) + 2)) = 1 ∧ (U ((j+1) + 1)) + 1 = base) ∨
  ((P ((j+1) + 1)) = 9 ∧ (carry P (W - (j+1))) = 0 ∧ (carry P (W - ((j+1) + 1))) = 1 ∧ (carry P (W - ((j+1) + 2))) = 1 ∧ (carry P ((j+1) + 2)) = 0 ∧ (U ((j+1) + 1)) = base + 10)) ∧
    ((∃ nextBase, nextBase ≤ 9 ∧ (P ((j+1) + 1) = nextBase + 9 * carry P (W - ((j+1) + 1)) ∧
  carry P (((j+1) + 1) + 1) = carry P (W - ((j+1) + 1))) ∧ U ((j+1) + 1) = base + nextBase) ∨
     ((P ((j+1) + 1) = 9 ∧ carry P (((j+1) + 1) + 1) = 1 ∧ carry P (W - ((j+1) + 1)) = 0) ∧ U ((j+1) + 1) + 1 = base) ∨
     ((P ((j+1) + 1) = 9 ∧ carry P (((j+1) + 1) + 1) = 0 ∧ carry P (W - ((j+1) + 1)) = 1) ∧ U ((j+1) + 1) = base + 10))) ∧
      U ((j+1)+1)≤base+10)))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 →
        ((nextColumns (nextColumns (nextColumns U L) L) L (j+1)=9 ∧
    j+3<W ∧
    (((U (j+2))=9 ∧ (nextColumns U L (j+2))=0 ∧ (nextColumns (nextColumns U L) L (j+2))=1+(carry (nextColumns U L) (L-(j+3))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=3+2*(carry (nextColumns U L) (L-(j+3)))+(carry (nextColumns (nextColumns U L) L) (L-(j+3))) ∧ (carry U (L-(j+3)))=1) ∨
  ((U (j+2))=10 ∧ (nextColumns U L (j+2))=1+(carry U (L-(j+3))) ∧ (nextColumns (nextColumns U L) L (j+2))=3+2*(carry U (L-(j+3)))+(carry (nextColumns U L) (L-(j+3))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=7+4*(carry U (L-(j+3)))+2*(carry (nextColumns U L) (L-(j+3)))+(carry (nextColumns (nextColumns U L) L) (L-(j+3)))) ∨
  ((U (j+2))=11 ∧ (nextColumns U L (j+2))=3 ∧ (nextColumns (nextColumns U L) L (j+2))=7+(carry (nextColumns U L) (L-(j+3))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=15+2*(carry (nextColumns U L) (L-(j+3)))+(carry (nextColumns (nextColumns U L) L) (L-(j+3))) ∧ (carry U (L-(j+3)))=0) ∨
  ((U (j+2))=11 ∧ (nextColumns U L (j+2))=4 ∧ (nextColumns (nextColumns U L) L (j+2))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=9 ∧ (carry U (L-(j+3)))=1 ∧ (carry (nextColumns U L) (L-(j+3)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+3)))=0) ∨
  ((U (j+2))=14 ∧ (nextColumns U L (j+2))=9 ∧ (nextColumns (nextColumns U L) L (j+2))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=9 ∧ (carry U (L-(j+3)))=0 ∧ (carry (nextColumns U L) (L-(j+3)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+3)))=0)) ∧
    (∃ base, (base=3 ∨ base=4 ∨ base=5 ∨ base=8) ∧
      (P (j+2) = base + 9 * carry P (W - (j+2)) ∧
  carry P ((j+2) + 1) = carry P (W - (j+2))) ∧ U (j+2)=6+base) ∧
    carry U (L-(j+3))≤1 ∧
    carry (nextColumns U L) (L-(j+3))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+3))≤1 ∧
    carry U (j+3)=1 ∧
    carry (nextColumns U L) (j+3)=(nextColumns U L (j+2)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+3)=
      (nextColumns (nextColumns U L) L (j+2)+1)/10 ∧
    (U (j+2)=14 → ((j+2)+1<W ∧ U ((j+2)+1)=9 ∧
    nextColumns U L ((j+2)+1)=9 ∧
    nextColumns (nextColumns U L) L ((j+2)+1)=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L ((j+2)+1)=9 ∧
    (P ((j+2)+1) = 1 + 9 * carry P (W - ((j+2)+1)) ∧
  carry P (((j+2)+1) + 1) = carry P (W - ((j+2)+1))) ∧
    carry U ((j+2)+2)=1 ∧ carry (nextColumns U L) ((j+2)+2)=1 ∧
    carry (nextColumns (nextColumns U L) L) ((j+2)+2)=1 ∧
    carry U (L-((j+2)+2))=0 ∧ carry (nextColumns U L) (L-((j+2)+2))=0 ∧
    carry (nextColumns (nextColumns U L) L) (L-((j+2)+2))=0 ∧
    ((j+2)+2<W ∨ W=(j+2)+2) ∧
    (W=(j+2)+2 → P ((j+2)+1)=10)))) ∧
        (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=1 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠3 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠8 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠12 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠17 ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=9 →
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+2)=1 ∧
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+2))=carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1)) ∧
      carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((j+1)+2)=0 ∧
      carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((j+1)+2)=0 ∧
      ((carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=0 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=9 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=9 ∧
        carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))=1 ∧
        carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((L+1)-((j+1)+2))=1) ∨
       (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=1 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=0 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=
          carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))))))))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 → j+4<W)) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 →
      ∃ exit, j+3≤exit ∧ exit+1<V ∧ exit+2<W ∧ U (exit+1)≠9 ∧
      ((P exit = 1 + 9 * carry P (W - exit) ∧
  carry P (exit + 1) = carry P (W - exit)) ∧ U (exit+1)≠9 ∧
  (exit+2<W ∧
    (((U (exit+1))=0 ∧ (nextColumns U L (exit+1))=1+(carry U (L-(exit+2))) ∧ (nextColumns (nextColumns U L) L (exit+1))=3+2*(carry U (L-(exit+2)))+(carry (nextColumns U L) (L-(exit+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=7+4*(carry U (L-(exit+2)))+2*(carry (nextColumns U L) (L-(exit+2)))+(carry (nextColumns (nextColumns U L) L) (L-(exit+2)))) ∨
  ((U (exit+1))=1 ∧ (carry U (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=3 ∧ (nextColumns (nextColumns U L) L (exit+1))=7+(carry (nextColumns U L) (L-(exit+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=15+2*(carry (nextColumns U L) (L-(exit+2)))+(carry (nextColumns (nextColumns U L) L) (L-(exit+2)))) ∨
  ((U (exit+1))=1 ∧ (carry U (L-(exit+2)))=1 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=4 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9) ∨
  ((U (exit+1))=4 ∧ (carry U (L-(exit+2)))=0 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=9 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9) ∨
  ((U (exit+1))=9 ∧ (carry U (L-(exit+2)))=0 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=9 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9)) ∧
    (((U (exit+1))=0 ∧ (P (exit+1) = 9 ∧ carry P ((exit+1) + 1) = 1 ∧ carry P (W - (exit+1)) = 0)) ∨
  ((U (exit+1))=1 ∧ (P (exit+1) = 0 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1)))) ∨
  ((U (exit+1))=4 ∧ (P (exit+1) = 3 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1)))) ∨
  ((U (exit+1))=9 ∧ (P (exit+1) = 8 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1))))) ∧
    carry U (L-(exit+2))≤1 ∧ carry (nextColumns U L) (L-(exit+2))≤1 ∧ carry (nextColumns (nextColumns U L) L) (L-(exit+2))≤1 ∧
    carry U (exit+2)=(U (exit+1)+1)/10 ∧
    carry (nextColumns U L) (exit+2)=(nextColumns U L (exit+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (exit+2)=(nextColumns (nextColumns U L) L (exit+1)+1)/10 ∧
    (U (exit+1)=9 → (P (exit+1) = 8 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1))) ∧ (U (exit+1)=9 ∧ nextColumns U L (exit+1)=9 ∧
  nextColumns (nextColumns U L) L (exit+1)=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)=9) ∧
      carry U (exit+2)=1 ∧ carry (nextColumns U L) (exit+2)=1 ∧
      carry (nextColumns (nextColumns U L) L) (exit+2)=1 ∧
      carry U (L-(exit+2))=0 ∧ carry (nextColumns U L) (L-(exit+2))=0 ∧ carry (nextColumns (nextColumns U L) L) (L-(exit+2))=0)) ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠3 ∧ nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠8 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠12 ∧ nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠17 ∧
  (U (exit+1)=0 ∨ U (exit+1)=1 ∨ U (exit+1)=4)) ∧ ((∃ base, base ≤ 9 ∧ (A (exit+1) = base + 9 * carry A (V - (exit+1)) ∧
  carry A ((exit+1) + 1) = carry A (V - (exit+1)))) ∨ (A (exit+1) = 9 ∧ carry A ((exit+1) + 1) = 1 ∧ carry A (V - (exit+1)) = 0) ∨ (A (exit+1) = 9 ∧ carry A ((exit+1) + 1) = 0 ∧ carry A (V - (exit+1)) = 1)) ∧
      (∀ k, j+3≤k → k≤exit →
        ((k<W ∧ ((P k = 1 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∨ (P k = 8 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k))) ∧ (U k=9 ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9) ∧
  carry U (k+1)=1 ∧ carry (nextColumns U L) (k+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (k+1)=1 ∧
  carry U (L-(k+1))=0 ∧ carry (nextColumns U L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) ∧ ((∃ base, base ≤ 9 ∧ (A k = base + 9 * carry A (V - k) ∧
  carry A (k + 1) = carry A (V - k))) ∨ (A k = 9 ∧ carry A (k + 1) = 1 ∧ carry A (V - k) = 0) ∨ (A k = 9 ∧ carry A (k + 1) = 0 ∧ carry A (V - k) = 1)) ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) k=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) k=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (k+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (k+1)=0)) ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+3+1))) ∧
      (∀ k, j+3≤k → k<exit → ((((P k = 1 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ (P (k+1) = 8 + 9 * carry P (W - (k+1)) ∧
  carry P ((k+1) + 1) = carry P (W - (k+1)))) ∨
  ((P k = 8 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ (P (k+1) = 1 + 9 * carry P (W - (k+1)) ∧
  carry P ((k+1) + 1) = carry P (W - (k+1))))) ∧
  carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1)))))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 →
        ∃ exit, (j+3≤exit ∧ exit+1<V ∧ exit+2<W ∧ U (exit+1)≠9 ∧
      ((P exit = 1 + 9 * carry P (W - exit) ∧
  carry P (exit + 1) = carry P (W - exit)) ∧ U (exit+1)≠9 ∧
  (exit+2<W ∧
    (((U (exit+1))=0 ∧ (nextColumns U L (exit+1))=1+(carry U (L-(exit+2))) ∧ (nextColumns (nextColumns U L) L (exit+1))=3+2*(carry U (L-(exit+2)))+(carry (nextColumns U L) (L-(exit+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=7+4*(carry U (L-(exit+2)))+2*(carry (nextColumns U L) (L-(exit+2)))+(carry (nextColumns (nextColumns U L) L) (L-(exit+2)))) ∨
  ((U (exit+1))=1 ∧ (carry U (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=3 ∧ (nextColumns (nextColumns U L) L (exit+1))=7+(carry (nextColumns U L) (L-(exit+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=15+2*(carry (nextColumns U L) (L-(exit+2)))+(carry (nextColumns (nextColumns U L) L) (L-(exit+2)))) ∨
  ((U (exit+1))=1 ∧ (carry U (L-(exit+2)))=1 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=4 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9) ∨
  ((U (exit+1))=4 ∧ (carry U (L-(exit+2)))=0 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=9 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9) ∨
  ((U (exit+1))=9 ∧ (carry U (L-(exit+2)))=0 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=9 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9)) ∧
    (((U (exit+1))=0 ∧ (P (exit+1) = 9 ∧ carry P ((exit+1) + 1) = 1 ∧ carry P (W - (exit+1)) = 0)) ∨
  ((U (exit+1))=1 ∧ (P (exit+1) = 0 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1)))) ∨
  ((U (exit+1))=4 ∧ (P (exit+1) = 3 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1)))) ∨
  ((U (exit+1))=9 ∧ (P (exit+1) = 8 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1))))) ∧
    carry U (L-(exit+2))≤1 ∧ carry (nextColumns U L) (L-(exit+2))≤1 ∧ carry (nextColumns (nextColumns U L) L) (L-(exit+2))≤1 ∧
    carry U (exit+2)=(U (exit+1)+1)/10 ∧
    carry (nextColumns U L) (exit+2)=(nextColumns U L (exit+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (exit+2)=(nextColumns (nextColumns U L) L (exit+1)+1)/10 ∧
    (U (exit+1)=9 → (P (exit+1) = 8 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1))) ∧ (U (exit+1)=9 ∧ nextColumns U L (exit+1)=9 ∧
  nextColumns (nextColumns U L) L (exit+1)=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)=9) ∧
      carry U (exit+2)=1 ∧ carry (nextColumns U L) (exit+2)=1 ∧
      carry (nextColumns (nextColumns U L) L) (exit+2)=1 ∧
      carry U (L-(exit+2))=0 ∧ carry (nextColumns U L) (L-(exit+2))=0 ∧ carry (nextColumns (nextColumns U L) L) (L-(exit+2))=0)) ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠3 ∧ nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠8 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠12 ∧ nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠17 ∧
  (U (exit+1)=0 ∨ U (exit+1)=1 ∨ U (exit+1)=4)) ∧ ((∃ base, base ≤ 9 ∧ (A (exit+1) = base + 9 * carry A (V - (exit+1)) ∧
  carry A ((exit+1) + 1) = carry A (V - (exit+1)))) ∨ (A (exit+1) = 9 ∧ carry A ((exit+1) + 1) = 1 ∧ carry A (V - (exit+1)) = 0) ∨ (A (exit+1) = 9 ∧ carry A ((exit+1) + 1) = 0 ∧ carry A (V - (exit+1)) = 1)) ∧
      (∀ k, j+3≤k → k≤exit →
        ((k<W ∧ ((P k = 1 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∨ (P k = 8 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k))) ∧ (U k=9 ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9) ∧
  carry U (k+1)=1 ∧ carry (nextColumns U L) (k+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (k+1)=1 ∧
  carry U (L-(k+1))=0 ∧ carry (nextColumns U L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) ∧ ((∃ base, base ≤ 9 ∧ (A k = base + 9 * carry A (V - k) ∧
  carry A (k + 1) = carry A (V - k))) ∨ (A k = 9 ∧ carry A (k + 1) = 1 ∧ carry A (V - k) = 0) ∨ (A k = 9 ∧ carry A (k + 1) = 0 ∧ carry A (V - k) = 1)) ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) k=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) k=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (k+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (k+1)=0)) ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+3+1))) ∧
      (∀ k, j+3≤k → k<exit → ((((P k = 1 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ (P (k+1) = 8 + 9 * carry P (W - (k+1)) ∧
  carry P ((k+1) + 1) = carry P (W - (k+1)))) ∨
  ((P k = 8 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ (P (k+1) = 1 + 9 * carry P (W - (k+1)) ∧
  carry P ((k+1) + 1) = carry P (W - (k+1))))) ∧
  carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))))) ∧
          (U (exit+1)=0 → (∃ finish base, (exit+1)<finish ∧ finish<W ∧ base≤8 ∧
    (P finish = base + 9 * carry P (W - finish) ∧
  carry P (finish + 1) = carry P (W - finish)) ∧ U finish=base+10 ∧
    (∀ s, (exit+1)≤s → s<finish →
      (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ ((exit+1)<s → U s=9))))))) ∧
    (∃ j, (((((i≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, i≤k → k≤j →
        (k+1<W ∧
  ((P k=1 ∨ P k=10) ∨ (P k=8 ∨ P k=17)) ∧
  carry P (k+1)=P k/10 ∧ carry P (W-k)=P k/10 ∧
  carry U (k+1)=0 ∧
  carry (nextColumns U L) (k+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (k+1)=1 ∧
  carry U (L-(k+1))=1 ∧
  carry (nextColumns U L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) ∧ ((∃ base, base≤9 ∧ (A k=base+9*carry A (V-k) ∧ carry A (k+1)=carry A (V-k))) ∨
  (A k=9 ∧ carry A (k+1)=1 ∧ carry A (V-k)=0) ∨
  (A k=9 ∧ carry A (k+1)=0 ∧ carry A (V-k)=1)) ∧
        ((nextColumns (nextColumns (nextColumns U L) L) L) k=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) k=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (k+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (k+1)=0) ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+1))) ∧
      (∀ k, i<k → k≤j → (U k=9 ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9)) ∧
      (∀ k, i≤k → k<j → ((((P k)=1 ∨ (P k)=10) ∧ ((P (k+1))=8 ∨ (P (k+1))=17)) ∨
  (((P k)=8 ∨ (P k)=17) ∧ ((P (k+1))=1 ∨ (P (k+1))=10)))) ∧
      ((∃ base, base≤9 ∧ (A (j+1)=base+9*carry A (V-(j+1)) ∧ carry A ((j+1)+1)=carry A (V-(j+1)))) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=1 ∧ carry A (V-(j+1))=0) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=0 ∧ carry A (V-(j+1))=1)) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11) ∧
      ((P j=8 ∨ P j=17) →
      (j+2<W ∧
    (U (j+1)=10 ∨ U (j+1)=11 ∨ U (j+1)=12 ∨ U (j+1)=14) ∧
    ((P (j+1)+8=U (j+1) ∧ carry P (W-(j+1))=0 ∧ carry P (j+2)=0) ∨
     (P (j+1)=U (j+1)+1 ∧ carry P (W-(j+1))=1 ∧ carry P (j+2)=1)) ∧
    carry U (L-(j+2))≤1 ∧
    carry (nextColumns U L) (L-(j+2))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+2))≤1 ∧
    (((U (j+1))=10 ∧ (nextColumns U L (j+1))=(carry U (L-(j+2))) ∧ (nextColumns (nextColumns U L) L (j+1))=1+2*(carry U (L-(j+2)))+(carry (nextColumns U L) (L-(j+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=3+4*(carry U (L-(j+2)))+2*(carry (nextColumns U L) (L-(j+2)))+(carry (nextColumns (nextColumns U L) L) (L-(j+2)))) ∨
  ((U (j+1))=11 ∧ (nextColumns U L (j+1))=2+(carry U (L-(j+2))) ∧ (nextColumns (nextColumns U L) L (j+1))=5+2*(carry U (L-(j+2)))+(carry (nextColumns U L) (L-(j+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=11+4*(carry U (L-(j+2)))+2*(carry (nextColumns U L) (L-(j+2)))+(carry (nextColumns (nextColumns U L) L) (L-(j+2)))) ∨
  ((U (j+1))=12 ∧ (nextColumns U L (j+1))=4 ∧ (nextColumns (nextColumns U L) L (j+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=9 ∧ (carry U (L-(j+2)))=0 ∧ (carry (nextColumns U L) (L-(j+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+2)))=0) ∨
  ((U (j+1))=14 ∧ (nextColumns U L (j+1))=9 ∧ (nextColumns (nextColumns U L) L (j+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=9 ∧ (carry U (L-(j+2)))=1 ∧ (carry (nextColumns U L) (L-(j+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+2)))=0)) ∧
    carry U (j+2)=1 ∧
    carry (nextColumns U L) (j+2)=(nextColumns U L (j+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+2)=
      (nextColumns (nextColumns U L) L (j+1)+1)/10)) ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=1 ∧
    (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠17 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=9 →
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+2)=1 ∧
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1)) ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (j+2)=0 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (j+2)=0 ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=9 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=9 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2))=1 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) ((L+1)-(j+2))=1) ∨
       (carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=1 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=
          carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2)))))) ∧
      ((P j=8 ∨ P j=17) →
        (∃ base, (base=2 ∨ base=3 ∨ base=4 ∨ base=6) ∧
      U (j+1)=base+8 ∧ (P (j+1) = base + 9 * carry P (W - (j+1)) ∧
  carry P ((j+1) + 1) = carry P (W - (j+1))) ∧
      ((((P ((j+1) + 1)) + base = (U ((j+1) + 1)) + 9 * (carry P (W - ((j+1) + 1))) ∧ (carry P ((j+1) + 2)) = (carry P (W - ((j+1) + 1)))) ∨
  ((P ((j+1) + 1)) = 9 ∧ (carry P (W - (j+1))) = 1 ∧ (carry P (W - ((j+1) + 1))) = 0 ∧ (carry P (W - ((j+1) + 2))) = 0 ∧ (carry P ((j+1) + 2)) = 1 ∧ (U ((j+1) + 1)) + 1 = base) ∨
  ((P ((j+1) + 1)) = 9 ∧ (carry P (W - (j+1))) = 0 ∧ (carry P (W - ((j+1) + 1))) = 1 ∧ (carry P (W - ((j+1) + 2))) = 1 ∧ (carry P ((j+1) + 2)) = 0 ∧ (U ((j+1) + 1)) = base + 10)) ∧
    ((∃ nextBase, nextBase ≤ 9 ∧ (P ((j+1) + 1) = nextBase + 9 * carry P (W - ((j+1) + 1)) ∧
  carry P (((j+1) + 1) + 1) = carry P (W - ((j+1) + 1))) ∧ U ((j+1) + 1) = base + nextBase) ∨
     ((P ((j+1) + 1) = 9 ∧ carry P (((j+1) + 1) + 1) = 1 ∧ carry P (W - ((j+1) + 1)) = 0) ∧ U ((j+1) + 1) + 1 = base) ∨
     ((P ((j+1) + 1) = 9 ∧ carry P (((j+1) + 1) + 1) = 0 ∧ carry P (W - ((j+1) + 1)) = 1) ∧ U ((j+1) + 1) = base + 10))) ∧
      U ((j+1)+1)≤base+10)))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 →
        ((nextColumns (nextColumns (nextColumns U L) L) L (j+1)=9 ∧
    j+3<W ∧
    (((U (j+2))=9 ∧ (nextColumns U L (j+2))=0 ∧ (nextColumns (nextColumns U L) L (j+2))=1+(carry (nextColumns U L) (L-(j+3))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=3+2*(carry (nextColumns U L) (L-(j+3)))+(carry (nextColumns (nextColumns U L) L) (L-(j+3))) ∧ (carry U (L-(j+3)))=1) ∨
  ((U (j+2))=10 ∧ (nextColumns U L (j+2))=1+(carry U (L-(j+3))) ∧ (nextColumns (nextColumns U L) L (j+2))=3+2*(carry U (L-(j+3)))+(carry (nextColumns U L) (L-(j+3))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=7+4*(carry U (L-(j+3)))+2*(carry (nextColumns U L) (L-(j+3)))+(carry (nextColumns (nextColumns U L) L) (L-(j+3)))) ∨
  ((U (j+2))=11 ∧ (nextColumns U L (j+2))=3 ∧ (nextColumns (nextColumns U L) L (j+2))=7+(carry (nextColumns U L) (L-(j+3))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=15+2*(carry (nextColumns U L) (L-(j+3)))+(carry (nextColumns (nextColumns U L) L) (L-(j+3))) ∧ (carry U (L-(j+3)))=0) ∨
  ((U (j+2))=11 ∧ (nextColumns U L (j+2))=4 ∧ (nextColumns (nextColumns U L) L (j+2))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=9 ∧ (carry U (L-(j+3)))=1 ∧ (carry (nextColumns U L) (L-(j+3)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+3)))=0) ∨
  ((U (j+2))=14 ∧ (nextColumns U L (j+2))=9 ∧ (nextColumns (nextColumns U L) L (j+2))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=9 ∧ (carry U (L-(j+3)))=0 ∧ (carry (nextColumns U L) (L-(j+3)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+3)))=0)) ∧
    (∃ base, (base=3 ∨ base=4 ∨ base=5 ∨ base=8) ∧
      (P (j+2) = base + 9 * carry P (W - (j+2)) ∧
  carry P ((j+2) + 1) = carry P (W - (j+2))) ∧ U (j+2)=6+base) ∧
    carry U (L-(j+3))≤1 ∧
    carry (nextColumns U L) (L-(j+3))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+3))≤1 ∧
    carry U (j+3)=1 ∧
    carry (nextColumns U L) (j+3)=(nextColumns U L (j+2)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+3)=
      (nextColumns (nextColumns U L) L (j+2)+1)/10 ∧
    (U (j+2)=14 → ((j+2)+1<W ∧ U ((j+2)+1)=9 ∧
    nextColumns U L ((j+2)+1)=9 ∧
    nextColumns (nextColumns U L) L ((j+2)+1)=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L ((j+2)+1)=9 ∧
    (P ((j+2)+1) = 1 + 9 * carry P (W - ((j+2)+1)) ∧
  carry P (((j+2)+1) + 1) = carry P (W - ((j+2)+1))) ∧
    carry U ((j+2)+2)=1 ∧ carry (nextColumns U L) ((j+2)+2)=1 ∧
    carry (nextColumns (nextColumns U L) L) ((j+2)+2)=1 ∧
    carry U (L-((j+2)+2))=0 ∧ carry (nextColumns U L) (L-((j+2)+2))=0 ∧
    carry (nextColumns (nextColumns U L) L) (L-((j+2)+2))=0 ∧
    ((j+2)+2<W ∨ W=(j+2)+2) ∧
    (W=(j+2)+2 → P ((j+2)+1)=10)))) ∧
        (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=1 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠3 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠8 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠12 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠17 ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=9 →
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+2)=1 ∧
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+2))=carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1)) ∧
      carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((j+1)+2)=0 ∧
      carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((j+1)+2)=0 ∧
      ((carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=0 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=9 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=9 ∧
        carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))=1 ∧
        carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((L+1)-((j+1)+2))=1) ∨
       (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=1 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=0 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=
          carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))))))))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 → j+4<W)) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 →
      ∃ exit, j+3≤exit ∧ exit+1<V ∧ exit+2<W ∧ U (exit+1)≠9 ∧
      ((P exit = 1 + 9 * carry P (W - exit) ∧
  carry P (exit + 1) = carry P (W - exit)) ∧ U (exit+1)≠9 ∧
  (exit+2<W ∧
    (((U (exit+1))=0 ∧ (nextColumns U L (exit+1))=1+(carry U (L-(exit+2))) ∧ (nextColumns (nextColumns U L) L (exit+1))=3+2*(carry U (L-(exit+2)))+(carry (nextColumns U L) (L-(exit+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=7+4*(carry U (L-(exit+2)))+2*(carry (nextColumns U L) (L-(exit+2)))+(carry (nextColumns (nextColumns U L) L) (L-(exit+2)))) ∨
  ((U (exit+1))=1 ∧ (carry U (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=3 ∧ (nextColumns (nextColumns U L) L (exit+1))=7+(carry (nextColumns U L) (L-(exit+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=15+2*(carry (nextColumns U L) (L-(exit+2)))+(carry (nextColumns (nextColumns U L) L) (L-(exit+2)))) ∨
  ((U (exit+1))=1 ∧ (carry U (L-(exit+2)))=1 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=4 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9) ∨
  ((U (exit+1))=4 ∧ (carry U (L-(exit+2)))=0 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=9 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9) ∨
  ((U (exit+1))=9 ∧ (carry U (L-(exit+2)))=0 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=9 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9)) ∧
    (((U (exit+1))=0 ∧ (P (exit+1) = 9 ∧ carry P ((exit+1) + 1) = 1 ∧ carry P (W - (exit+1)) = 0)) ∨
  ((U (exit+1))=1 ∧ (P (exit+1) = 0 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1)))) ∨
  ((U (exit+1))=4 ∧ (P (exit+1) = 3 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1)))) ∨
  ((U (exit+1))=9 ∧ (P (exit+1) = 8 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1))))) ∧
    carry U (L-(exit+2))≤1 ∧ carry (nextColumns U L) (L-(exit+2))≤1 ∧ carry (nextColumns (nextColumns U L) L) (L-(exit+2))≤1 ∧
    carry U (exit+2)=(U (exit+1)+1)/10 ∧
    carry (nextColumns U L) (exit+2)=(nextColumns U L (exit+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (exit+2)=(nextColumns (nextColumns U L) L (exit+1)+1)/10 ∧
    (U (exit+1)=9 → (P (exit+1) = 8 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1))) ∧ (U (exit+1)=9 ∧ nextColumns U L (exit+1)=9 ∧
  nextColumns (nextColumns U L) L (exit+1)=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)=9) ∧
      carry U (exit+2)=1 ∧ carry (nextColumns U L) (exit+2)=1 ∧
      carry (nextColumns (nextColumns U L) L) (exit+2)=1 ∧
      carry U (L-(exit+2))=0 ∧ carry (nextColumns U L) (L-(exit+2))=0 ∧ carry (nextColumns (nextColumns U L) L) (L-(exit+2))=0)) ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠3 ∧ nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠8 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠12 ∧ nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠17 ∧
  (U (exit+1)=0 ∨ U (exit+1)=1 ∨ U (exit+1)=4)) ∧ ((∃ base, base ≤ 9 ∧ (A (exit+1) = base + 9 * carry A (V - (exit+1)) ∧
  carry A ((exit+1) + 1) = carry A (V - (exit+1)))) ∨ (A (exit+1) = 9 ∧ carry A ((exit+1) + 1) = 1 ∧ carry A (V - (exit+1)) = 0) ∨ (A (exit+1) = 9 ∧ carry A ((exit+1) + 1) = 0 ∧ carry A (V - (exit+1)) = 1)) ∧
      (∀ k, j+3≤k → k≤exit →
        ((k<W ∧ ((P k = 1 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∨ (P k = 8 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k))) ∧ (U k=9 ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9) ∧
  carry U (k+1)=1 ∧ carry (nextColumns U L) (k+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (k+1)=1 ∧
  carry U (L-(k+1))=0 ∧ carry (nextColumns U L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) ∧ ((∃ base, base ≤ 9 ∧ (A k = base + 9 * carry A (V - k) ∧
  carry A (k + 1) = carry A (V - k))) ∨ (A k = 9 ∧ carry A (k + 1) = 1 ∧ carry A (V - k) = 0) ∨ (A k = 9 ∧ carry A (k + 1) = 0 ∧ carry A (V - k) = 1)) ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) k=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) k=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (k+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (k+1)=0)) ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+3+1))) ∧
      (∀ k, j+3≤k → k<exit → ((((P k = 1 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ (P (k+1) = 8 + 9 * carry P (W - (k+1)) ∧
  carry P ((k+1) + 1) = carry P (W - (k+1)))) ∨
  ((P k = 8 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ (P (k+1) = 1 + 9 * carry P (W - (k+1)) ∧
  carry P ((k+1) + 1) = carry P (W - (k+1))))) ∧
  carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1)))))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 →
        ∃ exit, (j+3≤exit ∧ exit+1<V ∧ exit+2<W ∧ U (exit+1)≠9 ∧
      ((P exit = 1 + 9 * carry P (W - exit) ∧
  carry P (exit + 1) = carry P (W - exit)) ∧ U (exit+1)≠9 ∧
  (exit+2<W ∧
    (((U (exit+1))=0 ∧ (nextColumns U L (exit+1))=1+(carry U (L-(exit+2))) ∧ (nextColumns (nextColumns U L) L (exit+1))=3+2*(carry U (L-(exit+2)))+(carry (nextColumns U L) (L-(exit+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=7+4*(carry U (L-(exit+2)))+2*(carry (nextColumns U L) (L-(exit+2)))+(carry (nextColumns (nextColumns U L) L) (L-(exit+2)))) ∨
  ((U (exit+1))=1 ∧ (carry U (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=3 ∧ (nextColumns (nextColumns U L) L (exit+1))=7+(carry (nextColumns U L) (L-(exit+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=15+2*(carry (nextColumns U L) (L-(exit+2)))+(carry (nextColumns (nextColumns U L) L) (L-(exit+2)))) ∨
  ((U (exit+1))=1 ∧ (carry U (L-(exit+2)))=1 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=4 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9) ∨
  ((U (exit+1))=4 ∧ (carry U (L-(exit+2)))=0 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=9 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9) ∨
  ((U (exit+1))=9 ∧ (carry U (L-(exit+2)))=0 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=9 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9)) ∧
    (((U (exit+1))=0 ∧ (P (exit+1) = 9 ∧ carry P ((exit+1) + 1) = 1 ∧ carry P (W - (exit+1)) = 0)) ∨
  ((U (exit+1))=1 ∧ (P (exit+1) = 0 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1)))) ∨
  ((U (exit+1))=4 ∧ (P (exit+1) = 3 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1)))) ∨
  ((U (exit+1))=9 ∧ (P (exit+1) = 8 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1))))) ∧
    carry U (L-(exit+2))≤1 ∧ carry (nextColumns U L) (L-(exit+2))≤1 ∧ carry (nextColumns (nextColumns U L) L) (L-(exit+2))≤1 ∧
    carry U (exit+2)=(U (exit+1)+1)/10 ∧
    carry (nextColumns U L) (exit+2)=(nextColumns U L (exit+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (exit+2)=(nextColumns (nextColumns U L) L (exit+1)+1)/10 ∧
    (U (exit+1)=9 → (P (exit+1) = 8 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1))) ∧ (U (exit+1)=9 ∧ nextColumns U L (exit+1)=9 ∧
  nextColumns (nextColumns U L) L (exit+1)=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)=9) ∧
      carry U (exit+2)=1 ∧ carry (nextColumns U L) (exit+2)=1 ∧
      carry (nextColumns (nextColumns U L) L) (exit+2)=1 ∧
      carry U (L-(exit+2))=0 ∧ carry (nextColumns U L) (L-(exit+2))=0 ∧ carry (nextColumns (nextColumns U L) L) (L-(exit+2))=0)) ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠3 ∧ nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠8 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠12 ∧ nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠17 ∧
  (U (exit+1)=0 ∨ U (exit+1)=1 ∨ U (exit+1)=4)) ∧ ((∃ base, base ≤ 9 ∧ (A (exit+1) = base + 9 * carry A (V - (exit+1)) ∧
  carry A ((exit+1) + 1) = carry A (V - (exit+1)))) ∨ (A (exit+1) = 9 ∧ carry A ((exit+1) + 1) = 1 ∧ carry A (V - (exit+1)) = 0) ∨ (A (exit+1) = 9 ∧ carry A ((exit+1) + 1) = 0 ∧ carry A (V - (exit+1)) = 1)) ∧
      (∀ k, j+3≤k → k≤exit →
        ((k<W ∧ ((P k = 1 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∨ (P k = 8 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k))) ∧ (U k=9 ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9) ∧
  carry U (k+1)=1 ∧ carry (nextColumns U L) (k+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (k+1)=1 ∧
  carry U (L-(k+1))=0 ∧ carry (nextColumns U L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) ∧ ((∃ base, base ≤ 9 ∧ (A k = base + 9 * carry A (V - k) ∧
  carry A (k + 1) = carry A (V - k))) ∨ (A k = 9 ∧ carry A (k + 1) = 1 ∧ carry A (V - k) = 0) ∨ (A k = 9 ∧ carry A (k + 1) = 0 ∧ carry A (V - k) = 1)) ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) k=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) k=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (k+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (k+1)=0)) ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+3+1))) ∧
      (∀ k, j+3≤k → k<exit → ((((P k = 1 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ (P (k+1) = 8 + 9 * carry P (W - (k+1)) ∧
  carry P ((k+1) + 1) = carry P (W - (k+1)))) ∨
  ((P k = 8 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ (P (k+1) = 1 + 9 * carry P (W - (k+1)) ∧
  carry P ((k+1) + 1) = carry P (W - (k+1))))) ∧
  carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))))) ∧
          (U (exit+1)=0 → (∃ finish base, (exit+1)<finish ∧ finish<W ∧ base≤8 ∧
    (P finish = base + 9 * carry P (W - finish) ∧
  carry P (finish + 1) = carry P (W - finish)) ∧ U finish=base+10 ∧
    (∀ s, (exit+1)≤s → s<finish →
      (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ ((exit+1)<s → U s=9)))))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 →
        ∃ exit, ((j+3≤exit ∧ exit+1<V ∧ exit+2<W ∧ U (exit+1)≠9 ∧
      ((P exit = 1 + 9 * carry P (W - exit) ∧
  carry P (exit + 1) = carry P (W - exit)) ∧ U (exit+1)≠9 ∧
  (exit+2<W ∧
    (((U (exit+1))=0 ∧ (nextColumns U L (exit+1))=1+(carry U (L-(exit+2))) ∧ (nextColumns (nextColumns U L) L (exit+1))=3+2*(carry U (L-(exit+2)))+(carry (nextColumns U L) (L-(exit+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=7+4*(carry U (L-(exit+2)))+2*(carry (nextColumns U L) (L-(exit+2)))+(carry (nextColumns (nextColumns U L) L) (L-(exit+2)))) ∨
  ((U (exit+1))=1 ∧ (carry U (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=3 ∧ (nextColumns (nextColumns U L) L (exit+1))=7+(carry (nextColumns U L) (L-(exit+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=15+2*(carry (nextColumns U L) (L-(exit+2)))+(carry (nextColumns (nextColumns U L) L) (L-(exit+2)))) ∨
  ((U (exit+1))=1 ∧ (carry U (L-(exit+2)))=1 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=4 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9) ∨
  ((U (exit+1))=4 ∧ (carry U (L-(exit+2)))=0 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=9 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9) ∨
  ((U (exit+1))=9 ∧ (carry U (L-(exit+2)))=0 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=9 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9)) ∧
    (((U (exit+1))=0 ∧ (P (exit+1) = 9 ∧ carry P ((exit+1) + 1) = 1 ∧ carry P (W - (exit+1)) = 0)) ∨
  ((U (exit+1))=1 ∧ (P (exit+1) = 0 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1)))) ∨
  ((U (exit+1))=4 ∧ (P (exit+1) = 3 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1)))) ∨
  ((U (exit+1))=9 ∧ (P (exit+1) = 8 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1))))) ∧
    carry U (L-(exit+2))≤1 ∧ carry (nextColumns U L) (L-(exit+2))≤1 ∧ carry (nextColumns (nextColumns U L) L) (L-(exit+2))≤1 ∧
    carry U (exit+2)=(U (exit+1)+1)/10 ∧
    carry (nextColumns U L) (exit+2)=(nextColumns U L (exit+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (exit+2)=(nextColumns (nextColumns U L) L (exit+1)+1)/10 ∧
    (U (exit+1)=9 → (P (exit+1) = 8 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1))) ∧ (U (exit+1)=9 ∧ nextColumns U L (exit+1)=9 ∧
  nextColumns (nextColumns U L) L (exit+1)=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)=9) ∧
      carry U (exit+2)=1 ∧ carry (nextColumns U L) (exit+2)=1 ∧
      carry (nextColumns (nextColumns U L) L) (exit+2)=1 ∧
      carry U (L-(exit+2))=0 ∧ carry (nextColumns U L) (L-(exit+2))=0 ∧ carry (nextColumns (nextColumns U L) L) (L-(exit+2))=0)) ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠3 ∧ nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠8 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠12 ∧ nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠17 ∧
  (U (exit+1)=0 ∨ U (exit+1)=1 ∨ U (exit+1)=4)) ∧ ((∃ base, base ≤ 9 ∧ (A (exit+1) = base + 9 * carry A (V - (exit+1)) ∧
  carry A ((exit+1) + 1) = carry A (V - (exit+1)))) ∨ (A (exit+1) = 9 ∧ carry A ((exit+1) + 1) = 1 ∧ carry A (V - (exit+1)) = 0) ∨ (A (exit+1) = 9 ∧ carry A ((exit+1) + 1) = 0 ∧ carry A (V - (exit+1)) = 1)) ∧
      (∀ k, j+3≤k → k≤exit →
        ((k<W ∧ ((P k = 1 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∨ (P k = 8 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k))) ∧ (U k=9 ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9) ∧
  carry U (k+1)=1 ∧ carry (nextColumns U L) (k+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (k+1)=1 ∧
  carry U (L-(k+1))=0 ∧ carry (nextColumns U L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) ∧ ((∃ base, base ≤ 9 ∧ (A k = base + 9 * carry A (V - k) ∧
  carry A (k + 1) = carry A (V - k))) ∨ (A k = 9 ∧ carry A (k + 1) = 1 ∧ carry A (V - k) = 0) ∨ (A k = 9 ∧ carry A (k + 1) = 0 ∧ carry A (V - k) = 1)) ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) k=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) k=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (k+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (k+1)=0)) ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+3+1))) ∧
      (∀ k, j+3≤k → k<exit → ((((P k = 1 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ (P (k+1) = 8 + 9 * carry P (W - (k+1)) ∧
  carry P ((k+1) + 1) = carry P (W - (k+1)))) ∨
  ((P k = 8 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ (P (k+1) = 1 + 9 * carry P (W - (k+1)) ∧
  carry P ((k+1) + 1) = carry P (W - (k+1))))) ∧
  carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))))) ∧
          (U (exit+1)=0 → (∃ finish base, (exit+1)<finish ∧ finish<W ∧ base≤8 ∧
    (P finish = base + 9 * carry P (W - finish) ∧
  carry P (finish + 1) = carry P (W - finish)) ∧ U finish=base+10 ∧
    (∀ s, (exit+1)≤s → s<finish →
      (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ ((exit+1)<s → U s=9))))) ∧
          ((U (exit+1)=0 ∨ U (exit+1)=1) → (∃ finishIndex, (exit+1)≤finishIndex ∧ finishIndex+1<W ∧ (∃ base, 1≤base ∧ base≤9 ∧ (P (finishIndex+1) = base + 9 * carry P (W - (finishIndex+1)) ∧
  carry P ((finishIndex+1) + 1) = carry P (W - (finishIndex+1))) ∧
    (((P finishIndex = 9 ∧ carry P (finishIndex + 1) = 1 ∧ carry P (W - finishIndex) = 0) ∧ base≤8 ∧ U (finishIndex+1)=base+10) ∨
     ((P finishIndex = 0 + 9 * carry P (W - finishIndex) ∧
  carry P (finishIndex + 1) = carry P (W - finishIndex)) ∧ U (finishIndex+1)=base) ∨
     ((P finishIndex = 9 ∧ carry P (finishIndex + 1) = 0 ∧ carry P (W - finishIndex) = 1) ∧ U (finishIndex+1)+1=base))) ∧
    (∀ s, (exit+1)≤s → s≤finishIndex → ((P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∨ (P s = 0 + 9 * carry P (W - s) ∧
  carry P (s + 1) = carry P (W - s)) ∨ (P s = 9 ∧ carry P (s + 1) = 0 ∧ carry P (W - s) = 1))) ∧
    (∀ s, (exit+1)≤s → s<finishIndex → (((P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ (P (s+1) = 9 ∧ carry P ((s+1) + 1) = 1 ∧ carry P (W - (s+1)) = 0) ∧ U (s+1)=9) ∨
  ((P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ (P (s+1) = 0 + 9 * carry P (W - (s+1)) ∧
  carry P ((s+1) + 1) = carry P (W - (s+1))) ∧ U (s+1)=10) ∨
  ((P s = 0 + 9 * carry P (W - s) ∧
  carry P (s + 1) = carry P (W - s)) ∧ (P (s+1) = 0 + 9 * carry P (W - (s+1)) ∧
  carry P ((s+1) + 1) = carry P (W - (s+1))) ∧ U (s+1)=0) ∨
  ((P s = 0 + 9 * carry P (W - s) ∧
  carry P (s + 1) = carry P (W - s)) ∧ (P (s+1) = 9 ∧ carry P ((s+1) + 1) = 0 ∧ carry P (W - (s+1)) = 1) ∧ U (s+1)=10) ∨
  ((P s = 9 ∧ carry P (s + 1) = 0 ∧ carry P (W - s) = 1) ∧ (P (s+1) = 9 ∧ carry P ((s+1) + 1) = 0 ∧ carry P (W - (s+1)) = 1) ∧ U (s+1)=9)))))))) ∧
    (∃ j, ((((((i≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, i≤k → k≤j →
        (k+1<W ∧
  ((P k=1 ∨ P k=10) ∨ (P k=8 ∨ P k=17)) ∧
  carry P (k+1)=P k/10 ∧ carry P (W-k)=P k/10 ∧
  carry U (k+1)=0 ∧
  carry (nextColumns U L) (k+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (k+1)=1 ∧
  carry U (L-(k+1))=1 ∧
  carry (nextColumns U L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) ∧ ((∃ base, base≤9 ∧ (A k=base+9*carry A (V-k) ∧ carry A (k+1)=carry A (V-k))) ∨
  (A k=9 ∧ carry A (k+1)=1 ∧ carry A (V-k)=0) ∨
  (A k=9 ∧ carry A (k+1)=0 ∧ carry A (V-k)=1)) ∧
        ((nextColumns (nextColumns (nextColumns U L) L) L) k=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) k=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (k+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (k+1)=0) ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+1))) ∧
      (∀ k, i<k → k≤j → (U k=9 ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9)) ∧
      (∀ k, i≤k → k<j → ((((P k)=1 ∨ (P k)=10) ∧ ((P (k+1))=8 ∨ (P (k+1))=17)) ∨
  (((P k)=8 ∨ (P k)=17) ∧ ((P (k+1))=1 ∨ (P (k+1))=10)))) ∧
      ((∃ base, base≤9 ∧ (A (j+1)=base+9*carry A (V-(j+1)) ∧ carry A ((j+1)+1)=carry A (V-(j+1)))) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=1 ∧ carry A (V-(j+1))=0) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=0 ∧ carry A (V-(j+1))=1)) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11) ∧
      ((P j=8 ∨ P j=17) →
      (j+2<W ∧
    (U (j+1)=10 ∨ U (j+1)=11 ∨ U (j+1)=12 ∨ U (j+1)=14) ∧
    ((P (j+1)+8=U (j+1) ∧ carry P (W-(j+1))=0 ∧ carry P (j+2)=0) ∨
     (P (j+1)=U (j+1)+1 ∧ carry P (W-(j+1))=1 ∧ carry P (j+2)=1)) ∧
    carry U (L-(j+2))≤1 ∧
    carry (nextColumns U L) (L-(j+2))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+2))≤1 ∧
    (((U (j+1))=10 ∧ (nextColumns U L (j+1))=(carry U (L-(j+2))) ∧ (nextColumns (nextColumns U L) L (j+1))=1+2*(carry U (L-(j+2)))+(carry (nextColumns U L) (L-(j+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=3+4*(carry U (L-(j+2)))+2*(carry (nextColumns U L) (L-(j+2)))+(carry (nextColumns (nextColumns U L) L) (L-(j+2)))) ∨
  ((U (j+1))=11 ∧ (nextColumns U L (j+1))=2+(carry U (L-(j+2))) ∧ (nextColumns (nextColumns U L) L (j+1))=5+2*(carry U (L-(j+2)))+(carry (nextColumns U L) (L-(j+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=11+4*(carry U (L-(j+2)))+2*(carry (nextColumns U L) (L-(j+2)))+(carry (nextColumns (nextColumns U L) L) (L-(j+2)))) ∨
  ((U (j+1))=12 ∧ (nextColumns U L (j+1))=4 ∧ (nextColumns (nextColumns U L) L (j+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=9 ∧ (carry U (L-(j+2)))=0 ∧ (carry (nextColumns U L) (L-(j+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+2)))=0) ∨
  ((U (j+1))=14 ∧ (nextColumns U L (j+1))=9 ∧ (nextColumns (nextColumns U L) L (j+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=9 ∧ (carry U (L-(j+2)))=1 ∧ (carry (nextColumns U L) (L-(j+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+2)))=0)) ∧
    carry U (j+2)=1 ∧
    carry (nextColumns U L) (j+2)=(nextColumns U L (j+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+2)=
      (nextColumns (nextColumns U L) L (j+1)+1)/10)) ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=1 ∧
    (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠17 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=9 →
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+2)=1 ∧
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1)) ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (j+2)=0 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (j+2)=0 ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=9 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=9 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2))=1 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) ((L+1)-(j+2))=1) ∨
       (carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=1 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=
          carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2)))))) ∧
      ((P j=8 ∨ P j=17) →
        (∃ base, (base=2 ∨ base=3 ∨ base=4 ∨ base=6) ∧
      U (j+1)=base+8 ∧ (P (j+1) = base + 9 * carry P (W - (j+1)) ∧
  carry P ((j+1) + 1) = carry P (W - (j+1))) ∧
      ((((P ((j+1) + 1)) + base = (U ((j+1) + 1)) + 9 * (carry P (W - ((j+1) + 1))) ∧ (carry P ((j+1) + 2)) = (carry P (W - ((j+1) + 1)))) ∨
  ((P ((j+1) + 1)) = 9 ∧ (carry P (W - (j+1))) = 1 ∧ (carry P (W - ((j+1) + 1))) = 0 ∧ (carry P (W - ((j+1) + 2))) = 0 ∧ (carry P ((j+1) + 2)) = 1 ∧ (U ((j+1) + 1)) + 1 = base) ∨
  ((P ((j+1) + 1)) = 9 ∧ (carry P (W - (j+1))) = 0 ∧ (carry P (W - ((j+1) + 1))) = 1 ∧ (carry P (W - ((j+1) + 2))) = 1 ∧ (carry P ((j+1) + 2)) = 0 ∧ (U ((j+1) + 1)) = base + 10)) ∧
    ((∃ nextBase, nextBase ≤ 9 ∧ (P ((j+1) + 1) = nextBase + 9 * carry P (W - ((j+1) + 1)) ∧
  carry P (((j+1) + 1) + 1) = carry P (W - ((j+1) + 1))) ∧ U ((j+1) + 1) = base + nextBase) ∨
     ((P ((j+1) + 1) = 9 ∧ carry P (((j+1) + 1) + 1) = 1 ∧ carry P (W - ((j+1) + 1)) = 0) ∧ U ((j+1) + 1) + 1 = base) ∨
     ((P ((j+1) + 1) = 9 ∧ carry P (((j+1) + 1) + 1) = 0 ∧ carry P (W - ((j+1) + 1)) = 1) ∧ U ((j+1) + 1) = base + 10))) ∧
      U ((j+1)+1)≤base+10)))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 →
        ((nextColumns (nextColumns (nextColumns U L) L) L (j+1)=9 ∧
    j+3<W ∧
    (((U (j+2))=9 ∧ (nextColumns U L (j+2))=0 ∧ (nextColumns (nextColumns U L) L (j+2))=1+(carry (nextColumns U L) (L-(j+3))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=3+2*(carry (nextColumns U L) (L-(j+3)))+(carry (nextColumns (nextColumns U L) L) (L-(j+3))) ∧ (carry U (L-(j+3)))=1) ∨
  ((U (j+2))=10 ∧ (nextColumns U L (j+2))=1+(carry U (L-(j+3))) ∧ (nextColumns (nextColumns U L) L (j+2))=3+2*(carry U (L-(j+3)))+(carry (nextColumns U L) (L-(j+3))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=7+4*(carry U (L-(j+3)))+2*(carry (nextColumns U L) (L-(j+3)))+(carry (nextColumns (nextColumns U L) L) (L-(j+3)))) ∨
  ((U (j+2))=11 ∧ (nextColumns U L (j+2))=3 ∧ (nextColumns (nextColumns U L) L (j+2))=7+(carry (nextColumns U L) (L-(j+3))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=15+2*(carry (nextColumns U L) (L-(j+3)))+(carry (nextColumns (nextColumns U L) L) (L-(j+3))) ∧ (carry U (L-(j+3)))=0) ∨
  ((U (j+2))=11 ∧ (nextColumns U L (j+2))=4 ∧ (nextColumns (nextColumns U L) L (j+2))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=9 ∧ (carry U (L-(j+3)))=1 ∧ (carry (nextColumns U L) (L-(j+3)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+3)))=0) ∨
  ((U (j+2))=14 ∧ (nextColumns U L (j+2))=9 ∧ (nextColumns (nextColumns U L) L (j+2))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=9 ∧ (carry U (L-(j+3)))=0 ∧ (carry (nextColumns U L) (L-(j+3)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+3)))=0)) ∧
    (∃ base, (base=3 ∨ base=4 ∨ base=5 ∨ base=8) ∧
      (P (j+2) = base + 9 * carry P (W - (j+2)) ∧
  carry P ((j+2) + 1) = carry P (W - (j+2))) ∧ U (j+2)=6+base) ∧
    carry U (L-(j+3))≤1 ∧
    carry (nextColumns U L) (L-(j+3))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+3))≤1 ∧
    carry U (j+3)=1 ∧
    carry (nextColumns U L) (j+3)=(nextColumns U L (j+2)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+3)=
      (nextColumns (nextColumns U L) L (j+2)+1)/10 ∧
    (U (j+2)=14 → ((j+2)+1<W ∧ U ((j+2)+1)=9 ∧
    nextColumns U L ((j+2)+1)=9 ∧
    nextColumns (nextColumns U L) L ((j+2)+1)=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L ((j+2)+1)=9 ∧
    (P ((j+2)+1) = 1 + 9 * carry P (W - ((j+2)+1)) ∧
  carry P (((j+2)+1) + 1) = carry P (W - ((j+2)+1))) ∧
    carry U ((j+2)+2)=1 ∧ carry (nextColumns U L) ((j+2)+2)=1 ∧
    carry (nextColumns (nextColumns U L) L) ((j+2)+2)=1 ∧
    carry U (L-((j+2)+2))=0 ∧ carry (nextColumns U L) (L-((j+2)+2))=0 ∧
    carry (nextColumns (nextColumns U L) L) (L-((j+2)+2))=0 ∧
    ((j+2)+2<W ∨ W=(j+2)+2) ∧
    (W=(j+2)+2 → P ((j+2)+1)=10)))) ∧
        (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=1 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠3 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠8 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠12 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠17 ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=9 →
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+2)=1 ∧
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+2))=carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1)) ∧
      carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((j+1)+2)=0 ∧
      carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((j+1)+2)=0 ∧
      ((carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=0 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=9 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=9 ∧
        carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))=1 ∧
        carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((L+1)-((j+1)+2))=1) ∨
       (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=1 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=0 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=
          carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))))))))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 → j+4<W)) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 →
      ∃ exit, j+3≤exit ∧ exit+1<V ∧ exit+2<W ∧ U (exit+1)≠9 ∧
      ((P exit = 1 + 9 * carry P (W - exit) ∧
  carry P (exit + 1) = carry P (W - exit)) ∧ U (exit+1)≠9 ∧
  (exit+2<W ∧
    (((U (exit+1))=0 ∧ (nextColumns U L (exit+1))=1+(carry U (L-(exit+2))) ∧ (nextColumns (nextColumns U L) L (exit+1))=3+2*(carry U (L-(exit+2)))+(carry (nextColumns U L) (L-(exit+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=7+4*(carry U (L-(exit+2)))+2*(carry (nextColumns U L) (L-(exit+2)))+(carry (nextColumns (nextColumns U L) L) (L-(exit+2)))) ∨
  ((U (exit+1))=1 ∧ (carry U (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=3 ∧ (nextColumns (nextColumns U L) L (exit+1))=7+(carry (nextColumns U L) (L-(exit+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=15+2*(carry (nextColumns U L) (L-(exit+2)))+(carry (nextColumns (nextColumns U L) L) (L-(exit+2)))) ∨
  ((U (exit+1))=1 ∧ (carry U (L-(exit+2)))=1 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=4 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9) ∨
  ((U (exit+1))=4 ∧ (carry U (L-(exit+2)))=0 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=9 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9) ∨
  ((U (exit+1))=9 ∧ (carry U (L-(exit+2)))=0 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=9 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9)) ∧
    (((U (exit+1))=0 ∧ (P (exit+1) = 9 ∧ carry P ((exit+1) + 1) = 1 ∧ carry P (W - (exit+1)) = 0)) ∨
  ((U (exit+1))=1 ∧ (P (exit+1) = 0 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1)))) ∨
  ((U (exit+1))=4 ∧ (P (exit+1) = 3 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1)))) ∨
  ((U (exit+1))=9 ∧ (P (exit+1) = 8 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1))))) ∧
    carry U (L-(exit+2))≤1 ∧ carry (nextColumns U L) (L-(exit+2))≤1 ∧ carry (nextColumns (nextColumns U L) L) (L-(exit+2))≤1 ∧
    carry U (exit+2)=(U (exit+1)+1)/10 ∧
    carry (nextColumns U L) (exit+2)=(nextColumns U L (exit+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (exit+2)=(nextColumns (nextColumns U L) L (exit+1)+1)/10 ∧
    (U (exit+1)=9 → (P (exit+1) = 8 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1))) ∧ (U (exit+1)=9 ∧ nextColumns U L (exit+1)=9 ∧
  nextColumns (nextColumns U L) L (exit+1)=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)=9) ∧
      carry U (exit+2)=1 ∧ carry (nextColumns U L) (exit+2)=1 ∧
      carry (nextColumns (nextColumns U L) L) (exit+2)=1 ∧
      carry U (L-(exit+2))=0 ∧ carry (nextColumns U L) (L-(exit+2))=0 ∧ carry (nextColumns (nextColumns U L) L) (L-(exit+2))=0)) ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠3 ∧ nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠8 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠12 ∧ nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠17 ∧
  (U (exit+1)=0 ∨ U (exit+1)=1 ∨ U (exit+1)=4)) ∧ ((∃ base, base ≤ 9 ∧ (A (exit+1) = base + 9 * carry A (V - (exit+1)) ∧
  carry A ((exit+1) + 1) = carry A (V - (exit+1)))) ∨ (A (exit+1) = 9 ∧ carry A ((exit+1) + 1) = 1 ∧ carry A (V - (exit+1)) = 0) ∨ (A (exit+1) = 9 ∧ carry A ((exit+1) + 1) = 0 ∧ carry A (V - (exit+1)) = 1)) ∧
      (∀ k, j+3≤k → k≤exit →
        ((k<W ∧ ((P k = 1 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∨ (P k = 8 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k))) ∧ (U k=9 ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9) ∧
  carry U (k+1)=1 ∧ carry (nextColumns U L) (k+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (k+1)=1 ∧
  carry U (L-(k+1))=0 ∧ carry (nextColumns U L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) ∧ ((∃ base, base ≤ 9 ∧ (A k = base + 9 * carry A (V - k) ∧
  carry A (k + 1) = carry A (V - k))) ∨ (A k = 9 ∧ carry A (k + 1) = 1 ∧ carry A (V - k) = 0) ∨ (A k = 9 ∧ carry A (k + 1) = 0 ∧ carry A (V - k) = 1)) ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) k=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) k=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (k+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (k+1)=0)) ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+3+1))) ∧
      (∀ k, j+3≤k → k<exit → ((((P k = 1 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ (P (k+1) = 8 + 9 * carry P (W - (k+1)) ∧
  carry P ((k+1) + 1) = carry P (W - (k+1)))) ∨
  ((P k = 8 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ (P (k+1) = 1 + 9 * carry P (W - (k+1)) ∧
  carry P ((k+1) + 1) = carry P (W - (k+1))))) ∧
  carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1)))))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 →
        ∃ exit, (j+3≤exit ∧ exit+1<V ∧ exit+2<W ∧ U (exit+1)≠9 ∧
      ((P exit = 1 + 9 * carry P (W - exit) ∧
  carry P (exit + 1) = carry P (W - exit)) ∧ U (exit+1)≠9 ∧
  (exit+2<W ∧
    (((U (exit+1))=0 ∧ (nextColumns U L (exit+1))=1+(carry U (L-(exit+2))) ∧ (nextColumns (nextColumns U L) L (exit+1))=3+2*(carry U (L-(exit+2)))+(carry (nextColumns U L) (L-(exit+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=7+4*(carry U (L-(exit+2)))+2*(carry (nextColumns U L) (L-(exit+2)))+(carry (nextColumns (nextColumns U L) L) (L-(exit+2)))) ∨
  ((U (exit+1))=1 ∧ (carry U (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=3 ∧ (nextColumns (nextColumns U L) L (exit+1))=7+(carry (nextColumns U L) (L-(exit+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=15+2*(carry (nextColumns U L) (L-(exit+2)))+(carry (nextColumns (nextColumns U L) L) (L-(exit+2)))) ∨
  ((U (exit+1))=1 ∧ (carry U (L-(exit+2)))=1 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=4 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9) ∨
  ((U (exit+1))=4 ∧ (carry U (L-(exit+2)))=0 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=9 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9) ∨
  ((U (exit+1))=9 ∧ (carry U (L-(exit+2)))=0 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=9 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9)) ∧
    (((U (exit+1))=0 ∧ (P (exit+1) = 9 ∧ carry P ((exit+1) + 1) = 1 ∧ carry P (W - (exit+1)) = 0)) ∨
  ((U (exit+1))=1 ∧ (P (exit+1) = 0 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1)))) ∨
  ((U (exit+1))=4 ∧ (P (exit+1) = 3 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1)))) ∨
  ((U (exit+1))=9 ∧ (P (exit+1) = 8 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1))))) ∧
    carry U (L-(exit+2))≤1 ∧ carry (nextColumns U L) (L-(exit+2))≤1 ∧ carry (nextColumns (nextColumns U L) L) (L-(exit+2))≤1 ∧
    carry U (exit+2)=(U (exit+1)+1)/10 ∧
    carry (nextColumns U L) (exit+2)=(nextColumns U L (exit+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (exit+2)=(nextColumns (nextColumns U L) L (exit+1)+1)/10 ∧
    (U (exit+1)=9 → (P (exit+1) = 8 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1))) ∧ (U (exit+1)=9 ∧ nextColumns U L (exit+1)=9 ∧
  nextColumns (nextColumns U L) L (exit+1)=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)=9) ∧
      carry U (exit+2)=1 ∧ carry (nextColumns U L) (exit+2)=1 ∧
      carry (nextColumns (nextColumns U L) L) (exit+2)=1 ∧
      carry U (L-(exit+2))=0 ∧ carry (nextColumns U L) (L-(exit+2))=0 ∧ carry (nextColumns (nextColumns U L) L) (L-(exit+2))=0)) ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠3 ∧ nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠8 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠12 ∧ nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠17 ∧
  (U (exit+1)=0 ∨ U (exit+1)=1 ∨ U (exit+1)=4)) ∧ ((∃ base, base ≤ 9 ∧ (A (exit+1) = base + 9 * carry A (V - (exit+1)) ∧
  carry A ((exit+1) + 1) = carry A (V - (exit+1)))) ∨ (A (exit+1) = 9 ∧ carry A ((exit+1) + 1) = 1 ∧ carry A (V - (exit+1)) = 0) ∨ (A (exit+1) = 9 ∧ carry A ((exit+1) + 1) = 0 ∧ carry A (V - (exit+1)) = 1)) ∧
      (∀ k, j+3≤k → k≤exit →
        ((k<W ∧ ((P k = 1 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∨ (P k = 8 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k))) ∧ (U k=9 ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9) ∧
  carry U (k+1)=1 ∧ carry (nextColumns U L) (k+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (k+1)=1 ∧
  carry U (L-(k+1))=0 ∧ carry (nextColumns U L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) ∧ ((∃ base, base ≤ 9 ∧ (A k = base + 9 * carry A (V - k) ∧
  carry A (k + 1) = carry A (V - k))) ∨ (A k = 9 ∧ carry A (k + 1) = 1 ∧ carry A (V - k) = 0) ∨ (A k = 9 ∧ carry A (k + 1) = 0 ∧ carry A (V - k) = 1)) ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) k=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) k=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (k+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (k+1)=0)) ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+3+1))) ∧
      (∀ k, j+3≤k → k<exit → ((((P k = 1 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ (P (k+1) = 8 + 9 * carry P (W - (k+1)) ∧
  carry P ((k+1) + 1) = carry P (W - (k+1)))) ∨
  ((P k = 8 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ (P (k+1) = 1 + 9 * carry P (W - (k+1)) ∧
  carry P ((k+1) + 1) = carry P (W - (k+1))))) ∧
  carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))))) ∧
          (U (exit+1)=0 → (∃ finish base, (exit+1)<finish ∧ finish<W ∧ base≤8 ∧
    (P finish = base + 9 * carry P (W - finish) ∧
  carry P (finish + 1) = carry P (W - finish)) ∧ U finish=base+10 ∧
    (∀ s, (exit+1)≤s → s<finish →
      (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ ((exit+1)<s → U s=9)))))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 →
        ∃ exit, ((j+3≤exit ∧ exit+1<V ∧ exit+2<W ∧ U (exit+1)≠9 ∧
      ((P exit = 1 + 9 * carry P (W - exit) ∧
  carry P (exit + 1) = carry P (W - exit)) ∧ U (exit+1)≠9 ∧
  (exit+2<W ∧
    (((U (exit+1))=0 ∧ (nextColumns U L (exit+1))=1+(carry U (L-(exit+2))) ∧ (nextColumns (nextColumns U L) L (exit+1))=3+2*(carry U (L-(exit+2)))+(carry (nextColumns U L) (L-(exit+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=7+4*(carry U (L-(exit+2)))+2*(carry (nextColumns U L) (L-(exit+2)))+(carry (nextColumns (nextColumns U L) L) (L-(exit+2)))) ∨
  ((U (exit+1))=1 ∧ (carry U (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=3 ∧ (nextColumns (nextColumns U L) L (exit+1))=7+(carry (nextColumns U L) (L-(exit+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=15+2*(carry (nextColumns U L) (L-(exit+2)))+(carry (nextColumns (nextColumns U L) L) (L-(exit+2)))) ∨
  ((U (exit+1))=1 ∧ (carry U (L-(exit+2)))=1 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=4 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9) ∨
  ((U (exit+1))=4 ∧ (carry U (L-(exit+2)))=0 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=9 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9) ∨
  ((U (exit+1))=9 ∧ (carry U (L-(exit+2)))=0 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=9 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9)) ∧
    (((U (exit+1))=0 ∧ (P (exit+1) = 9 ∧ carry P ((exit+1) + 1) = 1 ∧ carry P (W - (exit+1)) = 0)) ∨
  ((U (exit+1))=1 ∧ (P (exit+1) = 0 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1)))) ∨
  ((U (exit+1))=4 ∧ (P (exit+1) = 3 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1)))) ∨
  ((U (exit+1))=9 ∧ (P (exit+1) = 8 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1))))) ∧
    carry U (L-(exit+2))≤1 ∧ carry (nextColumns U L) (L-(exit+2))≤1 ∧ carry (nextColumns (nextColumns U L) L) (L-(exit+2))≤1 ∧
    carry U (exit+2)=(U (exit+1)+1)/10 ∧
    carry (nextColumns U L) (exit+2)=(nextColumns U L (exit+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (exit+2)=(nextColumns (nextColumns U L) L (exit+1)+1)/10 ∧
    (U (exit+1)=9 → (P (exit+1) = 8 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1))) ∧ (U (exit+1)=9 ∧ nextColumns U L (exit+1)=9 ∧
  nextColumns (nextColumns U L) L (exit+1)=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)=9) ∧
      carry U (exit+2)=1 ∧ carry (nextColumns U L) (exit+2)=1 ∧
      carry (nextColumns (nextColumns U L) L) (exit+2)=1 ∧
      carry U (L-(exit+2))=0 ∧ carry (nextColumns U L) (L-(exit+2))=0 ∧ carry (nextColumns (nextColumns U L) L) (L-(exit+2))=0)) ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠3 ∧ nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠8 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠12 ∧ nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠17 ∧
  (U (exit+1)=0 ∨ U (exit+1)=1 ∨ U (exit+1)=4)) ∧ ((∃ base, base ≤ 9 ∧ (A (exit+1) = base + 9 * carry A (V - (exit+1)) ∧
  carry A ((exit+1) + 1) = carry A (V - (exit+1)))) ∨ (A (exit+1) = 9 ∧ carry A ((exit+1) + 1) = 1 ∧ carry A (V - (exit+1)) = 0) ∨ (A (exit+1) = 9 ∧ carry A ((exit+1) + 1) = 0 ∧ carry A (V - (exit+1)) = 1)) ∧
      (∀ k, j+3≤k → k≤exit →
        ((k<W ∧ ((P k = 1 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∨ (P k = 8 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k))) ∧ (U k=9 ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9) ∧
  carry U (k+1)=1 ∧ carry (nextColumns U L) (k+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (k+1)=1 ∧
  carry U (L-(k+1))=0 ∧ carry (nextColumns U L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) ∧ ((∃ base, base ≤ 9 ∧ (A k = base + 9 * carry A (V - k) ∧
  carry A (k + 1) = carry A (V - k))) ∨ (A k = 9 ∧ carry A (k + 1) = 1 ∧ carry A (V - k) = 0) ∨ (A k = 9 ∧ carry A (k + 1) = 0 ∧ carry A (V - k) = 1)) ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) k=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) k=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (k+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (k+1)=0)) ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+3+1))) ∧
      (∀ k, j+3≤k → k<exit → ((((P k = 1 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ (P (k+1) = 8 + 9 * carry P (W - (k+1)) ∧
  carry P ((k+1) + 1) = carry P (W - (k+1)))) ∨
  ((P k = 8 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ (P (k+1) = 1 + 9 * carry P (W - (k+1)) ∧
  carry P ((k+1) + 1) = carry P (W - (k+1))))) ∧
  carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))))) ∧
          (U (exit+1)=0 → (∃ finish base, (exit+1)<finish ∧ finish<W ∧ base≤8 ∧
    (P finish = base + 9 * carry P (W - finish) ∧
  carry P (finish + 1) = carry P (W - finish)) ∧ U finish=base+10 ∧
    (∀ s, (exit+1)≤s → s<finish →
      (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ ((exit+1)<s → U s=9))))) ∧
          ((U (exit+1)=0 ∨ U (exit+1)=1) → (∃ finishIndex, (exit+1)≤finishIndex ∧ finishIndex+1<W ∧ (∃ base, 1≤base ∧ base≤9 ∧ (P (finishIndex+1) = base + 9 * carry P (W - (finishIndex+1)) ∧
  carry P ((finishIndex+1) + 1) = carry P (W - (finishIndex+1))) ∧
    (((P finishIndex = 9 ∧ carry P (finishIndex + 1) = 1 ∧ carry P (W - finishIndex) = 0) ∧ base≤8 ∧ U (finishIndex+1)=base+10) ∨
     ((P finishIndex = 0 + 9 * carry P (W - finishIndex) ∧
  carry P (finishIndex + 1) = carry P (W - finishIndex)) ∧ U (finishIndex+1)=base) ∨
     ((P finishIndex = 9 ∧ carry P (finishIndex + 1) = 0 ∧ carry P (W - finishIndex) = 1) ∧ U (finishIndex+1)+1=base))) ∧
    (∀ s, (exit+1)≤s → s≤finishIndex → ((P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∨ (P s = 0 + 9 * carry P (W - s) ∧
  carry P (s + 1) = carry P (W - s)) ∨ (P s = 9 ∧ carry P (s + 1) = 0 ∧ carry P (W - s) = 1))) ∧
    (∀ s, (exit+1)≤s → s<finishIndex → (((P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ (P (s+1) = 9 ∧ carry P ((s+1) + 1) = 1 ∧ carry P (W - (s+1)) = 0) ∧ U (s+1)=9) ∨
  ((P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ (P (s+1) = 0 + 9 * carry P (W - (s+1)) ∧
  carry P ((s+1) + 1) = carry P (W - (s+1))) ∧ U (s+1)=10) ∨
  ((P s = 0 + 9 * carry P (W - s) ∧
  carry P (s + 1) = carry P (W - s)) ∧ (P (s+1) = 0 + 9 * carry P (W - (s+1)) ∧
  carry P ((s+1) + 1) = carry P (W - (s+1))) ∧ U (s+1)=0) ∨
  ((P s = 0 + 9 * carry P (W - s) ∧
  carry P (s + 1) = carry P (W - s)) ∧ (P (s+1) = 9 ∧ carry P ((s+1) + 1) = 0 ∧ carry P (W - (s+1)) = 1) ∧ U (s+1)=10) ∨
  ((P s = 9 ∧ carry P (s + 1) = 0 ∧ carry P (W - s) = 1) ∧ (P (s+1) = 9 ∧ carry P ((s+1) + 1) = 0 ∧ carry P (W - (s+1)) = 1) ∧ U (s+1)=9))))))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 →
        ∃ exit, (((j+3≤exit ∧ exit+1<V ∧ exit+2<W ∧ U (exit+1)≠9 ∧
      ((P exit = 1 + 9 * carry P (W - exit) ∧
  carry P (exit + 1) = carry P (W - exit)) ∧ U (exit+1)≠9 ∧
  (exit+2<W ∧
    (((U (exit+1))=0 ∧ (nextColumns U L (exit+1))=1+(carry U (L-(exit+2))) ∧ (nextColumns (nextColumns U L) L (exit+1))=3+2*(carry U (L-(exit+2)))+(carry (nextColumns U L) (L-(exit+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=7+4*(carry U (L-(exit+2)))+2*(carry (nextColumns U L) (L-(exit+2)))+(carry (nextColumns (nextColumns U L) L) (L-(exit+2)))) ∨
  ((U (exit+1))=1 ∧ (carry U (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=3 ∧ (nextColumns (nextColumns U L) L (exit+1))=7+(carry (nextColumns U L) (L-(exit+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=15+2*(carry (nextColumns U L) (L-(exit+2)))+(carry (nextColumns (nextColumns U L) L) (L-(exit+2)))) ∨
  ((U (exit+1))=1 ∧ (carry U (L-(exit+2)))=1 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=4 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9) ∨
  ((U (exit+1))=4 ∧ (carry U (L-(exit+2)))=0 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=9 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9) ∨
  ((U (exit+1))=9 ∧ (carry U (L-(exit+2)))=0 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=9 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9)) ∧
    (((U (exit+1))=0 ∧ (P (exit+1) = 9 ∧ carry P ((exit+1) + 1) = 1 ∧ carry P (W - (exit+1)) = 0)) ∨
  ((U (exit+1))=1 ∧ (P (exit+1) = 0 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1)))) ∨
  ((U (exit+1))=4 ∧ (P (exit+1) = 3 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1)))) ∨
  ((U (exit+1))=9 ∧ (P (exit+1) = 8 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1))))) ∧
    carry U (L-(exit+2))≤1 ∧ carry (nextColumns U L) (L-(exit+2))≤1 ∧ carry (nextColumns (nextColumns U L) L) (L-(exit+2))≤1 ∧
    carry U (exit+2)=(U (exit+1)+1)/10 ∧
    carry (nextColumns U L) (exit+2)=(nextColumns U L (exit+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (exit+2)=(nextColumns (nextColumns U L) L (exit+1)+1)/10 ∧
    (U (exit+1)=9 → (P (exit+1) = 8 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1))) ∧ (U (exit+1)=9 ∧ nextColumns U L (exit+1)=9 ∧
  nextColumns (nextColumns U L) L (exit+1)=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)=9) ∧
      carry U (exit+2)=1 ∧ carry (nextColumns U L) (exit+2)=1 ∧
      carry (nextColumns (nextColumns U L) L) (exit+2)=1 ∧
      carry U (L-(exit+2))=0 ∧ carry (nextColumns U L) (L-(exit+2))=0 ∧ carry (nextColumns (nextColumns U L) L) (L-(exit+2))=0)) ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠3 ∧ nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠8 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠12 ∧ nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠17 ∧
  (U (exit+1)=0 ∨ U (exit+1)=1 ∨ U (exit+1)=4)) ∧ ((∃ base, base ≤ 9 ∧ (A (exit+1) = base + 9 * carry A (V - (exit+1)) ∧
  carry A ((exit+1) + 1) = carry A (V - (exit+1)))) ∨ (A (exit+1) = 9 ∧ carry A ((exit+1) + 1) = 1 ∧ carry A (V - (exit+1)) = 0) ∨ (A (exit+1) = 9 ∧ carry A ((exit+1) + 1) = 0 ∧ carry A (V - (exit+1)) = 1)) ∧
      (∀ k, j+3≤k → k≤exit →
        ((k<W ∧ ((P k = 1 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∨ (P k = 8 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k))) ∧ (U k=9 ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9) ∧
  carry U (k+1)=1 ∧ carry (nextColumns U L) (k+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (k+1)=1 ∧
  carry U (L-(k+1))=0 ∧ carry (nextColumns U L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) ∧ ((∃ base, base ≤ 9 ∧ (A k = base + 9 * carry A (V - k) ∧
  carry A (k + 1) = carry A (V - k))) ∨ (A k = 9 ∧ carry A (k + 1) = 1 ∧ carry A (V - k) = 0) ∨ (A k = 9 ∧ carry A (k + 1) = 0 ∧ carry A (V - k) = 1)) ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) k=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) k=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (k+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (k+1)=0)) ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+3+1))) ∧
      (∀ k, j+3≤k → k<exit → ((((P k = 1 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ (P (k+1) = 8 + 9 * carry P (W - (k+1)) ∧
  carry P ((k+1) + 1) = carry P (W - (k+1)))) ∨
  ((P k = 8 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ (P (k+1) = 1 + 9 * carry P (W - (k+1)) ∧
  carry P ((k+1) + 1) = carry P (W - (k+1))))) ∧
  carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))))) ∧
          (U (exit+1)=0 → (∃ finish base, (exit+1)<finish ∧ finish<W ∧ base≤8 ∧
    (P finish = base + 9 * carry P (W - finish) ∧
  carry P (finish + 1) = carry P (W - finish)) ∧ U finish=base+10 ∧
    (∀ s, (exit+1)≤s → s<finish →
      (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ ((exit+1)<s → U s=9))))) ∧
          ((U (exit+1)=0 ∨ U (exit+1)=1) → (∃ finishIndex, (exit+1)≤finishIndex ∧ finishIndex+1<W ∧ (∃ base, 1≤base ∧ base≤9 ∧ (P (finishIndex+1) = base + 9 * carry P (W - (finishIndex+1)) ∧
  carry P ((finishIndex+1) + 1) = carry P (W - (finishIndex+1))) ∧
    (((P finishIndex = 9 ∧ carry P (finishIndex + 1) = 1 ∧ carry P (W - finishIndex) = 0) ∧ base≤8 ∧ U (finishIndex+1)=base+10) ∨
     ((P finishIndex = 0 + 9 * carry P (W - finishIndex) ∧
  carry P (finishIndex + 1) = carry P (W - finishIndex)) ∧ U (finishIndex+1)=base) ∨
     ((P finishIndex = 9 ∧ carry P (finishIndex + 1) = 0 ∧ carry P (W - finishIndex) = 1) ∧ U (finishIndex+1)+1=base))) ∧
    (∀ s, (exit+1)≤s → s≤finishIndex → ((P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∨ (P s = 0 + 9 * carry P (W - s) ∧
  carry P (s + 1) = carry P (W - s)) ∨ (P s = 9 ∧ carry P (s + 1) = 0 ∧ carry P (W - s) = 1))) ∧
    (∀ s, (exit+1)≤s → s<finishIndex → (((P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ (P (s+1) = 9 ∧ carry P ((s+1) + 1) = 1 ∧ carry P (W - (s+1)) = 0) ∧ U (s+1)=9) ∨
  ((P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ (P (s+1) = 0 + 9 * carry P (W - (s+1)) ∧
  carry P ((s+1) + 1) = carry P (W - (s+1))) ∧ U (s+1)=10) ∨
  ((P s = 0 + 9 * carry P (W - s) ∧
  carry P (s + 1) = carry P (W - s)) ∧ (P (s+1) = 0 + 9 * carry P (W - (s+1)) ∧
  carry P ((s+1) + 1) = carry P (W - (s+1))) ∧ U (s+1)=0) ∨
  ((P s = 0 + 9 * carry P (W - s) ∧
  carry P (s + 1) = carry P (W - s)) ∧ (P (s+1) = 9 ∧ carry P ((s+1) + 1) = 0 ∧ carry P (W - (s+1)) = 1) ∧ U (s+1)=10) ∨
  ((P s = 9 ∧ carry P (s + 1) = 0 ∧ carry P (W - s) = 1) ∧ (P (s+1) = 9 ∧ carry P ((s+1) + 1) = 0 ∧ carry P (W - (s+1)) = 1) ∧ U (s+1)=9)))))) ∧
          ((((U (exit+1)=0 → (U (exit+1)=0 ∧ (P (exit+1) = 9 ∧ carry P ((exit+1) + 1) = 1 ∧ carry P (W - (exit+1)) = 0) ∧ carry U (L-((exit+1)+1))=1 ∧
  nextColumns U L (exit+1)=2 ∧
  ((nextColumns (nextColumns U L) L (exit+1)=5 ∧
    nextColumns (nextColumns (nextColumns U L) L) L (exit+1)=11 ∧
    carry (nextColumns U L) (L-((exit+1)+1))=0 ∧
    carry (nextColumns (nextColumns U L) L) (L-((exit+1)+1))=0) ∨
   (nextColumns (nextColumns U L) L (exit+1)=6 ∧
    nextColumns (nextColumns (nextColumns U L) L) L (exit+1)=13 ∧
    carry (nextColumns U L) (L-((exit+1)+1))=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-((exit+1)+1))=0) ∨
   (nextColumns (nextColumns U L) L (exit+1)=6 ∧
    nextColumns (nextColumns (nextColumns U L) L) L (exit+1)=14 ∧
    carry (nextColumns U L) (L-((exit+1)+1))=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-((exit+1)+1))=1)) ∧
  carry U ((exit+1)+1)=0 ∧ carry (nextColumns U L) ((exit+1)+1)=0 ∧
  carry (nextColumns (nextColumns U L) L) ((exit+1)+1)=0)) ∧
          (∀ k, exit+1≤k → k<W → (((P k = 9 ∧ carry P (k + 1) = 1 ∧ carry P (W - k) = 0) → carry U (L-(k+1))=1) ∧
  ((P k = 9 ∧ carry P (k + 1) = 0 ∧ carry P (W - k) = 1) → carry U (L-(k+1))=0)))) ∧
          (U (exit+1)=0 → U (exit+2)=9 → ((nextColumns (nextColumns (nextColumns U L) L) L (exit+1)=14 ∧
    ((exit+2)+1<W ∧ (P (exit+2) = 9 ∧ carry P ((exit+2) + 1) = 1 ∧ carry P (W - (exit+2)) = 0) ∧
  U (exit+2)=9 ∧ nextColumns U L (exit+2)=9 ∧
  nextColumns (nextColumns U L) L (exit+2)=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+2)=9 ∧
  carry U (exit+2)=0 ∧ carry (nextColumns U L) (exit+2)=0 ∧
  carry (nextColumns (nextColumns U L) L) (exit+2)=0 ∧
  carry U (L-((exit+2)+1))=1 ∧ carry (nextColumns U L) (L-((exit+2)+1))=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-((exit+2)+1))=1 ∧
  carry (nextColumns (nextColumns (nextColumns U L) L) L) (exit+2)=1 ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (exit+2)=
    4+carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2)) ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (exit+2)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (exit+2)=1) ∧ (carry (nextColumns (nextColumns (nextColumns U L) L) L) ((exit+2)+1)=1 ∧
  carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-((exit+2)+1))=
    carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2)) ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((exit+2)+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) ((exit+2)+1)=1 ∧
  (nextColumns (nextColumns (nextColumns U L) L) L ((exit+2)+1)=9 →
    nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L ((exit+2)+1)=
      (9+carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2)))%10))) ∧
  ((∃ base, base ≤ 9 ∧ (A (exit+2) = base + 9 * carry A (V - (exit+2)) ∧
  carry A ((exit+2) + 1) = carry A (V - (exit+2)))) ∨ (A (exit+2) = 9 ∧ carry A ((exit+2) + 1) = 1 ∧ carry A (V - (exit+2)) = 0) ∨ (A (exit+2) = 9 ∧ carry A ((exit+2) + 1) = 0 ∧ carry A (V - (exit+2)) = 1))))) ∧
          (U (exit+1)=0 → U (exit+2)=9 → (∃ finish base, exit+2<finish ∧ finish+1<W ∧ finish<V ∧
    (base=4 ∨ base=7 ∨ base=8) ∧
    (P finish = base + 9 * carry P (W - finish) ∧
  carry P (finish + 1) = carry P (W - finish)) ∧ P finish=base ∧
    carry P (finish+1)=0 ∧ carry P (W-finish)=0 ∧
    U finish=base+10 ∧
    (U finish=14 ∨ U finish=17 ∨ U finish=18) ∧
    ((U finish=9 ∨ U finish=14 ∨ U finish=17 ∨ U finish=18) ∧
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
    (carry (nextColumns (nextColumns (nextColumns U L) L) L) finish=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-finish)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L finish=((nextColumns (nextColumns (nextColumns U L) L) L) finish+1)%10+(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) finish=0 ∧
  ((finish=(exit+2)+1 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) finish=1) ∨
   ((exit+2)+1<finish ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) finish=1-(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
      (nextColumns (nextColumns (nextColumns U L) L) L) finish≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) finish≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) finish≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) finish≠17)) ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) finish=9 → ((nextColumns (nextColumns (nextColumns U L) L) L) finish=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) finish=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-finish)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L finish=(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) finish=0 ∧
  ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2)))=0 → carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) finish=1)))) ∧
    (exit+1<finish ∧ finish<W ∧ base≤8 ∧
      (P finish = base + 9 * carry P (W - finish) ∧
  carry P (finish + 1) = carry P (W - finish)) ∧ U finish=base+10 ∧
      (∀ s, exit+1≤s → s<finish →
        (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ (exit+1<s → U s=9))) ∧
    (∀ s, exit+2≤s → s<finish →
      (s+1<W ∧ (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ (U s=9 ∧ nextColumns U L s=9 ∧
  nextColumns (nextColumns U L) L s=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L s=9 ∧
  carry U s=0 ∧ carry (nextColumns U L) s=0 ∧
  carry (nextColumns (nextColumns U L) L) s=0 ∧
  carry U (L-(s+1))=1 ∧ carry (nextColumns U L) (L-(s+1))=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-(s+1))=1)) ∧ ((∃ base, base ≤ 9 ∧ (A s = base + 9 * carry A (V - s) ∧
  carry A (s + 1) = carry A (V - s))) ∨ (A s = 9 ∧ carry A (s + 1) = 1 ∧ carry A (V - s) = 0) ∨ (A s = 9 ∧ carry A (s + 1) = 0 ∧ carry A (V - s) = 1)) ∧
      (exit+2<s →
        ((nextColumns (nextColumns (nextColumns U L) L) L) s=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) s=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-s)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L s=(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) s=0 ∧
  ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2)))=0 → carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) s=1))))))))) := by
  exact P196.Research.OneEightLow111ZeroPositiveMatchedReturn.same_complete_phase_b_zero_positive_matched_return
    A P U V W L i hA hP hU hT hR hQ hB hWV hLW hGrowA hGrowP hAP hPU hP0 hcU hcT hcR hcQ hcB hcC hsmall hPhase hBoundary hFuture

end P196.Research.OneEightLow111ZeroPositiveMatchedReturnLiteral

#print axioms P196.Research.OneEightLow111ZeroPositiveMatchedReturn.same_canonical_nine_future_complete_step
#print axioms P196.Research.OneEightLow111ZeroPositiveMatchedReturnLiteral.literal_same_canonical_nine_future_complete_step
#print axioms P196.Research.OneEightLow111ZeroPositiveMatchedReturn.same_lower_nine_triple_transition
#print axioms P196.Research.OneEightLow111ZeroPositiveMatchedReturnLiteral.literal_same_lower_nine_triple_transition
#print axioms P196.Research.OneEightLow111ZeroPositiveMatchedReturn.same_lower_nine_first_positive_matched_return
#print axioms P196.Research.OneEightLow111ZeroPositiveMatchedReturnLiteral.literal_same_lower_nine_first_positive_matched_return
#print axioms P196.Research.OneEightLow111ZeroPositiveMatchedReturn.same_complete_phase_b_zero_positive_matched_return
#print axioms P196.Research.OneEightLow111ZeroPositiveMatchedReturnLiteral.literal_same_complete_phase_b_zero_positive_matched_return

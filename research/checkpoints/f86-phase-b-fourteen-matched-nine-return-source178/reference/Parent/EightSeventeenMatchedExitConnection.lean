import OneTenEightSeventeenFullPhaseBExit
import EightSeventeenExitPorts
import ActualAncestorPhaseClosure
import NineZeroLowFutureTransition

namespace P196.Research.EightSeventeenMatchedExitConnection
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.OneTenEightSeventeenNinePhase
open P196.Research.OneTenEightSeventeenFullPhase
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ActualAncestorPhaseClosure
open P196.Research.EightSeventeenExitPorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

private theorem phase_base_bound (base : Nat)
    (h : base=2 ∨ base=3 ∨ base=4 ∨ base=6) : base≤9 := by
  omega

private theorem exit_ports_match
    (P U : Nat → Nat) (W i : Nat)
    (values : U (i+1)=10 ∨ U (i+1)=11 ∨ U (i+1)=12 ∨ U (i+1)=14)
    (ports :
      (P (i+1)+8=U (i+1) ∧ carry P (W-(i+1))=0 ∧ carry P (i+2)=0) ∨
      (P (i+1)=U (i+1)+1 ∧ carry P (W-(i+1))=1 ∧ carry P (i+2)=1)) :
    ∃ base, (base=2 ∨ base=3 ∨ base=4 ∨ base=6) ∧
      U (i+1)=base+8 ∧ Matched P W (i+1) base := by
  let base := U (i+1)-8
  have bases : base=2 ∨ base=3 ∨ base=4 ∨ base=6 := by
    dsimp [base]
    omega
  have sum : U (i+1)=base+8 := by
    dsimp [base]
    omega
  refine ⟨base,bases,sum,?_⟩
  change P (i+1)=base+9*carry P (W-(i+1)) ∧
    carry P (i+2)=carry P (W-(i+1))
  rcases ports with ⟨relation,back,low⟩ | ⟨relation,back,low⟩
  · constructor
    · rw [back]
      omega
    · exact low.trans back.symm
  · constructor
    · rw [back]
      omega
    · exact low.trans back.symm

private theorem successor_arithmetic_bound (base value next : Nat)
    (h : (next≤9 ∧ value=base+next) ∨ value+1=base ∨ value=base+10) :
    value≤base+10 := by
  omega

theorem same_phase_b_exit_matched_successor
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ k, k<W+1 → nextColumns P W k=U k)
    (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (hBoundary : NineBoundary P U W L i)
    (hPhaseB : P i=8 ∨ P i=17) (notNine : U (i+1)≠9) :
    (i+2<W ∧
    (U (i+1)=10 ∨ U (i+1)=11 ∨ U (i+1)=12 ∨ U (i+1)=14) ∧
    ((P (i+1)+8=U (i+1) ∧ carry P (W-(i+1))=0 ∧ carry P (i+2)=0) ∨
     (P (i+1)=U (i+1)+1 ∧ carry P (W-(i+1))=1 ∧ carry P (i+2)=1)) ∧
    carry U (L-(i+2))≤1 ∧
    carry (nextColumns U L) (L-(i+2))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(i+2))≤1 ∧
    ExitRows (U (i+1)) (nextColumns U L (i+1))
      (nextColumns (nextColumns U L) L (i+1))
      (nextColumns (nextColumns (nextColumns U L) L) L (i+1))
      (carry U (L-(i+2))) (carry (nextColumns U L) (L-(i+2)))
      (carry (nextColumns (nextColumns U L) L) (L-(i+2))) ∧
    carry U (i+2)=1 ∧
    carry (nextColumns U L) (i+2)=(nextColumns U L (i+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (i+2)=
      (nextColumns (nextColumns U L) L (i+1)+1)/10) ∧
    (∃ base, (base=2 ∨ base=3 ∨ base=4 ∨ base=6) ∧
      U (i+1)=base+8 ∧ Matched P W (i+1) base ∧
      (CarryTransfer base (P ((i+1) + 1)) (carry P ((i+1) + 2)) (carry P (W - (i+1)))
      (carry P (W - ((i+1) + 1))) (carry P (W - ((i+1) + 2))) (U ((i+1) + 1)) ∧
    ((∃ nextBase, nextBase ≤ 9 ∧ Matched P W ((i+1) + 1) nextBase ∧ U ((i+1) + 1) = base + nextBase) ∨
     (LowerMismatch P W ((i+1) + 1) ∧ U ((i+1) + 1) + 1 = base) ∨
     (UpperMismatch P W ((i+1) + 1) ∧ U ((i+1) + 1) = base + 10))) ∧
      U ((i+1)+1)≤base+10) := by
  have previous := P196.Research.EightSeventeenExitPorts.same_eight_seventeen_non_nine_exit_ports
    P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR hBoundary hPhaseB notNine
  obtain ⟨base,bases,sum,matched⟩ := exit_ports_match P U W i previous.2.1 previous.2.2.1
  have room : (i+1)+1<W := by
    simpa only [Nat.add_assoc,Nat.reduceAdd] using previous.1
  have step := P196.Research.ActualAncestorPhaseClosure.same_matched_ancestor_phase_step
    P U W (i+1) base hP room hGrowP hPU (phase_base_bound base bases) matched
  have bound : U ((i+1)+1)≤base+10 := by
    rcases step.2 with ⟨nextBase,nextBound,_nextMatch,nextSum⟩ |
      ⟨_nextLower,nextSum⟩ | ⟨_nextUpper,nextSum⟩
    · exact successor_arithmetic_bound base (U ((i+1)+1)) nextBase
        (Or.inl ⟨nextBound,nextSum⟩)
    · exact successor_arithmetic_bound base (U ((i+1)+1)) 0
        (Or.inr (Or.inl nextSum))
    · exact successor_arithmetic_bound base (U ((i+1)+1)) 0
        (Or.inr (Or.inr nextSum))
  exact ⟨previous,base,bases,sum,matched,step,bound⟩

theorem same_complete_phase_b_exit_connection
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
    (hPhase : AncestorPhase A V i)
    (hBoundary : NineBoundary P U W L i)
    (hFuture : FutureBoundary (nextColumns (nextColumns (nextColumns U L) L) L) L i) :
    ((∃ j, i≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, i≤k → k≤j →
        NineBoundary P U W L k ∧ AncestorPhase A V k ∧
        FutureBoundary (nextColumns (nextColumns (nextColumns U L) L) L) L k ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+1))) ∧
      (∀ k, i<k → k≤j → TripleNine U L k) ∧
      (∀ k, i≤k → k<j → PhaseSwap (P k) (P (k+1))) ∧
      AncestorPhase A V (j+1) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11)) ∧
    (∃ j, i≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, i≤k → k≤j →
        NineBoundary P U W L k ∧ AncestorPhase A V k ∧
        FutureBoundary (nextColumns (nextColumns (nextColumns U L) L) L) L k ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+1))) ∧
      (∀ k, i<k → k≤j → TripleNine U L k) ∧
      (∀ k, i≤k → k<j → PhaseSwap (P k) (P (k+1))) ∧
      AncestorPhase A V (j+1) ∧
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
    ExitRows (U (j+1)) (nextColumns U L (j+1))
      (nextColumns (nextColumns U L) L (j+1))
      (nextColumns (nextColumns (nextColumns U L) L) L (j+1))
      (carry U (L-(j+2))) (carry (nextColumns U L) (L-(j+2)))
      (carry (nextColumns (nextColumns U L) L) (L-(j+2))) ∧
    carry U (j+2)=1 ∧
    carry (nextColumns U L) (j+2)=(nextColumns U L (j+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+2)=
      (nextColumns (nextColumns U L) L (j+1)+1)/10)))) ∧
    (∃ j, i≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, i≤k → k≤j →
        NineBoundary P U W L k ∧ AncestorPhase A V k ∧
        FutureBoundary (nextColumns (nextColumns (nextColumns U L) L) L) L k ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+1))) ∧
      (∀ k, i<k → k≤j → TripleNine U L k) ∧
      (∀ k, i≤k → k<j → PhaseSwap (P k) (P (k+1))) ∧
      AncestorPhase A V (j+1) ∧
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
    ExitRows (U (j+1)) (nextColumns U L (j+1))
      (nextColumns (nextColumns U L) L (j+1))
      (nextColumns (nextColumns (nextColumns U L) L) L (j+1))
      (carry U (L-(j+2))) (carry (nextColumns U L) (L-(j+2)))
      (carry (nextColumns (nextColumns U L) L) (L-(j+2))) ∧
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
      U (j+1)=base+8 ∧ Matched P W (j+1) base ∧
      (CarryTransfer base (P ((j+1) + 1)) (carry P ((j+1) + 2)) (carry P (W - (j+1)))
      (carry P (W - ((j+1) + 1))) (carry P (W - ((j+1) + 2))) (U ((j+1) + 1)) ∧
    ((∃ nextBase, nextBase ≤ 9 ∧ Matched P W ((j+1) + 1) nextBase ∧ U ((j+1) + 1) = base + nextBase) ∨
     (LowerMismatch P W ((j+1) + 1) ∧ U ((j+1) + 1) + 1 = base) ∨
     (UpperMismatch P W ((j+1) + 1) ∧ U ((j+1) + 1) = base + 10))) ∧
      U ((j+1)+1)≤base+10)))) := by
  have previous := P196.Research.OneTenEightSeventeenFullPhaseBExit.same_complete_two_phase_first_exit_with_phase_b
    A P U V W L i hA hP hU hT hR hQ hB hWV hLW hGrowA hGrowP hAP hPU hP0 hcU hcT hcR hcQ hcB hcC hsmall hPhase hBoundary hFuture
  refine ⟨previous,?_⟩
  obtain ⟨j,after,ancestorRoom,room,notNine,states,nines,swaps,
    ancestorAfter,qNotThree,qNotEight,qNotTwelve,qNotSeventeen,phaseA,phaseBPorts⟩ := previous.2
  refine ⟨j,after,ancestorRoom,room,notNine,states,nines,swaps,
    ancestorAfter,qNotThree,qNotEight,qNotTwelve,qNotSeventeen,phaseA,phaseBPorts,?_,?_⟩
  · obtain ⟨qj,qlj,blj,clj⟩ := (states j after (Nat.le_refl j)).2.2.1
    have roomL : j+1<L := by
      rw [hLW]
      exact Nat.lt_trans (Nat.lt_trans (Nat.lt_succ_self (j+1)) room)
        (Nat.lt_succ_self W)
    exact P196.Research.NineZeroLowFutureTransition.future_nine_zero_next_low_support
      (nextColumns (nextColumns (nextColumns U L) L) L) L j hQ hB roomL hcQ hcB hcC hsmall qj qlj blj clj
  · intro phaseB
    exact (P196.Research.EightSeventeenMatchedExitConnection.same_phase_b_exit_matched_successor
      P U W L j hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR
      (states j after (Nat.le_refl j)).1 phaseB notNine).2

#print axioms same_phase_b_exit_matched_successor
#print axioms same_complete_phase_b_exit_connection
end P196.Research.EightSeventeenMatchedExitConnection

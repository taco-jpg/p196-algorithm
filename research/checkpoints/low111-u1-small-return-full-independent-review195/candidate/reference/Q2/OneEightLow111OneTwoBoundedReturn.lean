import OneEightLow111OneTwoReturn
import NineOneTwoFourFutureEntry

namespace P196.Research.OneEightLow111OneTwoBoundedReturn
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.OneTenEightSeventeenFullPhase
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ActualAncestorPhaseClosure
open P196.Research.OneEightLow111Corridor
open P196.Research.HeadTenTransientPositiveReturn
open P196.Research.HeadTenTransientReflectedCarries
open P196.Research.OneEightLow111OneUpperEntry
open P196.Research.OneEightLow111OneImmediateReturn
open P196.Research.OneEightLow111OneTwoReturn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

def UpperZeroTBoundedReturn (P U : Nat → Nat) (W L k : Nat) : Prop :=
  ∃ finish base, k≤finish ∧ finish+1<W ∧
    1≤base ∧ base≤5 ∧ Matched P W (finish+1) base ∧
    U (finish+1)+1=base ∧
    (∀ s, k≤s → s≤finish → UpperZeroTFrame P U W L s) ∧
    finish≤k+1 ∧ (finish=k+1 → base≤2)

theorem same_bounded_return_retains_finite_return
    (P U : Nat → Nat) (W L k : Nat)
    (bounded : UpperZeroTBoundedReturn P U W L k) :
    UpperZeroTFirstReturn P U W L k := by
  obtain ⟨finish,base,after,room,positive,bound,matched,emission,states,_length,_delayed⟩ :=
    bounded
  exact ⟨finish,base,after,room,positive,bound,matched,emission,states⟩

theorem same_low111_one_q_two_bounded_return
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
    (hFuture : FutureBoundary (nextColumns (nextColumns (nextColumns U L) L) L) L i)
    (hExit : OneEightLow111ExitPorts P U W L i)
    (hOne : U (i+1)=1)
    (hHigh : carry U (L-(i+2))=1) :
    nextColumns (nextColumns (nextColumns U L) L) L (i+2)=2 →
      UpperZeroTBoundedReturn P U W L (i+2) := by
  intro qTwo
  have previous := same_low111_one_q_two_finite_small_return
    P U W L i hP hU hT hR hQ hB hLW hGrowP hPU hP0 hcU hcT hcR hcQ hcB hcC
    hsmall hFuture hExit hOne hHigh qTwo
  obtain ⟨finish,base,after,finishRoom,basePositive,baseBound,matched,emission,states⟩ :=
    previous
  let k := i+2
  let T := nextColumns U L
  let R := nextColumns T L
  let q := nextColumns R L
  let B := nextColumns q L
  change k≤finish at after
  change ∀ s, k≤s → s≤finish → UpperZeroTFrame P U W L s at states
  change q k=2 at qTwo
  change UpperZeroTBoundedReturn P U W L k
  have sharpened : finish≤k+1 ∧ (finish=k+1 → base≤2) := by
    by_cases immediate : finish=k
    · constructor
      · omega
      · intro delayed
        omega
    · have continued : k+1≤finish := by omega
      have currentFrame := states k (Nat.le_refl k) after
      have nextFrame := states (k+1) (by omega) continued
      have stepRoom : k+1<W := by omega
      have inside : k+1<L := by omega
      have index : L-1-(k+1)=L-(k+2) := by omega
      have uNine : U (k+1)=9 := by
        obtain ⟨_back,transition⟩ :=
          same_upper_ancestor_phase_step
            P U W k hP stepRoom hGrowP hPU currentFrame.1
        rcases transition with ⟨_newBase,_positive,_bound,nextMatched,_value⟩ |
          ⟨_upper,nine,_nextBack⟩
        · have balance := nextMatched.2
          rw [nextFrame.1.2.1,nextFrame.1.2.2] at balance
          omega
        · exact nine
      have highU : carry U (L-(k+2))=0 := by
        simpa only [Nat.add_assoc,Nat.reduceAdd] using
          same_head_ten_upper_reflected_zero
            P U W L (k+1) hP hU hLW hGrowP hPU hP0 stepRoom nextFrame.1
      have nextBackT : carry T (L-(k+2))=0 := by
        simpa only [Nat.add_assoc,Nat.reduceAdd] using nextFrame.2.2.2
      have tNine : T (k+1)=9 := by
        have step := folded_emission_no_overflow
          U L (k+1) inside hU.2.2.2.1 hcU
        change T (k+1)=(U (k+1)+carry U (k+1))%10+
          (U (k+1)+carry U (L-1-(k+1)))%10 at step
        simpa only [index,uNine,currentFrame.2.1,highU,
          Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using step
      have rEighteen : R (k+1)=18 := by
        have step := folded_emission_no_overflow
          T L (k+1) inside hT.2.2.2.1 hcT
        change R (k+1)=(T (k+1)+carry T (k+1))%10+
          (T (k+1)+carry T (L-1-(k+1)))%10 at step
        simpa only [index,tNine,currentFrame.2.2.1,nextBackT,
          Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using step
      have entry := same_one_upper_entry
        P U W L i hP hU hT hR hQ hB hLW hGrowP hPU hP0 hcU hcT hcR hcQ hcB hcC
        hsmall hFuture hExit hOne hHigh
      obtain ⟨_upper,_ten,_highU,_tZero,_rValue,_qValue,_correlated,
        _uLow,_tLow,rLow,_qLow⟩ := entry
      have lowR : carry R (k+1)=0 := by
        simpa only [k,R,T,Nat.add_assoc,Nat.reduceAdd] using rLow
      let c := carry R (L-(k+2))
      have cBit : c≤1 :=
        carry_bounded R L hR.2.2.1 _ (Nat.sub_le _ _)
      have qValue : q (k+1)=16+c := by
        have step := folded_emission_no_overflow
          R L (k+1) inside hR.2.2.2.1 hcR
        change q (k+1)=(R (k+1)+carry R (k+1))%10+
          (R (k+1)+carry R (L-1-(k+1)))%10 at step
        rw [index,rEighteen,lowR] at step
        change q (k+1)=(18+0)%10+(18+c)%10 at step
        omega
      have qNine : q (i+1)=9 := by
        have rows := hExit.2.2.1.2.1
        rcases rows with ⟨u0,_⟩ | ⟨_u1,a0,_⟩ |
          ⟨_u1,_a1,_b0,_c0,_t4,_r9,q9⟩ | ⟨u4,_⟩ | ⟨u9,_⟩
        · omega
        · omega
        · exact q9
        · omega
        · omega
      have support := P196.Research.NineZeroLowFutureTransition.future_nine_zero_next_low_support
        q L i hQ hB (by dsimp only [k] at after; omega) hcQ hcB hcC hsmall
        hFuture.1 hFuture.2.1 hFuture.2.2.1 hFuture.2.2.2
      obtain ⟨_priorQLow,_priorQBack,bLow,cLow,_priorCases⟩ :=
        support.2.2.2.2.2 qNine
      have twoAt : q ((i+1)+1)=2 := by
        simpa only [k,Nat.add_assoc,Nat.reduceAdd] using qTwo
      have future := P196.Research.NineOneTwoFourFutureEntry.same_nine_one_two_four_future_entry
        q L (i+1) hQ hB (by dsimp only [k] at after; omega) hcQ hcB hcC hsmall
        qNine support.1
        (by simpa only [Nat.add_assoc,Nat.reduceAdd] using bLow)
        (by simpa only [Nat.add_assoc,Nat.reduceAdd] using cLow)
        (Or.inr (Or.inl twoAt))
      obtain ⟨_low,_back,_bValue,_cValue,futureCases,nextQLow,_nextBLow,_nextCLow⟩ :=
        future
      have bIncoming : carry B ((L+1)-(k+1))=0 := by
        rcases futureCases with ⟨q1,_value⟩ | ⟨_q2,zero,_value⟩ |
          ⟨q4,_b1,_c1,_value⟩
        · omega
        · simpa only [B,k,Nat.add_assoc,Nat.reduceAdd] using zero
        · omega
      have qLow : carry q (k+1)=0 := by
        simpa only [k,Nat.add_assoc,Nat.reduceAdd] using nextQLow
      have qBack : carry q (L-(k+1))=1 := by
        have bit := carry_bounded q L hQ.2.2.1 (L-(k+2)) (Nat.sub_le _ _)
        have step := (folded_carry_transition q L (k+1) inside hQ.2.2.2.1).2
        rw [index,qValue] at step
        omega
      have reflectedDigit : extended q L (L-(k+1))=3 := by
        have previousIndex : L-1-k=L-(k+1) := by omega
        have step := folded_delay_update q L k (by omega) hQ.2.2.2.1
        simpa only [previousIndex,qTwo,qBack,Nat.reduceAdd,Nat.reduceMod] using step
      have bValue : B (k+1)=9+c := by
        have step := folded_emission_overflow q L (k+1) inside hcQ
        change B (k+1)=(q (k+1)+carry q (k+1))%10+
          extended q L (L-(k+1)) at step
        rw [qValue,qLow,reflectedDigit] at step
        omega
      have cZero : c=0 := by
        have bIndex : (L+1)-1-(k+1)=(L+1)-(k+2) := by omega
        have step := (folded_carry_transition B (L+1) (k+1)
          (by omega) hB.2.2.2.1).2
        rw [bIndex,bIncoming,bValue] at step
        omega
      have nextBackR : carry R (L-((k+1)+1))=0 := by
        simpa only [c,Nat.add_assoc,Nat.reduceAdd] using cZero
      obtain ⟨smallBase,_smallPositive,smallBound,smallMatched,smallEmission⟩ :=
        same_upper_zero_reflected_next_base_at_most_two
          P U W L (k+1) hP hU hT hR hLW hGrowP hPU hP0 hcU hcT
          stepRoom nextFrame.1 nextFrame.2.1 nextFrame.2.2.1
          nextFrame.2.2.2 nextBackR
      have bound : finish≤k+1 := by
        by_cases beyond : k+2≤finish
        · have later := states ((k+1)+1) (by omega) (by omega)
          have balance := smallMatched.2
          rw [later.1.2.1,later.1.2.2] at balance
          omega
        · omega
      refine ⟨bound,?_⟩
      intro delayed
      have sameValue : base=smallBase := by
        rw [delayed] at emission
        omega
      omega
  exact ⟨finish,base,after,finishRoom,basePositive,baseBound,matched,emission,
    states,sharpened.1,sharpened.2⟩

#print axioms same_bounded_return_retains_finite_return
#print axioms same_low111_one_q_two_bounded_return
end P196.Research.OneEightLow111OneTwoBoundedReturn

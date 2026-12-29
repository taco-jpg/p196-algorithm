import OneEightLow111OneImmediateReturn

namespace P196.Research.OneEightLow111OneTwoReturn
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.OneTenEightSeventeenFullPhase
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ActualAncestorPhaseClosure
open P196.Research.OneEightLow111Corridor
open P196.Research.HeadTenTransientPositiveReturn
open P196.Research.HeadTenTransientReflectedCarries
open P196.Research.OneEightLow111OneUpperEntry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

def UpperZeroTFrame (P U : Nat → Nat) (W L s : Nat) : Prop :=
  UpperMismatch P W s ∧ carry U (s+1)=1 ∧
  carry (nextColumns U L) (s+1)=0 ∧
  carry (nextColumns U L) (L-(s+1))=0

def UpperZeroTFirstReturn (P U : Nat → Nat) (W L k : Nat) : Prop :=
  ∃ finish base, k≤finish ∧ finish+1<W ∧
    1≤base ∧ base≤5 ∧ Matched P W (finish+1) base ∧
    U (finish+1)+1=base ∧
    (∀ s, k≤s → s≤finish → UpperZeroTFrame P U W L s)

private theorem upper_zero_t_preserved
    (P U : Nat → Nat) (W L s : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j, j<W+1 → nextColumns P W j=U j)
    (hP0 : P 0=10) (hcU : carry U L=0)
    (room : s+1<W) (frame : UpperZeroTFrame P U W L s)
    (edge : HeadTenTransientStep P U W s) :
    UpperZeroTFrame P U W L (s+1) := by
  have lowP := frame.1.2.1
  have highP := frame.1.2.2
  have advance : UpperMismatch P W (s+1) ∧ U (s+1)=9 := by
    rcases edge with a | a | a | a | a
    · have wrong := a.1.2.1
      omega
    · have wrong := a.1.2.1
      omega
    · have wrong := a.1.2
      omega
    · have wrong := a.1.2
      omega
    · exact ⟨a.2.1,a.2.2⟩
  have highU : carry U (L-(s+2))=0 := by
    simpa only [Nat.add_assoc,Nat.reduceAdd] using
      same_head_ten_upper_reflected_zero
        P U W L (s+1) hP hU hLW hGrowP hPU hP0 room advance.1
  have inside : s+1<L := by omega
  have index : L-1-(s+1)=L-(s+2) := by omega
  have tNine : nextColumns U L (s+1)=9 := by
    simpa only [index,advance.2,frame.2.1,highU,Nat.reduceAdd,Nat.reduceMod] using
      folded_emission_no_overflow U L (s+1) inside hU.2.2.2.1 hcU
  have nextU : carry U (s+2)=1 := by
    simpa only [Nat.add_assoc,Nat.reduceAdd,advance.2,frame.2.1,Nat.reduceDiv] using
      (folded_carry_transition U L (s+1) inside hU.2.2.2.1).1
  have nextT : carry (nextColumns U L) (s+2)=0 := by
    simpa only [Nat.add_assoc,Nat.reduceAdd,tNine,frame.2.2.1,Nat.reduceDiv] using
      (folded_carry_transition (nextColumns U L) L (s+1) inside hT.2.2.2.1).1
  have reflected := (folded_carry_transition
    (nextColumns U L) L (s+1) inside hT.2.2.2.1).2
  rw [index,tNine,frame.2.2.2] at reflected
  have nextBack : carry (nextColumns U L) (L-(s+2))=0 := by omega
  exact ⟨advance.1,
    by simpa only [Nat.add_assoc,Nat.reduceAdd] using nextU,
    by simpa only [Nat.add_assoc,Nat.reduceAdd] using nextT,
    by simpa only [Nat.add_assoc,Nat.reduceAdd] using nextBack⟩

theorem same_upper_zero_t_finite_small_return
    (P U : Nat → Nat) (W L k : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j, j<W+1 → nextColumns P W j=U j)
    (hP0 : P 0=10) (hcU : carry U L=0)
    (hk : k<W) (upper : UpperMismatch P W k)
    (hLowU : carry U (k+1)=1)
    (hLowT : carry (nextColumns U L) (k+1)=0)
    (hBackT : carry (nextColumns U L) (L-(k+1))=0) :
    UpperZeroTFirstReturn P U W L k := by
  obtain ⟨finish,after,finishRoom,positive,_states,steps⟩ :=
    same_head_ten_transient_finite_positive_exit
      P U W k hP hGrowP hPU hP0 hk (Or.inr (Or.inr upper))
  have propagation : ∀ n, k+n≤finish → UpperZeroTFrame P U W L (k+n) := by
    intro n
    induction n with
    | zero =>
      intro _bound
      simpa only [Nat.add_zero] using
        (show UpperZeroTFrame P U W L k from ⟨upper,hLowU,hLowT,hBackT⟩)
    | succ n ih =>
      intro bound
      have current := ih (by omega)
      have edge := steps (k+n) (by omega) (by omega)
      have next := upper_zero_t_preserved P U W L (k+n)
        hP hU hT hLW hGrowP hPU hP0 hcU (by omega) current edge
      simpa only [Nat.succ_eq_add_one,Nat.add_assoc] using next
  have endpoint := propagation (finish-k) (by omega)
  have endpointIndex : k+(finish-k)=finish := by omega
  rw [endpointIndex] at endpoint
  obtain ⟨base,basePositive,baseBound,matched,exitRows⟩ := positive
  have lowP := endpoint.1.2.1
  have highP := endpoint.1.2.2
  have emission : U (finish+1)+1=base := by
    rcases exitRows with lower | zero | upperExit
    · have wrong := lower.1.2.1
      omega
    · have wrong := zero.1.2
      omega
    · exact upperExit.2
  have inside : finish+1<L := by omega
  have index : L-1-(finish+1)=L-(finish+2) := by omega
  have uBit := carry_bounded U L hU.2.2.1 (L-(finish+2)) (Nat.sub_le _ _)
  have tEmission := folded_emission_no_overflow
    U L (finish+1) inside hU.2.2.2.1 hcU
  rw [index,endpoint.2.1] at tEmission
  have tValue : nextColumns U L (finish+1)=
      2*U (finish+1)+1+carry U (L-(finish+2)) := by omega
  have tHigh := (folded_carry_transition
    (nextColumns U L) L (finish+1) inside hT.2.2.2.1).2
  rw [index,endpoint.2.2.2] at tHigh
  have boundFive : base≤5 := by omega
  refine ⟨finish,base,after,finishRoom,basePositive,boundFive,matched,emission,?_⟩
  intro s lower upperBound
  have atS := propagation (s-k) (by omega)
  have atIndex : k+(s-k)=s := by omega
  simpa only [atIndex] using atS

theorem same_low111_one_q_two_finite_small_return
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
      UpperZeroTFirstReturn P U W L (i+2) := by
  intro qTwo
  have entry := same_one_upper_entry
    P U W L i hP hU hT hR hQ hB hLW hGrowP hPU hP0 hcU hcT hcR hcQ hcB hcC
    hsmall hFuture hExit hOne hHigh
  obtain ⟨upper,_ten,_highU,_tZero,_rValue,_qValue,correlated,uLow,tLow,_rLow,_qLow⟩ := entry
  have backZero : carry (nextColumns U L) (L-(i+3))=0 := by
    rcases correlated with ⟨_b0,_c0,q1⟩ | ⟨b0,_c1,_q2⟩ | ⟨_b1,_c1,q4⟩
    · omega
    · exact b0
    · omega
  exact same_upper_zero_t_finite_small_return
    P U W L (i+2) hP hU hT hLW hGrowP hPU hP0 hcU hExit.2.2.1.1 upper
    (by simpa only [Nat.add_assoc,Nat.reduceAdd] using uLow)
    (by simpa only [Nat.add_assoc,Nat.reduceAdd] using tLow)
    (by simpa only [Nat.add_assoc,Nat.reduceAdd] using backZero)

#print axioms same_upper_zero_t_finite_small_return
#print axioms same_low111_one_q_two_finite_small_return
end P196.Research.OneEightLow111OneTwoReturn

import OneEightLow111SeventeenImmediateZero

namespace P196.Research.OneEightLow111SeventeenZeroPositiveTrace
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ActualAncestorPhaseClosure
open P196.Research.HeadTenTransientPositiveReturn
open P196.Research.OneEightLow111SeventeenMatchedSuccessor
open P196.Research.OneEightLow111SeventeenImmediateZero
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

def ZeroUpperLowCarryState (P U : Nat → Nat) (W i : Nat) : Prop :=
  (Matched P W i 0 ∧ carry U (i+1)=0) ∨
  (UpperMismatch P W i ∧ carry U (i+1)=1)

def MatchedZeroPositiveTrace (P U : Nat → Nat) (W start : Nat) : Prop :=
  ∃ finishIndex base,
    start≤finishIndex ∧ finishIndex+1<W ∧
    1≤base ∧ base≤9 ∧ Matched P W (finishIndex+1) base ∧
    (∀ s, start≤s → s≤finishIndex → HeadTenTransient P W s) ∧
    (∀ s, start≤s → s<finishIndex → HeadTenTransientStep P U W s) ∧
    (∀ s, start≤s → s≤finishIndex → ZeroUpperLowCarryState P U W s) ∧
    ((Matched P W finishIndex 0 ∧ U (finishIndex+1)=base ∧
        carry U (finishIndex+1)=0) ∨
     (UpperMismatch P W finishIndex ∧ U (finishIndex+1)+1=base ∧
        carry U (finishIndex+1)=1)) ∧
    U (finishIndex+1)+carry U (finishIndex+1)=base ∧
    U (finishIndex+1)≤9 ∧ carry U ((finishIndex+1)+1)=0

private theorem row_low (U : Nat → Nat) (i : Nat) :
    carry U (i+1)=(U i+carry U i)/10 := rfl

private theorem zero_upper_not_lower
    (P U : Nat → Nat) (W i : Nat)
    (state : ZeroUpperLowCarryState P U W i)
    (lower : LowerMismatch P W i) : False := by
  have low := lower.2.1
  have high := lower.2.2
  rcases state with ⟨matched,_carryZero⟩ | ⟨upper,_carryOne⟩
  · have balance := matched.2
    omega
  · have opposite := upper.2.1
    omega

private theorem matched_state_low
    (P U : Nat → Nat) (W i : Nat)
    (state : ZeroUpperLowCarryState P U W i)
    (matched : Matched P W i 0) : carry U (i+1)=0 := by
  rcases state with ⟨_matched,low⟩ | ⟨upper,_low⟩
  · exact low
  · have balance := matched.2
    have low := upper.2.1
    have high := upper.2.2
    omega

private theorem upper_state_low
    (P U : Nat → Nat) (W i : Nat)
    (state : ZeroUpperLowCarryState P U W i)
    (upper : UpperMismatch P W i) : carry U (i+1)=1 := by
  rcases state with ⟨matched,_low⟩ | ⟨_upper,low⟩
  · have balance := matched.2
    have low := upper.2.1
    have high := upper.2.2
    omega
  · exact low

private theorem zero_upper_low_step
    (P U : Nat → Nat) (W i : Nat)
    (state : ZeroUpperLowCarryState P U W i)
    (edge : HeadTenTransientStep P U W i) :
    ZeroUpperLowCarryState P U W (i+1) := by
  rcases edge with ⟨lower,_nextLower,_uNine⟩ |
    ⟨lower,_nextMatched,_uTen⟩ |
    ⟨matched,nextMatched,uZero⟩ |
    ⟨matched,nextUpper,uTen⟩ |
    ⟨upper,nextUpper,uNine⟩
  · exact False.elim (zero_upper_not_lower P U W i state lower)
  · exact False.elim (zero_upper_not_lower P U W i state lower)
  · have low := matched_state_low P U W i state matched
    refine Or.inl ⟨nextMatched,?_⟩
    simpa only [uZero,low,Nat.reduceAdd,Nat.reduceDiv] using row_low U (i+1)
  · have low := matched_state_low P U W i state matched
    refine Or.inr ⟨nextUpper,?_⟩
    simpa only [uTen,low,Nat.reduceAdd,Nat.reduceDiv] using row_low U (i+1)
  · have low := upper_state_low P U W i state upper
    refine Or.inr ⟨nextUpper,?_⟩
    simpa only [uNine,low,Nat.reduceAdd,Nat.reduceDiv] using row_low U (i+1)

private theorem supplied_zero_upper_low_run
    (P U : Nat → Nat) (W start finishIndex : Nat)
    (initial : ZeroUpperLowCarryState P U W start)
    (steps : ∀ s, start≤s → s<finishIndex → HeadTenTransientStep P U W s) :
    ∀ s, start≤s → s≤finishIndex → ZeroUpperLowCarryState P U W s := by
  have byOffset : ∀ n, start+n≤finishIndex →
      ZeroUpperLowCarryState P U W (start+n) := by
    intro n
    induction n with
    | zero =>
        intro _bound
        simpa only [Nat.add_zero] using initial
    | succ n ih =>
        intro bound
        have previousBound : start+n≤finishIndex := by omega
        have edge := steps (start+n) (by omega) (by omega)
        have evolved := zero_upper_low_step P U W (start+n) (ih previousBound) edge
        simpa only [Nat.succ_eq_add_one,Nat.add_assoc] using evolved
  intro s lower upper
  have index : start+(s-start)=s := by omega
  have bound : start+(s-start)≤finishIndex := by omega
  simpa only [index] using byOffset (s-start) bound

private theorem refine_supplied_positive_exit
    (P U : Nat → Nat) (W start : Nat)
    (matched : Matched P W start 0)
    (low : carry U (start+1)=0)
    (returned : HeadTenPositiveFirstExit P U W start) :
    MatchedZeroPositiveTrace P U W start := by
  obtain ⟨finishIndex,initialBound,room,exit,states,steps⟩ := returned
  have initial : ZeroUpperLowCarryState P U W start := Or.inl ⟨matched,low⟩
  have trace := supplied_zero_upper_low_run P U W start finishIndex initial steps
  have finalState := trace finishIndex initialBound (by omega)
  obtain ⟨base,basePositive,baseBound,finalMatched,alternatives⟩ := exit
  have refined :
      (Matched P W finishIndex 0 ∧ U (finishIndex+1)=base ∧
        carry U (finishIndex+1)=0) ∨
      (UpperMismatch P W finishIndex ∧ U (finishIndex+1)+1=base ∧
        carry U (finishIndex+1)=1) := by
    rcases alternatives with ⟨lower,_small,_value⟩ |
      ⟨zero,value⟩ | ⟨upper,value⟩
    · exact False.elim (zero_upper_not_lower P U W finishIndex finalState lower)
    · exact Or.inl ⟨zero,value,matched_state_low P U W finishIndex finalState zero⟩
    · exact Or.inr ⟨upper,value,upper_state_low P U W finishIndex finalState upper⟩
  have balance : U (finishIndex+1)+carry U (finishIndex+1)=base := by
    rcases refined with ⟨_zero,value,carryZero⟩ | ⟨_upper,value,carryOne⟩ <;> omega
  have small : U (finishIndex+1)≤9 := by omega
  have reset : carry U ((finishIndex+1)+1)=0 := by
    have transition := row_low U (finishIndex+1)
    rw [balance] at transition
    have belowTen : base<10 := by omega
    simpa only [Nat.div_eq_of_lt belowTen] using transition
  exact ⟨finishIndex,base,initialBound,room,basePositive,baseBound,finalMatched,
    states,steps,trace,refined,balance,small,reset⟩

private theorem trace_from_seven_ports
    (P U : Nat → Nat) (W L j : Nat)
    (matched : Matched P W j 0)
    (ports : MatchedZeroSevenPorts P U W L j) :
    MatchedZeroPositiveTrace P U W j := by
  obtain ⟨_room,low,_tl,_rl,_aBit,_bBit,_cBit,_tValue,_rValue,_qValue,
    _qLower,_qUpper,_uBound,_nextAlternatives,returned⟩ := ports
  exact refine_supplied_positive_exit P U W j matched low returned

theorem same_matched_zero_seven_positive_trace
    (P U : Nat → Nat) (W L j : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s, s<W+1 → nextColumns P W s=U s)
    (hP0 : P 0=10)
    (hcU : carry U L=0)
    (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (hj : j<W) (matched : Matched P W j 0) (uSeven : U j=7)
    (ul : carry U j=1)
    (tl : carry (nextColumns U L) j=1)
    (rl : carry (nextColumns (nextColumns U L) L) j=0) :
    MatchedZeroSevenPorts P U W L j ∧ MatchedZeroPositiveTrace P U W j := by
  have ports := same_matched_zero_seven_successor_ports
    P U W L j hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR
    hj matched uSeven ul tl rl
  exact ⟨ports,trace_from_seven_ports P U W L j matched ports⟩

theorem same_seventeen_zero_positive_trace
    (P U : Nat → Nat) (W L k : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s, s<W+1 → nextColumns P W s=U s)
    (hP0 : P 0=10)
    (hcU : carry U L=0)
    (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (hk : k<W) (entry : SeventeenZeroEntry P U W L k) :
    SeventeenZeroSuccessor P U W L k ∧
    (Matched P W (k+1) 0 →
      SeventeenImmediateZeroPorts P U W L k ∧ MatchedZeroPositiveTrace P U W (k+1)) := by
  have parent := same_seventeen_immediate_zero_ports
    P U W L k hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR hk entry
  refine ⟨parent.1,?_⟩
  intro matchedZero
  have immediate := parent.2 matchedZero
  have ports : MatchedZeroSevenPorts P U W L (k+1) := by
    obtain ⟨_uSeven,_tk,_rk,_qk,_ul,_tl,_rl,_uh,_th,_rh,ports⟩ := immediate
    exact ports
  exact ⟨immediate,trace_from_seven_ports P U W L (k+1) matchedZero ports⟩

#check same_matched_zero_seven_positive_trace
#print axioms same_matched_zero_seven_positive_trace
#check same_seventeen_zero_positive_trace
#print axioms same_seventeen_zero_positive_trace
end P196.Research.OneEightLow111SeventeenZeroPositiveTrace

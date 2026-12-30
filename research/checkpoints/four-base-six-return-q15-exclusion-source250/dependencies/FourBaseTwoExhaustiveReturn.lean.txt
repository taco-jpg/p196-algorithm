import OneEightLow111FourBaseTwoEighteenReturn
import OneEightLow111FourBaseTwoMiddleReturn
import HeadTenTransientReflectedCarries

namespace P196.Research.OneEightLow111FourBaseTwoExhaustiveReturn
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ActualAncestorPhaseClosure
open P196.Research.HeadTenTransientReflectedCarries
open P196.Research.OneEightLow111SmallSurvivorSuccessor
open P196.Research.OneEightLow111FourLowerFiniteExit
open P196.Research.OneEightLow111FourBaseTwoLowerOne
open P196.Research.OneEightLow111FourBaseTwoEighteenReturn
open P196.Research.OneEightLow111FourBaseTwoMiddleReturn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

/- SOURCE_ONLY_UNCOMPILED.
   The accepted lower-reflected-one theorem excludes the retained Q15 case.
   Q16/Q17 use the already supplied source247 return; Q18 invokes source246.
   Each branch exposes exactly its existing later finish/base/run.
   The complete source247 parent and the SAME original first finish remain.
   No finite existence, row transition, or reflected-carry theorem is reproved.
   No new public caller hypothesis or canonical reset is introduced. -/

private theorem surviving_q_not_fifteen (q : Nat)
    (choices : q=16 ∨ q=17 ∨ q=18) : q≠15 := by
  rcases choices with rfl | rfl | rfl <;> decide

def BaseTwoExhaustiveFiniteReturn
    (P U : Nat → Nat) (W L k : Nat) : Prop :=
  let Q := nextColumns (nextColumns (nextColumns U L) L) L
  ∃ finish base,k<finish ∧ finish<W ∧ base≤8 ∧
    Matched P W finish base ∧ U finish=base+10 ∧
    (∀ s,k≤s → s<finish →
      LowerMismatch P W s ∧ (k<s → U s=9)) ∧
    (((Q k=16 ∨ Q k=17) ∧
      (∀ s,k<s → s≤finish → MiddleZeroZeroFrame U L k s) ∧
      (∀ s,k<s → s<finish → MiddleLowerNineRow U L s) ∧
      MiddleMatchedReturnEndpoint P U W L k finish base ∧
      (Q k=16 → MiddleImmediateSixteenReturn U L k finish base) ∧
      (Q k=17 → MiddleSeventeenEndpointTiming U L k finish base)) ∨
     (Q k=18 ∧
      (∀ s,k<s → s≤finish → ZeroLowReflected110 U L s) ∧
      (∀ s,k<s → s<finish → EighteenNineRow U L s) ∧
      EighteenMatchedReturnEndpoint P U W L finish base))

def LowerFourFirstMatchedExitWithBaseTwoExhaustive
    (P U : Nat → Nat) (W L start : Nat) : Prop :=
  let Q := nextColumns (nextColumns (nextColumns U L) L) L
  ∃ finish,start≤finish ∧ finish+2<W ∧
    (∀ s,start≤s → s≤finish → LowerFourRunState P U W L s) ∧
    (∀ s,start<s → s≤finish → U s=9) ∧
    LowerFourMatchedExit P U W L finish ∧
    (U (finish+1)=12 →
      (BaseTwoLowerOneSupport P U W L (finish+1) ∧
        ((Q ((finish+1)+1)=16 ∨ Q ((finish+1)+1)=17) →
          LowerOneMiddleFiniteReturn P U W L ((finish+1)+1))) ∧
      Q ((finish+1)+1)≠15 ∧
      (Q ((finish+1)+1)=16 ∨ Q ((finish+1)+1)=17 ∨ Q ((finish+1)+1)=18) ∧
      BaseTwoExhaustiveFiniteReturn P U W L ((finish+1)+1))

private theorem existing_base_two_exhaustive_join
    (P U : Nat → Nat) (W L j : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s,s<W+1 → nextColumns P W s=U s) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (state : BaseTwoLowerOneSupport P U W L j)
    (middleGuard :
      (nextColumns (nextColumns (nextColumns U L) L) L (j+1)=16 ∨
       nextColumns (nextColumns (nextColumns U L) L) L (j+1)=17) →
        LowerOneMiddleFiniteReturn P U W L (j+1)) :
    nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠15 ∧
      (nextColumns (nextColumns (nextColumns U L) L) L (j+1)=16 ∨
       nextColumns (nextColumns (nextColumns U L) L) L (j+1)=17 ∨
       nextColumns (nextColumns (nextColumns U L) L) L (j+1)=18) ∧
      BaseTwoExhaustiveFiniteReturn P U W L (j+1) := by
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let k := j+1
  let a := carry U (L-(k+1))
  have retainedState : BaseTwoLowerOneSupport P U W L j := state
  obtain ⟨room,lower,_uOne,_uLow,_tLow,_rLow,_uHigh,_tHigh,_rHigh,
    _nextU,_nextT,_nextR,_aBit,_bBit,_cBit,_tForm,_rForm,_qForm,branches,_zeroFuture⟩ := state
  have inside : k<W := Nat.lt_trans (Nat.lt_succ_self k) room
  have actualOne : a=1 :=
    same_head_ten_lower_reflected_one P U W L k
      hP hU hLW hGrowP hPU hP0 inside lower
  have choices : Q k=16 ∨ Q k=17 ∨ Q k=18 := by
    rcases branches with bad | sixteen | seventeen | eighteen
    · obtain ⟨aZero,_b,_c,_t,_r,_q⟩ := bad
      exact False.elim (Nat.zero_ne_one (aZero.symm.trans actualOne))
    · obtain ⟨_a,_b,_c,_t,_r,qSixteen⟩ := sixteen
      exact Or.inl qSixteen
    · obtain ⟨_a,_b,_c,_t,_r,qSeventeen⟩ := seventeen
      exact Or.inr (Or.inl qSeventeen)
    · obtain ⟨_a,_b,_c,_t,_r,qEighteen⟩ := eighteen
      exact Or.inr (Or.inr qEighteen)
  have notFifteen : Q k≠15 := surviving_q_not_fifteen (Q k) choices
  have middleReturn :
      Q k=16 ∨ Q k=17 → BaseTwoExhaustiveFiniteReturn P U W L k := by
    intro middle
    obtain ⟨finish,base,after,before,baseBound,matched,emission,run,
      allFrames,allRows,endpoint,atSixteen,atSeventeen⟩ := middleGuard middle
    exact ⟨finish,base,after,before,baseBound,matched,emission,run,
      Or.inl ⟨middle,allFrames,allRows,endpoint,atSixteen,atSeventeen⟩⟩
  have eighteenReturn : Q k=18 → BaseTwoExhaustiveFiniteReturn P U W L k := by
    intro qEighteen
    have selected := (same_base_two_lower_one_eighteen_return P U W L j
      hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR retainedState).2 qEighteen
    obtain ⟨finish,base,after,before,baseBound,matched,emission,run,
      allFrames,allRows,endpoint⟩ := selected
    exact ⟨finish,base,after,before,baseBound,matched,emission,run,
      Or.inr ⟨qEighteen,allFrames,allRows,endpoint⟩⟩
  refine ⟨notFifteen,choices,?_⟩
  rcases choices with sixteen | seventeen | eighteen
  · exact middleReturn (Or.inl sixteen)
  · exact middleReturn (Or.inr seventeen)
  · exact eighteenReturn eighteen

theorem same_base_two_lower_one_exhaustive_return
    (P U : Nat → Nat) (W L j : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s,s<W+1 → nextColumns P W s=U s) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (state : BaseTwoLowerOneSupport P U W L j) :
    (BaseTwoLowerOneSupport P U W L j ∧
      ((nextColumns (nextColumns (nextColumns U L) L) L (j+1)=16 ∨
        nextColumns (nextColumns (nextColumns U L) L) L (j+1)=17) →
        LowerOneMiddleFiniteReturn P U W L (j+1))) ∧
    nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠15 ∧
    (nextColumns (nextColumns (nextColumns U L) L) L (j+1)=16 ∨
     nextColumns (nextColumns (nextColumns U L) L) L (j+1)=17 ∨
     nextColumns (nextColumns (nextColumns U L) L) L (j+1)=18) ∧
    BaseTwoExhaustiveFiniteReturn P U W L (j+1) := by
  have previous := same_base_two_lower_one_sixteen_seventeen_return P U W L j
    hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR state
  have joined := existing_base_two_exhaustive_join P U W L j
    hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR previous.1 previous.2
  exact ⟨previous,joined⟩

theorem same_small_low110_four_six_eleven_base_two_exhaustive_refinement
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s,s<W+1 → nextColumns P W s=U s) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (state : SmallLow110SurvivingEntry P U W L i)  :
    (((SmallLow110NextSupport P U W L i ∧
      (nextColumns (nextColumns (nextColumns U L) L) L i=4 →
        U (i+1)=6 →
        nextColumns (nextColumns (nextColumns U L) L) L (i+1)=11 →
        LowerFourFirstMatchedExit P U W L ((i+1)+1))) ∧
    (nextColumns (nextColumns (nextColumns U L) L) L i=4 →
      U (i+1)=6 →
      nextColumns (nextColumns (nextColumns U L) L) L (i+1)=11 →
      LowerFourFirstMatchedExitWithBaseTwo P U W L ((i+1)+1))) ∧
    (nextColumns (nextColumns (nextColumns U L) L) L i=4 →
      U (i+1)=6 →
      nextColumns (nextColumns (nextColumns U L) L) L (i+1)=11 →
      LowerFourFirstMatchedExitWithBaseTwoMiddle P U W L ((i+1)+1))) ∧
    (nextColumns (nextColumns (nextColumns U L) L) L i=4 →
      U (i+1)=6 →
      nextColumns (nextColumns (nextColumns U L) L) L (i+1)=11 →
      LowerFourFirstMatchedExitWithBaseTwoExhaustive P U W L ((i+1)+1)) := by
  have previous := same_small_low110_four_six_eleven_base_two_middle_refinement P U W L i
    hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR state
  refine ⟨previous,?_⟩
  intro qFour uSix qEleven
  obtain ⟨finish,afterStart,finishRoom,allFrames,laterNines,atExit,atBaseTwo⟩ :=
    previous.2 qFour uSix qEleven
  refine ⟨finish,afterStart,finishRoom,allFrames,laterNines,atExit,?_⟩
  intro uTwelve
  have current := atBaseTwo uTwelve
  have joined := existing_base_two_exhaustive_join P U W L (finish+1)
    hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR current.1 current.2
  exact ⟨current,joined⟩

#check same_base_two_lower_one_exhaustive_return
#print axioms same_base_two_lower_one_exhaustive_return
#check same_small_low110_four_six_eleven_base_two_exhaustive_refinement
#print axioms same_small_low110_four_six_eleven_base_two_exhaustive_refinement

end P196.Research.OneEightLow111FourBaseTwoExhaustiveReturn

import OneEightLow111FourBaseTwoLowerOne

namespace P196.Research.OneEightLow111FourBaseTwoExclusion
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.ActualAncestorPhaseClosure
open P196.Research.OneEightLow111SmallSurvivorSuccessor
open P196.Research.OneEightLow111FourLowerFiniteExit
open P196.Research.OneEightLow111FourBaseTwoLowerOne
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

/- SOURCE_ONLY_UNCOMPILED.
   Exclude U12 at the SAME supplied LowerFourMatchedExit.
   Source242 supplies zero incoming ancestor carry at j+1, where j=finish+1.
   The accepted source244 conditional U12 consequence supplies LowerMismatch
   at that exact j+1. Its value9 and outgoing carry1 contradict the defining
   carry recursion, which has incoming carry0.
   The original17 caller retains its complete source244 result and the SAME
   selected first finish, full run, physical exit and conditional support.
   No new finite witness, width, room, carry or original-entry premise.
   Uniform952 identified the obstruction and supplied the two private proof
   bodies below; they receive no repeated independent mathematical credit.
   This excludes only the triggered upstream U12 branch, not an arbitrary
   bare endpoint or a complete actual196 trajectory. -/

private theorem zero_incoming_excludes_lower
    (P : Nat → Nat) (W k : Nat) (incoming : carry P k=0) :
    ¬ LowerMismatch P W k := by
  intro lower
  have transition : carry P (k+1)=(P k+carry P k)/10 := rfl
  have impossible : (1:Nat)=(9+0)/10 := by
    simpa only [lower.1,lower.2.1,incoming] using transition
  exact (by decide : ¬ ((1:Nat)=(9+0)/10)) impossible

private theorem selected_first_exit_and_lower_one_are_incompatible
    (P U : Nat → Nat) (W L finish : Nat)
    (first : LowerFourMatchedExit P U W L finish)
    (after : BaseTwoLowerOneSupport P U W L (finish+1)) : False := by
  have incoming : carry P ((finish+1)+1)=0 := by
    rcases first with ⟨_room,_base,_choices,_matched,_value,incoming,_rest⟩
    exact incoming
  have lower : LowerMismatch P W ((finish+1)+1) := after.2.1
  exact zero_incoming_excludes_lower P W ((finish+1)+1) incoming lower

def LowerFourFirstMatchedExitWithBaseTwoExcluded
    (P U : Nat → Nat) (W L start : Nat) : Prop :=
  ∃ finish,(start≤finish ∧ finish+2<W ∧
    (∀ s,start≤s → s≤finish → LowerFourRunState P U W L s) ∧
    (∀ s,start<s → s≤finish → U s=9) ∧
    LowerFourMatchedExit P U W L finish ∧
    (U (finish+1)=12 → BaseTwoLowerOneSupport P U W L (finish+1))) ∧
    U (finish+1)≠12

theorem same_lower_four_existing_exit_excludes_twelve
    (P U : Nat → Nat) (W L finish : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s,s<W+1 → nextColumns P W s=U s) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (state : LowerFourMatchedExit P U W L finish) :
    LowerFourMatchedExit P U W L finish ∧ U (finish+1)≠12 := by
  have attached := same_lower_four_base_two_existing_exit P U W L finish
    hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR state
  refine ⟨attached.1,?_⟩
  intro twelve
  exact selected_first_exit_and_lower_one_are_incompatible
    P U W L finish attached.1 (attached.2 twelve)

theorem same_small_low110_four_six_eleven_base_two_excluded
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s,s<W+1 → nextColumns P W s=U s) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (state : SmallLow110SurvivingEntry P U W L i) :
    ((SmallLow110NextSupport P U W L i ∧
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
      LowerFourFirstMatchedExitWithBaseTwoExcluded P U W L ((i+1)+1)) := by
  have previous := same_small_low110_four_six_eleven_base_two_refinement P U W L i
    hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR state
  refine ⟨previous,?_⟩
  intro qFour uSix qEleven
  obtain ⟨finish,afterStart,finishRoom,allFrames,laterNines,atExit,baseTwoSupport⟩ :=
    previous.2 qFour uSix qEleven
  refine ⟨finish,⟨afterStart,finishRoom,allFrames,laterNines,atExit,baseTwoSupport⟩,?_⟩
  intro twelve
  exact selected_first_exit_and_lower_one_are_incompatible
    P U W L finish atExit (baseTwoSupport twelve)

#check same_lower_four_existing_exit_excludes_twelve
#print axioms same_lower_four_existing_exit_excludes_twelve
#check same_small_low110_four_six_eleven_base_two_excluded
#print axioms same_small_low110_four_six_eleven_base_two_excluded

end P196.Research.OneEightLow111FourBaseTwoExclusion

import P196.UniformCapLeftTailDynamics.RootEightB581Row107FourSixPhaseTen
import P196.UniformCapLeftTailDynamics.RootEightB581Row107PhaseTwelveSixSevenNineExclusion
import P196.UniformCapLeftTailDynamics.RootEightB581Row107PhaseTwelveSixHeadTransport
import P196.UniformCapLeftTailDynamics.RootEightB581Row107FourThirteenCoupled

/-! The Q9D head4 case cannot have following Q11 head6.
The shared six-head transport is reused unchanged. The phase10 chain
forces9 where the exact phase12 inlet makes a positive target impossible.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open B581Row107FourSixPhaseTen B581Row107PhaseTwelveSixSevenNineExclusion
open B581Row107PhaseTwelveSixHeadTransport B581Row107FourThirteenCoupled
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107FourThirteenFourSixExclusion

theorem phase10_phase12_state_five_six_impossible
    (A D R : List Nat)
    (hAState : Terminal16State (A++[16,16]) 5)
    (hAMap : AlignedPaddedState A ((6::D)++[10]) 0 1 1 1 4 1)
    (hUState : Terminal16State ((6::D)++[10,13]) 1)
    (hUMap : AlignedPaddedState (6::D) (R++[4]) 0 1 0 6 2 0)
    (hR : bounded R) (hRImage : bounded (aligned R 0 0))
    (hRState : Terminal16State (R++[4,10]) 6)
    (hRReverse : exitCarry R.reverse 0=1)
    (hRImageReverse : exitCarry (aligned R 0 0).reverse 0=1) :
    False := by
  obtain ⟨J,hD,hJState,hJMap⟩ :=
    phase12_source_six_row107_transport D R hUState hUMap
      hR hRImage hRState hRReverse hRImageReverse
  have hJne : J≠[] := by
    intro hNil
    have hTen : Terminal16State [13] 8 :=
      terminal16_normal_step [13] 2 10
        (by simpa only [hNil,List.nil_append] using hJState)
        (by decide) (by decide)
    have hEmpty : Terminal16State ([] : List Nat) 5 :=
      terminal16_normal_step [] 8 13 hTen (by decide) (by decide)
    have hUpper := (terminal16_head_bounds ([] : List Nat) 5 hEmpty).2
    have hBad : (16:Nat)≤15 := by
      simpa only [List.nil_append,List.headD_cons,Nat.reduceAdd] using hUpper
    omega
  have hA67 : AlignedPaddedState A ((6::7::J)++[10]) 0 1 1 1 4 1 := by
    simpa only [hD] using hAMap
  have hJWord := phase10_state_five_six_seven_positive_next_nine A J
    hAState hA67 hJMap.source_bounded hJMap.source_reverse hJne
  have hUWord : 6::D=6::7::9::J.tail :=
    congrArg (fun W : List Nat => 6::W)
      (hD.trans (congrArg (fun W : List Nat => 7::W) hJWord))
  have hU679 : AlignedPaddedState (6::7::9::J.tail) (R++[4]) 0 1 0 6 2 0 :=
    Eq.mp (congrArg
      (fun W : List Nat => AlignedPaddedState W (R++[4]) 0 1 0 6 2 0)
      hUWord) hUMap
  have hJBoundNine : bounded (9::J.tail) :=
    Eq.mp (congrArg bounded hJWord) hJMap.source_bounded
  have hTail : bounded J.tail := fun z hz =>
    hJBoundNine z (List.mem_cons_of_mem 9 hz)
  have hTailBit : exitCarry J.tail.reverse 1≤1 :=
    exit_bound J.tail.reverse 1 (by decide)
      (fun z hz => hTail z (List.mem_reverse.mp hz))
  have hJReverseNine : exitCarry (9::J.tail).reverse 1=1 :=
    Eq.mp (congrArg (fun W : List Nat => exitCarry W.reverse 1=1) hJWord)
      hJMap.source_reverse
  have hCell : (9+exitCarry J.tail.reverse 1)/10=1 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hJReverseNine
  have hTailReverse : exitCarry J.tail.reverse 1=1 := by omega
  exact phase12_six_seven_nine_positive_target_impossible J.tail R
    hU679 hTailReverse hR hRReverse

theorem four_thirteen_coupled_four_not_six
    (Z H U R : List Nat)
    (hCoupled : FourThirteenCoupledCases Z H U)
    (hUState : Terminal16State (U++[10,13]) 1)
    (hUMap : AlignedPaddedState U (R++[4]) 0 1 0 6 2 0)
    (hR : bounded R) (hRImage : bounded (aligned R 0 0))
    (hRState : Terminal16State (R++[4,10]) 6)
    (hRReverse : exitCarry R.reverse 0=1)
    (hRImageReverse : exitCarry (aligned R 0 0).reverse 0=1)
    (hHFour : H.headD 0=4) :
    U.headD 0≠6 := by
  intro hUSix
  rcases hCoupled with
    ⟨T,A,hZ,hZero,hTState,hTMap,hTExact,hAState,hAMap,hAExact⟩ |
    ⟨T,A,hZ,hFour,hTState,hTMap,hTExact,hAState,hAMap,hAExact⟩
  · have hBad : (0:Nat)=4 := by
      simpa only [hZero,List.headD_cons] using hHFour
    omega
  · cases U with
    | nil =>
      change (0:Nat)=6 at hUSix
      omega
    | cons u D =>
      have hu : u=6 := by simpa only [List.headD_cons] using hUSix
      exact phase10_phase12_state_five_six_impossible A D R
        hAState (by simpa only [hu] using hAMap)
        (by simpa only [hu] using hUState)
        (by simpa only [hu] using hUMap)
        hR hRImage hRState hRReverse hRImageReverse

end B581Row107FourThirteenFourSixExclusion
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.B581Row107FourThirteenFourSixExclusion.phase10_phase12_state_five_six_impossible
#print axioms UniformCapLeftTailDynamics.B581Row107FourThirteenFourSixExclusion.four_thirteen_coupled_four_not_six

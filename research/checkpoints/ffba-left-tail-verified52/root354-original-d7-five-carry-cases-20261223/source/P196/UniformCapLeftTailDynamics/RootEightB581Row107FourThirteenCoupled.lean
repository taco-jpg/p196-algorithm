import P196.UniformCapLeftTailDynamics.RootEightB581Row107PhaseEightFourThirteenNext
import P196.UniformCapLeftTailDynamics.RootEightB581Row107Q9FourThirteenNext

/-! Coupled phase8/phase10 successor cases with the SAME intermediate H.
No independently chosen Q9 word or terminal marker is substituted.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open B581Row107PhaseEightFourThirteenBoundary B581Row107PhaseEightFourThirteenNext
open B581Row107Q9FourThirteenNext
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107FourThirteenCoupled

def FourThirteenCoupledCases (Z H U : List Nat) : Prop :=
  (∃ T A, Z=4::T ∧ H=0::A ∧
    Terminal16State (T++[10]) 2 ∧
    AlignedPaddedState T (A++[16]) 0 0 0 1 8 1 ∧
    paddedScan (aligned T 0 0) 1 0
      (exitCarry (aligned T 0 0).reverse 0) 8=A++[16] ∧
    Terminal16State (A++[16,16]) 1 ∧
    AlignedPaddedState A (U++[10]) 0 1 1 1 4 0 ∧
    paddedScan (aligned A 0 1) 0 1
      (1+exitCarry (aligned A 0 1).reverse 1) 4=U++[10]) ∨
  (∃ T A, Z=6::T ∧ H=4::A ∧
    Terminal16State (T++[10]) 4 ∧
    AlignedPaddedState T (A++[16]) 0 0 0 5 8 1 ∧
    paddedScan (aligned T 0 0) 1 0
      (4+exitCarry (aligned T 0 0).reverse 0) 8=A++[16] ∧
    Terminal16State (A++[16,16]) 5 ∧
    AlignedPaddedState A (U++[10]) 0 1 1 1 4 1 ∧
    paddedScan (aligned A 0 1) 1 1
      (exitCarry (aligned A 0 1).reverse 1) 4=U++[10])

theorem phase8_phase10_four_thirteen_coupled
    (Z H U : List Nat)
    (hPhase8 : PhaseEightFourThirteenResidual Z H)
    (hPhase10 : Phase10FourThirteenCases H U) :
    FourThirteenCoupledCases Z H U := by
  rcases hPhase10 with ⟨A,hZero,hAState,hAMap,hAExact⟩ |
    ⟨A,hFour,hAState,hAMap,hAExact⟩
  · obtain ⟨x,T,hZ,hCases,hTState,hTMap,hTExact⟩ :=
      phase8_four_thirteen_zero_four_step Z A 0 (Or.inl rfl)
        (by simpa only [hZero] using hPhase8)
    have hx : x=4 := by
      rcases hCases with ⟨_,hx⟩ | ⟨hBad,_⟩
      · exact hx
      · omega
    have hZFour : Z=4::T := by simpa only [hx] using hZ
    have hTTwo : Terminal16State (T++[10]) 2 := by
      simpa only [hx,Nat.reduceSub] using hTState
    have hTExactZero : paddedScan (aligned T 0 0) 1 0
        (exitCarry (aligned T 0 0).reverse 0) 8=A++[16] := by
      simpa only [Nat.zero_add] using hTExact
    exact Or.inl ⟨T,A,hZFour,hZero,hTTwo,hTMap,hTExactZero,
      hAState,hAMap,hAExact⟩
  · obtain ⟨x,T,hZ,hCases,hTState,hTMap,hTExact⟩ :=
      phase8_four_thirteen_zero_four_step Z A 4 (Or.inr rfl)
        (by simpa only [hFour] using hPhase8)
    have hx : x=6 := by
      rcases hCases with ⟨hBad,_⟩ | ⟨_,hx⟩
      · omega
      · exact hx
    have hZSix : Z=6::T := by simpa only [hx] using hZ
    have hTFour : Terminal16State (T++[10]) 4 := by
      simpa only [hx,Nat.reduceSub] using hTState
    exact Or.inr ⟨T,A,hZSix,hFour,hTFour,hTMap,hTExact,
      hAState,hAMap,hAExact⟩

end B581Row107FourThirteenCoupled
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.B581Row107FourThirteenCoupled.phase8_phase10_four_thirteen_coupled

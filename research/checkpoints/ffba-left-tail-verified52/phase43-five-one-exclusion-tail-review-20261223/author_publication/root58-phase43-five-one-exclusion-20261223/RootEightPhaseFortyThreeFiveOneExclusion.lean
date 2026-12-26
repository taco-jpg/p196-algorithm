import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeFiveOnePrefix
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortySixFiveNineExclusion
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwelveTwoSecondNineContinuation

/-! Join the actual phase42/44 prefix to the accepted-shape phase46/47
obstruction. The head5 arm must have following reverse inlet0 outlet0.
This excludes only the following-one subcase, not the whole head5 arm. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseThirtyThreeTwelveCoupledTrace PhaseFortyThreeSixSources
open PhaseThirtyNineFiveSixSources PhaseFiftyHeadExclusion
open PhaseFortySevenFollowingPorts PhaseFortyThreeFiveOneSources
open PhaseFortyThreeFiveOnePrefix PhaseFortySixFiveNineExclusion
open PhaseTwelveTwoSecondNineContinuation
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeFiveOneExclusion

abbrev FiveOneJoinedTrace (Q : Nat → List Nat) : Prop :=
  Head12CompleteTrace Q ∧ FiftyHeadTrace Q ∧ FortySevenPortTrace Q ∧
    FortyThreeSixSourceTrace Q ∧ FortyThreeFiveOneTrace Q ∧
    FiveSixSecondRows ((Q 39).tail.headD 0)
      (exitCarry (Q 39).tail.tail.reverse 1)
      ((Q 41).tail.headD 0) (exitCarry (Q 41).tail.tail.reverse 1)
      ((Q 43).tail.headD 0) ∧
    FortyThreeFiveOnePrefixTrace Q

abbrev FiveOneExclusionTrace (Q : Nat → List Nat) : Prop :=
  FiveOneJoinedTrace Q ∧ FortyFiveFiveNineTrace Q ∧
    ((Q 43).tail.headD 0=5 →
      exitCarry (Q 43).tail.tail.reverse 0=0)

/-- The prefix supplier and the downstream guard use the SAME U,
identified by its literal Q45 equality. The old actual carry bound
then strengthens exclusion of1 to the forced outlet0. -/
theorem returning_phase39_five_six_phase43_five_zero
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6) :
    FiveOneExclusionTrace Q := by
  have ht : FiveOneJoinedTrace Q :=
    returning_phase39_five_six_phase43_five_one_prefix Q h hsix hp
  have hg := returning_phase45_five_nine_exclusion Q h
  have hnotone : (Q 43).tail.headD 0=5 →
      exitCarry (Q 43).tail.tail.reverse 0≠1 := by
    intro hk5 hcarry
    obtain ⟨U,h45,hU,hUne,hUr,hUf,hsource,hprefix⟩ :=
      ht.2.2.2.2.2.2 hk5 hcarry
    exact hg.2.2.2 U h45 hprefix.2.1 hprefix.2.2.1
  have hbound : exitCarry (Q 43).tail.tail.reverse 0≤1 := by
    obtain ⟨hKf,U,h45,hU,hUne,hUr,hsource⟩ := ht.2.2.2.1
    obtain ⟨k,L,hK,hL,hk7,hcarry,hrest⟩ := hsource
    simpa only [hK,List.tail_cons] using hcarry
  have hzero : (Q 43).tail.headD 0=5 →
      exitCarry (Q 43).tail.tail.reverse 0=0 := by
    intro hk5
    have hn := hnotone hk5
    omega
  exact ⟨ht,hg.2.2.2,hzero⟩

/-- The original Q12 terminal2 and Q33 second9 assumptions remain.
Their complete earlier/later trace is retained with the new forced
actual following-zero carry on the phase43 head5 arm. -/
theorem returning_phase12_two_second9_phase43_five_zero
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9) :
    SecondNineContinuationTrace Q ∧ FiveOneExclusionTrace Q := by
  have ht := returning_phase12_two_second9_complete_continuation Q h P hrow12 h9
  have hx := returning_phase39_five_six_phase43_five_zero Q h
    ht.1.2.1.2.2.1 ht.2.2.2.2.1
  exact ⟨ht,hx⟩

#print axioms returning_phase39_five_six_phase43_five_zero
#print axioms returning_phase12_two_second9_phase43_five_zero
end PhaseFortyThreeFiveOneExclusion
end UniformCapLeftTailDynamics

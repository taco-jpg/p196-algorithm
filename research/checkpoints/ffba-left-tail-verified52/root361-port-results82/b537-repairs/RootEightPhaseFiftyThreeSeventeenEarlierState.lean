import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates
import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyOneFiftyThreeComplete

/-! The original complete phase52 map supplies the literal state of the
SAME third17 tail. Its deficit5/state6 cell forwards the accepted
deficit scan, then the ordinary17/state10 cell gives tail state7.
The original C=[] border is excluded by the retained10,13 suffix.
No later-head hypothesis or replacement tail is introduced.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFourteenThirtySmallOnePrefixInverse PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseTwentySevenTenFiveDeficit
open PhaseFiftyOneFiftyThreeComplete PhaseThirtyNinePrefixFilters
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFiftyThreeSeventeenEarlierState

private theorem terminal16_deficit_following_state
    (U : List Nat) (b : Nat) (hb : 0<b)
    (hState : Terminal16State ((b-1)::U) b) :
    Terminal16State U 10 := by
  obtain ⟨F,i,p,hF,hi,hs,hm⟩ := hState
  have hNe : U++[16]≠[] := by
    intro hz
    have hh := congrArg List.length hz
    simp only [List.length_append,List.length_cons,List.length_nil] at hh
    omega
  have hMap : phase38Scan F i p=(b-1)::(U++[16]) := by
    simpa only [List.cons_append] using hm.symm
  obtain ⟨A,_,hA,_,_,hReverse,hTail⟩ :=
    scan_deficit_one_step F (U++[16]) i p b hF hi hNe hb hs hMap
  exact ⟨A,1,9,hA,by decide,by omega,hTail⟩

structure SeventeenPhase52TailStateData
    (Q : Nat → List Nat) (C : List Nat) : Prop where
  returning : ReturningLeftCap 0 Q
  full51_53 : FiftyOneFiftyThreeTrace Q
  word53 : Q 53=[9,5,17]++C
  whole_state : Terminal16State (Q 53++[10,13]) 3
  tail_state : Terminal16State (C++[10,13]) 7
  nonempty_tail : C≠[]

theorem phase53_seventeen_earlier_tail_state
    (Q : Nat → List Nat) (C : List Nat)
    (hReturn : ReturningLeftCap 0 Q)
    (h53 : Q 53=[9,5,17]++C) :
    SeventeenPhase52TailStateData Q C := by
  have hTrace := (returning_phase51_fiftythree_complete Q hReturn).2.2
  have hTraceKeep : FiftyOneFiftyThreeTrace Q := hTrace
  obtain ⟨hEdges,h51,h52,hBound53,hForward51,hReverse51,hAligned51,
    hMap52,hMap53,hReverse53,hRows51,hFollowing⟩ := hTrace
  have hPadded : paddedScan (Q 52) 1 1
      (2+exitCarry (Q 52).reverse 1) 4=Q 53++[10] := by
    simpa only [paddedScan,phase52Prefix] using hMap52
  have hEmbed := padded_terminal16_state (Q 52) (Q 53++[10])
    1 1 (2+exitCarry (Q 52).reverse 1) 4 3 h52
    (by decide) (by decide) (by decide) (by omega) hPadded.symm
  have hState53 : Terminal16State (Q 53++[10,13]) 3 := by
    simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,List.nil_append]
      using hEmbed
  have hWordState : Terminal16State (9::5::17::(C++[10,13])) 3 := by
    simpa only [h53,List.append_assoc,List.cons_append,List.nil_append]
      using hState53
  have hSix : Terminal16State (5::17::(C++[10,13])) 6 :=
    terminal16_normal_step (5::17::(C++[10,13])) 3 9 hWordState (by decide) (by decide)
  have hTen : Terminal16State (17::(C++[10,13])) 10 :=
    terminal16_deficit_following_state (17::(C++[10,13])) 6 (by decide) hSix
  have hSeven : Terminal16State (C++[10,13]) 7 :=
    terminal16_normal_step (C++[10,13]) 10 17 hTen (by decide) (by decide)
  have hCne : C≠[] := by
    intro hn
    have hLiteral : Terminal16State [10,13] 7 := by
      simpa only [hn,List.nil_append] using hSeven
    have hThirteen : Terminal16State [13] 3 :=
      terminal16_normal_step [13] 7 10 hLiteral (by decide) (by decide)
    exact terminal16_excess_reverse_impossible [] 3 hThirteen
      (by intro x hx; cases hx) (by rfl)
  exact
    { returning := hReturn
      full51_53 := hTraceKeep
      word53 := h53
      whole_state := hState53
      tail_state := hSeven
      nonempty_tail := hCne }

#print axioms phase53_seventeen_earlier_tail_state
end PhaseFiftyThreeSeventeenEarlierState
end UniformCapLeftTailDynamics

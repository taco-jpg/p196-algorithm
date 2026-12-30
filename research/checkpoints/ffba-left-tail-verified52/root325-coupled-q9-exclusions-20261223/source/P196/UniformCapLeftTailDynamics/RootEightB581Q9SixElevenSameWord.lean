import P196.UniformCapLeftTailDynamics.RootEightB581Q9SixElevenCut
import P196.UniformCapLeftTailDynamics.RootEightB581Q9SixElevenTailExclusion
import P196.UniformCapLeftTailDynamics.RootEightB581Row107Q11SurvivorSameWord
import P196.UniformCapLeftTailDynamics.RootEightPhaseNineElevenSameWordPredecessor

/-! Exclude the Q9 six/eleven prefix on the SAME complete B581 row107 parent.
The original Q/B/n and complete survivor record are returned unchanged.
The fixed cut10 is independent of n; no finite inverse cover is required.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open PhaseNineElevenSameWordPredecessor ClosingOpeningSameWordPredecessor
open PhaseSixteenEighteenB581ForwardSources PhaseThirteenCommonSixTerminalCut
open B581Row107Q11SurvivorNext B581Row107Q11SurvivorSameWord
open B581Q9SixElevenCut B581Q9SixElevenTailExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Q9SixElevenSameWord

theorem closing_b581_row107_q9_six_eleven_impossible
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107) :
    ClosingOpeningWholeState Q B n ∧
      B581Row107Q11SurvivorData Q B ∧
      ((Q 11).take 10=q11SurvivorSix →
        (Q 9).take 10≠q9SixElevenPrefix) := by
  have hData :=
    (closing_b581_row107_survivor_next Q B n hWhole hB9 hC10).2
  refine ⟨hWhole,hData,?_⟩
  intro hQ11Prefix hQ9Prefix
  have hNine : PhaseNineElevenPredecessorPrefix Q B n :=
    hWhole.1.1.1.1.1.1
  rcases hNine with
    ⟨hEarlier,_,hQ9,_,hRow10,_,_,_,hFull,hTerminal,
      _,_,_,_,_,_,_⟩
  have hQ11 : bounded (Q 11) := hEarlier.1.2.2.1
  have hImage : bounded (aligned (Q 9) 1 1) := by
    simpa only [hRow10] using hEarlier.1.2.1
  let K := (Q 9).drop 10
  let R := (Q 11).drop 10
  have hQ9Split : Q 9=q9SixElevenPrefix++K := by
    dsimp only [K]
    rw [←hQ9Prefix,List.take_append_drop]
  have hQ11Split : Q 11=(Q 11).take 10++R :=
    (List.take_append_drop 10 (Q 11)).symm
  have hK : bounded K := by
    intro x hx
    apply hQ9 x
    rw [hQ9Split]
    exact List.mem_append_right _ hx
  have hR : bounded R := by
    intro x hx
    apply hQ11 x
    rw [hQ11Split]
    exact List.mem_append_right _ hx
  have hForward : exitCarry q9SixElevenPrefix 1=1 := by rfl
  have hH : bounded (aligned K 1 1) := by
    intro x hx
    apply hImage x
    rw [hQ9Split,aligned_append,hForward]
    exact List.mem_append_right _ hx
  have hMap :
      paddedScan (aligned (q9SixElevenPrefix++K) 1 1) 0 1
        (6+exitCarry (aligned (q9SixElevenPrefix++K) 1 1).reverse 1) 4=
        Q 11++[10] := by
    exact Eq.mp
      (congrArg (fun W : List Nat =>
        paddedScan (aligned W 1 1) 0 1
          (6+exitCarry (aligned W 1 1).reverse 1) 4=Q 11++[10])
        hQ9Split) hFull
  have hQ11Fixed : (Q 11).take 10=q11SecondSurvivor := by
    simpa only [q11SurvivorSix,q11SecondSurvivor] using hQ11Prefix
  have hCut := six_eleven_same_phase10_cut K (Q 11) hK hH hMap hQ11Fixed
  have hTailTerminal : Terminal16State (K++[16,16]) 6 :=
    six_eleven_terminal_state_six K
      (Eq.mp (congrArg (fun W : List Nat =>
        Terminal16State (W++[16,16]) 8) hQ9Split) hTerminal)
  have hAlternatives :
      (∃ T, R=3::T) ∨
        (∃ T, R=7::T ∧ exitCarry T.reverse 1=1) := by
    rcases hData.six_next hQ11Prefix with
      ⟨T,hShape,hTerminalT,hStateT⟩ | ⟨T,hShape,hTerminalT,hStateT⟩
    · exact Or.inl ⟨T,hShape⟩
    · exact Or.inr ⟨T,hShape,hStateT.source_reverse⟩
  exact b581_q9_six_eleven_tail_impossible K R
    hK hR hH hTailTerminal hCut.1 hCut.2 hAlternatives

#print axioms closing_b581_row107_q9_six_eleven_impossible
end B581Q9SixElevenSameWord
end UniformCapLeftTailDynamics

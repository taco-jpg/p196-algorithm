import P196.UniformCapLeftTailDynamics.RootEightB581Row107Q11SecondBranchBounds
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirteenCommonSixTerminalCut

/-! Actual residual restrictions for the two remaining second-branch words.
The fixed images are the original query642 words, with source endpoint zero.
Every unknown suffix and the complete phase12 target remain attached.
No inverse or terminal predicate is evaluated. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates TerminalSixteenDeficitStep
open PhaseThirteenCommonSixTerminalCut B581Row107Q11SecondBranchBounds
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107Q11SurvivorNext

def q11SurvivorFive : List Nat := [9,13,5,13,17,9,3,5,0,16]
def q11SurvivorSix : List Nat := [9,13,5,13,17,9,3,5,5,6]
def survivorImage (a : Nat) : List Nat := [0,7,12,7,15,9,7,10,a,12]

theorem survivor_fixed_phase12
    (H : List Nat) (a : Nat) (ha : a=1 ∨ a=10)
    (hr : exitCarry H.reverse 0≤1) :
    paddedScan (survivorImage a++H) 0 0
      (2+exitCarry (survivorImage a++H).reverse 0) 2=
      q13B581Row107++paddedScan H 1 0 (2+exitCarry H.reverse 0) 2 := by
  have hBit : exitCarry H.reverse 0=0 ∨ exitCarry H.reverse 0=1 := by omega
  rcases ha with rfl | rfl <;> rcases hBit with hz | hz <;>
    simp only [survivorImage,q13B581Row107,List.cons_append,List.nil_append,
      padded_scan_cons,List.reverse_cons,List.reverse_append,List.reverse_nil,
      List.singleton_append,exit_append,exitCarry,hz,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]

theorem survivor_complete_cut
    (P K R : List Nat) (a l : Nat) (ha : a=1 ∨ a=10) (hl : l≤1)
    (hFixed : N152CarrySeparation.NeutralRunInverse.aligned P 1 0=survivorImage a)
    (hForward : exitCarry P 1=l)
    (hK : bounded K)
    (hH : bounded (N152CarrySeparation.NeutralRunInverse.aligned K l 1))
    (hSource : exitCarry K.reverse 1=0)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (P++K) 1 1) 0 0
      (2+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (P++K) 1 1).reverse 0) 2=
      (q13B581Row107++R)++[4]) :
    AlignedPaddedState K (R++[4]) l 1 0 3 2 0 := by
  let H := N152CarrySeparation.NeutralRunInverse.aligned K l 1
  have hBit : exitCarry H.reverse 0≤1 :=
    exit_bound H.reverse 0 (by decide)
      (fun x hx => hH x (List.mem_reverse.mp hx))
  have hAligned :
      N152CarrySeparation.NeutralRunInverse.aligned (P++K) 1 1=
        survivorImage a++H := by
    rw [aligned_append,hSource,hForward,hFixed]
  have hMapped : paddedScan (survivorImage a++H) 0 0
      (2+exitCarry (survivorImage a++H).reverse 0) 2=
      q13B581Row107++(R++[4]) := by
    simpa only [hAligned,List.append_assoc] using hMap
  have hCut : paddedScan H 1 0 (2+exitCarry H.reverse 0) 2=R++[4] :=
    List.append_cancel_left
      ((survivor_fixed_phase12 H a ha hBit).symm.trans hMapped)
  exact
    { source_bounded := hK
      image_bounded := hH
      low_bit := hl
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hSource
      source_reverse_bit := by decide
      scan := ⟨1,2+exitCarry H.reverse 0,by decide,by omega,hCut⟩ }

theorem survivor_terminal_cuts (K : List Nat) :
    (Terminal16State ((q11SurvivorFive++K)++[10,13]) 6 →
      Terminal16State (K++[10,13]) 6) ∧
    (Terminal16State ((q11SurvivorSix++K)++[10,13]) 6 →
      Terminal16State (K++[10,13]) 2) := by
  constructor
  · intro hState
    have hSeven :
        Terminal16State ((q11SecondBranchSeven++(5::0::16::K))++[10,13]) 6 := by
      simpa only [q11SecondBranchSeven,q11SurvivorFive,
        List.cons_append,List.nil_append] using hState
    have hFour : Terminal16State (5::0::16::(K++[10,13])) 4 := by
      simpa only [List.cons_append] using
        second_branch_terminal_cut (5::0::16::K) hSeven
    have hOne := terminal16_normal_step (0::16::(K++[10,13])) 4 5
      hFour (by decide) (by decide)
    have hTen : Terminal16State (16::(K++[10,13])) 10 :=
      terminal16_deficit_step (16::(K++[10,13])) 1 (by decide) hOne
    exact terminal16_normal_step (K++[10,13]) 10 16 hTen (by decide) (by decide)
  · intro hState
    have hSeven :
        Terminal16State ((q11SecondBranchSeven++(5::5::6::K))++[10,13]) 6 := by
      simpa only [q11SecondBranchSeven,q11SurvivorSix,
        List.cons_append,List.nil_append] using hState
    have hFour : Terminal16State (5::5::6::(K++[10,13])) 4 := by
      simpa only [List.cons_append] using
        second_branch_terminal_cut (5::5::6::K) hSeven
    have hOne := terminal16_normal_step (5::6::(K++[10,13])) 4 5
      hFour (by decide) (by decide)
    have hFourAgain := terminal16_normal_step (6::(K++[10,13])) 1 5
      hOne (by decide) (by decide)
    exact terminal16_normal_step (K++[10,13]) 4 6
      hFourAgain (by decide) (by decide)

theorem survivor_five_next
    (K Z : List Nat) (hZ : Z≠[])
    (hTerminal : Terminal16State (K++[10,13]) 6)
    (hMap : AlignedPaddedState K (9::Z) 1 1 0 3 2 0) :
    ∃ T, K=7::T ∧ Terminal16State (T++[10,13]) 1 ∧
      AlignedPaddedState T Z 0 1 0 6 2 0 := by
  obtain ⟨x,T,s,k,hShape,hx,hs,hk,hCell,hNext⟩ :=
    aligned_padded_normal_step K Z 1 1 0 3 2 0 6 hMap hZ
      (by decide) (by decide)
  have hLower := (terminal16_head_bounds (K++[10,13]) 6 hTerminal).1
  have hLowerX : 6≤x+1 := by
    simpa only [hShape,List.cons_append,List.headD_cons] using hLower
  have hxSeven : x=7 := by omega
  have hsZero : s=0 := by omega
  have hSeven : Terminal16State (7::(T++[10,13])) 6 := by
    simpa only [hShape,hxSeven,List.cons_append] using hTerminal
  have hTail : Terminal16State (T++[10,13]) 1 :=
    terminal16_normal_step (T++[10,13]) 6 7 hSeven (by decide) (by decide)
  exact ⟨T,by simpa only [hxSeven] using hShape,hTail,
    by simpa only [hsZero] using hNext⟩

theorem survivor_six_next
    (K Z : List Nat) (hZ : Z≠[])
    (hTerminal : Terminal16State (K++[10,13]) 2)
    (hMap : AlignedPaddedState K (9::Z) 0 1 0 3 2 0) :
    (∃ T, K=3::T ∧ Terminal16State (T++[10,13]) 1 ∧
      AlignedPaddedState T Z 0 1 0 6 2 0) ∨
    (∃ T, K=7::T ∧ Terminal16State (T++[10,13]) 5 ∧
      AlignedPaddedState T Z 0 1 0 6 2 1) := by
  obtain ⟨x,T,s,k,hShape,hx,hs,hk,hCell,hNext⟩ :=
    aligned_padded_normal_step K Z 0 1 0 3 2 0 6 hMap hZ
      (by decide) (by decide)
  have hCases : (x=3 ∧ s=0) ∨ (x=7 ∧ s=1) := by omega
  rcases hCases with ⟨hxThree,hsZero⟩ | ⟨hxSeven,hsOne⟩
  · have hThree : Terminal16State (3::(T++[10,13])) 2 := by
      simpa only [hShape,hxThree,List.cons_append] using hTerminal
    have hTail : Terminal16State (T++[10,13]) 1 :=
      terminal16_normal_step (T++[10,13]) 2 3 hThree (by decide) (by decide)
    exact Or.inl ⟨T,by simpa only [hxThree] using hShape,hTail,
      by simpa only [hsZero] using hNext⟩
  · have hSeven : Terminal16State (7::(T++[10,13])) 2 := by
      simpa only [hShape,hxSeven,List.cons_append] using hTerminal
    have hTail : Terminal16State (T++[10,13]) 5 :=
      terminal16_normal_step (T++[10,13]) 2 7 hSeven (by decide) (by decide)
    exact Or.inr ⟨T,by simpa only [hxSeven] using hShape,hTail,
      by simpa only [hsOne] using hNext⟩

#print axioms survivor_fixed_phase12
#print axioms survivor_complete_cut
#print axioms survivor_terminal_cuts
#print axioms survivor_five_next
#print axioms survivor_six_next
end B581Row107Q11SurvivorNext
end UniformCapLeftTailDynamics

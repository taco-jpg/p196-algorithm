import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyOneFortyFiveComplete
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! The complete phase42 three-cell cut for the original D7 continuation.
The arbitrary complete suffix Y and the literal output4 remain unchanged.
No nonempty suffix or original-orbit hypothesis is required.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFortyOneFortyFiveComplete PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581U9SevenPhaseFortyTwoFullCut

theorem phase42_u9_seven_three_cell_complete_cut
    (Y J : List Nat) (f : Nat) (hY : bounded Y) (hJ : bounded J)
    (hF : f≤1)
    (hMap : phase42Prefix ([1,15,12+f]++Y)=J++[4]) :
    let nu := exitCarry Y.reverse 0
    let p := 2+f+nu
    ∃ Z, J=[6,7,9+f]++Z ∧ Z=J.drop 3 ∧
      J.take 3=[6,7,9+f] ∧ bounded Z ∧ Z.length=Y.length ∧
      nu≤1 ∧ exitCarry ([1,15,12+f]++Y).reverse 0=0 ∧
      paddedScan Y 1 0 p 2=Z++[4] ∧
      Terminal16State (J++[4,10]) 5 ∧
      Terminal16State (Z++[4,10]) (3+f) := by
  let nu := exitCarry Y.reverse 0
  let p := 2+f+nu
  have hNu : nu≤1 := exit_bound Y.reverse 0 (by decide)
    (fun x hx => hY x (List.mem_reverse.mp hx))
  have hSource : bounded ([1,15,12+f]++Y) := by
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl <;> omega
    · exact hY x hx
  have hThirdReverse : exitCarry ((12+f)::Y).reverse 0=1 := by
    rw [List.reverse_cons,exit_append]
    change (12+f+exitCarry Y.reverse 0)/10=1
    change (12+f+nu)/10=1
    omega
  have hSecondReverse : exitCarry (15::(12+f)::Y).reverse 0=1 := by
    rw [List.reverse_cons,exit_append]
    change (15+exitCarry ((12+f)::Y).reverse 0)/10=1
    simp only [hThirdReverse,Nat.reduceAdd,Nat.reduceDiv]
  have hFirstReverse : exitCarry (1::15::(12+f)::Y).reverse 0=0 := by
    rw [List.reverse_cons,exit_append]
    change (1+exitCarry (15::(12+f)::Y).reverse 0)/10=0
    simp only [hSecondReverse,Nat.reduceAdd,Nat.reduceDiv]
  have hReverse : exitCarry ([1,15,12+f]++Y).reverse 0=0 := hFirstReverse
  have hThirdForward : (12+f+1)/10=1 := by omega
  have hThirdHead : (12+f+1)%10+6=9+f := by omega
  have hThirdPad : (12+f+exitCarry Y.reverse 0)%10=p := by
    change (12+f+nu)%10=2+f+nu
    omega
  have hCut1 :
      paddedScan (1::15::(12+f)::Y) 0 0 5 2=
        6::paddedScan (15::(12+f)::Y) 0 0 2 2 := by
    simpa only [hSecondReverse,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using
      (padded_scan_cons 1 (15::(12+f)::Y) 0 0 5 2)
  have hCut2 :
      paddedScan (15::(12+f)::Y) 0 0 2 2=
        7::paddedScan ((12+f)::Y) 1 0 6 2 := by
    simpa only [hThirdReverse,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using
      (padded_scan_cons 15 ((12+f)::Y) 0 0 2 2)
  have hCut3 :
      paddedScan ((12+f)::Y) 1 0 6 2=
        (9+f)::paddedScan Y 1 0 p 2 := by
    simpa only [hThirdHead,hThirdForward,hThirdPad] using
      (padded_scan_cons (12+f) Y 1 0 6 2)
  have hMap0 :
      paddedScan ([1,15,12+f]++Y) 0 0
        (5+exitCarry ([1,15,12+f]++Y).reverse 0) 2=J++[4] := hMap
  have hExpanded :
      paddedScan ([1,15,12+f]++Y) 0 0
        (5+exitCarry ([1,15,12+f]++Y).reverse 0) 2=
        [6,7,9+f]++paddedScan Y 1 0 p 2 := by
    rw [hReverse]
    change paddedScan (1::15::(12+f)::Y) 0 0 5 2=
      [6,7,9+f]++paddedScan Y 1 0 p 2
    simp only [hCut1,hCut2,hCut3,List.cons_append,List.nil_append]
  have hFull : [6,7,9+f]++paddedScan Y 1 0 p 2=J++[4] :=
    hExpanded.symm.trans hMap0
  have hLengthFull := congrArg List.length hFull
  simp only [List.length_append,List.length_cons,List.length_nil,
    padded_scan_length,Nat.reduceAdd] at hLengthFull
  have hJThree : 3≤J.length := by omega
  have hTake : J.take 3=[6,7,9+f] := by
    have hh := congrArg (fun A : List Nat => A.take 3) hFull
    rw [List.take_append_of_le_length hJThree] at hh
    change [6,7,9+f]=J.take 3 at hh
    exact hh.symm
  let Z := J.drop 3
  have hWord : J=[6,7,9+f]++Z := by
    calc
      J=J.take 3++Z := (List.take_append_drop 3 J).symm
      _=[6,7,9+f]++Z := congrArg (fun A : List Nat => A++Z) hTake
  have hZ : bounded Z := fun x hx => hJ x
    (by rw [hWord]; exact List.mem_append.mpr (Or.inr hx))
  have hFullTail :
      [6,7,9+f]++paddedScan Y 1 0 p 2=[6,7,9+f]++(Z++[4]) := by
    calc
      [6,7,9+f]++paddedScan Y 1 0 p 2=J++[4] := hFull
      _=([6,7,9+f]++Z)++[4] := congrArg (fun A : List Nat => A++[4]) hWord
      _=[6,7,9+f]++(Z++[4]) := List.append_assoc _ _ _
  have hTail : paddedScan Y 1 0 p 2=Z++[4] :=
    congrArg (fun A : List Nat => A.drop 3) hFullTail
  have hLength : Z.length=Y.length := by
    have hh := congrArg List.length hTail
    simp only [padded_scan_length,List.length_append,List.length_cons,
      List.length_nil] at hh
    omega
  have hWholeState : Terminal16State (J++[4,10]) 5 := by
    have hs := padded_terminal16_state ([1,15,12+f]++Y) (J++[4])
      0 0 (5+exitCarry ([1,15,12+f]++Y).reverse 0) 2 5
      hSource (by decide) (by decide) (by decide)
      (by simp only [Nat.add_zero]) hMap0.symm
    simpa only [List.append_assoc,List.cons_append,List.nil_append,
      Nat.reduceAdd] using hs
  have hTailState : Terminal16State (Z++[4,10]) (3+f) := by
    have hs := padded_terminal16_state Y (Z++[4]) 1 0 p 2 (3+f)
      hY (by decide) (by decide) (by decide)
      (by dsimp only [p,nu]; omega) hTail.symm
    simpa only [List.append_assoc,List.cons_append,List.nil_append,
      Nat.reduceAdd] using hs
  exact ⟨Z,hWord,rfl,hTake,hZ,hLength,hNu,hReverse,hTail,hWholeState,hTailState⟩

#print axioms phase42_u9_seven_three_cell_complete_cut
end B581U9SevenPhaseFortyTwoFullCut
end UniformCapLeftTailDynamics

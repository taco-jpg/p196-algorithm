import P196.UniformCapLeftTailDynamics.RootEightB581U9SevenPhaseThirtyFourCut

/-! Complete phase36 continuation of the SAME selected phase35 suffix.
The source reverse1 and aligned-image reverse0 outlets remain independent.
The target4 and terminal10 borders are retained. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open PhaseThirtyThreeTwelveSources B581U9SevenPhaseThirtyFourCut
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581U9SevenPhaseThirtySixCut

def u9SevenPhaseThirtySevenTailPrefix (sigma tau rho : Nat) : List Nat :=
  [6,6,8,8,6+4*sigma+2*tau+rho]

theorem phase36_u9_seven_five_cell_complete_cut
    (P Y : List Nat) (sigma tau : Nat) (hSigma : sigma≤1) (hTau : tau≤1)
    (hP : bounded P) (hY : bounded Y)
    (hImage : bounded (aligned
      (5::(u9SevenPhaseThirtyFiveTailPrefix sigma tau++P)) 0 1))
    (hMap : phase36AfterFourteen (aligned
      (5::(u9SevenPhaseThirtyFiveTailPrefix sigma tau++P)) 0 1)=Y++[4]) :
    let rho := exitCarry P.reverse 1
    let H := aligned P 1 1
    let f := 1+4*sigma+2*tau+rho
    ∃ Z,
      Y=u9SevenPhaseThirtySevenTailPrefix sigma tau rho++Z ∧
      Y.drop 5=Z ∧ Y.take 5=u9SevenPhaseThirtySevenTailPrefix sigma tau rho ∧
      bounded Z ∧ bounded H ∧ Z.length=P.length ∧
      rho≤1 ∧ exitCarry H.reverse 0≤1 ∧
      Terminal16State (Z++[4,10]) f ∧
      AlignedPaddedState P (Z++[4]) 1 1 0 f 2 rho ∧
      paddedScan H 0 0 (f+exitCarry H.reverse 0) 2=Z++[4] := by
  let C := 5::u9SevenPhaseThirtyFiveTailPrefix sigma tau
  let rho := exitCarry P.reverse 1
  let H := aligned P 1 1
  let f := 1+4*sigma+2*tau+rho
  have hRho : rho≤1 := exit_bound P.reverse 1 (by decide)
    (fun a ha => hP a (List.mem_reverse.mp ha))
  have hSigmaCases : sigma=0 ∨ sigma=1 := by omega
  have hTauCases : tau=0 ∨ tau=1 := by omega
  have hRhoCases : rho=0 ∨ rho=1 := by omega
  have hForward : exitCarry C 0=1 := by
    dsimp only [C,u9SevenPhaseThirtyFiveTailPrefix]
    rcases hSigmaCases with s0|s1
    · rw [s0]
      rcases hTauCases with t0|t1
      · rw [t0]; rfl
      · rw [t1]; rfl
    · rw [s1]
      rcases hTauCases with t0|t1
      · rw [t0]; rfl
      · rw [t1]; rfl
  have hFixed : aligned C 0 rho=[10,5,3,14,f] := by
    dsimp only [C,u9SevenPhaseThirtyFiveTailPrefix,f]
    rcases hSigmaCases with s0|s1
    · rw [s0]
      rcases hTauCases with t0|t1
      · rw [t0]
        rcases hRhoCases with r0|r1
        · rw [r0]; rfl
        · rw [r1]; rfl
      · rw [t1]
        rcases hRhoCases with r0|r1
        · rw [r0]; rfl
        · rw [r1]; rfl
    · rw [s1]
      rcases hTauCases with t0|t1
      · rw [t0]
        rcases hRhoCases with r0|r1
        · rw [r0]; rfl
        · rw [r1]; rfl
      · rw [t1]
        rcases hRhoCases with r0|r1
        · rw [r0]; rfl
        · rw [r1]; rfl
  have hForm : aligned
      (5::(u9SevenPhaseThirtyFiveTailPrefix sigma tau++P)) 0 1=
      [10,5,3,14,f]++H := by
    change aligned (C++P) 0 1=[10,5,3,14,f]++H
    rw [aligned_append,hForward]
    change aligned C 0 rho++H=[10,5,3,14,f]++H
    rw [hFixed]
  have hH : bounded H := fun a ha => hImage a
    (by rw [hForm]; exact List.mem_append.mpr (Or.inr ha))
  let u := exitCarry H.reverse 0
  have hu : u≤1 := exit_bound H.reverse 0 (by decide)
    (fun a ha => hH a (List.mem_reverse.mp ha))
  have hfq : (f+u)/10=0 := by dsimp only [f]; omega
  have hfm : (f+u)%10=f+u := by dsimp only [f]; omega
  have hf1q : (f+1)/10=0 := by dsimp only [f]; omega
  have hf1m : (f+1)%10=f+1 := by dsimp only [f]; omega
  have hLast : (f+1)+4=6+4*sigma+2*tau+rho := by dsimp only [f]; omega
  have hFixedScan : phase36AfterFourteen (aligned
      (5::(u9SevenPhaseThirtyFiveTailPrefix sigma tau++P)) 0 1)=
      u9SevenPhaseThirtySevenTailPrefix sigma tau rho++
        paddedScan H 0 0 (f+u) 2 := by
    change paddedScan
      (aligned (5::(u9SevenPhaseThirtyFiveTailPrefix sigma tau++P)) 0 1)
      1 0 ((14+exitCarry
        (aligned (5::(u9SevenPhaseThirtyFiveTailPrefix sigma tau++P)) 0 1).reverse 0)%10)
      2=u9SevenPhaseThirtySevenTailPrefix sigma tau rho++
        paddedScan H 0 0 (f+u) 2
    rw [hForm]
    simp only [u9SevenPhaseThirtySevenTailPrefix,List.cons_append,List.nil_append,
      padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
      hfq,hfm,hf1q,hf1m,hLast,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      Nat.add_zero,Nat.zero_add,u]
  have hFull : u9SevenPhaseThirtySevenTailPrefix sigma tau rho++
      paddedScan H 0 0 (f+u) 2=Y++[4] := hFixedScan.symm.trans hMap
  have hYLength : 5≤Y.length := by
    have hh := congrArg List.length hFull
    simp only [u9SevenPhaseThirtySevenTailPrefix,List.length_append,List.length_cons,
      List.length_nil,padded_scan_length,Nat.reduceAdd] at hh
    omega
  have hTake : Y.take 5=u9SevenPhaseThirtySevenTailPrefix sigma tau rho := by
    have hh := congrArg (fun A : List Nat => A.take 5) hFull
    rw [List.take_append_of_le_length hYLength] at hh
    simpa only [u9SevenPhaseThirtySevenTailPrefix,List.cons_append,List.nil_append,
      List.take_succ_cons,List.take_zero] using hh.symm
  let Z := Y.drop 5
  have hWord : Y=u9SevenPhaseThirtySevenTailPrefix sigma tau rho++Z :=
    (List.take_append_drop 5 Y).symm.trans
      (congrArg (fun A : List Nat => A++Z) hTake)
  have hTargetDrop : (Y++[4]).drop 5=Z++[4] := by
    have hh := congrArg (fun A : List Nat => (A++[4]).drop 5) hWord
    simpa only [u9SevenPhaseThirtySevenTailPrefix,List.append_assoc,List.cons_append,
      List.nil_append,List.drop_succ_cons,List.drop_zero] using hh
  have hTail : paddedScan H 0 0 (f+u) 2=Z++[4] := by
    have hh := congrArg (fun A : List Nat => A.drop 5) hFull
    simpa only [u9SevenPhaseThirtySevenTailPrefix,List.cons_append,List.nil_append,
      List.drop_succ_cons,List.drop_zero,hTargetDrop] using hh
  have hFullBound : bounded (u9SevenPhaseThirtySevenTailPrefix sigma tau rho++Z) :=
    Eq.mp (congrArg (fun A : List Nat => bounded A) hWord) hY
  have hZ : bounded Z := fun a ha =>
    hFullBound a (List.mem_append.mpr (Or.inr ha))
  have hLength : Z.length=P.length := by
    have hh := congrArg List.length hTail
    simp only [padded_scan_length,H,aligned_length,List.length_append,
      List.length_cons,List.length_nil,Nat.reduceAdd] at hh
    omega
  have hState : Terminal16State (Z++[4,10]) f := by
    have hh := padded_terminal16_state H (Z++[4]) 0 0 (f+u) 2 f
      hH (by decide) (by decide) (by decide)
      (by dsimp only [u]; omega) hTail.symm
    simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,
      List.nil_append] using hh
  have hFrame : AlignedPaddedState P (Z++[4]) 1 1 0 f 2 rho :=
    { source_bounded := hP
      image_bounded := hH
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := rfl
      source_reverse_bit := hRho
      scan := ⟨0,f+u,by decide,by dsimp only [u,H]; omega,hTail⟩ }
  exact ⟨Z,hWord,rfl,hTake,hZ,hH,hLength,hRho,hu,hState,hFrame,hTail⟩

#print axioms phase36_u9_seven_five_cell_complete_cut
end B581U9SevenPhaseThirtySixCut
end UniformCapLeftTailDynamics

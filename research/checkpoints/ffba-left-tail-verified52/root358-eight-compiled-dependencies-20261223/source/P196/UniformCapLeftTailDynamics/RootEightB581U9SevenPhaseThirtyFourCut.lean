import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeTwelveSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates
import Init.Data.List.Nat.TakeDrop

/-! Complete phase34 continuation of the selected original phase33 row.
The source reverse1 port and its aligned-image reverse1 port stay distinct.
Both target10 and terminal13 are retained. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open PhaseThirtyThreeTwelveSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581U9SevenPhaseThirtyFourCut

def u9SevenPhaseThirtyFiveTailPrefix (sigma tau : Nat) : List Nat :=
  [2,11,16,10+2*sigma+tau]

theorem phase34_u9_seven_four_cell_complete_cut
    (V J : List Nat) (sigma : Nat) (hSigma : sigma≤1)
    (hV : bounded V) (hJ : bounded J)
    (hImage : bounded (aligned ([10,18,17,11+sigma]++V) 1 1))
    (hMap : phase34AfterFive
      (0::aligned ([10,18,17,11+sigma]++V) 1 1)=(5::J)++[10]) :
    let tau := exitCarry V.reverse 1
    let G := aligned V 1 1
    let d := 3+2*sigma+tau
    ∃ P,
      J=u9SevenPhaseThirtyFiveTailPrefix sigma tau++P ∧
      J.drop 4=P ∧ J.take 4=u9SevenPhaseThirtyFiveTailPrefix sigma tau ∧
      bounded P ∧ bounded G ∧ P.length=V.length ∧
      tau≤1 ∧ exitCarry G.reverse 1≤1 ∧ exitCarry J.reverse 1=0 ∧
      exitCarry ([10,18,17,11+sigma]++V) 1=exitCarry V 1 ∧
      exitCarry J 0=exitCarry P 1 ∧
      Terminal16State (P++[10,13]) d ∧
      AlignedPaddedState V (P++[10]) 1 1 1 d 4 tau ∧
      paddedScan G 0 1 (d+exitCarry G.reverse 1) 4=P++[10] := by
  let C : List Nat := [10,18,17,11+sigma]
  let tau := exitCarry V.reverse 1
  let G := aligned V 1 1
  let d := 3+2*sigma+tau
  have hTau : tau≤1 := exit_bound V.reverse 1 (by decide)
    (fun a ha => hV a (List.mem_reverse.mp ha))
  have hSigmaCases : sigma=0 ∨ sigma=1 := by omega
  have hTauCases : tau=0 ∨ tau=1 := by omega
  have hForward : exitCarry C 1=1 := by
    dsimp only [C]
    rcases hSigmaCases with s0|s1
    · rw [s0]; rfl
    · rw [s1]; rfl
  have hFixed : aligned C 1 tau=[2,18,16,d] := by
    dsimp only [C,d]
    rcases hSigmaCases with s0|s1
    · rw [s0]
      rcases hTauCases with t0|t1
      · rw [t0]; rfl
      · rw [t1]; rfl
    · rw [s1]
      rcases hTauCases with t0|t1
      · rw [t0]; rfl
      · rw [t1]; rfl
  have hForm : aligned (C++V) 1 1=[2,18,16,d]++G := by
    rw [aligned_append,hForward]
    change aligned C 1 tau++G=[2,18,16,d]++G
    rw [hFixed]
  have hG : bounded G := fun a ha => hImage a
    (by rw [hForm]; exact List.mem_append.mpr (Or.inr ha))
  let u := exitCarry G.reverse 1
  have hu : u≤1 := exit_bound G.reverse 1 (by decide)
    (fun a ha => hG a (List.mem_reverse.mp ha))
  have hdq : (d+u)/10=0 := by dsimp only [d]; omega
  have hdm : (d+u)%10=d+u := by dsimp only [d]; omega
  have hd1q : (d+1)/10=0 := by dsimp only [d]; omega
  have hd1m : (d+1)%10=d+1 := by dsimp only [d]; omega
  have hLast : (d+1)+6=10+2*sigma+tau := by dsimp only [d]; omega
  have hImageReverse : exitCarry (aligned (C++V) 1 1).reverse 1=0 := by
    rw [hForm]
    simp only [List.cons_append,List.nil_append,List.reverse_cons,
      exit_append,exitCarry,hdq,Nat.reduceAdd,Nat.reduceDiv,u]
  have hZeroReverse : exitCarry (0::aligned (C++V) 1 1).reverse 1=0 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hImageReverse,
      Nat.zero_add,Nat.reduceDiv]
  have hFactor : phase34AfterFive (0::aligned (C++V) 1 1)=
      5::paddedScan (aligned (C++V) 1 1) 0 1 0 4 := by
    change paddedScan (0::aligned (C++V) 1 1) 0 1
      (5+exitCarry (0::aligned (C++V) 1 1).reverse 1) 4=
      5::paddedScan (aligned (C++V) 1 1) 0 1 0 4
    simp only [padded_scan_cons,hZeroReverse,hImageReverse,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,Nat.zero_add]
  have hSuffixMap : paddedScan (aligned (C++V) 1 1) 0 1 0 4=J++[10] := by
    have hh : 5::paddedScan (aligned (C++V) 1 1) 0 1 0 4=5::(J++[10]) := by
      simpa only [List.cons_append] using hFactor.symm.trans hMap
    exact (List.cons.inj hh).2
  have hFixedScan : paddedScan (aligned (C++V) 1 1) 0 1 0 4=
      u9SevenPhaseThirtyFiveTailPrefix sigma tau++paddedScan G 0 1 (d+u) 4 := by
    rw [hForm]
    simp only [u9SevenPhaseThirtyFiveTailPrefix,List.cons_append,List.nil_append,
      padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
      hdq,hdm,hd1q,hd1m,hLast,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      Nat.add_zero,Nat.zero_add,u]
  have hFull : u9SevenPhaseThirtyFiveTailPrefix sigma tau++
      paddedScan G 0 1 (d+u) 4=J++[10] := hFixedScan.symm.trans hSuffixMap
  have hJLength : 4≤J.length := by
    have hh := congrArg List.length hFull
    simp only [u9SevenPhaseThirtyFiveTailPrefix,List.length_append,List.length_cons,
      List.length_nil,padded_scan_length,Nat.reduceAdd] at hh
    omega
  have hTake : J.take 4=u9SevenPhaseThirtyFiveTailPrefix sigma tau := by
    have hh := congrArg (fun A : List Nat => A.take 4) hFull
    rw [List.take_append_of_le_length hJLength] at hh
    simpa only [u9SevenPhaseThirtyFiveTailPrefix,List.cons_append,List.nil_append,
      List.take_succ_cons,List.take_zero] using hh.symm
  let P := J.drop 4
  have hWord : J=u9SevenPhaseThirtyFiveTailPrefix sigma tau++P :=
    (List.take_append_drop 4 J).symm.trans
      (congrArg (fun A : List Nat => A++P) hTake)
  have hTargetDrop : (J++[10]).drop 4=P++[10] := by
    have hh := congrArg (fun A : List Nat => (A++[10]).drop 4) hWord
    simpa only [u9SevenPhaseThirtyFiveTailPrefix,List.append_assoc,List.cons_append,
      List.nil_append,List.drop_succ_cons,List.drop_zero] using hh
  have hTail : paddedScan G 0 1 (d+u) 4=P++[10] := by
    have hh := congrArg (fun A : List Nat => A.drop 4) hFull
    simpa only [u9SevenPhaseThirtyFiveTailPrefix,List.cons_append,List.nil_append,
      List.drop_succ_cons,List.drop_zero,hTargetDrop] using hh
  have hFullBound : bounded (u9SevenPhaseThirtyFiveTailPrefix sigma tau++P) :=
    Eq.mp (congrArg (fun A : List Nat => bounded A) hWord) hJ
  have hP : bounded P := fun a ha =>
    hFullBound a (List.mem_append.mpr (Or.inr ha))
  have hLength : P.length=V.length := by
    have hh := congrArg List.length hTail
    simp only [padded_scan_length,G,aligned_length,List.length_append,
      List.length_cons,List.length_nil,Nat.reduceAdd] at hh
    omega
  let rho := exitCarry P.reverse 1
  have hRho : rho≤1 := exit_bound P.reverse 1 (by decide)
    (fun a ha => hP a (List.mem_reverse.mp ha))
  have hAQ : (10+2*sigma+tau+rho)/10=1 := by omega
  have hJReverse : exitCarry J.reverse 1=0 := by
    rw [hWord]
    simp only [u9SevenPhaseThirtyFiveTailPrefix,List.cons_append,List.nil_append,
      List.reverse_cons,exit_append,exitCarry,hAQ,
      Nat.reduceAdd,Nat.reduceDiv,rho]
  have hSourceForward :
      exitCarry ([10,18,17,11+sigma]++V) 1=exitCarry V 1 := by
    change exitCarry (C++V) 1=exitCarry V 1
    rw [exit_append,hForward]
  have hAF : (10+2*sigma+tau+1)/10=1 := by omega
  have hTargetForward : exitCarry J 0=exitCarry P 1 := by
    rw [hWord,exit_append]
    simp only [u9SevenPhaseThirtyFiveTailPrefix,exitCarry,
      Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,hAF]
  have hState : Terminal16State (P++[10,13]) d := by
    have hh := padded_terminal16_state G (P++[10]) 0 1 (d+u) 4 d
      hG (by decide) (by decide) (by decide)
      (by dsimp only [u]; omega) hTail.symm
    simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,
      List.nil_append] using hh
  have hFrame : AlignedPaddedState V (P++[10]) 1 1 1 d 4 tau :=
    { source_bounded := hV
      image_bounded := hG
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := rfl
      source_reverse_bit := hTau
      scan := ⟨0,d+u,by decide,by dsimp only [u,G]; omega,hTail⟩ }
  exact ⟨P,hWord,rfl,hTake,hP,hG,hLength,hTau,hu,hJReverse,
    hSourceForward,hTargetForward,hState,hFrame,hTail⟩

#print axioms phase34_u9_seven_four_cell_complete_cut
end B581U9SevenPhaseThirtyFourCut
end UniformCapLeftTailDynamics

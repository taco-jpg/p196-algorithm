import P196.UniformCapLeftTailDynamics.RootEightB581U9ThreeMapHeadCases
import P196.UniformCapLeftTailDynamics.RootEightB581PhaseTwoU9EightTenCoupledCut

/-! The SAME U9 phase4/6/8 maps exclude phase4 source heads1 and2
without any phase2-pair premise. Existing complete head and reverse-port
suppliers are reused; every original outer scan and border is retained.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open B581U9ThreeMapHeadCases B581PhaseTwoU9EightTenCoupledCut
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581U9PhaseFourOneTwoExclusion

theorem phase4_phase6_phase8_u9_one_two_impossible
    (D Z F E : List Nat)
    (hDState : Terminal16State D 1)
    (hDMap : AlignedPaddedState D (Z++[10]) 0 1 1 9 4 0)
    (hDExact : paddedScan (aligned D 0 1) 1 1
      (8+exitCarry (aligned D 0 1).reverse 1) 4=Z++[10])
    (hZMap : AlignedPaddedState Z F 1 1 0 9 2 1)
    (hZExact : paddedScan (aligned Z 1 1) 1 0
      (8+exitCarry (aligned Z 1 1).reverse 0) 2=F)
    (hFMap : AlignedPaddedState F (5::(E++[16])) 1 0 0 3 8 1)
    (hEState : Terminal16State (E++[16,16]) 2)
    (hHeads : D.headD 0=1 ∨ D.headD 0=2) : False := by
  obtain ⟨d,A,z,V,f,K,rD,rZ,rF,hDWord,hZWord,hFWord,hKNe,hThree,
      hATail,hVTail,hKTail⟩ :=
    phase4_phase6_phase8_u9_head_cases D Z F E hDMap hZMap hFMap hEState
  have hHeadCases : d=1 ∨ d=2 := by
    simpa only [hDWord,List.headD_cons] using hHeads
  have hRows :
      (d=1 ∧ rD=1 ∧ z=12 ∧ rZ=1 ∧ f=15 ∧ rF=0) ∨
      (d=2 ∧ rD=1 ∧ z=14 ∧ rZ=1 ∧ f=10 ∧ rF=1) := by
    unfold U9ThreeMapHeadCase at hThree
    omega
  have hCommon : 1≤d ∧ d≤2 ∧ rD=1 ∧ rZ=1 ∧ z=2*d+10 := by
    rcases hRows with h | h <;> omega
  obtain ⟨hdLo,hdHi,hRD,hRZ,hZValue⟩ := hCommon
  have hAMap : AlignedPaddedState A (V++[10]) 0 1 1 (z-9) 4 1 := by
    simpa only [hRD] using hATail
  have hVFrame : AlignedPaddedState V K 1 1 0 (f-9) 2 1 := by
    simpa only [hRZ] using hVTail
  have hAState : Terminal16State A (d-1) :=
    terminal16_normal_step A 1 d
      (by simpa only [hDWord] using hDState) hdLo (by omega)
  have hDLow : (d+0)/10=0 := by omega
  have hDFirst : (d+0)%10+(d+1)%10=z-9 := by omega
  have hDForm : aligned D 0 1=(z-9)::aligned A 0 1 := by
    rw [hDWord,aligned_cons,hAMap.source_reverse,hDLow,hDFirst]
  have hAImageBit : exitCarry (aligned A 0 1).reverse 1≤1 :=
    exit_bound (aligned A 0 1).reverse 1 (by decide)
      (fun a ha => hAMap.image_bounded a (List.mem_reverse.mp ha))
  have hAForward : (z-9+1)/10=0 := by omega
  have hAPad : (z-9+exitCarry (aligned A 0 1).reverse 1)%10=
      z-9+exitCarry (aligned A 0 1).reverse 1 := by omega
  have hAExact : paddedScan (aligned A 0 1) 0 1
      (z-9+exitCarry (aligned A 0 1).reverse 1) 4=V++[10] := by
    have hh := congrArg List.tail hDExact
    simpa only [hDForm,padded_scan_cons,List.tail_cons,hAForward,hAPad,
      hZWord,List.cons_append] using hh
  have hVBounds := phase4_small_terminal_positive_target_bounds A V (d-1) (z-9)
    (by omega) (by omega) hAState hAMap hAExact
    hVFrame.source_bounded hVFrame.source_reverse
  have hVImageBit : exitCarry (aligned V 1 1).reverse 0≤1 :=
    exit_bound (aligned V 1 1).reverse 0 (by decide)
      (fun a ha => hVFrame.image_bounded a (List.mem_reverse.mp ha))
  rcases hRows with ⟨hDVal,_,hZVal,_,hFVal,hRF⟩ |
      ⟨hDVal,_,hZVal,_,hFVal,hRF⟩
  · have hVMap : AlignedPaddedState V K 1 1 0 6 2 1 := by
      simpa only [hFVal,Nat.reduceSub] using hVFrame
    have hZForm : aligned Z 1 1=6::aligned V 1 1 := by
      simp only [hZWord,hZVal,aligned_cons,hVMap.source_reverse,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hVPad : (6+exitCarry (aligned V 1 1).reverse 0)%10=
        6+exitCarry (aligned V 1 1).reverse 0 := by omega
    have hVExact : paddedScan (aligned V 1 1) 0 0
        (6+exitCarry (aligned V 1 1).reverse 0) 2=K := by
      have hh := congrArg List.tail hZExact
      simpa only [hZForm,padded_scan_cons,List.tail_cons,Nat.reduceAdd,
        Nat.reduceDiv,hVPad,hFWord] using hh
    have hKReverse : exitCarry K.reverse 0=0 := hKTail.source_reverse.trans hRF
    exact phase6_twelve_thirteen_reverse_zero_impossible V K
      (by simpa only [hZVal,Nat.reduceSub,Nat.reduceAdd] using hVBounds.1)
      (by simpa only [hZVal,Nat.reduceSub,Nat.reduceAdd] using hVBounds.2)
      hVMap hVExact hKReverse
  · have hVMap : AlignedPaddedState V K 1 1 0 1 2 1 := by
      simpa only [hFVal,Nat.reduceSub] using hVFrame
    have hZForm : aligned Z 1 1=10::aligned V 1 1 := by
      simp only [hZWord,hZVal,aligned_cons,hVMap.source_reverse,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hVPad : (10+exitCarry (aligned V 1 1).reverse 0)%10=
        exitCarry (aligned V 1 1).reverse 0 := by omega
    have hVExact : paddedScan (aligned V 1 1) 1 0
        (exitCarry (aligned V 1 1).reverse 0) 2=K := by
      have hh := congrArg List.tail hZExact
      simpa only [hZForm,padded_scan_cons,List.tail_cons,Nat.reduceAdd,
        Nat.reduceDiv,hVPad,hFWord] using hh
    have hKReverse : exitCarry K.reverse 0=1 := hKTail.source_reverse.trans hRF
    exact phase6_fourteen_fifteen_reverse_one_impossible V K
      (by simpa only [hZVal,Nat.reduceSub,Nat.reduceAdd] using hVBounds.1)
      (by simpa only [hZVal,Nat.reduceSub,Nat.reduceAdd] using hVBounds.2)
      hVMap hVExact hKTail.source_bounded hKReverse

#print axioms phase4_phase6_phase8_u9_one_two_impossible
end B581U9PhaseFourOneTwoExclusion
end UniformCapLeftTailDynamics

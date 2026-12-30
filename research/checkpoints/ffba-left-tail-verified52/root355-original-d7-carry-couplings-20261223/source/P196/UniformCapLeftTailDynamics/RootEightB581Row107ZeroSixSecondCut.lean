import P196.UniformCapLeftTailDynamics.RootEightB581Row107ZeroSixCut
import P196.UniformCapLeftTailDynamics.RootEightAlignedPaddedTenBoundary

/-! The original U6 phase12 transport supplies following7. At that
SAME target, phase10 forces literal excess11 and phase8 forces14 with
the exceptional image reverse carry1. The earlier phase6 map then
forces13,12. Complete maps and exceptional borders remain explicit.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open AlignedPaddedTenBoundary B581Row107ZeroSixCut
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107ZeroSixSecondCut

theorem phase8_phase10_zero_six_second_cut
    (F C J : List Nat)
    (hFState : Terminal16State (F++[10]) 8)
    (hFMap : AlignedPaddedState F (C++[16]) 1 0 0 1 8 1)
    (hCState : Terminal16State (C++[16,16]) 1)
    (hCMap : AlignedPaddedState C (7::(J++[10])) 0 1 1 5 4 1)
    (hCExact : paddedScan (aligned C 0 1) 0 1
      (5+exitCarry (aligned C 0 1).reverse 1) 4=7::(J++[10])) :
    ∃ G E, F=14::G ∧ C=11::E ∧
      Terminal16State (G++[10]) 6 ∧
      bounded G ∧ bounded (aligned G 1 0) ∧
      exitCarry G.reverse 0=0 ∧
      exitCarry (aligned G 1 0).reverse 0=1 ∧
      paddedScan (aligned G 1 0) 0 0 0 8=E++[16] ∧
      Terminal16State (11::(E++[16,16])) 1 ∧
      AlignedPaddedState E (J++[10]) 1 1 1 2 4 0 ∧
      paddedScan (aligned E 1 1) 0 1
        (2+exitCarry (aligned E 1 1).reverse 1) 4=J++[10] := by
  obtain ⟨c,E,s,k,hCWord,hc,hs,hk,hCell,hETail⟩ :=
    aligned_padded_normal_step C (J++[10]) 0 1 1 5 4 1 2
      hCMap (by simp) (by decide) (by decide)
  have hUpper : c≤11 := by
    have hh := (terminal16_head_bounds (C++[16,16]) 1 hCState).2
    simpa only [hCWord,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
  have hCValues : c=11 ∧ s=0 := by omega
  obtain ⟨hCEleven,hSZero⟩ := hCValues
  have hEMap : AlignedPaddedState E (J++[10]) 1 1 1 2 4 0 := by
    simpa only [hSZero] using hETail
  have hCLiteral : Terminal16State (11::(E++[16,16])) 1 := by
    simpa only [hCWord,hCEleven,List.cons_append] using hCState
  have hFMapEleven : AlignedPaddedState F (11::(E++[16])) 1 0 0 1 8 1 := by
    simpa only [hCWord,hCEleven,List.cons_append] using hFMap
  obtain ⟨f,G,r,hFWord,hf,hr,hG,hGReverse,hSource,hImageHead,
      hGImage,hGImageReverse,hGScan⟩ :=
    aligned_padded_ten_step F (E++[16]) 1 0 0 1 8 1 hFMapEleven (by simp)
  have hFValues : f=14 ∧ r=0 := by omega
  obtain ⟨hFFourteen,hRZero⟩ := hFValues
  have hGState : Terminal16State (G++[10]) 6 :=
    terminal16_normal_step (G++[10]) 8 14
      (by simpa only [hFWord,hFFourteen,List.cons_append] using hFState)
      (by decide) (by decide)
  have hGReverseZero : exitCarry G.reverse 0=0 := hGReverse.trans hRZero
  have hGImageOne : bounded (aligned G 1 0) := by
    simpa only [hFFourteen,Nat.reduceAdd,Nat.reduceDiv] using hGImage
  have hGImagePositive : exitCarry (aligned G 1 0).reverse 0=1 := by
    simpa only [hFFourteen,Nat.reduceAdd,Nat.reduceDiv] using hGImageReverse
  have hGExact : paddedScan (aligned G 1 0) 0 0 0 8=E++[16] := by
    simpa only [hFFourteen,Nat.reduceAdd,Nat.reduceDiv] using hGScan
  have hCForm : aligned C 0 1=2::aligned E 1 1 := by
    simp only [hCWord,hCEleven,aligned_cons,hEMap.source_reverse,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hEImageBit : exitCarry (aligned E 1 1).reverse 1≤1 :=
    exit_bound (aligned E 1 1).reverse 1 (by decide)
      (fun z hz => hEMap.image_bounded z (List.mem_reverse.mp hz))
  have hEPad : (2+exitCarry (aligned E 1 1).reverse 1)%10=
      2+exitCarry (aligned E 1 1).reverse 1 := by omega
  have hEExact : paddedScan (aligned E 1 1) 0 1
      (2+exitCarry (aligned E 1 1).reverse 1) 4=J++[10] := by
    have hh := congrArg List.tail hCExact
    simpa only [hCForm,padded_scan_cons,List.tail_cons,Nat.reduceAdd,
      Nat.reduceDiv,hEPad] using hh
  exact ⟨G,E,by simpa only [hFFourteen] using hFWord,
    by simpa only [hCEleven] using hCWord,
    hGState,hG,hGImageOne,hGReverseZero,hGImagePositive,hGExact,
    hCLiteral,hEMap,hEExact⟩

theorem phase6_terminal_nine_ten_fourteen_complete_cut
    (Y G : List Nat) (hG : G≠[])
    (hYState : Terminal16State (Y++[10,13]) 9)
    (hYMap : AlignedPaddedState Y (10::14::G) 1 1 0 2 2 1)
    (hYExact : paddedScan (aligned Y 1 1) 0 0
      (2+exitCarry (aligned Y 1 1).reverse 0) 2=10::14::G) :
    ∃ Z, Y=13::12::Z ∧ Terminal16State (Z++[10,13]) 8 ∧
      AlignedPaddedState Z G 1 1 0 6 2 1 ∧
      paddedScan (aligned Z 1 1) 0 0
        (6+exitCarry (aligned Z 1 1).reverse 0) 2=G := by
  obtain ⟨y,X,s,k,hYWord,hCases,hXState,hXMap,hXScan⟩ :=
    phase6_terminal_nine_target_ten_complete_cut Y (14::G)
      (by intro h; cases h) hYState hYMap hYExact
  rcases hCases with hThirteen | hEighteen
  · have hStateFour : Terminal16State (X++[10,13]) 4 := by
      simpa only [hThirteen.1,Nat.reduceSub] using hXState
    have hMapFourteen : AlignedPaddedState X (14::G) 1 1 0 8 2 1 := by
      simpa only [hThirteen.2.1] using hXMap
    have hScanFourteen : paddedScan (aligned X 1 1) 0 0
        (8+exitCarry (aligned X 1 1).reverse 0) 2=14::G := by
      simpa only [hThirteen.2.2,Nat.reduceSub] using hXScan
    obtain ⟨x,Z,r,j,hXWord,hx,hr,hj,hCell,hZTail⟩ :=
      aligned_padded_normal_step X G 1 1 0 8 2 1 6
        hMapFourteen hG (by decide) (by decide)
    have hUpper : x≤14 := by
      have hh := (terminal16_head_bounds (X++[10,13]) 4 hStateFour).2
      simpa only [hXWord,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
    have hValues : x=12 ∧ r=1 := by omega
    obtain ⟨hXTwelve,hROne⟩ := hValues
    have hZMap : AlignedPaddedState Z G 1 1 0 6 2 1 := by
      simpa only [hROne] using hZTail
    have hZState : Terminal16State (Z++[10,13]) 8 :=
      terminal16_normal_step (Z++[10,13]) 4 12
        (by simpa only [hXWord,hXTwelve,List.cons_append] using hStateFour)
        (by decide) (by decide)
    have hForm : aligned X 1 1=6::aligned Z 1 1 := by
      simp only [hXWord,hXTwelve,aligned_cons,hZMap.source_reverse,
        Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
    have hImageBit : exitCarry (aligned Z 1 1).reverse 0≤1 :=
      exit_bound (aligned Z 1 1).reverse 0 (by decide)
        (fun z hz => hZMap.image_bounded z (List.mem_reverse.mp hz))
    have hPad : (6+exitCarry (aligned Z 1 1).reverse 0)%10=
        6+exitCarry (aligned Z 1 1).reverse 0 := by omega
    have hZExact : paddedScan (aligned Z 1 1) 0 0
        (6+exitCarry (aligned Z 1 1).reverse 0) 2=G := by
      have hh := congrArg List.tail hScanFourteen
      simpa only [hForm,padded_scan_cons,List.tail_cons,Nat.reduceAdd,
        Nat.reduceDiv,hPad] using hh
    exact ⟨Z,by simpa only [hThirteen.1,hXWord,hXTwelve] using hYWord,
      hZState,hZMap,hZExact⟩
  · have hStateNine : Terminal16State (X++[10,13]) 9 := by
      simpa only [hEighteen.1,Nat.reduceSub] using hXState
    have hMapFourteen : AlignedPaddedState X (14::G) 1 1 0 8 2 0 := by
      simpa only [hEighteen.2.1] using hXMap
    obtain ⟨x,Z,r,j,hXWord,hx,hr,hj,hCell,hZTail⟩ :=
      aligned_padded_normal_step X G 1 1 0 8 2 0 6
        hMapFourteen hG (by decide) (by decide)
    have hLower : 9≤x+1 := by
      have hh := (terminal16_head_bounds (X++[10,13]) 9 hStateNine).1
      simpa only [hXWord,List.cons_append,List.headD_cons] using hh
    omega

#print axioms phase8_phase10_zero_six_second_cut
#print axioms phase6_terminal_nine_ten_fourteen_complete_cut
end B581Row107ZeroSixSecondCut
end UniformCapLeftTailDynamics

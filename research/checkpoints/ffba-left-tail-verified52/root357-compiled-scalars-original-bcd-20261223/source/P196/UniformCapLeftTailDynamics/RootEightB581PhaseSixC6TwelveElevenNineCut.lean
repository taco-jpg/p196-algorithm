import P196.UniformCapLeftTailDynamics.RootEightB581PhaseSixC6TwelveFirstTenCut
import P196.UniformCapLeftTailDynamics.RootEightLowOneZeroSourceEqualHeadExclusion

/-! The original residual10 has already been consumed by the imported cut.
The SAME phase4/phase6 maps now consume11,9 and reject the intermediate13.
Every source suffix and reflected port remains explicit.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open B581PhaseSixC6TwelveFirstTenCut LowOneZeroSourceEqualHeadExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581PhaseSixC6TwelveElevenNineCut

theorem phase4_phase6_thirteen_thirteen_nine_impossible
    (W L T : List Nat)
    (hWState : Terminal16State W 4)
    (hWMap : AlignedPaddedState W (13::(L++[10])) 1 1 1 8 4 1)
    (hWExact : paddedScan (aligned W 1 1) 0 1
      (8+exitCarry (aligned W 1 1).reverse 1) 4=13::(L++[10]))
    (hLState : Terminal16State (L++[10,13]) 5)
    (hLMap : AlignedPaddedState L (9::(T++[4])) 1 1 0 7 2 0) : False := by
  obtain ⟨x,A,s,k,hWord,hx,hs,hk,hCell,hTail⟩ :=
    aligned_padded_normal_step W (L++[10]) 1 1 1 8 4 1 5
      hWMap (by simp) (by decide) (by decide)
  have hUpper : x≤14 := by
    have hh := (terminal16_head_bounds W 4 hWState).2
    simpa only [hWord,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
  have hValues : x=12 ∧ s=0 := by omega
  obtain ⟨hX,hS⟩ := hValues
  have hAMap : AlignedPaddedState A (L++[10]) 1 1 1 5 4 0 := by
    simpa only [hS] using hTail
  have hForm : aligned W 1 1=5::aligned A 1 1 := by
    simp only [hWord,hX,aligned_cons,hAMap.source_reverse,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hu : exitCarry (aligned A 1 1).reverse 1≤1 :=
    exit_bound (aligned A 1 1).reverse 1 (by decide)
      (fun a ha => hAMap.image_bounded a (List.mem_reverse.mp ha))
  have hPad : (5+exitCarry (aligned A 1 1).reverse 1)%10=
      5+exitCarry (aligned A 1 1).reverse 1 := by omega
  have hAExact : paddedScan (aligned A 1 1) 0 1
      (5+exitCarry (aligned A 1 1).reverse 1) 4=L++[10] := by
    have hh := congrArg List.tail hWExact
    simpa only [hForm,padded_scan_cons,List.tail_cons,Nat.reduceAdd,
      Nat.reduceDiv,hPad] using hh
  obtain ⟨y,M,r,e,hLWord,hy,hr,he,hLCell,hLTail⟩ :=
    aligned_padded_normal_step L (T++[4]) 1 1 0 7 2 0 2
      hLMap (by simp) (by decide) (by decide)
  have hLower : 5≤y+1 := by
    have hh := (terminal16_head_bounds (L++[10,13]) 5 hLState).1
    simpa only [hLWord,List.cons_append,List.headD_cons] using hh
  have hY : y=5 := by omega
  have hEqual : paddedScan (aligned A 1 1) 0 1
      (5+exitCarry (aligned A 1 1).reverse 1) 4=5::(M++[10]) := by
    simpa only [hLWord,hY,List.cons_append] using hAExact
  exact low_one_zero_source_equal_head_impossible A (M++[10]) 1 1 5 4
    (by decide) (by decide) (by decide) hAMap.source_bounded
    hAMap.image_bounded hAMap.source_reverse hEqual

def C6TwelveElevenNineData (V K T : List Nat) : Prop :=
  C6TwelveFirstTenData V K (11::9::T) ∧
    ∃ L, K=11::17::L ∧ Terminal16State (L++[10,13]) 9 ∧
      AlignedPaddedState L (9::(T++[4])) 1 1 0 7 2 1 ∧
      paddedScan (aligned L 1 1) 1 0
        (6+exitCarry (aligned L 1 1).reverse 0) 2=9::(T++[4])

theorem phase4_phase6_c6_twelve_eleven_nine_cut
    (V K T : List Nat)
    (hData : C6TwelveFirstTenData V K (11::9::T)) :
    C6TwelveElevenNineData V K T := by
  have hOriginal := hData
  rcases hData with
    ⟨P,a,W,s,k,hKWord,hPState,hPMap,hPExact,hVWord,hVValues,hWState,hWMap,hWExact⟩
  have hPMapFixed : AlignedPaddedState P (11::9::(T++[4])) 1 1 0 4 2 1 := by
    simpa only [List.cons_append] using hPMap
  have hPExactFixed : paddedScan (aligned P 1 1) 0 0
      (4+exitCarry (aligned P 1 1).reverse 0) 2=11::9::(T++[4]) := by
    simpa only [List.cons_append] using hPExact
  obtain ⟨x,L,r,e,hPWord,hx,hr,he,hPCell,hPTail⟩ :=
    aligned_padded_normal_step P (9::(T++[4])) 1 1 0 4 2 1 7
      hPMapFixed (by simp) (by decide) (by decide)
  have hPCases : (x=13 ∧ r=0) ∨ (x=17 ∧ r=1) := by omega
  rcases hPCases with ⟨hX,hR⟩ | ⟨hX,hR⟩
  · have hLState : Terminal16State (L++[10,13]) 5 :=
      terminal16_normal_step (L++[10,13]) 8 13
        (by simpa only [hPWord,hX,List.cons_append] using hPState)
        (by decide) (by decide)
    have hLMap : AlignedPaddedState L (9::(T++[4])) 1 1 0 7 2 0 := by
      simpa only [hR] using hPTail
    have hWMapFixed : AlignedPaddedState W (13::(L++[10])) 1 1 1 8 4 s := by
      simpa only [hPWord,hX,List.cons_append] using hWMap
    have hWExactFixed : paddedScan (aligned W 1 1) k 1
        (8-k+exitCarry (aligned W 1 1).reverse 1) 4=13::(L++[10]) := by
      simpa only [hPWord,hX,List.cons_append] using hWExact
    rcases hVValues with ⟨hA,hS,hK⟩ | ⟨hA,hS,hK⟩
    · have hWStateFour : Terminal16State W 4 := by
        simpa only [hA,Nat.reduceSub] using hWState
      have hWMapOne : AlignedPaddedState W (13::(L++[10])) 1 1 1 8 4 1 := by
        simpa only [hS] using hWMapFixed
      have hWExactZero : paddedScan (aligned W 1 1) 0 1
          (8+exitCarry (aligned W 1 1).reverse 1) 4=13::(L++[10]) := by
        simpa only [hK,Nat.reduceSub] using hWExactFixed
      exact False.elim (phase4_phase6_thirteen_thirteen_nine_impossible
        W L T hWStateFour hWMapOne hWExactZero hLState hLMap)
    · have hWStateNine : Terminal16State W 9 := by
        simpa only [hA,Nat.reduceSub] using hWState
      have hWMapZero : AlignedPaddedState W (13::(L++[10])) 1 1 1 8 4 0 := by
        simpa only [hS] using hWMapFixed
      obtain ⟨z,A,t,j,hWWord,hz,ht,hj,hWCell,hWTail⟩ :=
        aligned_padded_normal_step W (L++[10]) 1 1 1 8 4 0 5
          hWMapZero (by simp) (by decide) (by decide)
      have hWLower : 9≤z+1 := by
        have hh := (terminal16_head_bounds W 9 hWStateNine).1
        simpa only [hWWord,List.cons_append,List.headD_cons] using hh
      omega
  · have hLState : Terminal16State (L++[10,13]) 9 :=
      terminal16_normal_step (L++[10,13]) 8 17
        (by simpa only [hPWord,hX,List.cons_append] using hPState)
        (by decide) (by decide)
    have hLMap : AlignedPaddedState L (9::(T++[4])) 1 1 0 7 2 1 := by
      simpa only [hR] using hPTail
    have hForm : aligned P 1 1=16::aligned L 1 1 := by
      simp only [hPWord,hX,aligned_cons,hLMap.source_reverse,
        Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
    have hu : exitCarry (aligned L 1 1).reverse 0≤1 :=
      exit_bound (aligned L 1 1).reverse 0 (by decide)
        (fun q hq => hLMap.image_bounded q (List.mem_reverse.mp hq))
    have hPad : (16+exitCarry (aligned L 1 1).reverse 0)%10=
        6+exitCarry (aligned L 1 1).reverse 0 := by omega
    have hLExact : paddedScan (aligned L 1 1) 1 0
        (6+exitCarry (aligned L 1 1).reverse 0) 2=9::(T++[4]) := by
      have hh := congrArg List.tail hPExactFixed
      simpa only [hForm,padded_scan_cons,List.tail_cons,Nat.reduceAdd,
        Nat.reduceDiv,hPad] using hh
    exact ⟨hOriginal,L,by simpa only [hPWord,hX] using hKWord,
      hLState,hLMap,hLExact⟩

theorem phase6_terminal_nine_target_nine_complete_cut
    (L T : List Nat)
    (hState : Terminal16State (L++[10,13]) 9)
    (hMap : AlignedPaddedState L (9::(T++[4])) 1 1 0 7 2 1)
    (hExact : paddedScan (aligned L 1 1) 1 0
      (6+exitCarry (aligned L 1 1).reverse 0) 2=9::(T++[4])) :
    ∃ x A s k, L=x::A ∧
      ((x=10 ∧ s=1 ∧ k=0) ∨ (x=15 ∧ s=0 ∧ k=1)) ∧
      Terminal16State (A++[10,13]) (x-9) ∧
      AlignedPaddedState A (T++[4]) 1 1 0 2 2 s ∧
      paddedScan (aligned A 1 1) k 0
        (2-k+exitCarry (aligned A 1 1).reverse 0) 2=T++[4] := by
  obtain ⟨x,A,s,k,hWord,hx,hs,hk,hCell,hTail⟩ :=
    aligned_padded_normal_step L (T++[4]) 1 1 0 7 2 1 2
      hMap (by simp) (by decide) (by decide)
  have hValues : (x=10 ∧ s=1 ∧ k=0) ∨ (x=15 ∧ s=0 ∧ k=1) := by omega
  have hxLower : 9≤x := by omega
  have hxUpper : x≤18 := by omega
  have hxForward : (x+1)/10=1 := by omega
  have hAState : Terminal16State (A++[10,13]) (x-9) :=
    terminal16_normal_step (A++[10,13]) 9 x
      (by simpa only [hWord,List.cons_append] using hState) hxLower hxUpper
  let g := (x+1)%10+(x+s)%10
  have hGDef : g=(x+1)%10+(x+s)%10 := rfl
  have hForm : aligned L 1 1=g::aligned A 1 1 := by
    simp only [hWord,aligned_cons,hTail.source_reverse,hxForward,g]
  let u := exitCarry (aligned A 1 1).reverse 0
  have hu : u≤1 := exit_bound (aligned A 1 1).reverse 0 (by decide)
    (fun q hq => hTail.image_bounded q (List.mem_reverse.mp hq))
  have hGForward : (g+1)/10=k := by omega
  have hPad : (g+u)%10=2-k+u := by omega
  have hCut : paddedScan (aligned A 1 1) ((g+1)/10) 0
      ((g+u)%10) 2=T++[4] := by
    have hh := congrArg List.tail hExact
    simpa only [hForm,padded_scan_cons,List.tail_cons] using hh
  have hAExact : paddedScan (aligned A 1 1) k 0
      (2-k+exitCarry (aligned A 1 1).reverse 0) 2=T++[4] := by
    simpa only [hGForward,hPad] using hCut
  exact ⟨x,A,s,k,hWord,hValues,hAState,hTail,hAExact⟩

#print axioms phase4_phase6_thirteen_thirteen_nine_impossible
#print axioms phase4_phase6_c6_twelve_eleven_nine_cut
#print axioms phase6_terminal_nine_target_nine_complete_cut
end B581PhaseSixC6TwelveElevenNineCut
end UniformCapLeftTailDynamics

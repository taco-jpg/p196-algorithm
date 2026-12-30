import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Consume the original residual10 in the c6 ten-v12 branch.
The phase4 and phase6 cuts share the complete intermediate word K.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581PhaseSixC6TwelveFirstTenCut

theorem phase6_c6_ten_twelve_first_ten_cut
    (K R : List Nat)
    (hState : Terminal16State (K++[10,13]) 3)
    (hMap : AlignedPaddedState K (10::(R++[4])) 1 1 0 6 2 1)
    (hExact : paddedScan (aligned K 1 1) 0 0
      (6+exitCarry (aligned K 1 1).reverse 0) 2=10::(R++[4])) :
    ∃ P, K=11::P ∧ Terminal16State (P++[10,13]) 8 ∧
      AlignedPaddedState P (R++[4]) 1 1 0 4 2 1 ∧
      paddedScan (aligned P 1 1) 0 0
        (4+exitCarry (aligned P 1 1).reverse 0) 2=R++[4] := by
  obtain ⟨x,P,s,k,hWord,hx,hs,hk,hCell,hTail⟩ :=
    aligned_padded_normal_step K (R++[4]) 1 1 0 6 2 1 4
      hMap (by simp) (by decide) (by decide)
  have hUpper : x≤13 := by
    have hh := (terminal16_head_bounds (K++[10,13]) 3 hState).2
    simpa only [hWord,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
  have hValues : x=11 ∧ s=1 := by omega
  obtain ⟨hX,hS⟩ := hValues
  have hPMap : AlignedPaddedState P (R++[4]) 1 1 0 4 2 1 := by
    simpa only [hS] using hTail
  have hPState : Terminal16State (P++[10,13]) 8 :=
    terminal16_normal_step (P++[10,13]) 3 11
      (by simpa only [hWord,hX,List.cons_append] using hState)
      (by decide) (by decide)
  have hForm : aligned K 1 1=4::aligned P 1 1 := by
    simp only [hWord,hX,aligned_cons,hPMap.source_reverse,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hu : exitCarry (aligned P 1 1).reverse 0≤1 :=
    exit_bound (aligned P 1 1).reverse 0 (by decide)
      (fun a ha => hPMap.image_bounded a (List.mem_reverse.mp ha))
  have hPad : (4+exitCarry (aligned P 1 1).reverse 0)%10=
      4+exitCarry (aligned P 1 1).reverse 0 := by omega
  have hPExact : paddedScan (aligned P 1 1) 0 0
      (4+exitCarry (aligned P 1 1).reverse 0) 2=R++[4] := by
    have hh := congrArg List.tail hExact
    simpa only [hForm,padded_scan_cons,List.tail_cons,Nat.reduceAdd,
      Nat.reduceDiv,hPad] using hh
  exact ⟨P,by simpa only [hX] using hWord,hPState,hPMap,hPExact⟩

def C6TwelveFirstTenData (V K R : List Nat) : Prop :=
  ∃ P a W s k, K=11::P ∧ Terminal16State (P++[10,13]) 8 ∧
    AlignedPaddedState P (R++[4]) 1 1 0 4 2 1 ∧
    paddedScan (aligned P 1 1) 0 0
      (4+exitCarry (aligned P 1 1).reverse 0) 2=R++[4] ∧
    V=a::W ∧ ((a=13 ∧ s=1 ∧ k=0) ∨ (a=18 ∧ s=0 ∧ k=1)) ∧
    Terminal16State W (a-9) ∧
    AlignedPaddedState W (P++[10]) 1 1 1 8 4 s ∧
    paddedScan (aligned W 1 1) k 1
      (8-k+exitCarry (aligned W 1 1).reverse 1) 4=P++[10]

theorem phase4_phase6_c6_twelve_first_ten_cut
    (V K R : List Nat)
    (hVState : Terminal16State V 9)
    (hVMap : AlignedPaddedState V (K++[10]) 1 1 1 3 4 1)
    (hVExact : paddedScan (aligned V 1 1) 0 1
      (3+exitCarry (aligned V 1 1).reverse 1) 4=K++[10])
    (hKState : Terminal16State (K++[10,13]) 3)
    (hKMap : AlignedPaddedState K (10::(R++[4])) 1 1 0 6 2 1)
    (hKExact : paddedScan (aligned K 1 1) 0 0
      (6+exitCarry (aligned K 1 1).reverse 0) 2=10::(R++[4])) :
    C6TwelveFirstTenData V K R := by
  obtain ⟨P,hKWord,hPState,hPMap,hPExact⟩ :=
    phase6_c6_ten_twelve_first_ten_cut K R hKState hKMap hKExact
  have hVNormal : AlignedPaddedState V (11::(P++[10])) 1 1 1 3 4 1 := by
    simpa only [hKWord,List.cons_append] using hVMap
  obtain ⟨a,W,s,k,hWord,ha,hs,hk,hCell,hTail⟩ :=
    aligned_padded_normal_step V (P++[10]) 1 1 1 3 4 1 8
      hVNormal (by simp) (by decide) (by decide)
  have hValues : (a=13 ∧ s=1 ∧ k=0) ∨ (a=18 ∧ s=0 ∧ k=1) := by omega
  have haLow : 9≤a := by omega
  have haHigh : a≤18 := by omega
  have haForward : (a+1)/10=1 := by omega
  have hWState : Terminal16State W (a-9) :=
    terminal16_normal_step W 9 a (by simpa only [hWord] using hVState)
      haLow haHigh
  let g := (a+1)%10+(a+s)%10
  have hGDef : g=(a+1)%10+(a+s)%10 := rfl
  have hForm : aligned V 1 1=g::aligned W 1 1 := by
    simp only [hWord,aligned_cons,hTail.source_reverse,haForward,g]
  let u := exitCarry (aligned W 1 1).reverse 1
  have hu : u≤1 := exit_bound (aligned W 1 1).reverse 1 (by decide)
    (fun x hx => hTail.image_bounded x (List.mem_reverse.mp hx))
  have hGForward : g/10=k := by omega
  have hPad : (g+u)%10=8-k+u := by omega
  have hCut : paddedScan (aligned W 1 1) (g/10) 1
      ((g+u)%10) 4=P++[10] := by
    have hh := congrArg List.tail hVExact
    simpa only [hForm,padded_scan_cons,hKWord,List.cons_append,
      List.tail_cons,Nat.add_zero] using hh
  have hWExact : paddedScan (aligned W 1 1) k 1
      (8-k+exitCarry (aligned W 1 1).reverse 1) 4=P++[10] := by
    simpa only [hGForward,hPad] using hCut
  exact ⟨P,a,W,s,k,hKWord,hPState,hPMap,hPExact,
    hWord,hValues,hWState,hTail,hWExact⟩

#print axioms phase6_c6_ten_twelve_first_ten_cut
#print axioms phase4_phase6_c6_twelve_first_ten_cut
end B581PhaseSixC6TwelveFirstTenCut
end UniformCapLeftTailDynamics

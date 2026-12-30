import P196.UniformCapLeftTailDynamics.RootEightB581U9SevenCompleteCut
import P196.UniformCapLeftTailDynamics.RootEightB581U9SevenFiveResidualExclusion

/-! Exclude the original U9 pair8,15 source7,5 subcase on identical words.
The complete first-row cover is reused; original inlets and borders remain.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open B581U9SevenCompleteCut B581U9SevenFiveResidualExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581U9SevenFiveExclusion

theorem phase2_u9_eight_fifteen_seven_five_impossible
    (H D Z F E P : List Nat)
    (hHWord : H=7::5::P)
    (hHState : Terminal16State (H++[10]) 7)
    (hHMap : AlignedPaddedState H (D++[16]) 1 0 0 1 8 0)
    (hHExact : paddedScan (aligned H 1 0) 1 0
      (exitCarry (aligned H 1 0).reverse 0) 8=D++[16])
    (hDHead : D.headD 0=7)
    (hDState : Terminal16State D 1)
    (hZState : Terminal16State (Z++[10,13]) 9)
    (hDMap : AlignedPaddedState D (Z++[10]) 0 1 1 9 4 0)
    (hDExact : paddedScan (aligned D 0 1) 1 1
      (8+exitCarry (aligned D 0 1).reverse 1) 4=Z++[10])
    (hZMap : AlignedPaddedState Z F 1 1 0 9 2 1)
    (hZExact : paddedScan (aligned Z 1 1) 1 0
      (8+exitCarry (aligned Z 1 1).reverse 0) 2=F)
    (hFMap : AlignedPaddedState F (5::(E++[16])) 1 0 0 3 8 1)
    (hEState : Terminal16State (E++[16,16]) 2) : False := by
  obtain ⟨A,V,K,hDWord,hZWord,hFWord,hK,hKReverse,
      hAFrame,hAExact,hVFrame,hVExact⟩ :=
    phase4_phase6_phase8_u9_seven_complete_cut D Z F E
      hDHead hDState hZState hDMap hDExact hZMap hZExact hFMap hEState
  have hP : bounded P := fun x hx => hHMap.source_bounded x
    (by rw [hHWord]; exact List.mem_cons_of_mem 7 (List.mem_cons_of_mem 5 hx))
  let r := exitCarry P.reverse 0
  have hr : r≤1 := exit_bound P.reverse 0 (by decide)
    (fun x hx => hP x (List.mem_reverse.mp hx))
  let G := aligned P 0 0
  have hFiveReverse : exitCarry (5::P).reverse 0=0 := by
    simp only [List.reverse_cons,exit_append,exitCarry]
    change (5+r)/10=0
    omega
  have hFiveHead : (5+0)%10+(5+r)%10=10+r := by omega
  have hFiveForm : aligned (5::P) 0 0=(10+r)::G := by
    simpa only [aligned_cons,r,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using congrArg (fun x : Nat => x::G) hFiveHead
  have hForm : aligned H 1 0=15::(10+r)::G := by
    rw [hHWord,aligned_cons,hFiveReverse]
    simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using congrArg (fun W : List Nat => 15::W) hFiveForm
  have hG : bounded G := fun x hx => hHMap.image_bounded x
    (by rw [hForm]; exact List.mem_cons_of_mem 15 (List.mem_cons_of_mem (10+r) hx))
  let u := exitCarry G.reverse 0
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun x hx => hG x (List.mem_reverse.mp hx))
  have hImage : exitCarry (aligned H 1 0).reverse 0=1 := by
    simp only [hForm,List.reverse_cons,exit_append,exitCarry]
    change (15+(10+r+u)/10)/10=1
    omega
  have hFirstPad : (15+exitCarry ((10+r)::G).reverse 0)%10=6 := by
    simp only [List.reverse_cons,exit_append,exitCarry]
    change (15+(10+r+u)/10)%10=6
    omega
  have hSecondHead : (10+r+1)%10+6=7+r := by omega
  have hSecondForward : (10+r+1)/10=1 := by omega
  have hSecondPad : (10+r+exitCarry G.reverse 0)%10=r+u := by
    change (10+r+u)%10=r+u
    omega
  have hFull : 7::(7+r)::paddedScan G 1 0 (r+u) 8=D++[16] := by
    rw [hImage] at hHExact
    simpa only [hForm,padded_scan_cons,hFirstPad,hSecondHead,hSecondForward,
      hSecondPad,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hHExact
  have hrOne : r=1 := by
    have hh := congrArg (fun W : List Nat => (W.drop 1).headD 0) hFull
    simp only [hDWord,List.cons_append,List.drop_succ_cons,List.drop_zero,
      List.headD_cons] at hh
    omega
  have hPExact : paddedScan G 1 0 (1+exitCarry G.reverse 0) 8=A++[16] := by
    have hh := congrArg (fun W : List Nat => W.drop 2) hFull
    simpa only [hrOne,u,hDWord,List.cons_append,List.drop_succ_cons,
      List.drop_zero] using hh
  have hAfterSeven : Terminal16State (5::(P++[10])) 0 :=
    terminal16_normal_step (5::(P++[10])) 7 7
      (by simpa only [hHWord,List.cons_append] using hHState)
      (by decide) (by decide)
  have hPState : Terminal16State (P++[10]) 5 :=
    terminal16_normal_step (P++[10]) 0 5 hAfterSeven (by decide) (by decide)
  have hPFrame : AlignedPaddedState P (A++[16]) 0 0 0 2 8 1 :=
    { source_bounded := hP
      image_bounded := hG
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hrOne
      source_reverse_bit := by decide
      scan := ⟨1,1+exitCarry G.reverse 0,by decide,
        by dsimp only [G]; omega,hPExact⟩ }
  exact phase2_five_phase4_eight_phase6_eight_positive_impossible P A V K
    hPState hPFrame hPExact hAFrame hAExact hVFrame hVExact hK hKReverse

#print axioms phase2_u9_eight_fifteen_seven_five_impossible
end B581U9SevenFiveExclusion
end UniformCapLeftTailDynamics

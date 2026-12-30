import P196.UniformCapLeftTailDynamics.RootEightPhaseTwoTerminalTwoPositiveHeadCut
import P196.UniformCapLeftTailDynamics.RootEightB537ClosingSevenNinePositiveTail

/-! Targeted three-map head correlation for the physical Q1
sixteen-fourteen-ten branch. The shared phase2 cut is reused unchanged;
the closing9 case uses the recovered arbitrary-length obstruction.
Both complete phase2/phase4 tail maps remain.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates PhaseTwoTerminalTwoPositiveHeadCut
open B537ClosingSevenNinePositiveTail
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537ClosingTwoOneHeads

def ClosingTwoOneHeads (D V Z : List Nat) (e : Nat) : Prop :=
  ∃ A B, bounded A ∧
    bounded (N152CarrySeparation.NeutralRunInverse.aligned A 1 0) ∧
    bounded B ∧ bounded (N152CarrySeparation.NeutralRunInverse.aligned B 0 1) ∧
    exitCarry A.reverse 0=1 ∧
    ((e=8 ∧ D=10::A ∧ V=3::B ∧ exitCarry B.reverse 1=0 ∧
      Terminal16State (A++[10]) 8 ∧ Terminal16State B 2 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 1 0) 0 0
        (2+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned A 1 0).reverse 0) 8=B++[16] ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned B 0 1) 0 1
        (7+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned B 0 1).reverse 1) 4=Z) ∨
     (e=4 ∧ D=11::A ∧ V=5::B ∧ exitCarry B.reverse 1=1 ∧
      Terminal16State (A++[10]) 9 ∧ Terminal16State B 4 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 1 0) 0 0
        (4+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned A 1 0).reverse 0) 8=B++[16] ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned B 0 1) 1 1
        (2+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned B 0 1).reverse 1) 4=Z))

theorem closing_phase2_phase4_ten_heads
    (J D V Z : List Nat) (e : Nat) (he : e=4 ∨ e=8) (hZ : Z≠[])
    (hJ : bounded J)
    (hJImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned J 1 1))
    (hJr : exitCarry J.reverse 1=0)
    (hJTerminal : Terminal16State (J++[10,13]) 7)
    (hJMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned J 1 1) 0 0
      (2+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned J 1 1).reverse 0) 2=D)
    (hD : bounded D)
    (hDImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned D 1 0))
    (hDr : exitCarry D.reverse 0=1)
    (hDTerminal : Terminal16State (D++[10]) 2)
    (hDMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned D 1 0) 0 0
      (1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned D 1 0).reverse 0) 8=
        V++[16])
    (hV : bounded V)
    (hVImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned V 1 1))
    (hVr : exitCarry V.reverse 1=0)
    (hVTerminal : Terminal16State V 1)
    (hVMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned V 1 1) 0 1
      (1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned V 1 1).reverse 1) 4=
        e::Z) : ClosingTwoOneHeads D V Z e := by
  have hDStart : AlignedPaddedState D (V++[16]) 1 0 0 1 8 1 :=
    { source_bounded := hD
      image_bounded := hDImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hDr
      source_reverse_bit := by decide
      scan := ⟨0,1+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned D 1 0).reverse 0,
        by decide,by omega,hDMap⟩ }
  obtain ⟨x,A,y,B,s,hDWord,hVWord,hx,hs,hyPos,hyUpper,hCell,hAState,hAMap⟩ :=
    phase2_terminal_two_positive_head_cut D V hDTerminal hDStart hDMap
  have hVStart : AlignedPaddedState V (e::Z) 1 1 1 1 4 0 :=
    { source_bounded := hV
      image_bounded := hVImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hVr
      source_reverse_bit := by decide
      scan := ⟨0,1+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned V 1 1).reverse 1,
        by decide,by omega,hVMap⟩ }
  rcases he with rfl | rfl
  · obtain ⟨v,C,r,k,hShape,_,hr,hk,hVCell,hAfter⟩ :=
      aligned_padded_normal_step V Z 1 1 1 1 4 0 3 hVStart hZ
        (by decide) (by decide)
    have hSame := hVWord.symm.trans hShape
    have hYV : y=v := (List.cons.inj hSame).1
    have hBC : B=C := (List.cons.inj hSame).2
    have hCellV : 2*y+1+r=3+9*k := by simpa only [←hYV] using hVCell
    have hBState : AlignedPaddedState B Z 0 1 1 3 4 r := by
      simpa only [←hBC] using hAfter
    have hCases : (y=1 ∧ r=0) ∨ (y=5 ∧ r=1) := by omega
    rcases hCases with ⟨hyOne,hrZero⟩ | ⟨hyFive,hrOne⟩
    · have hxNine : x=9 := by omega
      have hsOne : s=1 := by omega
      have hDWord' : D=9::A := by rw [hDWord,hxNine]
      have hAr : exitCarry A.reverse 0=1 := by
        simpa only [hsOne] using hAState.source_reverse
      exact False.elim (closing_seven_zero_nine_positive_tail_impossible
        J A hJ hAState.source_bounded hJImage hJr hAr hJTerminal
          (hJMap.trans hDWord'))
    · have hxEleven : x=11 := by omega
      have hsOne : s=1 := by omega
      have hDWord' : D=11::A := by rw [hDWord,hxEleven]
      have hVWord' : V=5::B := by rw [hVWord,hyFive]
      have hAr : exitCarry A.reverse 0=1 := by
        simpa only [hsOne] using hAState.source_reverse
      have hBr : exitCarry B.reverse 1=1 := by
        simpa only [hrOne] using hBState.source_reverse
      have hEleven : Terminal16State (11::(A++[10])) 2 := by
        simpa only [hDWord',List.cons_append] using hDTerminal
      have hATerminal : Terminal16State (A++[10]) 9 :=
        terminal16_normal_step (A++[10]) 2 11 hEleven (by decide) (by decide)
      have hFive : Terminal16State (5::B) 1 := by
        simpa only [hVWord'] using hVTerminal
      have hBTerminal : Terminal16State B 4 :=
        terminal16_normal_step B 1 5 hFive (by decide) (by decide)
      have hACut : paddedScan
          (N152CarrySeparation.NeutralRunInverse.aligned A 1 0) 0 0
          (4+exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned A 1 0).reverse 0) 8=
              B++[16] := by
        simpa only [hyFive,Nat.reduceSub] using hAMap
      let G := N152CarrySeparation.NeutralRunInverse.aligned B 0 1
      have hG : bounded G := hBState.image_bounded
      have hAlign : N152CarrySeparation.NeutralRunInverse.aligned V 1 1=12::G := by
        simp only [hVWord',aligned_cons,hBr,G,
          Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      have hBit : exitCarry G.reverse 1≤1 := exit_bound G.reverse 1 (by decide)
        (fun a ha => hG a (List.mem_reverse.mp ha))
      have hPort : exitCarry G.reverse 1=0 ∨ exitCarry G.reverse 1=1 := by omega
      have hFull : 4::paddedScan G 1 1 (2+exitCarry G.reverse 1) 4=4::Z := by
        rcases hPort with hPort | hPort
        all_goals
          simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
            hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hVMap
      exact ⟨A,B,hAState.source_bounded,hAState.image_bounded,
        hBState.source_bounded,hG,hAr,Or.inr
          ⟨rfl,hDWord',hVWord',hBr,hATerminal,hBTerminal,hACut,
            (List.cons.inj hFull).2⟩⟩
  · obtain ⟨v,C,r,k,hShape,_,hr,hk,hVCell,hAfter⟩ :=
      aligned_padded_normal_step V Z 1 1 1 1 4 0 7 hVStart hZ
        (by decide) (by decide)
    have hSame := hVWord.symm.trans hShape
    have hYV : y=v := (List.cons.inj hSame).1
    have hBC : B=C := (List.cons.inj hSame).2
    have hCellV : 2*y+1+r=7+9*k := by simpa only [←hYV] using hVCell
    have hBState : AlignedPaddedState B Z 0 1 1 7 4 r := by
      simpa only [←hBC] using hAfter
    have hyThree : y=3 := by omega
    have hrZero : r=0 := by omega
    have hxTen : x=10 := by omega
    have hsOne : s=1 := by omega
    have hDWord' : D=10::A := by rw [hDWord,hxTen]
    have hVWord' : V=3::B := by rw [hVWord,hyThree]
    have hAr : exitCarry A.reverse 0=1 := by
      simpa only [hsOne] using hAState.source_reverse
    have hBr : exitCarry B.reverse 1=0 := by
      simpa only [hrZero] using hBState.source_reverse
    have hTen : Terminal16State (10::(A++[10])) 2 := by
      simpa only [hDWord',List.cons_append] using hDTerminal
    have hATerminal : Terminal16State (A++[10]) 8 :=
      terminal16_normal_step (A++[10]) 2 10 hTen (by decide) (by decide)
    have hThree : Terminal16State (3::B) 1 := by
      simpa only [hVWord'] using hVTerminal
    have hBTerminal : Terminal16State B 2 :=
      terminal16_normal_step B 1 3 hThree (by decide) (by decide)
    have hACut : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned A 1 0) 0 0
        (2+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned A 1 0).reverse 0) 8=
            B++[16] := by
      simpa only [hyThree,Nat.reduceSub] using hAMap
    let G := N152CarrySeparation.NeutralRunInverse.aligned B 0 1
    have hG : bounded G := hBState.image_bounded
    have hAlign : N152CarrySeparation.NeutralRunInverse.aligned V 1 1=7::G := by
      simp only [hVWord',aligned_cons,hBr,G,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hBit : exitCarry G.reverse 1≤1 := exit_bound G.reverse 1 (by decide)
      (fun a ha => hG a (List.mem_reverse.mp ha))
    have hPort : exitCarry G.reverse 1=0 ∨ exitCarry G.reverse 1=1 := by omega
    have hFull : 8::paddedScan G 0 1 (7+exitCarry G.reverse 1) 4=8::Z := by
      rcases hPort with hPort | hPort
      all_goals
        simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
          hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hVMap
    exact ⟨A,B,hAState.source_bounded,hAState.image_bounded,
      hBState.source_bounded,hG,hAr,Or.inl
        ⟨rfl,hDWord',hVWord',hBr,hATerminal,hBTerminal,hACut,
          (List.cons.inj hFull).2⟩⟩

#print axioms closing_phase2_phase4_ten_heads
end B537ClosingTwoOneHeads
end UniformCapLeftTailDynamics

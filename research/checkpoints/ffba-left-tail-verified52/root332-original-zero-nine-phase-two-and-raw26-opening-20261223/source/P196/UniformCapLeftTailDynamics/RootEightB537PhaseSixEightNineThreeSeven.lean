import P196.UniformCapLeftTailDynamics.RootEightB537PhaseSixEightNine

/-! Exact three-cell phase6 restrictions for the remaining raw26 Q7
cases. The four source alternatives keep different low inlets, states,
reverse ports and full scans.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates B537PhaseSixEightNine
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537PhaseSixEightNineThreeSeven

def EightNineThreeSevenResidual (X R : List Nat) (z : Nat) : Prop :=
  ∃ L, bounded L ∧
    ((z=3 ∧ X=8::10::5::L ∧
      bounded (N152CarrySeparation.NeutralRunInverse.aligned L 0 1) ∧
      exitCarry L.reverse 1=1 ∧ Terminal16State (L++[10,13]) 2 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned L 0 1) 1 0
        (2+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned L 0 1).reverse 0) 2=R) ∨
     (z=3 ∧ X=8::14::15::L ∧
      bounded (N152CarrySeparation.NeutralRunInverse.aligned L 1 1) ∧
      exitCarry L.reverse 1=1 ∧ Terminal16State (L++[10,13]) 8 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned L 1 1) 1 0
        (2+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned L 1 1).reverse 0) 2=R) ∨
     (z=7 ∧ X=8::10::3::L ∧
      bounded (N152CarrySeparation.NeutralRunInverse.aligned L 0 1) ∧
      exitCarry L.reverse 1=0 ∧ Terminal16State (L++[10,13]) 0 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned L 0 1) 0 0
        (7+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned L 0 1).reverse 0) 2=R) ∨
     (z=7 ∧ X=8::10::7::L ∧
      bounded (N152CarrySeparation.NeutralRunInverse.aligned L 0 1) ∧
      exitCarry L.reverse 1=1 ∧ Terminal16State (L++[10,13]) 4 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned L 0 1) 1 0
        (6+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned L 0 1).reverse 0) 2=R))

theorem phase6_eight_nine_three_seven_source_cases
    (X R : List Nat) (z : Nat) (hz : z=3 ∨ z=7) (hR : R≠[])
    (hCut : EightNineCut X (z::R)) :
    EightNineThreeSevenResidual X R z := by
  obtain ⟨D,hD,hDImage,hCases⟩ := hCut
  rcases hCases with ⟨hX,hDr,hDTerminal,hMap⟩ |
    ⟨hX,hDr,hDTerminal,hDImageReverse,hMap⟩
  · have hState : AlignedPaddedState D (z::R) 1 1 0 0 2 0 :=
      { source_bounded := hD
        image_bounded := hDImage
        low_bit := by decide
        high_bit := by decide
        reflected_bit := by decide
        source_reverse := hDr
        source_reverse_bit := by decide
        scan := ⟨0,exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned D 1 1).reverse 0,
          by decide,by omega,hMap⟩ }
    rcases hz with hz3 | hz7
    · have hState3 : AlignedPaddedState D (3::R) 1 1 0 0 2 0 := by
        simpa only [hz3] using hState
      obtain ⟨c,L,s,k,hShape,_,hs,hk,hCell,hAfter⟩ :=
        aligned_padded_normal_step D R 1 1 0 0 2 0 3
          hState3 hR (by decide) (by decide)
      have hLower : 3≤c+1 := by
        have hBound := (terminal16_head_bounds (D++[10,13]) 3 hDTerminal).1
        simpa only [hShape,List.cons_append,List.headD_cons] using hBound
      have hc5 : c=5 := by omega
      have hsOne : s=1 := by omega
      have hLr : exitCarry L.reverse 1=1 := by
        simpa only [hsOne] using hAfter.source_reverse
      have hFive : Terminal16State (5::(L++[10,13])) 3 := by
        simpa only [hShape,hc5,List.cons_append] using hDTerminal
      have hLTerminal : Terminal16State (L++[10,13]) 2 :=
        terminal16_normal_step (L++[10,13]) 3 5 hFive (by decide) (by decide)
      let G := N152CarrySeparation.NeutralRunInverse.aligned L 0 1
      have hG : bounded G := hAfter.image_bounded
      have hAlign :
          N152CarrySeparation.NeutralRunInverse.aligned D 1 1=12::G := by
        simp only [hShape,hc5,aligned_cons,hLr,G,Nat.reduceAdd,
          Nat.reduceDiv,Nat.reduceMod]
      have hBit : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
        (fun a ha => hG a (List.mem_reverse.mp ha))
      have hPort : exitCarry G.reverse 0=0 ∨ exitCarry G.reverse 0=1 := by omega
      have hFull :
          3::paddedScan G 1 0 (2+exitCarry G.reverse 0) 2=3::R := by
        rcases hPort with hPort | hPort
        all_goals
          simpa only [hAlign,hz3,padded_scan_cons,List.reverse_cons,exit_append,
            exitCarry,hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
      have hWord : X=8::10::5::L := by rw [hX,hShape,hc5]
      exact ⟨L,hAfter.source_bounded,
        Or.inl ⟨hz3,hWord,hG,hLr,hLTerminal,(List.cons.inj hFull).2⟩⟩
    · have hState7 : AlignedPaddedState D (7::R) 1 1 0 0 2 0 := by
        simpa only [hz7] using hState
      obtain ⟨c,L,s,k,hShape,_,hs,hk,hCell,hAfter⟩ :=
        aligned_padded_normal_step D R 1 1 0 0 2 0 7
          hState7 hR (by decide) (by decide)
      have hThirdCases : (c=3 ∧ s=0) ∨ (c=7 ∧ s=1) := by omega
      rcases hThirdCases with ⟨hc3,hsZero⟩ | ⟨hc7,hsOne⟩
      · have hLr : exitCarry L.reverse 1=0 := by
          simpa only [hsZero] using hAfter.source_reverse
        have hThree : Terminal16State (3::(L++[10,13])) 3 := by
          simpa only [hShape,hc3,List.cons_append] using hDTerminal
        have hLTerminal : Terminal16State (L++[10,13]) 0 :=
          terminal16_normal_step (L++[10,13]) 3 3 hThree (by decide) (by decide)
        let G := N152CarrySeparation.NeutralRunInverse.aligned L 0 1
        have hG : bounded G := hAfter.image_bounded
        have hAlign :
            N152CarrySeparation.NeutralRunInverse.aligned D 1 1=7::G := by
          simp only [hShape,hc3,aligned_cons,hLr,G,Nat.reduceAdd,
            Nat.reduceDiv,Nat.reduceMod]
        have hBit : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
          (fun a ha => hG a (List.mem_reverse.mp ha))
        have hPort : exitCarry G.reverse 0=0 ∨ exitCarry G.reverse 0=1 := by omega
        have hFull :
            7::paddedScan G 0 0 (7+exitCarry G.reverse 0) 2=7::R := by
          rcases hPort with hPort | hPort
          all_goals
            simpa only [hAlign,hz7,padded_scan_cons,List.reverse_cons,exit_append,
              exitCarry,hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
        have hWord : X=8::10::3::L := by rw [hX,hShape,hc3]
        exact ⟨L,hAfter.source_bounded,Or.inr (Or.inr
          (Or.inl ⟨hz7,hWord,hG,hLr,hLTerminal,(List.cons.inj hFull).2⟩))⟩
      · have hLr : exitCarry L.reverse 1=1 := by
          simpa only [hsOne] using hAfter.source_reverse
        have hSeven : Terminal16State (7::(L++[10,13])) 3 := by
          simpa only [hShape,hc7,List.cons_append] using hDTerminal
        have hLTerminal : Terminal16State (L++[10,13]) 4 :=
          terminal16_normal_step (L++[10,13]) 3 7 hSeven (by decide) (by decide)
        let G := N152CarrySeparation.NeutralRunInverse.aligned L 0 1
        have hG : bounded G := hAfter.image_bounded
        have hAlign :
            N152CarrySeparation.NeutralRunInverse.aligned D 1 1=16::G := by
          simp only [hShape,hc7,aligned_cons,hLr,G,Nat.reduceAdd,
            Nat.reduceDiv,Nat.reduceMod]
        have hBit : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
          (fun a ha => hG a (List.mem_reverse.mp ha))
        have hPort : exitCarry G.reverse 0=0 ∨ exitCarry G.reverse 0=1 := by omega
        have hFull :
            7::paddedScan G 1 0 (6+exitCarry G.reverse 0) 2=7::R := by
          rcases hPort with hPort | hPort
          all_goals
            simpa only [hAlign,hz7,padded_scan_cons,List.reverse_cons,exit_append,
              exitCarry,hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
        have hWord : X=8::10::7::L := by rw [hX,hShape,hc7]
        exact ⟨L,hAfter.source_bounded,Or.inr (Or.inr
          (Or.inr ⟨hz7,hWord,hG,hLr,hLTerminal,(List.cons.inj hFull).2⟩))⟩
  · cases D with
    | nil =>
      simp [N152CarrySeparation.NeutralRunInverse.aligned,exitCarry]
        at hDImageReverse
    | cons c L =>
      have hL : bounded L := fun a ha => hD a (List.mem_cons_of_mem c ha)
      let s := exitCarry L.reverse 1
      have hs : s≤1 := exit_bound L.reverse 1 (by decide)
        (fun a ha => hL a (List.mem_reverse.mp ha))
      have hSource : (c+s)/10=1 := by
        simpa only [List.reverse_cons,exit_append,exitCarry,s] using hDr
      let g := (c+1)%10+(c+s)%10
      let G := N152CarrySeparation.NeutralRunInverse.aligned L ((c+1)/10) 1
      have hAlign :
          N152CarrySeparation.NeutralRunInverse.aligned (c::L) 1 1=g::G := by
        simp only [aligned_cons,g,G,s]
      have hg : g≤18 := hDImage g
        (by rw [hAlign]; exact List.mem_cons_self)
      have hG : bounded G := fun a ha => hDImage a
        (by rw [hAlign]; exact List.mem_cons_of_mem g ha)
      let u := exitCarry G.reverse 0
      have hu : u≤1 := exit_bound G.reverse 0 (by decide)
        (fun a ha => hG a (List.mem_reverse.mp ha))
      have hImagePort : (g+u)/10=1 := by
        simpa only [hAlign,List.reverse_cons,exit_append,exitCarry,u]
          using hDImageReverse
      have hHead : (g+1)%10=z := by
        have hEq := congrArg (fun xs : List Nat => xs.headD 0) hMap
        simpa only [hAlign,padded_scan_cons,Nat.add_zero,List.headD_cons] using hEq
      rcases hz with hz3 | hz7
      · have hg12 : g=12 := by omega
        have hc15 : c=15 := by dsimp [g] at hg12; omega
        have hsOne : s=1 := by dsimp [g] at hg12; omega
        have hLr : exitCarry L.reverse 1=1 := hsOne
        have hGWord : G=N152CarrySeparation.NeutralRunInverse.aligned L 1 1 := by
          dsimp [G]
          rw [hc15]
          rfl
        have hLImage : bounded
            (N152CarrySeparation.NeutralRunInverse.aligned L 1 1) := by
          simpa only [hGWord] using hG
        have hFifteen : Terminal16State (15::(L++[10,13])) 7 := by
          simpa only [hc15,List.cons_append] using hDTerminal
        have hLTerminal : Terminal16State (L++[10,13]) 8 :=
          terminal16_normal_step (L++[10,13]) 7 15 hFifteen (by decide) (by decide)
        have hPeel :
            ((g+1)%10)::paddedScan G ((g+1)/10) 0 ((g+u)%10) 2=z::R := by
          simpa only [hAlign,padded_scan_cons,Nat.add_zero,u] using hMap
        have hPad : (12+u)%10=2+u := by omega
        have hCutL : paddedScan
            (N152CarrySeparation.NeutralRunInverse.aligned L 1 1) 1 0
            (2+exitCarry
              (N152CarrySeparation.NeutralRunInverse.aligned L 1 1).reverse 0) 2=R := by
          simpa only [hg12,Nat.reduceAdd,Nat.reduceDiv,hPad,u,hGWord]
            using (List.cons.inj hPeel).2
        have hWord : X=8::14::15::L := by simpa only [hc15] using hX
        exact ⟨L,hL,Or.inr
          (Or.inl ⟨hz3,hWord,hLImage,hLr,hLTerminal,hCutL⟩)⟩
      · have hg16 : g=16 := by omega
        have hc17 : c=17 := by dsimp [g] at hg16; omega
        have hsOne : s=1 := by dsimp [g] at hg16; omega
        have hLr : exitCarry L.reverse 1=1 := hsOne
        have hExcess : Terminal16State (17::(L++[10,13])) 7 := by
          simpa only [hc17,List.cons_append] using hDTerminal
        have hPadded : bounded (L++[10,13]) := by
          intro y hy
          rcases List.mem_append.mp hy with hy | hy
          · exact hL y hy
          · simp only [List.mem_cons,List.mem_singleton] at hy
            rcases hy with rfl | rfl <;> decide
        have hPaddedReverse : exitCarry (L++[10,13]).reverse 1=1 := by
          simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
            List.nil_append,List.cons_append,exit_append,exitCarry,hLr,
            Nat.reduceAdd,Nat.reduceDiv]
        exact False.elim
          (terminal16_excess_reverse_impossible (L++[10,13]) 7
            hExcess hPadded hPaddedReverse)

#print axioms phase6_eight_nine_three_seven_source_cases
end B537PhaseSixEightNineThreeSeven
end UniformCapLeftTailDynamics

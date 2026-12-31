import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! The original phase18 residual18,13 emits12,16 with its full final4
border. The independent image reverse0 and exact remaining low1 map
are retained. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581U9PhaseEighteenResidualCut

theorem phase18_eighteen_thirteen_complete_cut
    (K R : List Nat)
    (hKReverse : exitCarry K.reverse 1=0)
    (hMap : AlignedPaddedState (18::13::K) (R++[4]) 1 1 0 3 2 1)
    (hExact : paddedScan (aligned (18::13::K) 1 1) 1 0
      (2+exitCarry (aligned (18::13::K) 1 1).reverse 0) 2=R++[4]) :
    ∃ P, R=12::16::P ∧
      Terminal16State (P++[4,10]) 7 ∧
      AlignedPaddedState K (P++[4]) 1 1 0 7 2 0 ∧
      paddedScan (aligned K 1 1) 0 0
        (7+exitCarry (aligned K 1 1).reverse 0) 2=P++[4] := by
  have hK : bounded K := fun a ha => hMap.source_bounded a
    (List.mem_cons_of_mem 18 (List.mem_cons_of_mem 13 ha))
  let G := aligned K 1 1
  have hThirteenReverse : exitCarry (13::K).reverse 1=1 := by
    rw [List.reverse_cons,exit_append,hKReverse] <;> rfl
  have hThirteenForm : aligned (13::K) 1 1=7::G := by
    simp only [aligned_cons,hKReverse,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,G]
  have hForm : aligned (18::13::K) 1 1=18::7::G := by
    rw [aligned_cons,hThirteenReverse]
    simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using congrArg (fun A : List Nat => 18::A) hThirteenForm
  have hG : bounded G := fun a ha => hMap.image_bounded a
    (by rw [hForm]; exact List.mem_cons_of_mem 18 (List.mem_cons_of_mem 7 ha))
  have hGBit : exitCarry G.reverse 0≤1 :=
    exit_bound G.reverse 0 (by decide)
      (fun a ha => hG a (List.mem_reverse.mp ha))
  have hSevenReverse : exitCarry (7::G).reverse 0=0 := by
    simp only [List.reverse_cons,exit_append,exitCarry]
    omega
  have hImageReverse : exitCarry (aligned (18::13::K) 1 1).reverse 0=1 := by
    rw [hForm,List.reverse_cons,exit_append,hSevenReverse] <;> rfl
  have hFirstPad : (18+exitCarry (7::G).reverse 0)%10=8 := by
    rw [hSevenReverse]
  have hSecondPad : (7+exitCarry G.reverse 0)%10=
      7+exitCarry G.reverse 0 := by omega
  have hFull : 12::16::paddedScan G 0 0
      (7+exitCarry G.reverse 0) 2=R++[4] := by
    have hh := hExact
    rw [hImageReverse,hForm] at hh
    simpa only [padded_scan_cons,hFirstPad,hSecondPad,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hh
  obtain ⟨P,hWord,hTail⟩ :
      ∃ P, R=12::16::P ∧
        paddedScan G 0 0 (7+exitCarry G.reverse 0) 2=P++[4] := by
    cases R with
    | nil =>
      have hh := congrArg (fun A : List Nat => A.headD 0) hFull
      simp only [List.nil_append,List.headD_cons] at hh
      omega
    | cons r T =>
      change 12::16::paddedScan G 0 0 (7+exitCarry G.reverse 0) 2=
        r::(T++[4]) at hFull
      have hFirst : 12=r := (List.cons.inj hFull).1
      have hRest : 16::paddedScan G 0 0 (7+exitCarry G.reverse 0) 2=T++[4] :=
        (List.cons.inj hFull).2
      cases T with
      | nil =>
        have hh := congrArg (fun A : List Nat => A.headD 0) hRest
        simp only [List.nil_append,List.headD_cons] at hh
        omega
      | cons t P =>
        change 16::paddedScan G 0 0 (7+exitCarry G.reverse 0) 2=
          t::(P++[4]) at hRest
        have hSecond : 16=t := (List.cons.inj hRest).1
        exact ⟨P,by simp only [←hFirst,←hSecond],(List.cons.inj hRest).2⟩
  have hEmbedded := padded_terminal16_state
    (aligned (18::13::K) 1 1) (R++[4]) 1 0
    (2+exitCarry (aligned (18::13::K) 1 1).reverse 0) 2 3
    hMap.image_bounded (by decide) (by decide) (by decide)
    (by omega) hExact.symm
  have hStateR : Terminal16State (R++[4,10]) 3 := by
    simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,List.nil_append]
      using hEmbedded
  have hStateFirst : Terminal16State (16::(P++[4,10])) 9 :=
    terminal16_normal_step (16::(P++[4,10])) 3 12
      (by simpa only [hWord,List.cons_append] using hStateR) (by decide) (by decide)
  have hStateP : Terminal16State (P++[4,10]) 7 :=
    terminal16_normal_step (P++[4,10]) 9 16 hStateFirst (by decide) (by decide)
  have hFrame : AlignedPaddedState K (P++[4]) 1 1 0 7 2 0 :=
    { source_bounded := hK
      image_bounded := hG
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hKReverse
      source_reverse_bit := by decide
      scan := ⟨0,7+exitCarry G.reverse 0,by decide,
        by dsimp only [G]; omega,hTail⟩ }
  exact ⟨P,hWord,hStateP,hFrame,hTail⟩

#print axioms phase18_eighteen_thirteen_complete_cut
end B581U9PhaseEighteenResidualCut
end UniformCapLeftTailDynamics

import P196.UniformCapLeftTailDynamics.RootEightB581Row107PhaseEightFourThirteenBoundary

/-! The Q9 head0/head4 alternatives determine the SAME phase8 source head.
The original zero-pad map has source0/image1 ports and is used literally;
a natural aligned balance is introduced only after the actual first cell.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open B581Row107PhaseEightFourThirteenBoundary
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107PhaseEightFourThirteenNext

theorem phase8_four_thirteen_zero_four_step
    (Z A : List Nat) (y : Nat) (hy : y=0 ∨ y=4)
    (hResidual : PhaseEightFourThirteenResidual Z (y::A)) :
    ∃ x T, Z=x::T ∧ ((y=0 ∧ x=4) ∨ (y=4 ∧ x=6)) ∧
      Terminal16State (T++[10]) (x-2) ∧
      AlignedPaddedState T (A++[16]) 0 0 0 (y+1) 8 1 ∧
      paddedScan (aligned T 0 0) 1 0
        (y+exitCarry (aligned T 0 0).reverse 0) 8=A++[16] := by
  cases Z with
  | nil =>
    have hh := congrArg List.length hResidual.complete_scan
    simp only [padded_scan_length,aligned_length,List.length_nil,
      List.length_cons,List.length_append] at hh
    omega
  | cons x T =>
    have hT : bounded T := fun z hz =>
      hResidual.source_bounded z (List.mem_cons_of_mem x hz)
    let s := exitCarry T.reverse 0
    have hs : s≤1 := exit_bound T.reverse 0 (by decide)
      (fun z hz => hT z (List.mem_reverse.mp hz))
    have hSourceCell : (x+s)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,s]
        using hResidual.source_reverse_zero
    let g := (x+1)%10+(x+s)%10
    let G := aligned T ((x+1)/10) 0
    have hForm : aligned (x::T) 1 0=g::G := by
      simp only [aligned_cons,g,G,s]
    have hgBound : g≤18 := hResidual.image_bounded g
      (by rw [hForm]; exact List.mem_cons_self)
    have hG : bounded G := fun z hz => hResidual.image_bounded z
      (by rw [hForm]; exact List.mem_cons_of_mem g hz)
    let u := exitCarry G.reverse 0
    have hu : u≤1 := exit_bound G.reverse 0 (by decide)
      (fun z hz => hG z (List.mem_reverse.mp hz))
    have hImageCell : (g+u)/10=1 := by
      simpa only [hForm,List.reverse_cons,exit_append,exitCarry,u]
        using hResidual.image_reverse_one
    have hHead : g%10=y := by
      have hh := congrArg (fun W : List Nat => W.headD 0) hResidual.complete_scan
      simpa only [hForm,padded_scan_cons,List.cons_append,List.headD_cons,
        Nat.add_zero] using hh
    have hgDef : g=(x+1)%10+(x+s)%10 := rfl
    have hCases : (y=0 ∧ x=4 ∧ s=1) ∨ (y=4 ∧ x=6 ∧ s=1) := by
      rcases hy with hyZero | hyFour
      · left
        refine ⟨hyZero,?_,?_⟩ <;> omega
      · right
        refine ⟨hyFour,?_,?_⟩ <;> omega
    have hShapeCases : (y=0 ∧ x=4) ∨ (y=4 ∧ x=6) := by
      rcases hCases with ⟨h0,h4,hs1⟩ | ⟨h4,h6,hs1⟩
      · exact Or.inl ⟨h0,h4⟩
      · exact Or.inr ⟨h4,h6⟩
    have hsOne : s=1 := by omega
    have hSourceLow : (x+1)/10=0 := by omega
    have hForward : g/10=1 := by omega
    have hPad : (g+u)%10=y+u := by omega
    have hTState : Terminal16State (T++[10]) (x-2) :=
      terminal16_normal_step (T++[10]) 2 x
        (by simpa only [List.cons_append] using hResidual.terminal_two)
        (by omega) (by omega)
    have hGWord : G=aligned T 0 0 := by
      dsimp only [G]
      rw [hSourceLow]
    have hTImage : bounded (aligned T 0 0) := by
      simpa only [hGWord] using hG
    have hPadExact : (g+exitCarry G.reverse 0)%10=
        y+exitCarry G.reverse 0 := hPad
    have hNextG : paddedScan G 1 0
        (y+exitCarry G.reverse 0) 8=A++[16] := by
      have hh := congrArg List.tail hResidual.complete_scan
      simpa only [hForm,padded_scan_cons,List.cons_append,List.tail_cons,
        Nat.add_zero,hForward,hPadExact] using hh
    have hNext : paddedScan (aligned T 0 0) 1 0
        (y+exitCarry (aligned T 0 0).reverse 0) 8=A++[16] := by
      simpa only [hGWord] using hNextG
    have hNextState : AlignedPaddedState T (A++[16]) 0 0 0 (y+1) 8 1 :=
      { source_bounded := hT
        image_bounded := hTImage
        low_bit := by decide
        high_bit := by decide
        reflected_bit := by decide
        source_reverse := hsOne
        source_reverse_bit := by decide
        scan := ⟨1,y+exitCarry (aligned T 0 0).reverse 0,by decide,by omega,hNext⟩ }
    exact ⟨x,T,rfl,hShapeCases,hTState,hNextState,hNext⟩

end B581Row107PhaseEightFourThirteenNext
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.B581Row107PhaseEightFourThirteenNext.phase8_four_thirteen_zero_four_step

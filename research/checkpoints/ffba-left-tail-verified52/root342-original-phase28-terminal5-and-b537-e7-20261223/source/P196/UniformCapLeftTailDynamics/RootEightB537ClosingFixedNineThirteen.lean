import P196.UniformCapLeftTailDynamics.RootEightTerminalSixteenDeficitStep

/-! The SAME closing fixed9/image0 map with target13 forces its
source cell1. The actual deficit is transported by the existing
deficit supplier, retaining the literal terminal[10,13] suffix.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates TerminalSixteenDeficitStep
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537ClosingFixedNineThirteen

def ClosingThirteenTail (K S : List Nat) : Prop :=
  ∃ L, K=1::L ∧ Terminal16State (L++[10,13]) 10 ∧
    AlignedPaddedState L S 0 1 0 4 2 1 ∧
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned L 0 1) 0 0
      (4+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned L 0 1).reverse 0) 2=S

theorem closing_fixed_nine_thirteen_cut
    (K S : List Nat)
    (hK : bounded K)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned K 1 1))
    (hKr : exitCarry K.reverse 1=0)
    (hTerminal : Terminal16State (K++[10,13]) 2)
    (hImageZero : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned K 1 1).reverse 0=0)
    (hMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned K 1 1)
      0 0 9 2=13::S) :
    ClosingThirteenTail K S := by
  have hSne : S≠[] := by
    intro hn
    have hh := congrArg List.length hMap
    rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length]
      at hh
    simp only [hn,List.length_cons,List.length_nil] at hh
    have hLength : K.length=0 := by omega
    have hNil : K=[] := List.length_eq_zero.mp hLength
    simp only [hNil,List.reverse_nil,exitCarry] at hKr
  have hStart : AlignedPaddedState K (13::S) 1 1 0 9 2 0 :=
    { source_bounded := hK
      image_bounded := hImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hKr
      source_reverse_bit := by decide
      scan := ⟨0,9,by decide,by simpa only [hImageZero,Nat.add_zero],hMap⟩ }
  obtain ⟨x,L,s,k,hWord,hx,hs,hk,hCell,hAfter⟩ :=
    aligned_padded_normal_step K S 1 1 0 9 2 0 4
      hStart hSne (by decide) (by decide)
  have hSmall : x≤6 := by omega
  have hLow : (x+1)/10=0 := by omega
  let g := (x+1)%10+(x+s)%10
  let G := N152CarrySeparation.NeutralRunInverse.aligned L 0 1
  have hAlign : N152CarrySeparation.NeutralRunInverse.aligned K 1 1=g::G := by
    simp only [hWord,aligned_cons,hAfter.source_reverse,hLow,g,G]
  let u := exitCarry G.reverse 0
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun z hz => hAfter.image_bounded z (List.mem_reverse.mp hz))
  have hImageCell : (g+u)/10=0 := by
    simpa only [hAlign,List.reverse_cons,exit_append,exitCarry,u] using hImageZero
  have hValues : x=1 ∧ s=1 ∧ g=4 := by
    dsimp only [g] at hImageCell ⊢
    omega
  have hKWord : K=1::L := by rw [hWord,hValues.1]
  have hLiteral : Terminal16State (1::(L++[10,13])) 2 := by
    simpa only [hKWord,List.cons_append] using hTerminal
  have hLTerminal : Terminal16State (L++[10,13]) 10 :=
    terminal16_deficit_step (L++[10,13]) 2 (by decide) hLiteral
  have hLAfter : AlignedPaddedState L S 0 1 0 4 2 1 := by
    simpa only [hValues.2.1] using hAfter
  have hForward : g/10=0 := by omega
  have hPad : (g+u)%10=4+u := by omega
  have hTail : paddedScan G (g/10) 0 ((g+u)%10) 2=S := by
    have hh := congrArg List.tail hMap
    rw [hAlign,padded_scan_cons] at hh
    simpa only [Nat.add_zero,List.tail_cons,u] using hh
  have hLMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned L 0 1) 0 0
      (4+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned L 0 1).reverse 0) 2=S := by
    rw [hForward,hPad] at hTail
    simpa only [G,u] using hTail
  exact ⟨L,hKWord,hLTerminal,hLAfter,hLMap⟩

#print axioms closing_fixed_nine_thirteen_cut
end B537ClosingFixedNineThirteen
end UniformCapLeftTailDynamics

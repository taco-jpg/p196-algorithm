import P196.UniformCapLeftTailDynamics.RootEightAlignedPaddedTenBoundary

/-! The state4 source of a complete reflected excess15 map.
The existing accepted exceptional-cell theorem supplies the image head9
and the complete outer0/pad0 tail. This specialization retains the same
source, arbitrary suffix, actual reverse outlet, and both whole maps.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates AlignedPaddedTenBoundary
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PaddedFifteenZeroTail

private theorem zero_source_nine_image (x s : Nat)
    (hx : x≤18) (hs : s≤1) (hr : (x+s)/10=0)
    (hg : (x+1)%10+(x+s)%10=9) :
    s=0 ∧ (x=4 ∨ x=9) := by
  have hx9 : x≤9 := by omega
  by_cases hn : x=9
  · have hs0 : s=0 := by omega
    exact ⟨hs0,Or.inr hn⟩
  · have hx8 : x≤8 := by omega
    have hm1 : (x+1)%10=x+1 := Nat.mod_eq_of_lt (by omega)
    have hm2 : (x+s)%10=x+s := Nat.mod_eq_of_lt (by omega)
    rw [hm1,hm2] at hg
    have hs0 : s=0 := by omega
    exact ⟨hs0,Or.inl (by omega)⟩

structure FifteenZeroTailData
    (X Y suffix : List Nat) (t x : Nat) (T : List Nat) : Prop where
  source_bounded : bounded X
  image_bounded : bounded (aligned X 1 1)
  source_state : Terminal16State (X++suffix) 4
  source_reverse : exitCarry X.reverse 1=0
  target_nonempty : Y≠[]
  full_map : paddedScan (aligned X 1 1) 0 0
    (5+exitCarry (aligned X 1 1).reverse 0) t=15::Y
  source_word : X=x::T
  head_cases : x=4 ∨ x=9
  tail_bounded : bounded T
  tail_nonempty : T≠[]
  tail_reverse : exitCarry T.reverse 1=0
  tail_forward : exitCarry T ((x+1)/10)=exitCarry X 1
  tail_state : Terminal16State (T++suffix) (x-4)
  full_image : aligned X 1 1=9::aligned T ((x+1)/10) 1
  image_tail_bounded : bounded (aligned T ((x+1)/10) 1)
  image_tail_reverse : exitCarry (aligned T ((x+1)/10) 1).reverse 0=1
  full_tail_map : paddedScan (aligned T ((x+1)/10) 1) 0 0 0 t=Y

theorem state_four_excess_fifteen_zero_tail
    (X Y suffix : List Nat) (t : Nat)
    (hX : bounded X) (hImage : bounded (aligned X 1 1))
    (hState : Terminal16State (X++suffix) 4)
    (hReverse : exitCarry X.reverse 1=0) (hY : Y≠[])
    (hMap : paddedScan (aligned X 1 1) 0 0
      (5+exitCarry (aligned X 1 1).reverse 0) t=15::Y) :
    ∃ x T, FifteenZeroTailData X Y suffix t x T := by
  have hAligned : AlignedPaddedState X ((5+10)::Y) 1 1 0 5 t 0 := by
    refine
      { source_bounded := hX
        image_bounded := hImage
        low_bit := by decide
        high_bit := by decide
        reflected_bit := by decide
        source_reverse := hReverse
        source_reverse_bit := by decide
        scan := ?_ }
    exact ⟨0,5+exitCarry (aligned X 1 1).reverse 0,by decide,by omega,hMap⟩
  obtain ⟨x,T,s,hWord,hx,hs,hT,hsId,hQuot,hHead,hG,hGout,hCut⟩ :=
    aligned_padded_ten_step X Y 1 1 0 5 t 0 hAligned hY
  have hRows := zero_source_nine_image x s hx hs hQuot hHead
  have hTailReverse : exitCarry T.reverse 1=0 := hsId.trans hRows.1
  have hTailState : Terminal16State (T++suffix) (x-4) := by
    apply terminal16_normal_step (T++suffix) 4 x
    · simpa only [hWord,List.cons_append] using hState
    · rcases hRows.2 with h4|h9 <;> omega
    · rcases hRows.2 with h4|h9 <;> omega
  have hFullImage : aligned X 1 1=9::aligned T ((x+1)/10) 1 := by
    rw [hWord,aligned_cons,hsId,hHead]
  have hTailNe : T≠[] := by
    intro hn
    have hBad : (0:Nat)=1 := by
      simpa only [hn,N152CarrySeparation.NeutralRunInverse.aligned,
        digits,List.reverse_nil,List.zipWith_nil_left,exitCarry] using hGout
    exact (by decide : ¬((0:Nat)=1)) hBad
  refine ⟨x,T,{
    source_bounded := hX
    image_bounded := hImage
    source_state := hState
    source_reverse := hReverse
    target_nonempty := hY
    full_map := hMap
    source_word := hWord
    head_cases := hRows.2
    tail_bounded := hT
    tail_nonempty := hTailNe
    tail_reverse := hTailReverse
    tail_forward := ?_
    tail_state := hTailState
    full_image := hFullImage
    image_tail_bounded := hG
    image_tail_reverse := hGout
    full_tail_map := hCut }⟩
  simp only [hWord,exitCarry]

#print axioms state_four_excess_fifteen_zero_tail
end PaddedFifteenZeroTail
end UniformCapLeftTailDynamics

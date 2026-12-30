import P196.UniformCapLeftTailDynamics.RootEightB537OpeningFifteenLargeNext

/-! Exclude the positive terminal9 source family at opening targets
16,14,10 and16,14,14. Normal cells preserve the same literal[10,13]
boundary throughout. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates B537OpeningFifteenLargeNext
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537OpeningSixteenFourteenExclusion

theorem opening_positive_nine_sixteen_fourteen_small_impossible
    (X R : List Nat) (z : Nat) (hz : z=10 ∨ z=14) (hR : R≠[])
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 0 1))
    (hReverse : exitCarry X.reverse 1=1)
    (hTerminal : Terminal16State (X++[10,13]) 9)
    (hMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned X 0 1) 1 0
      (8+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned X 0 1).reverse 0) 2=
        16::14::z::R) : False := by
  have hStart : AlignedPaddedState X (16::14::z::R) 0 1 0 9 2 1 :=
    { source_bounded := hX
      image_bounded := hImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hReverse
      source_reverse_bit := by decide
      scan := ⟨1,8+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 0 1).reverse 0,
        by decide,by omega,hMap⟩ }
  obtain ⟨x,T,s,k,hShape,_,hs,hk,hCell,hAfter⟩ :=
    aligned_padded_normal_step X (14::z::R) 0 1 0 9 2 1 7 hStart
      (by intro he; cases he) (by decide) (by decide)
  have hCases : (x=13 ∧ s=1) ∨ (x=18 ∧ s=0) := by omega
  rcases hCases with ⟨hxThirteen,hsOne⟩ | ⟨hxEighteen,hsZero⟩
  · have hLiteral : Terminal16State (13::(T++[10,13])) 9 := by
      simpa only [hShape,hxThirteen,List.cons_append] using hTerminal
    have hTTerminal : Terminal16State (T++[10,13]) 4 :=
      terminal16_normal_step (T++[10,13]) 9 13 hLiteral (by decide) (by decide)
    have hTState : AlignedPaddedState T (14::z::R) 1 1 0 7 2 1 := by
      simpa only [hsOne] using hAfter
    obtain ⟨y,U,t,k2,hShape2,_,ht,hk2,hCell2,hAfter2⟩ :=
      aligned_padded_normal_step T (z::R) 1 1 0 7 2 1 7 hTState
        (by intro he; cases he) (by decide) (by decide)
    have hUpper : y≤14 := by
      have hh := (terminal16_head_bounds (T++[10,13]) 4 hTTerminal).2
      simpa only [hShape2,List.cons_append,List.headD_cons] using hh
    have hyThirteen : y=13 := by omega
    have htZero : t=0 := by omega
    have hThirteen : Terminal16State (13::(U++[10,13])) 4 := by
      simpa only [hShape2,hyThirteen,List.cons_append] using hTTerminal
    have hUTerminal : Terminal16State (U++[10,13]) 9 :=
      terminal16_normal_step (U++[10,13]) 4 13 hThirteen (by decide) (by decide)
    have hUState : AlignedPaddedState U (z::R) 1 1 0 7 2 0 := by
      simpa only [htZero] using hAfter2
    rcases hz with rfl | rfl
    · obtain ⟨a,V,v,k3,hShape3,_,hv,hk3,hCell3,hAfter3⟩ :=
        aligned_padded_normal_step U R 1 1 0 7 2 0 3 hUState hR
          (by decide) (by decide)
      have hLower : 9≤a+1 := by
        have hh := (terminal16_head_bounds (U++[10,13]) 9 hUTerminal).1
        simpa only [hShape3,List.cons_append,List.headD_cons] using hh
      omega
    · obtain ⟨a,V,v,k3,hShape3,_,hv,hk3,hCell3,hAfter3⟩ :=
        aligned_padded_normal_step U R 1 1 0 7 2 0 7 hUState hR
          (by decide) (by decide)
      have hLower : 9≤a+1 := by
        have hh := (terminal16_head_bounds (U++[10,13]) 9 hUTerminal).1
        simpa only [hShape3,List.cons_append,List.headD_cons] using hh
      omega
  · have hLiteral : Terminal16State (18::(T++[10,13])) 9 := by
      simpa only [hShape,hxEighteen,List.cons_append] using hTerminal
    have hTTerminal : Terminal16State (T++[10,13]) 9 :=
      terminal16_normal_step (T++[10,13]) 9 18 hLiteral (by decide) (by decide)
    have hTState : AlignedPaddedState T (14::z::R) 1 1 0 7 2 0 := by
      simpa only [hsZero] using hAfter
    obtain ⟨y,U,t,k2,hShape2,_,ht,hk2,hCell2,hAfter2⟩ :=
      aligned_padded_normal_step T (z::R) 1 1 0 7 2 0 7 hTState
        (by intro he; cases he) (by decide) (by decide)
    have hLower : 9≤y+1 := by
      have hh := (terminal16_head_bounds (T++[10,13]) 9 hTTerminal).1
      simpa only [hShape2,List.cons_append,List.headD_cons] using hh
    omega

def OpeningFifteenSixteenCases (X R : List Nat) (z : Nat) : Prop :=
  ∃ C, bounded C ∧
    bounded (N152CarrySeparation.NeutralRunInverse.aligned C 0 1) ∧
    ((X=4::6::13::9::3::C ∧ exitCarry C.reverse 1=0 ∧
      Terminal16State (C++[10,13]) 4 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned C 0 1) 0 0
        (7+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned C 0 1).reverse 0) 2=14::z::R) ∨
     (X=8::12::7::9::8::C ∧ exitCarry C.reverse 1=0 ∧
      Terminal16State (C++[10,13]) 1 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned C 0 1) 1 0
        (6+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned C 0 1).reverse 0) 2=14::z::R))

theorem opening_fifteen_sixteen_filter
    (X R : List Nat) (z : Nat) (hz : z=10 ∨ z=14) (hR : R≠[])
    (hCover : OpeningFifteenLargeNextCases X (14::z::R) 16) :
    OpeningFifteenSixteenCases X R z := by
  obtain ⟨C,hC,hCImage,hCases⟩ := hCover
  rcases hCases with hFirst | hSecond | hThird
  · obtain ⟨y,hPair,hWord,hCr,hCTerminal,hMap⟩ := hFirst
    have hyThree : y=3 := by
      rcases hPair with hPair | hPair <;> omega
    have hWord' : X=4::6::13::9::3::C := by simpa only [hyThree] using hWord
    have hTerminal' : Terminal16State (C++[10,13]) 4 := by
      simpa only [hyThree,Nat.reduceAdd] using hCTerminal
    have hMap' : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned C 0 1) 0 0
        (7+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned C 0 1).reverse 0) 2=14::z::R := by
      simpa only [hyThree,Nat.reduceMul,Nat.reduceAdd] using hMap
    exact ⟨C,hC,hCImage,Or.inl ⟨hWord',hCr,hTerminal',hMap'⟩⟩
  · obtain ⟨hWord,hCr,hCTerminal,hMap⟩ := hSecond
    exact False.elim (opening_positive_nine_sixteen_fourteen_small_impossible
      C R z hz hR hC hCImage hCr hCTerminal hMap)
  · obtain ⟨_,hWord,hCr,hCTerminal,hMap⟩ := hThird
    exact ⟨C,hC,hCImage,Or.inr ⟨hWord,hCr,hCTerminal,hMap⟩⟩

#print axioms opening_positive_nine_sixteen_fourteen_small_impossible
#print axioms opening_fifteen_sixteen_filter
end B537OpeningSixteenFourteenExclusion
end UniformCapLeftTailDynamics

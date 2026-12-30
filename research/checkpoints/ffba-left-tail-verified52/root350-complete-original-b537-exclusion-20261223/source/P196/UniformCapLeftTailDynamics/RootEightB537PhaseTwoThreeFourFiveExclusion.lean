import P196.UniformCapLeftTailDynamics.RootEightB537RawTwentySixSevenSevenEarlierSameWord

/-! The physical terminal3/source-zero phase2 tail cannot produce
4,5,3 or4,5,7. The positive earlier-phase branch retains its full
phase4 residual record. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open B537PhaseFourSevenSevenContinuations
open B537RawTwentySixSevenSevenEarlierSameWord
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537PhaseTwoThreeFourFiveExclusion

theorem phase2_three_zero_four_five_next_impossible
    (A R : List Nat) (d : Nat) (hd : d=3 ∨ d=7) (hR : R≠[])
    (hA : bounded A)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned A 1 0))
    (hReverse : exitCarry A.reverse 0=0)
    (hTerminal : Terminal16State (A++[10]) 3)
    (hMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 1 0) 0 0
      (1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned A 1 0).reverse 0) 8=
        4::5::d::R) : False := by
  have hStart : AlignedPaddedState A (4::5::d::R) 1 0 0 1 8 0 :=
    { source_bounded := hA
      image_bounded := hImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hReverse
      source_reverse_bit := by decide
      scan := ⟨0,1+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned A 1 0).reverse 0,
        by decide,by omega,hMap⟩ }
  obtain ⟨a,T,s,k,hShape,_,hs,hk,hCell,hAfter⟩ :=
    aligned_padded_normal_step A (5::d::R) 1 0 0 1 8 0 3 hStart
      (by intro he; cases he) (by decide) (by decide)
  have hLower : 3≤a+1 := by
    have hh := (terminal16_head_bounds (A++[10]) 3 hTerminal).1
    simpa only [hShape,List.cons_append,List.headD_cons] using hh
  have haFive : a=5 := by omega
  have hsOne : s=1 := by omega
  have hFive : Terminal16State (5::(T++[10])) 3 := by
    simpa only [hShape,haFive,List.cons_append] using hTerminal
  have hTTerminal : Terminal16State (T++[10]) 2 :=
    terminal16_normal_step (T++[10]) 3 5 hFive (by decide) (by decide)
  have hTState : AlignedPaddedState T (5::d::R) 0 0 0 3 8 1 := by
    simpa only [hsOne] using hAfter
  obtain ⟨t,U,v,k2,hShape2,_,hv,hk2,hCell2,hAfter2⟩ :=
    aligned_padded_normal_step T (d::R) 0 0 0 3 8 1 2 hTState
      (by intro he; cases he) (by decide) (by decide)
  have hUpper : t≤12 := by
    have hh := (terminal16_head_bounds (T++[10]) 2 hTTerminal).2
    simpa only [hShape2,List.cons_append,List.headD_cons] using hh
  have htEleven : t=11 := by omega
  have hvZero : v=0 := by omega
  have hEleven : Terminal16State (11::(U++[10])) 2 := by
    simpa only [hShape2,htEleven,List.cons_append] using hTTerminal
  have hUTerminal : Terminal16State (U++[10]) 9 :=
    terminal16_normal_step (U++[10]) 2 11 hEleven (by decide) (by decide)
  have hUState : AlignedPaddedState U (d::R) 1 0 0 2 8 0 := by
    simpa only [hvZero] using hAfter2
  rcases hd with rfl | rfl
  · obtain ⟨u,V,w,k3,hShape3,_,hw,hk3,hCell3,hAfter3⟩ :=
      aligned_padded_normal_step U R 1 0 0 2 8 0 1 hUState hR
        (by decide) (by decide)
    have hLower2 : 9≤u+1 := by
      have hh := (terminal16_head_bounds (U++[10]) 9 hUTerminal).1
      simpa only [hShape3,List.cons_append,List.headD_cons] using hh
    omega
  · obtain ⟨u,V,w,k3,hShape3,_,hw,hk3,hCell3,hAfter3⟩ :=
      aligned_padded_normal_step U R 1 0 0 2 8 0 5 hUState hR
        (by decide) (by decide)
    have hLower2 : 9≤u+1 := by
      have hh := (terminal16_head_bounds (U++[10]) 9 hUTerminal).1
      simpa only [hShape3,List.cons_append,List.headD_cons] using hh
    omega

def SevenSevenPositiveEarlierData (Q : Nat → List Nat) : Prop :=
  ∃ U, Q 3=10::12::8::5::8::6::2::8::10::U ∧
    PositiveThreeSevenSevenCases U ((Q 5).drop 11++[10])

theorem phase2_three_zero_earlier_positive
    (Q : Nat → List Nat) (A : List Nat)
    (hEarlier : SevenSevenEarlierData Q)
    (hA : bounded A)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned A 1 0))
    (hReverse : exitCarry A.reverse 0=0)
    (hTerminal : Terminal16State (A++[10]) 3)
    (hMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 1 0) 0 0
      (1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned A 1 0).reverse 0) 8=
        (Q 3).drop 7++[16]) : SevenSevenPositiveEarlierData Q := by
  obtain ⟨X,U,hQWord,hCases⟩ := hEarlier
  rcases hCases with ⟨hXWord,hZero⟩ | ⟨hXWord,hPositive⟩
  · obtain ⟨C,hC,hForms⟩ := hZero
    have hNext : ∃ d e, (d=3 ∨ d=7) ∧ U=d::e::C := by
      rcases hForms with hFirst | hSecond | hThird | hFourth
      · exact ⟨3,0,Or.inl rfl,hFirst.1⟩
      · exact ⟨3,5,Or.inl rfl,hSecond.1⟩
      · exact ⟨7,10,Or.inr rfl,hThird.1⟩
      · exact ⟨7,15,Or.inr rfl,hFourth.1⟩
    obtain ⟨d,e,hd,hUWord⟩ := hNext
    have hPhysical : Q 3=10::12::8::5::8::6::2::4::5::d::e::C := by
      rw [hQWord,hXWord,hUWord]
    have hTarget : (Q 3).drop 7++[16]=4::5::d::e::(C++[16]) := by
      simp only [hPhysical,List.drop_succ_cons,List.drop_zero,List.cons_append]
    exact False.elim (phase2_three_zero_four_five_next_impossible
      A (e::(C++[16])) d hd (by intro he; cases he) hA hImage hReverse
      hTerminal (hMap.trans hTarget))
  · have hPhysical : Q 3=10::12::8::5::8::6::2::8::10::U := by
      rw [hQWord,hXWord]
    exact ⟨U,hPhysical,hPositive⟩

#print axioms phase2_three_zero_four_five_next_impossible
#print axioms phase2_three_zero_earlier_positive
end B537PhaseTwoThreeFourFiveExclusion
end UniformCapLeftTailDynamics

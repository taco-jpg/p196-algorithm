import P196.UniformCapLeftTailDynamics.RootEightB537PhaseFourEightTenThree

/-! The remaining raw26 second3 target8,10,5 has two complete
phase4 source continuations. The earlier source interface is reused;
the source terminal state has no appended suffix.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates B537PhaseFourEightTenThree
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537PhaseFourEightTenFive

def EightTenFiveResidual (X R : List Nat) : Prop :=
  ∃ A, bounded A ∧ bounded (aligned A 0 1) ∧
    ((X=8::6::1::A ∧ exitCarry A.reverse 1=0 ∧ Terminal16State A 0 ∧
      AlignedPaddedState A R 0 1 1 2 4 0 ∧
      paddedScan (aligned A 0 1) 0 1
        (2+exitCarry (aligned A 0 1).reverse 1) 4=R) ∨
     (X=8::6::5::A ∧ exitCarry A.reverse 1=1 ∧ Terminal16State A 4 ∧
      AlignedPaddedState A R 0 1 1 2 4 1 ∧
      paddedScan (aligned A 0 1) 1 1
        (1+exitCarry (aligned A 0 1).reverse 1) 4=R))

theorem phase4_eight_ten_five_complete_cut
    (X R : List Nat) (hR : R≠[])
    (hX : bounded X) (hImage : bounded (aligned X 0 1))
    (hReverse : exitCarry X.reverse 1=0)
    (hTerminal : Terminal16State X 3)
    (hMap : paddedScan (aligned X 0 1) 1 1
      (exitCarry (aligned X 0 1).reverse 1) 4=8::10::5::R) :
    EightTenFiveResidual X R := by
  obtain ⟨D,hXWord,hD,hDImage,hDReverse,hDState,hDMap⟩ :=
    phase4_eight_ten_two X (5::R) (by simp)
      hX hImage hReverse hTerminal hMap
  have hFrame : AlignedPaddedState D (5::R) 0 1 1 3 4 0 :=
    { source_bounded := hD
      image_bounded := hDImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hDReverse
      source_reverse_bit := by decide
      scan := ⟨1,2+exitCarry (aligned D 0 1).reverse 1,
        by decide,by omega,hDMap⟩ }
  obtain ⟨x,A,s,k,hDWord,hx,hs,hk,hCell,hAfter⟩ :=
    aligned_padded_normal_step D R 0 1 1 3 4 0 2
      hFrame hR (by decide) (by decide)
  have hCases : (x=1 ∧ s=0) ∨ (x=5 ∧ s=1) := by omega
  let G := aligned A 0 1
  have hG : bounded G := hAfter.image_bounded
  let u := exitCarry G.reverse 1
  have hu : u≤1 := exit_bound G.reverse 1 (by decide)
    (fun z hz => hG z (List.mem_reverse.mp hz))
  refine ⟨A,hAfter.source_bounded,hG,?_⟩
  rcases hCases with ⟨hx1,hs0⟩|⟨hx5,hs1⟩
  · have hDOne : D=1::A := by simpa only [hx1] using hDWord
    have hAr : exitCarry A.reverse 1=0 := by
      simpa only [hs0] using hAfter.source_reverse
    have hOne : Terminal16State (1::A) 1 := by
      simpa only [hDOne] using hDState
    have hAState : Terminal16State A 0 :=
      terminal16_normal_step A 1 1 hOne (by decide) (by decide)
    have hAlign : aligned D 0 1=2::G := by
      simp only [hDOne,aligned_cons,hAr,G,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hWholeReverse : exitCarry (2::G).reverse 1=0 := by
      simp only [List.reverse_cons,exit_append,exitCarry]
      change (2+u)/10=0
      omega
    have hMod : (2+u)%10=2+u := by omega
    have hFull : 5::paddedScan G 0 1 (2+u) 4=5::R := by
      have hh := hDMap
      rw [hAlign,hWholeReverse] at hh
      simpa only [padded_scan_cons,u,hMod,Nat.reduceAdd,Nat.reduceDiv,
        Nat.reduceMod,Nat.add_zero] using hh
    have hWord : X=8::6::1::A := by
      simpa only [hDOne] using hXWord
    exact Or.inl ⟨hWord,hAr,hAState,
      by simpa only [hs0] using hAfter,(List.cons.inj hFull).2⟩
  · have hDFive : D=5::A := by simpa only [hx5] using hDWord
    have hAr : exitCarry A.reverse 1=1 := by
      simpa only [hs1] using hAfter.source_reverse
    have hFive : Terminal16State (5::A) 1 := by
      simpa only [hDFive] using hDState
    have hAState : Terminal16State A 4 :=
      terminal16_normal_step A 1 5 hFive (by decide) (by decide)
    have hAlign : aligned D 0 1=11::G := by
      simp only [hDFive,aligned_cons,hAr,G,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hWholeReverse : exitCarry (11::G).reverse 1=1 := by
      simp only [List.reverse_cons,exit_append,exitCarry]
      change (11+u)/10=1
      omega
    have hMod : (11+u)%10=1+u := by omega
    have hFull : 5::paddedScan G 1 1 (1+u) 4=5::R := by
      have hh := hDMap
      rw [hAlign,hWholeReverse] at hh
      simpa only [padded_scan_cons,u,hMod,Nat.reduceAdd,Nat.reduceDiv,
        Nat.reduceMod] using hh
    have hWord : X=8::6::5::A := by
      simpa only [hDFive] using hXWord
    exact Or.inr ⟨hWord,hAr,hAState,
      by simpa only [hs1] using hAfter,(List.cons.inj hFull).2⟩

#print axioms phase4_eight_ten_five_complete_cut
end B537PhaseFourEightTenFive
end UniformCapLeftTailDynamics

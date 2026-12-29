import P196.UniformCapLeftTailDynamics.RootEightPhaseSeventeenTwentyFourHighSevenActual
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyFourHighSevenExclusion

/-! Actual SAME-Q attachment of the five complete-map exclusion.
The entire phase16/18 head7 predecessor remains the first conjunct.
The B witness is obtained once from that parent and is used in both
the existing phase16 cut and the raw five-stage exclusion.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseSixteenPrefix PhaseEighteenPrefix PhaseFifteenNineteenHead
open PhaseTwentyPrefix PhaseTwentyFourPrefix
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentySixTwentyEightHighThreePrefixRows
open PhaseTwentyTwentyFourHighSevenActual
open PhaseSeventeenTwentyFourHighSevenActual
open PhaseSixteenTwentyFourHighSevenExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseSixteenTwentyFourHighSevenActualExclusion

abbrev HighSevenFiveStageWholeParent (Q : Nat → List Nat) (R : List Nat) : Prop :=
    HighSevenPhase18Parent Q R ∧
      ∃ B, PhaseFifteenNineteenHeadTrace Q (Q 13) B ∧
        PhaseSixteenEighteenTrace Q B ∧
        PhaseEighteenTwentyTrace Q (Q 18) ∧
        bounded B ∧ B≠[] ∧ Q 15=11::B ∧
        exitCarry B 1=1 ∧ exitCarry B.reverse 1=1 ∧
        bounded (N152CarrySeparation.NeutralRunInverse.aligned B 1 1) ∧
        Q 16=N152CarrySeparation.NeutralRunInverse.aligned B 1 1++[14] ∧
        Q 17=phase16Prefix
          (N152CarrySeparation.NeutralRunInverse.aligned B 1 1) ∧
        bounded (Q 17) ∧ bounded (Q 18) ∧ Q 17≠[] ∧
        Q 18=N152CarrySeparation.NeutralRunInverse.aligned (Q 17) 1 1 ∧
        exitCarry (Q 17) 1=1 ∧ exitCarry (Q 17).reverse 1=0 ∧
        exitCarry (Q 17).tail.reverse 1=0 ∧
        ((Q 17).headD 0=4 ∨ (Q 17).headD 0=9) ∧
        (((Q 17).headD 0=4 ∧ B.headD 0=10 ∧ exitCarry B.tail.reverse 1=0) ∨
         ((Q 17).headD 0=4 ∧ B.headD 0=14 ∧ exitCarry B.tail.reverse 1=1) ∨
         ((Q 17).headD 0=9 ∧ B.headD 0=12 ∧ exitCarry B.tail.reverse 1=1)) ∧
        (Q 17).getLastD 0=10 ∧ exitCarry (Q 17).dropLast 1=1 ∧
        (paddedScan (Q 18) 0 0
          (3+exitCarry (Q 18).reverse 0) 2=Q 19++[4]) ∧
        (paddedScan
          (N152CarrySeparation.NeutralRunInverse.aligned (Q 17) 1 1) 0 0
          (3+exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned (Q 17) 1 1).reverse 0) 2=
          Q 19++[4])

theorem returning_high_three_head_seven_no_bad25
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (h29 : Q 29=highThreeTargetPrefix++R)
    (h7 : (Q 23).headD 0=7) :
    HighSevenFiveStageWholeParent Q R ∧ (Q 25).take 8≠bad25 := by
  have hParent : HighSevenFiveStageWholeParent Q R :=
    returning_high_three_head_seven_phase18_predecessor Q h R h29 h7
  refine ⟨hParent,?_⟩
  intro hBad
  let V := (Q 25).drop 8
  have h25 : Q 25=bad25++V := by
    have hb := (List.take_append_drop 8 (Q 25)).symm
    rw [hBad] at hb
    exact hb
  have hData := hParent
  rcases hData with
    ⟨hFive,B,_,_,_,hB,hBne,_,_,hBr,hGB,_,h17,hE,h18bound,_,h18word,
      _,hEr,_,hEheads,hRowsB,hElast,_,_,h18⟩
  have hFiveData := hFive
  rcases hFiveData with
    ⟨hWhole,_,_,d,W,_,_,hSr,hAr,hPr,h20,h22,_,_,_⟩
  have hEarly := hWhole.1.1
  have h19 : (Q 19).headD 0=13 := hEarly.2.2.1
  have h21 : (Q 21).headD 0=7 := hEarly.2.2.2.2
  have hEarlier := hEarly.2.1.2.1
  rcases hEarlier with ⟨hGS,_,hA,_,h22word,_,_,hGA,_,_,_⟩
  have h23 := hWhole.1.2.1
  rcases h23 with ⟨hP,_,_,_,_,h24word,hGP,h24old,_⟩
  have hS : bounded (Q 19) := by
    have hStep := h 19 (by decide)
    have hBound := hStep.1
    intro x hx
    exact hBound x (List.mem_append_left _ hx)
  have hGE : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 17) 1 1) := by
    simpa only [h18word] using h18bound
  have hGAraw : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 21) 0 1) := by
    simpa only [h22word] using hGA
  have hGPraw : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1) := by
    simpa only [h24word] using hGP
  have seed (X : List Nat) (a : Nat) (ha : 0<a)
      (hh : X.headD 0=a) : ∃ T, X=a::T := by
    cases X with
    | nil =>
      have hz : (0 : Nat)=a := by simpa only [List.headD_nil] using hh
      omega
    | cons x T =>
      have hx : x=a := by simpa only [List.headD_cons] using hh
      exact ⟨T,by rw [hx]⟩
  have hBheads : B.headD 0=10 ∨ B.headD 0=12 ∨ B.headD 0=14 := by
    rcases hRowsB with ⟨_,h10,_⟩|⟨_,h14,_⟩|⟨_,h12,_⟩
    · exact Or.inl h10
    · exact Or.inr (Or.inr h14)
    · exact Or.inr (Or.inl h12)
  have hSeedB : ∃ b T, (b=10 ∨ b=12 ∨ b=14) ∧ B=b::T := by
    obtain ⟨b,T,hBshape⟩ : ∃ b T, B=b::T := by
      cases B with
      | nil => exact False.elim (hBne rfl)
      | cons b T => exact ⟨b,T,rfl⟩
    exact ⟨b,T,by simpa only [hBshape,List.headD_cons] using hBheads,hBshape⟩
  have hSeedE : (∃ T, Q 17=4::T) ∨ (∃ T, Q 17=9::T) := by
    rcases hEheads with h4|h9
    · exact Or.inl (seed (Q 17) 4 (by decide) h4)
    · exact Or.inr (seed (Q 17) 9 (by decide) h9)
  have hSeedS : ∃ T, Q 19=13::T := seed (Q 19) 13 (by decide) h19
  have hSeedA : ∃ T, Q 21=7::T := seed (Q 21) 7 (by decide) h21
  have hSeedP : ∃ T, Q 23=7::T := seed (Q 23) 7 (by decide) h7
  have h16 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned B 1 1) 0 1
      (3+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned B 1 1).reverse 1) 4=Q 17 := by
    simpa only [phase16Prefix,paddedScan] using h17.symm
  have h20full : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 19) 1 0) 0 0
      (0+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (Q 19) 1 0).reverse 0) 8=
      Q 21++[16] := by
    simpa only [Nat.zero_add] using h20
  have h24 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1) 0 0
      (1+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1).reverse 0) 2=
      (bad25++V)++[4] := by
    simpa only [phase24Prefix,paddedScan,h24word,h25] using h24old
  exact complete_phase16_to24_bad_prefix_impossible
    B (Q 17) (Q 19) (Q 21) (Q 23) V
    hB hE hS hA hP hGB hGE hGS hGAraw hGPraw
    hBr hEr hSr hAr hPr hSeedB hSeedE hSeedS hSeedA hSeedP hElast
    h16 h18 h20full h22 h24

#print axioms returning_high_three_head_seven_no_bad25
end PhaseSixteenTwentyFourHighSevenActualExclusion
end UniformCapLeftTailDynamics

import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwoTwentyEightHighThreeActualHeads
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourHighSevenPrefix

/-! Actual head7 specialization of the complete same-Q high-three parent.
The original early and late physical parent remains a literal conjunct.
The existing ten high pairs supply the phase25 prefix; the actual head7
rules out the two low pairs. All three padded maps retain their terminals.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseTwentyPrefix PhaseTwentyFourPrefix
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentySixTwentyEightHighThreePrefixRows
open PhaseTwentyFourTwentyEightHighThreeRows
open PhaseTwentyTwoTwentyEightHighThreeRows
open PhaseTwentyTwoTwentyEightHighThreePhysical
open PhaseTwentyTwoTwentyEightHighThreeActualHeads
open PhaseTwentyTwentyFourHighSevenPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseTwentyTwentyFourHighSevenActual

abbrev HighSevenWholeParent (Q : Nat → List Nat) (R : List Nat) : Prop :=
    ((   ((Q 14=N152CarrySeparation.NeutralRunInverse.aligned (Q 13) 0 0 ∧
      exitCarry (Q 13) 0=0 ∧ exitCarry (Q 13).reverse 0=0) ∧
      ∃ B, PhaseFifteenNineteenHeadTrace Q (Q 13) B ∧
        (Q 19).headD 0=13) ∧
      PhaseNineteenHeadTrace Q (Q 18) ∧
      (Q 19).headD 0=13 ∧ exitCarry (Q 19).tail.reverse 0=0 ∧
      (Q 21).headD 0=7) ∧
      PhaseTwentyThreeTwentySevenTrace Q (Q 23) ∧
      PhaseTwentySevenThirtyOneTrace Q (Q 27) ∧
      PhaseThirtyOneThirtyEightTrace Q ∧
      PhaseThirtyThreeHeadState ((Q 33).headD 0)
        (exitCarry (Q 33).tail.reverse 1)
        ((Q 35).headD 0) (exitCarry (Q 35).tail.reverse 1) ∧
      ((Q 33).headD 0=9 → exitCarry (Q 34).tail.reverse 1=1) ∧
      Q 31≠[] ∧
      PhaseThirtyOneHeadState ((Q 31).headD 0)
        (exitCarry (Q 31).tail.reverse 0) ((Q 33).headD 0) ∧
      (Q 29).headD 0≠9 ∧
      PhaseTwentyThreeHeadState ((Q 23).headD 0)
        (exitCarry (Q 23).tail.reverse 1)
        ((Q 25).headD 0) (exitCarry (Q 25).tail.reverse 0)
        ((Q 27).headD 0) (exitCarry (Q 27).tail.reverse 1)
        ((Q 29).headD 0) ∧
      ((Q 29).headD 0=10 ∨ (Q 29).headD 0=14) ∧
      exitCarry (Q 25).tail.reverse 0=1) ∧
      Phase29HighThreePhase22Rows Q R ∧ ActualPhase29TenHeads Q

private theorem take_eight_head (W : List Nat) :
    (W.take 8).headD 0=W.headD 0 := by
  cases W <;> rfl

private theorem high_pairs_five_prefix
    (X Y : List Nat)
    (hRows : (X.take 8,Y.take 8)∈highThreePhase24HighPairs) :
    ∃ d V, (d=5 ∨ d=7) ∧ Y=[7,12,12,9,d]++V := by
  have extend (d b c e : Nat) (hd : d=5 ∨ d=7)
      (hY : Y.take 8=[7,12,12,9,d,b,c,e]) :
      ∃ d V, (d=5 ∨ d=7) ∧ Y=[7,12,12,9,d]++V := by
    refine ⟨d,[b,c,e]++Y.drop 8,hd,?_⟩
    have hRebuild := (List.take_append_drop 8 Y).symm
    rw [hY] at hRebuild
    simpa only [List.cons_append,List.nil_append] using hRebuild
  simp only [highThreePhase24HighPairs,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at hRows
  rcases hRows with ⟨_,hY⟩|⟨_,hY⟩|⟨_,hY⟩|⟨_,hY⟩|⟨_,hY⟩|
    ⟨_,hY⟩|⟨_,hY⟩|⟨_,hY⟩|⟨_,hY⟩|⟨_,hY⟩
  · exact extend 5 2 1 3 (Or.inl rfl) hY
  · exact extend 5 2 1 8 (Or.inl rfl) hY
  · exact extend 5 2 5 13 (Or.inl rfl) hY
  · exact extend 5 6 11 7 (Or.inl rfl) hY
  · exact extend 7 7 3 1 (Or.inr rfl) hY
  · exact extend 7 7 3 6 (Or.inr rfl) hY
  · exact extend 7 7 7 11 (Or.inr rfl) hY
  · exact extend 7 7 3 1 (Or.inr rfl) hY
  · exact extend 7 7 3 5 (Or.inr rfl) hY
  · exact extend 7 7 7 11 (Or.inr rfl) hY

theorem returning_high_three_head_seven_prefixes
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (h29 : Q 29=highThreeTargetPrefix++R)
    (h7 : (Q 23).headD 0=7) :
    HighSevenWholeParent Q R ∧
      Q 29=highThreeTargetPrefix++R ∧ (Q 23).headD 0=7 ∧
      ∃ d V, (d=5 ∨ d=7) ∧ Q 25=[7,12,12,9,d]++V ∧
        exitCarry (Q 19).reverse 0=1 ∧
        exitCarry (Q 21).reverse 1=0 ∧
        exitCarry (Q 23).reverse 1=0 ∧
        (paddedScan
          (N152CarrySeparation.NeutralRunInverse.aligned (Q 19) 1 0) 0 0
          (exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned (Q 19) 1 0).reverse 0) 8=
          Q 21++[16]) ∧
        (paddedScan
          (N152CarrySeparation.NeutralRunInverse.aligned (Q 21) 0 1) 0 1
          (4+exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned (Q 21) 0 1).reverse 1) 4=
          10::Q 23) ∧
        (paddedScan
          (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1) 0 0
          (1+exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1).reverse 0) 2=
          ([7,12,12,9,d]++V)++[4]) ∧
        (Q 23).take 2=[7,3] ∧ (Q 21).take 3=[7,10,10] := by
  have hParent : HighSevenWholeParent Q R :=
    returning_high_three_joint_actual_sources Q h R h29
  have hData := hParent
  rcases hData with ⟨hGlobal,hPhysical,hHeads⟩
  have hEarly := hGlobal.1
  have h19 : (Q 19).headD 0=13 := hEarly.2.2.1
  have h19tail : exitCarry (Q 19).tail.reverse 0=0 := hEarly.2.2.2.1
  have h21 : (Q 21).headD 0=7 := hEarly.2.2.2.2
  have hEarlier := hEarly.2.1.2.1
  rcases hEarlier with
    ⟨hGS,_,hA,h20,h22word,_,hAr,hGA,h22,_,_⟩
  have h23 := hGlobal.2.1
  rcases h23 with ⟨hP,_,_,hPr,_,h24word,hGP,h24,_⟩
  have hS : bounded (Q 19) := by
    have hStep := h 19 (by decide)
    have hBound := hStep.1
    intro x hx
    exact hBound x (List.mem_append_left _ hx)
  have hSeedS : ∃ S0, Q 19=13::S0 := by
    cases hWord : Q 19 with
    | nil =>
      have hz : (0 : Nat)=13 := by
        simpa only [hWord,List.headD_nil] using h19
      exact False.elim ((by decide : (0 : Nat)≠13) hz)
    | cons a S0 =>
      have ha : a=13 := by
        simpa only [hWord,List.headD_cons] using h19
      exact ⟨S0,by simp only [hWord,ha]⟩
  obtain ⟨S0,hSshape⟩ := hSeedS
  have hSrTail : exitCarry S0.reverse 0=0 := by
    simpa only [hSshape,List.tail_cons] using h19tail
  have hSr : exitCarry (Q 19).reverse 0=1 := by
    simp only [hSshape,List.reverse_cons,exit_append,exitCarry,hSrTail,
      Nat.reduceAdd,Nat.reduceDiv]
  have hSeedA : ∃ A0, Q 21=7::A0 := by
    cases hWord : Q 21 with
    | nil =>
      have hz : (0 : Nat)=7 := by
        simpa only [hWord,List.headD_nil] using h21
      exact False.elim ((by decide : (0 : Nat)≠7) hz)
    | cons a A0 =>
      have ha : a=7 := by
        simpa only [hWord,List.headD_cons] using h21
      exact ⟨A0,by simp only [hWord,ha]⟩
  have h25head : (Q 25).headD 0=7 := by
    rcases hHeads with hLow | hHigh
    · exact False.elim ((by decide : (7 : Nat)≠6) (h7.symm.trans hLow.1))
    · exact hHigh.2.2.1
  have h25prefix : ∃ d V, (d=5 ∨ d=7) ∧ Q 25=[7,12,12,9,d]++V := by
    rcases hPhysical.2.2 with ⟨_,hLow⟩|⟨_,hHigh⟩
    · simp only [highThreePhase22LowPairs,List.mem_cons,List.not_mem_nil,
        or_false,Prod.mk.injEq] at hLow
      rcases hLow with ⟨_,hY⟩|⟨_,hY⟩
      all_goals
        have hHead := congrArg (fun W : List Nat => W.headD 0) hY
        have h5 : (Q 25).headD 0=5 := by
          simpa only [take_eight_head,List.headD_cons] using hHead
        exact False.elim ((by decide : (7 : Nat)≠5) (h25head.symm.trans h5))
    · exact high_pairs_five_prefix (Q 27) (Q 25) hHigh
  obtain ⟨d,V,hd,h25⟩ := h25prefix
  have hGAraw : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 21) 0 1) := by
    simpa only [h22word] using hGA
  have hGPraw : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1) := by
    simpa only [h24word] using hGP
  have h20raw : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 19) 1 0) 0 0
      (exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (Q 19) 1 0).reverse 0) 8=
      Q 21++[16] := by
    simpa only [phase20Prefix,paddedScan,Nat.zero_add] using h20
  have h22raw : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 21) 0 1) 0 1
      (4+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (Q 21) 0 1).reverse 1) 4=
      10::Q 23 := by
    simpa only [phase22Prefix,paddedScan,h22word] using h22
  have h24raw : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1) 0 0
      (1+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1).reverse 0) 2=
      ([7,12,12,9,d]++V)++[4] := by
    simpa only [phase24Prefix,paddedScan,h24word,h25] using h24
  have hRaw := complete_phase20_phase22_phase24_high_seven_prefixes
    (Q 19) (Q 21) (Q 23) V d hS hA hP hGS hGAraw hGPraw
    hSr hAr hPr ⟨S0,hSshape⟩ hSeedA hd h20raw h22raw h24raw
  exact ⟨hParent,h29,h7,d,V,hd,h25,hSr,hAr,hPr,h20raw,h22raw,h24raw,
    hRaw.2.2.2.1,hRaw.2.2.2.2⟩

#print axioms take_eight_head
#print axioms high_pairs_five_prefix
#print axioms returning_high_three_head_seven_prefixes
end PhaseTwentyTwentyFourHighSevenActual
end UniformCapLeftTailDynamics

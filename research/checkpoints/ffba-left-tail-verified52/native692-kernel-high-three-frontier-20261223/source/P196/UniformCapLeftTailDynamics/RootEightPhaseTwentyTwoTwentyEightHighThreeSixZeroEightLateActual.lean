import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwoTwentyEightHighThreeSixZeroEightEighteenActual
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightTenThirteenSuffix
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyEightPhysical

/-! Attach the two complete phase26/28 suffix cuts to the SAME actual
phase25/27/29 words. Preserve the entire previous u8 parent and both
physical traces. The ten-thirteen arm uses true aligned inlet1.
No whole u8 exclusion is asserted.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting PhaseTwentyPrefix PhaseTwentyFourPrefix
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentySixTwentyEightHighThreePrefixRows
open PhaseTwentyFourTwentyEightHighThreeRows
open PhaseTwentyTwoTwentyEightHighThreeRows
open PhaseTwentyTwoTwentyEightHighThreePhysical
open PhaseTwentyTwoTwentyEightHighThreeActualHeads
open PhaseThirteenActualTwentyThreeSixSecondTen
open PhaseTwentyTwoTwentyEightHighThreeSixSecondTen
open PhaseTwentyTwoTwentyEightHighThreeSixTenSevenActual
open PhaseTwentyTwoSixTenSevenFollowingSources
open PhaseTwentyTwoTwentyEightHighThreeSixTenFollowingActual
open PhaseTwentyFourSixSevenSevenElevenSources
open PhaseTwentyTwentyFourSixTenNineExclusion
open PhaseTwentyTwentyFourSixTenTenSources
open PhaseTwentyTwoTwentyEightHighThreeSixFourthElevenActual
open PhaseTwentyFourThreeSevenTenSources
open PhaseTwentyTwentyFourSixTenTenSevenExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

open PhaseTwentyTwoTwentyEightHighThreeSixFifthTenActual
open PhaseTwentyTwoSixTenZeroThreeSevenSources
open PhaseTwentySevenTenTwoCellBounds PhaseThirtyNinePrefixFilters

open PhaseTwentyTwoTwentyEightHighThreeSixZeroFollowingActual
open PhaseTwentyTwentyFourSixTenZeroOneExclusion

open PhaseTwentyTwoTwentyEightHighThreeSixZeroOneExclusionActual
open PhaseTwentyTwentyFourSixTenZeroSixExclusion PhaseTwentyFiveHighThreeSixthElevenPrefix

open PhaseTwentyTwoTwentyEightHighThreeSixZeroThreeEightActual
open PhaseTwentyTwentyFourSixTenZeroEightNineSources
open PhaseTwentyFourFourThirteenElevenOneSources

open PhaseTwentyTwoTwentyEightHighThreeSixZeroEightNineActual
open PhaseTwentyTwoTwentyFourSixteenPairSources
open PhaseTwentyTwoTwentyEightHighThreeSixZeroThreeSixteenActual


open PhaseTwentyTwoTwentyEightHighThreeSixZeroEightPairsActual
open PhaseTwentyTwoThirteenEightFourSourceRefinement
open PhaseTwentyTwoAlignedNineReverseZeroSources
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseTwentyTwoTwentyEightHighThreeSixZeroEightThirteenActual
open PhaseTwentyTwoSeventeenEighteenSourceRefinement

open PhaseTwentyEightPrefix
open PhaseTwentySixTwentyEightFifteenSevenSuffix
open PhaseTwentySixTwentyEightTenThirteenSuffix
open PhaseTwentyTwoTwentyEightHighThreeSixZeroEightEighteenActual
namespace PhaseTwentyTwoTwentyEightHighThreeSixZeroEightLateActual

abbrev TenThirteenLateSuffix (W Y : List Nat) : Prop :=
  bounded W ∧ bounded (aligned W 1 0) ∧
    (paddedScan (aligned (5::9::10::11::10::11::10::13::W) 0 0) 0 0 0 8 =
      (1::1::11::5::6::6::6::9::Y)++[16]) ∧
    exitCarry W.reverse 0=0 ∧ W≠[] ∧
    (W.headD 0=0 ∨ W.headD 0=4 ∨ W.headD 0=5) ∧
    Y++[16]=phase38Scan (aligned W 1 0) 0
      (7+exitCarry (aligned W 1 0).reverse 0) ∧
    Terminal16State Y 7

abbrev FifteenSevenLateSuffix (W Y : List Nat) : Prop :=
  bounded W ∧ bounded (aligned W 0 0) ∧
    (paddedScan (aligned (5::9::10::11::10::11::15::7::W) 0 0) 0 0 0 8 =
      (1::1::11::5::6::6::6::9::Y)++[16]) ∧
    exitCarry W.reverse 0=1 ∧ W≠[] ∧
    9≤W.headD 0 ∧ W.headD 0≤15 ∧
    Y++[16]=phase38Scan (aligned W 0 0) 1
      (6+exitCarry (aligned W 0 0).reverse 0) ∧
    Terminal16State Y 7

abbrev SameActualLowLateSuffix (Q : Nat → List Nat) (R : List Nat) : Prop :=
  PhaseTwentyThreeTwentySevenTrace Q (Q 23) ∧
    PhaseTwentySevenThirtyOneTrace Q (Q 27) ∧
    ∃ Y, bounded Y ∧ Q 27=1::1::11::5::6::6::6::9::Y ∧
      bounded (aligned Y 0 1) ∧ exitCarry Y.reverse 1=0 ∧
      (paddedScan
        (aligned (1::1::11::5::6::6::6::9::Y) 1 1) 0 1
          (7+exitCarry
            (aligned (1::1::11::5::6::6::6::9::Y) 1 1).reverse 1) 4 =
        (10::6::5::4::5::6::6::12::R)++[10]) ∧
      R++[10]=paddedScan (aligned Y 0 1) 1 1
        (8+exitCarry (aligned Y 0 1).reverse 1) 4 ∧
      (∀ W, Q 25=5::9::10::11::10::11::10::13::W →
        TenThirteenLateSuffix W Y) ∧
      (∀ W, Q 25=5::9::10::11::10::11::15::7::W →
        FifteenSevenLateSuffix W Y)

theorem actual_phase26_phase28_low_suffixes
    (Q : Nat → List Nat) (R : List Nat)
    (h23 : PhaseTwentyThreeTwentySevenTrace Q (Q 23))
    (h27 : PhaseTwentySevenThirtyOneTrace Q (Q 27))
    (hTake : (Q 27).take 8=[1,1,11,5,6,6,6,9])
    (h29 : Q 29=highThreeTargetPrefix++R) :
    SameActualLowLateSuffix Q R := by
  have h23whole := h23
  have h27whole := h27
  rcases h23 with ⟨h23b,h23eq,h23f,h23r,h23ne,h24eq,h24b,h24map,
    h25b,h25f,h25r,h26eq,h26b,h26r,h26map,h23rest⟩
  rcases h27 with ⟨h27b,h27eq,h27f,h27r,h28eq,h28b,h28map,h27rest⟩
  let Y := (Q 27).drop 8
  have h27word : Q 27=1::1::11::5::6::6::6::9::Y := by
    have he := List.take_append_drop 8 (Q 27)
    rw [hTake] at he
    simpa only [List.cons_append,List.nil_append,Y] using he.symm
  have hY : bounded Y := by
    intro a ha
    apply h27b a
    rw [h27word]
    exact List.mem_append_right [1,1,11,5,6,6,6,9] ha
  have hKtail : (Q 28).tail.tail.tail.tail.tail.tail.tail.tail=
      aligned Y 0 1 := by
    rw [h28eq,h27word]
    simp only [aligned_cons,List.tail_cons,Nat.reduceAdd,Nat.reduceDiv]
  have hK : bounded (aligned Y 0 1) := by
    intro a ha
    have ht : a∈(Q 28).tail.tail.tail.tail.tail.tail.tail.tail := by
      rw [hKtail]
      exact ha
    exact h28b a (List.mem_of_mem_tail (List.mem_of_mem_tail
      (List.mem_of_mem_tail (List.mem_of_mem_tail (List.mem_of_mem_tail
        (List.mem_of_mem_tail (List.mem_of_mem_tail (List.mem_of_mem_tail ht))))))))
  have h28full : paddedScan
      (aligned (1::1::11::5::6::6::6::9::Y) 1 1) 0 1
        (7+exitCarry
          (aligned (1::1::11::5::6::6::6::9::Y) 1 1).reverse 1) 4 =
      (10::6::5::4::5::6::6::12::R)++[10] := by
    change paddedScan (Q 28) 0 1 (7+exitCarry (Q 28).reverse 1) 4 =
      Q 29++[10] at h28map
    simpa only [h28eq,h27word,h29,highThreeTargetPrefix,
      List.cons_append,List.nil_append] using h28map
  obtain ⟨hYr,h28tail⟩ := phase28_low_prefix_suffix Y R hY hK h28full
  change paddedScan (Q 26) 0 0 0 8=Q 27++[16] at h26map
  refine ⟨h23whole,h27whole,Y,hY,h27word,hK,hYr,h28full,h28tail,?_,?_⟩
  · intro W h25word
    have hW : bounded W := by
      intro a ha
      apply h25b a
      rw [h25word]
      exact List.mem_append_right [5,9,10,11,10,11,10,13] ha
    have hN : bounded (aligned W 1 0) := by
      intro a ha
      apply h26b a
      rw [h26eq,h25word,phase26_ten_aligned_prefix W hW]
      exact List.mem_append_right
        [11,9,1,4,2,4,2,7+exitCarry W.reverse 0] ha
    have h26full : paddedScan
        (aligned (5::9::10::11::10::11::10::13::W) 0 0) 0 0 0 8 =
        (1::1::11::5::6::6::6::9::Y)++[16] := by
      simpa only [h26eq,h25word,h27word] using h26map
    obtain ⟨hWr,h26tail,hState⟩ := phase26_ten_suffix W Y hW hN h26full
    obtain ⟨hWne,hWh⟩ := phase26_ten_suffix_head_sources W Y hW hN hWr hYr h26tail
    exact ⟨hW,hN,h26full,hWr,hWne,hWh,h26tail,hState⟩
  · intro W h25word
    have hW : bounded W := by
      intro a ha
      apply h25b a
      rw [h25word]
      exact List.mem_append_right [5,9,10,11,10,11,15,7] ha
    have hN : bounded (aligned W 0 0) := by
      intro a ha
      apply h26b a
      rw [h26eq,h25word,phase26_fifteen_aligned_prefix W hW]
      exact List.mem_append_right
        [11,9,1,4,2,4,11,15+exitCarry W.reverse 0] ha
    have h26full : paddedScan
        (aligned (5::9::10::11::10::11::15::7::W) 0 0) 0 0 0 8 =
        (1::1::11::5::6::6::6::9::Y)++[16] := by
      simpa only [h26eq,h25word,h27word] using h26map
    obtain ⟨hWr,h26tail,hState⟩ := phase26_fifteen_suffix W Y hW hN h26full
    obtain ⟨hWne,hWlo,hWhi⟩ :=
      phase26_fifteen_suffix_head_bounds W Y hW hN hWr hYr h26tail
    exact ⟨hW,hN,h26full,hWr,hWne,hWlo,hWhi,h26tail,hState⟩

theorem returning_high_three_six_zero_eight_late_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (h29 : Q 29=highThreeTargetPrefix++R)
    (h23head : (Q 23).headD 0=6) :
    (
(
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (    ((   ((Q 14=N152CarrySeparation.NeutralRunInverse.aligned (Q 13) 0 0 ∧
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
      Phase29HighThreePhase22Rows Q R ∧ ActualPhase29TenHeads Q) ∧
      (exitCarry (Q 28).reverse 1=0 ∧
        ((Q 27).take 8,(Q 25).take 8)∈highThreePhase22LowPairs) ∧
      ∃ S, Q 25=5::9::10::S ∧
        (    (    ((   ((Q 14=N152CarrySeparation.NeutralRunInverse.aligned (Q 13) 0 0 ∧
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
      ∃ B, PhaseFifteenNineteenHeadTrace Q (Q 13) B ∧
        PhaseTwentyThreeTwentySevenTrace Q (Q 23) ∧
        PhaseTwentyOneSixSecondState (Q 21) (Q 22)) ∧
      PhaseTwentyTwentyThreeTrace Q (Q 20) ∧
      Q 25=5::9::10::S ∧
      (Q 21).tail.headD 0=10 ∧ exitCarry (Q 21).tail.tail.reverse 1=0)
    ) ∧
      ∃ S v T J, Q 25=5::9::10::S ∧ Q 21=7::10::v::T ∧
        Q 23=6::7::7::J ∧ bounded T ∧ bounded J ∧
        exitCarry J.reverse 1=0 ∧
        ((v=3 ∧ exitCarry T.reverse 1=0) ∨
         (v=7 ∧ exitCarry T.reverse 1=1)) ∧
        phase20Prefix (Q 20)=Q 21++[16] ∧
        Q 22=aligned (Q 21) 0 1 ∧ phase22Prefix (Q 22)=10::Q 23 ∧
        Q 24=aligned (Q 23) 1 1 ∧ phase24Prefix (Q 24)=Q 25++[4]
    ) ∧
      ∃ S v t U J A, Q 25=5::9::10::S ∧ Q 21=7::10::v::t::U ∧
        Q 23=6::7::7::J ∧ bounded U ∧ bounded J ∧ bounded A ∧
        U≠[] ∧ J≠[] ∧ exitCarry J.reverse 1=0 ∧ exitCarry J 0=1 ∧
        ((v=3 ∧ t=0 ∧ exitCarry U.reverse 1=0 ∧ exitCarry U 0=1 ∧
          A=aligned U 0 1 ∧ J=paddedScan A 0 1 (exitCarry A.reverse 1) 4) ∨
         (v=7 ∧ t=10 ∧ exitCarry U.reverse 1=0 ∧ exitCarry U 1=1 ∧
          A=aligned U 1 1 ∧ J=paddedScan A 0 1 (exitCarry A.reverse 1) 4) ∨
         (v=7 ∧ t=9 ∧ exitCarry U.reverse 1=1 ∧ exitCarry U 0=1 ∧
          A=aligned U 0 1 ∧ exitCarry A.reverse 1=1 ∧
          J=paddedScan A 1 1 0 4)) ∧
        phase20Prefix (Q 20)=Q 21++[16] ∧
        Q 22=aligned (Q 21) 0 1 ∧ phase22Prefix (Q 22)=10::Q 23 ∧
        Q 24=aligned (Q 23) 1 1 ∧ phase24Prefix (Q 24)=Q 25++[4]
    ) ∧
      ∃ S0 S v t U J A z K L,
        S0=11::S ∧ Q 25=5::9::10::S0 ∧ Q 25=5::9::10::11::S ∧
        Q 21=7::10::v::t::U ∧ Q 23=6::7::7::J ∧ J=z::K ∧
        bounded U ∧ bounded J ∧ bounded A ∧ bounded K ∧ bounded L ∧
        U≠[] ∧ J≠[] ∧ exitCarry J.reverse 1=0 ∧ exitCarry J 0=1 ∧
        ((v=3 ∧ t=0 ∧ exitCarry U.reverse 1=0 ∧ exitCarry U 0=1 ∧
          A=aligned U 0 1 ∧ J=paddedScan A 0 1 (exitCarry A.reverse 1) 4) ∨
         (v=7 ∧ t=10 ∧ exitCarry U.reverse 1=0 ∧ exitCarry U 1=1 ∧
          A=aligned U 1 1 ∧ J=paddedScan A 0 1 (exitCarry A.reverse 1) 4)) ∧
        L=aligned K 0 1 ∧
        ((z=3 ∧ exitCarry K.reverse 1=0 ∧
          S++[4]=paddedScan L 0 0 (6+exitCarry L.reverse 0) 2) ∨
         (z=7 ∧ exitCarry K.reverse 1=1 ∧
          S++[4]=paddedScan L 1 0 (5+exitCarry L.reverse 0) 2)) ∧
        (t=10 → ∃ u B M, U=u::B ∧ bounded B ∧ bounded M ∧ B≠[] ∧
          exitCarry B.reverse 1=1 ∧ exitCarry B 0=1 ∧ M=aligned B 0 1 ∧
          ((z=3 ∧ u=5 ∧ A=12::M ∧
            K=paddedScan M 1 1 (2+exitCarry M.reverse 1) 4) ∨
           (z=7 ∧ u=7 ∧ A=16::M ∧
            K=paddedScan M 1 1 (6+exitCarry M.reverse 1) 4))) ∧
        phase20Prefix (Q 20)=Q 21++[16] ∧
        Q 22=aligned (Q 21) 0 1 ∧ phase22Prefix (Q 22)=10::Q 23 ∧
        Q 24=aligned (Q 23) 1 1 ∧ phase24Prefix (Q 24)=Q 25++[4]
    ) ∧
      ∃ S0 S T v t U J A z K L,
        S0=11::S ∧ S=10::T ∧ Q 25=5::9::10::S0 ∧
        Q 25=5::9::10::11::10::T ∧
        Q 21=7::10::v::t::U ∧ Q 23=6::7::7::J ∧ J=z::K ∧
        bounded U ∧ bounded J ∧ bounded A ∧ bounded K ∧ bounded L ∧
        U≠[] ∧ J≠[] ∧ exitCarry J.reverse 1=0 ∧ exitCarry J 0=1 ∧
        ((v=3 ∧ t=0 ∧ exitCarry U.reverse 1=0 ∧ exitCarry U 0=1 ∧
          A=aligned U 0 1 ∧ J=paddedScan A 0 1 (exitCarry A.reverse 1) 4) ∨
         (v=7 ∧ t=10 ∧ exitCarry U.reverse 1=0 ∧ exitCarry U 1=1 ∧
          A=aligned U 1 1 ∧ J=paddedScan A 0 1 (exitCarry A.reverse 1) 4)) ∧
        L=aligned K 0 1 ∧
        ((z=3 ∧ exitCarry K.reverse 1=0 ∧
          S++[4]=paddedScan L 0 0 (6+exitCarry L.reverse 0) 2) ∨
         (z=7 ∧ exitCarry K.reverse 1=1 ∧
          S++[4]=paddedScan L 1 0 (5+exitCarry L.reverse 0) 2)) ∧
        (
    L=aligned K 0 1 ∧
    ((z=3 ∧ exitCarry K.reverse 1=0 ∧
        (10::T)++[4]=paddedScan L 0 0 (6+exitCarry L.reverse 0) 2) ∨
     (z=7 ∧ exitCarry K.reverse 1=1 ∧
        (10::T)++[4]=paddedScan L 1 0 (5+exitCarry L.reverse 0) 2)) ∧
      FifthTenRows K L T z
        ) ∧
        (t=10 → ∃ B M, U=5::B ∧ z=3 ∧ bounded B ∧ bounded M ∧ B≠[] ∧
          exitCarry B.reverse 1=1 ∧ exitCarry B 0=1 ∧
          M=aligned B 0 1 ∧ A=12::M ∧
          K=paddedScan M 1 1 (2+exitCarry M.reverse 1) 4 ∧
          Q 21=7::10::7::10::5::B ∧ Q 23=6::7::7::3::K) ∧
        phase20Prefix (Q 20)=Q 21++[16] ∧
        Q 22=aligned (Q 21) 0 1 ∧ phase22Prefix (Q 22)=10::Q 23 ∧
        Q 24=aligned (Q 23) 1 1 ∧ phase24Prefix (Q 24)=Q 25++[4]
    ) ∧
      ∃ S0 S T v t U J A z K L,
        S0=11::S ∧ S=10::T ∧ Q 25=5::9::10::S0 ∧
        Q 25=5::9::10::11::10::T ∧
        Q 21=7::10::v::t::U ∧ Q 23=6::7::7::J ∧ J=z::K ∧
        bounded U ∧ bounded J ∧ bounded A ∧ bounded K ∧ bounded L ∧
        U≠[] ∧ J≠[] ∧ exitCarry J.reverse 1=0 ∧ exitCarry J 0=1 ∧
        ((v=3 ∧ t=0 ∧ exitCarry U.reverse 1=0 ∧ exitCarry U 0=1 ∧
          A=aligned U 0 1 ∧ J=paddedScan A 0 1 (exitCarry A.reverse 1) 4) ∨
         (v=7 ∧ t=10 ∧ exitCarry U.reverse 1=0 ∧ exitCarry U 1=1 ∧
          A=aligned U 1 1 ∧ J=paddedScan A 0 1 (exitCarry A.reverse 1) 4)) ∧
        L=aligned K 0 1 ∧
        ((z=3 ∧ exitCarry K.reverse 1=0 ∧
          S++[4]=paddedScan L 0 0 (6+exitCarry L.reverse 0) 2) ∨
         (z=7 ∧ exitCarry K.reverse 1=1 ∧
          S++[4]=paddedScan L 1 0 (5+exitCarry L.reverse 0) 2)) ∧
        (
    L=aligned K 0 1 ∧
    ((z=3 ∧ exitCarry K.reverse 1=0 ∧
        (10::T)++[4]=paddedScan L 0 0 (6+exitCarry L.reverse 0) 2) ∨
     (z=7 ∧ exitCarry K.reverse 1=1 ∧
        (10::T)++[4]=paddedScan L 1 0 (5+exitCarry L.reverse 0) 2)) ∧
      FifthTenRows K L T z
        ) ∧
        (t=10 → ∃ B M, U=5::B ∧ z=3 ∧ bounded B ∧ bounded M ∧ B≠[] ∧
          exitCarry B.reverse 1=1 ∧ exitCarry B 0=1 ∧
          M=aligned B 0 1 ∧ A=12::M ∧
          K=paddedScan M 1 1 (2+exitCarry M.reverse 1) 4 ∧
          Q 21=7::10::7::10::5::B ∧ Q 23=6::7::7::3::K) ∧
        phase20Prefix (Q 20)=Q 21++[16] ∧
        Q 22=aligned (Q 21) 0 1 ∧ phase22Prefix (Q 22)=10::Q 23 ∧
        Q 24=aligned (Q 23) 1 1 ∧ phase24Prefix (Q 24)=Q 25++[4] ∧
        (t=0 → SixTenZeroNextRows U A K z) ∧
        (t=0 → U.headD 0=1 → z=3 ∧ K.headD 0=6) ∧
        (t=0 → ∃ F i p, bounded F ∧ i≤1 ∧
          p+i=exitCarry F.reverse 0 ∧ U++[16]=phase38Scan F i p)
    ) ∧ ∀ B : List Nat, Q 21≠7::10::3::0::1::B
    ) ∧
    (∀ U0 : List Nat, Q 21=7::10::3::0::U0 →
      ∃ B M K, bounded B ∧ bounded M ∧ bounded K ∧ B≠[] ∧
        exitCarry B 0=1 ∧ M=aligned B 0 1 ∧
        ((U0=3::B ∧ exitCarry B.reverse 1=1 ∧
            K=paddedScan M 0 1 (7+exitCarry M.reverse 1) 4) ∨
         (U0=8::B ∧ exitCarry B.reverse 1=0 ∧
            K=paddedScan M 1 1 (6+exitCarry M.reverse 1) 4)) ∧
        Q 23=6::7::7::7::K)
    ) ∧
    (∀ B : List Nat, Q 21=7::10::3::0::8::B →
      ∃ V M K L C P D N,
        bounded B ∧ bounded M ∧ bounded K ∧ bounded L ∧
        bounded C ∧ bounded P ∧ bounded D ∧ bounded N ∧ C≠[] ∧
        exitCarry B.reverse 1=0 ∧ exitCarry B 0=1 ∧
        M=aligned B 0 1 ∧ K=paddedScan M 1 1 (6+exitCarry M.reverse 1) 4 ∧
        FifthTenRows K L (11::V) 7 ∧
        B=9::C ∧ exitCarry C.reverse 1=0 ∧ P=aligned C 0 1 ∧
        M=18::P ∧ K=16::D ∧
        Q 21=7::10::3::0::8::9::C ∧ Q 23=6::7::7::7::16::D ∧
        Q 25=5::9::10::11::10::11::V ∧
        D=paddedScan P 1 1 (8+exitCarry P.reverse 1) 4 ∧
        exitCarry D.reverse 1=1 ∧ N=aligned D 1 1 ∧ L=13::N ∧
        (11::V)++[4]=paddedScan N 1 0 (3+exitCarry N.reverse 0) 2 ∧
        NextElevenOneRows D N V ∧
        phase20Prefix (Q 20)=Q 21++[16] ∧
        Q 22=aligned (Q 21) 0 1 ∧ phase22Prefix (Q 22)=10::Q 23 ∧
        Q 24=aligned (Q 23) 1 1 ∧ phase24Prefix (Q 24)=Q 25++[4] ∧
        ∃ F i p, bounded F ∧ i≤1 ∧
          p+i=1+exitCarry F.reverse 0 ∧ C++[16]=phase38Scan F i p)
    ) ∧
    (∀ B : List Nat, Q 21=7::10::3::0::8::B →
      ∃ V M K L C P D N,
        bounded B ∧ bounded M ∧ bounded K ∧ bounded L ∧
        bounded C ∧ bounded P ∧ bounded D ∧ bounded N ∧ C≠[] ∧
        exitCarry B.reverse 1=0 ∧ exitCarry B 0=1 ∧
        M=aligned B 0 1 ∧ K=paddedScan M 1 1 (6+exitCarry M.reverse 1) 4 ∧
        FifthTenRows K L (11::V) 7 ∧
        B=9::C ∧ exitCarry C.reverse 1=0 ∧ P=aligned C 0 1 ∧
        M=18::P ∧ K=16::D ∧
        Q 21=7::10::3::0::8::9::C ∧ Q 23=6::7::7::7::16::D ∧
        Q 25=5::9::10::11::10::11::V ∧
        D=paddedScan P 1 1 (8+exitCarry P.reverse 1) 4 ∧
        exitCarry D.reverse 1=1 ∧ N=aligned D 1 1 ∧ L=13::N ∧
        (11::V)++[4]=paddedScan N 1 0 (3+exitCarry N.reverse 0) 2 ∧
        NextElevenOneRows D N V ∧
        phase20Prefix (Q 20)=Q 21++[16] ∧
        Q 22=aligned (Q 21) 0 1 ∧ phase22Prefix (Q 22)=10::Q 23 ∧
        Q 24=aligned (Q 23) 1 1 ∧ phase24Prefix (Q 24)=Q 25++[4] ∧
        (∃ F i p, bounded F ∧ i≤1 ∧
          p+i=1+exitCarry F.reverse 0 ∧ C++[16]=phase38Scan F i p) ∧
        SixteenPairRows P D N V ∧
        ∃ H Z,
          ((Q 23=6::7::7::7::16::13::8::H ∧
            Q 25=5::9::10::11::10::11::15::7::Z) ∨
           (Q 23=6::7::7::7::16::17::11::H ∧
            Q 25=5::9::10::11::10::11::10::13::Z) ∨
           (Q 23=6::7::7::7::16::17::18::H ∧
            Q 25=5::9::10::11::10::11::15::7::Z)))
    ) ∧
    (∀ B H : List Nat,
      Q 21=7::10::3::0::8::B →
      Q 23=6::7::7::7::16::13::8::H →
      ∃ C P T S A Z,
        bounded C ∧ bounded P ∧ bounded T ∧ bounded S ∧ bounded A ∧
        B=9::C ∧ C=2::6::S ∧ exitCarry C.reverse 1=0 ∧
        exitCarry S.reverse 1=1 ∧ H=4::T ∧ exitCarry T.reverse 1=1 ∧
        P=aligned C 0 1 ∧ A=aligned T 0 1 ∧ exitCarry A.reverse 0=0 ∧
        Terminal16State C 1 ∧ Terminal16State S 5 ∧
        13::8::4::T=paddedScan P 1 1 (8+exitCarry P.reverse 1) 4 ∧
        Z++[4]=paddedScan A 1 0 9 2 ∧
        Q 21=7::10::3::0::8::9::2::6::S ∧
        Q 23=6::7::7::7::16::13::8::4::T ∧
        Q 25=5::9::10::11::10::11::15::7::Z)
    ) ∧
    ∀ (B H : List Nat),
      Q 21=7::10::3::0::8::B →
      Q 23=6::7::7::7::16::17::18::H →
      ∃ C P S F T A Z,
        bounded C ∧ bounded P ∧ bounded S ∧ bounded F ∧ bounded T ∧ bounded A ∧
        B=9::C ∧ C=4::4::9::S ∧ exitCarry C.reverse 1=0 ∧
        exitCarry S.reverse 1=1 ∧ Terminal16State C 1 ∧ Terminal16State S 8 ∧
        P=aligned C 0 1 ∧ F=aligned S 0 1 ∧ exitCarry F.reverse 1=1 ∧
        H=9::T ∧ exitCarry H.reverse 1=0 ∧ exitCarry T.reverse 1=0 ∧
        T=paddedScan F 0 1 0 4 ∧ A=aligned T 1 1 ∧ exitCarry A.reverse 0=0 ∧
        17::18::9::T=paddedScan P 1 1 (8+exitCarry P.reverse 1) 4 ∧
        Z++[4]=paddedScan A 1 0 9 2 ∧
        Q 21=7::10::3::0::8::9::4::4::9::S ∧
        Q 23=6::7::7::7::16::17::18::9::T ∧
        Q 25=5::9::10::11::10::11::15::7::Z
    ) ∧ SameActualLowLateSuffix Q R := by
  have hWhole := returning_high_three_six_zero_eight_eighteen_sources
    Q h R h29 h23head
  have hLow := returning_high_three_six_second_ten_sources Q h R h29 h23head
  have hTake : (Q 27).take 8=[1,1,11,5,6,6,6,9] := by
    have hPair := hLow.2.1.2
    simp only [highThreePhase22LowPairs,List.mem_cons,List.not_mem_nil,
      or_false,Prod.mk.injEq] at hPair
    rcases hPair with ⟨hTake,_⟩|⟨hTake,_⟩
    · exact hTake
    · exact hTake
  have h23 := returning_phase23_twenty_seven_prefix Q h (Q 23) rfl
  have h27 := returning_phase27_thirty_one_prefix Q h (Q 27) rfl
  exact ⟨hWhole,actual_phase26_phase28_low_suffixes Q R h23 h27 hTake h29⟩

#print axioms actual_phase26_phase28_low_suffixes
#print axioms returning_high_three_six_zero_eight_late_sources
end PhaseTwentyTwoTwentyEightHighThreeSixZeroEightLateActual
end UniformCapLeftTailDynamics

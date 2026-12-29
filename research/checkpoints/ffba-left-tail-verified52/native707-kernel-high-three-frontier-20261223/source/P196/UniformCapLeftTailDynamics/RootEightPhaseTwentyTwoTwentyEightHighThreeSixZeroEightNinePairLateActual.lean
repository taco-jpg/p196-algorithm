import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwoTwentyEightHighThreeSixZeroEightSeventeenLateThirteenFourteenActual
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwoNineNineResidualSources

/-! Preserve the entire current u8 parent and its SAME source9 row.
Two nines peel from the raw five-word residual family. The unchanged
physical late maps then force the actual R head13 or14. No shorter
ReturningLeftCap orbit is asserted. SOURCE_ONLY_NATIVE_PENDING. -/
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
open PhaseTwentyTwoTwentyEightHighThreeSixZeroEightLateActual
open PhaseTwentyTwoSeventeenElevenLateRefinement
open PhaseTwentyTwoTwentyEightHighThreeSixZeroEightSeventeenElevenLateActual
open PhaseTwentySixTwentyEightTenThirteenHighTailSources
open PhaseTwentyTwoTwentyEightHighThreeSixZeroEightSeventeenElevenHighTailActual
open PhaseTwentyTwoThirteenEightLateHeadSources PhaseTwentySixFifteenSevenHeadSources
open PhaseTwentyTwoTwentyEightHighThreeSixZeroEightThirteenLateActual
open PhaseTwentyTwoSeventeenEighteenLateHeadSources
open PhaseTwentyTwoTwentyEightHighThreeSixZeroEightSeventeenEighteenLateActual
open PhaseTwentyTwoSeventeenEighteenSixteenFollowing
open PhaseTwentyTwoTwentyEightHighThreeSixZeroEightSixteenNineActual
open PhaseTwentyTwoSeventeenEighteenFifteenThirteenSources
open PhaseTwentyTwoTwentyEightHighThreeSixZeroEightFifteenThirteenActual
open PhaseTwentyTwoSeventeenNineLateSources
open PhaseTwentyTwoTwentyEightHighThreeSixZeroEightSeventeenNineActual
open PhaseTwentyTwoSixteenNineLateEighteenSources
open PhaseTwentyTwoTwentyEightHighThreeSixZeroEightSixteenEighteenActual
open PhaseTwentySixTwentyEightNineNineSources
open PhaseTwentyTwoTwentyEightHighThreeSixZeroEightSeventeenLateThirteenFourteenActual
open PhaseTwentyTwoNineNineResidualSources
namespace PhaseTwentyTwoTwentyEightHighThreeSixZeroEightNinePairLateActual

theorem returning_high_three_six_zero_eight_nine_pair_late_sources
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
    ) ∧ SameActualLowLateSuffix Q R
    ) ∧
    ∀ B H, Q 21=7::10::3::0::8::B →
      Q 23=6::7::7::7::16::17::11::H →
      ∃ C P A W x t S G z Z Y,
        bounded C ∧ bounded P ∧ bounded A ∧ bounded W ∧
        bounded S ∧ bounded G ∧ bounded Z ∧ bounded Y ∧
        B=9::C ∧ exitCarry C.reverse 1=0 ∧ Terminal16State C 1 ∧
        P=aligned C 0 1 ∧
        exitCarry H.reverse 1=0 ∧ aligned H 1 1=9::A ∧
        exitCarry A.reverse 0=1 ∧
        17::11::H=paddedScan P 1 1 (8+exitCarry P.reverse 1) 4 ∧
        W++[4]=paddedScan A 0 0 0 2 ∧
        H=x::t::S ∧ A=(z+10)::G ∧ W=z::Z ∧ G=aligned S 0 1 ∧
        Z++[4]=paddedScan G 1 0 (z+exitCarry G.reverse 0) 2 ∧
        SeventeenElevenLateHeadRows x t z (exitCarry S.reverse 1) ∧
        Q 21=7::10::3::0::8::9::C ∧
        Q 23=6::7::7::7::16::17::11::x::t::S ∧
        Q 25=5::9::10::11::10::11::10::13::z::Z ∧
        Q 27=1::1::11::5::6::6::6::9::Y ∧
        exitCarry Y.reverse 1=0 ∧ TenThirteenLateSuffix W Y ∧
        R++[10]=paddedScan (aligned Y 0 1) 1 1
          (8+exitCarry (aligned Y 0 1).reverse 1) 4
    ) ∧
    ∀ B H, Q 21=7::10::3::0::8::B →
      Q 23=6::7::7::7::16::17::11::H →
      ∃ W Y, Q 25=5::9::10::11::10::11::10::13::W ∧
        Q 27=1::1::11::5::6::6::6::9::Y ∧
        bounded W ∧ bounded Y ∧ bounded (aligned Y 0 1) ∧
        TenThirteenLateSuffix W Y ∧
        R++[10]=paddedScan (aligned Y 0 1) 1 1
          (8+exitCarry (aligned Y 0 1).reverse 1) 4 ∧
        R≠[] ∧ exitCarry R.reverse 1=1 ∧
        (R.headD 0=16 ∨ R.headD 0=17 ∨ R.headD 0=18) ∧
        (W.headD 0=5 → R.headD 0=18) ∧
        (∃ z Z y T M n, bounded Z ∧ bounded T ∧ bounded M ∧
          W=z::Z ∧ Y=y::T ∧ M=aligned Z 0 0 ∧
          aligned W 1 0=n::M ∧ n=2*z+1+exitCarry Z.reverse 0 ∧
          TenThirteenFirstSuffixRows z (exitCarry Z.reverse 0) y n ∧
          T++[16]=phase38Scan M (n/10) ((n+exitCarry M.reverse 0)%10)) ∧
        (∃ y T L k E, bounded T ∧ bounded L ∧ bounded E ∧
          Y=y::T ∧ L=aligned T 0 1 ∧ aligned Y 0 1=k::L ∧ R=k::E ∧
          k=2*y+exitCarry T.reverse 1 ∧
          EightNinePhase28HeadRows y (exitCarry T.reverse 1) k ∧
          E++[10]=paddedScan L 1 1 (k-10+exitCarry L.reverse 1) 4)
    ) ∧
    (∀ B H : List Nat,
      Q 21=7::10::3::0::8::B →
      Q 23=6::7::7::7::16::13::8::H →
      ∃ C P T S A W Y F i p D G Z,
        bounded C ∧ bounded P ∧ bounded T ∧ bounded S ∧ bounded A ∧
        bounded W ∧ bounded Y ∧ bounded F ∧ bounded D ∧
        bounded G ∧ bounded Z ∧
        B=9::C ∧ C=2::6::S ∧ exitCarry C.reverse 1=0 ∧
        exitCarry S.reverse 1=1 ∧ H=4::T ∧ exitCarry T.reverse 1=1 ∧
        P=aligned C 0 1 ∧ A=aligned T 0 1 ∧ exitCarry A.reverse 0=0 ∧
        Terminal16State C 1 ∧ Terminal16State S 5 ∧
        13::8::4::T=paddedScan P 1 1 (8+exitCarry P.reverse 1) 4 ∧
        W++[4]=paddedScan A 1 0 9 2 ∧
        Q 21=7::10::3::0::8::9::2::6::S ∧
        Q 23=6::7::7::7::16::13::8::4::T ∧
        Q 25=5::9::10::11::10::11::15::7::W ∧
        Q 27=1::1::11::5::6::6::6::9::Y ∧ exitCarry Y.reverse 1=0 ∧
        FifteenSevenLateSuffix W Y ∧
        R++[10]=paddedScan (aligned Y 0 1) 1 1
          (8+exitCarry (aligned Y 0 1).reverse 1) 4 ∧
        i≤1 ∧ p+i=exitCarry F.reverse 1 ∧ T=paddedScan F i 1 p 4 ∧
        ((T=9::D ∧ exitCarry D.reverse 1=1 ∧
          A=9::G ∧ G=aligned D 0 1 ∧ exitCarry G.reverse 0=0 ∧
          W=9::Z ∧ Z++[4]=paddedScan G 1 0 9 2) ∨
         (T=10::D ∧ exitCarry D.reverse 1=0 ∧
          A=0::G ∧ G=aligned D 1 1 ∧
          W=10::Z ∧ Z++[4]=paddedScan G 0 0 (exitCarry G.reverse 0) 2)) ∧
        ((Y++[16]=phase38Scan (aligned W 0 0) 1
          (6+exitCarry (aligned W 0 0).reverse 0)) ∧
        exitCarry W.reverse 0=1 ∧ exitCarry Y.reverse 1=0 ∧
        (W.headD 0=9 ∨ W.headD 0=10 ∨ W.headD 0=11 ∨
          W.headD 0=14 ∨ W.headD 0=15) ∧
        ∃ w Z0 y T0 N a, bounded Z0 ∧ bounded T0 ∧ bounded N ∧
          W=w::Z0 ∧ Y=y::T0 ∧ N=aligned Z0 (w/10) 0 ∧
          aligned W 0 0=a::N ∧
          a=w%10+(w+exitCarry Z0.reverse 0)%10 ∧
          FifteenSevenFirstSuffixRows w (exitCarry Z0.reverse 0) a y
            (exitCarry N.reverse 0) ∧
          T0++[16]=phase38Scan N ((a+1)/10)
            ((a+exitCarry N.reverse 0)%10)))
    ) ∧
    (∀ B H : List Nat,
      Q 21=7::10::3::0::8::B →
      Q 23=6::7::7::7::16::17::18::H →
      ∃ C P S F T A W Y,
        bounded C ∧ bounded P ∧ bounded S ∧ bounded F ∧ bounded T ∧
        bounded A ∧ bounded W ∧ bounded Y ∧
        B=9::C ∧ C=4::4::9::S ∧ exitCarry C.reverse 1=0 ∧
        exitCarry S.reverse 1=1 ∧ Terminal16State C 1 ∧ Terminal16State S 8 ∧
        P=aligned C 0 1 ∧ F=aligned S 0 1 ∧ exitCarry F.reverse 1=1 ∧
        H=9::T ∧ exitCarry H.reverse 1=0 ∧ exitCarry T.reverse 1=0 ∧
        T=paddedScan F 0 1 0 4 ∧ A=aligned T 1 1 ∧ exitCarry A.reverse 0=0 ∧
        17::18::9::T=paddedScan P 1 1 (8+exitCarry P.reverse 1) 4 ∧
        W++[4]=paddedScan A 1 0 9 2 ∧
        Q 21=7::10::3::0::8::9::4::4::9::S ∧
        Q 23=6::7::7::7::16::17::18::9::T ∧
        Q 25=5::9::10::11::10::11::15::7::W ∧
        Q 27=1::1::11::5::6::6::6::9::Y ∧ exitCarry Y.reverse 1=0 ∧
        FifteenSevenLateSuffix W Y ∧
        R++[10]=paddedScan (aligned Y 0 1) 1 1
          (8+exitCarry (aligned Y 0 1).reverse 1) 4 ∧
        (∃ f J t D a G w Z, bounded J ∧ bounded D ∧ bounded G ∧ bounded Z ∧
          F=f::J ∧ T=t::D ∧ A=a::G ∧ W=w::Z ∧
          D=paddedScan J (f/10) 1 ((f+exitCarry J.reverse 1)%10) 4 ∧
          G=aligned D ((t+1)/10) 1 ∧
          (a=9 → exitCarry G.reverse 0=0) ∧
          Z++[4]=paddedScan G ((a+1)/10) 0 ((a+exitCarry G.reverse 0)%10) 2 ∧
          ∃ s E, bounded E ∧ S=s::E ∧
            J=aligned E (s/10) 1 ∧ Terminal16State E (s-8) ∧
            SeventeenEighteenLateFirstRows s f t a w
              (exitCarry E.reverse 1) (exitCarry D.reverse 1)) ∧
        ((Y++[16]=phase38Scan (aligned W 0 0) 1
          (6+exitCarry (aligned W 0 0).reverse 0)) ∧
        exitCarry W.reverse 0=1 ∧ exitCarry Y.reverse 1=0 ∧
        (W.headD 0=9 ∨ W.headD 0=10 ∨ W.headD 0=11 ∨
          W.headD 0=14 ∨ W.headD 0=15) ∧
        ∃ w Z0 y T0 N a, bounded Z0 ∧ bounded T0 ∧ bounded N ∧
          W=w::Z0 ∧ Y=y::T0 ∧ N=aligned Z0 (w/10) 0 ∧
          aligned W 0 0=a::N ∧
          a=w%10+(w+exitCarry Z0.reverse 0)%10 ∧
          FifteenSevenFirstSuffixRows w (exitCarry Z0.reverse 0) a y
            (exitCarry N.reverse 0) ∧
          T0++[16]=phase38Scan N ((a+1)/10)
            ((a+exitCarry N.reverse 0)%10)))
    ) ∧
    ∀ B H E : List Nat,
      Q 21=7::10::3::0::8::B →
      Q 23=6::7::7::7::16::17::18::H →
      Q 21=7::10::3::0::8::9::4::4::9::16::E →
      ∃ C P S F T A W Y J D G Z C0 N K r,
        bounded C ∧ bounded P ∧ bounded S ∧ bounded F ∧ bounded T ∧
        bounded A ∧ bounded W ∧ bounded Y ∧ bounded E ∧
        bounded J ∧ bounded D ∧ bounded G ∧ bounded Z ∧
        bounded C0 ∧ bounded N ∧ bounded K ∧
        B=9::C ∧ C=4::4::9::S ∧ S=16::E ∧ E=9::C0 ∧
        exitCarry C.reverse 1=0 ∧ exitCarry S.reverse 1=1 ∧
        exitCarry E.reverse 1=0 ∧ exitCarry C0.reverse 1=0 ∧
        Terminal16State C 1 ∧ Terminal16State S 8 ∧
        Terminal16State E 8 ∧ Terminal16State C0 1 ∧
        P=aligned C 0 1 ∧ F=aligned S 0 1 ∧
        exitCarry F.reverse 1=1 ∧ F=12::J ∧ J=aligned E 1 1 ∧
        J=9::N ∧ N=aligned C0 1 1 ∧
        H=9::T ∧ exitCarry H.reverse 1=0 ∧ exitCarry T.reverse 1=0 ∧
        T=paddedScan F 0 1 0 4 ∧ T=2::D ∧ exitCarry D.reverse 1=0 ∧
        D=paddedScan J 1 1 ((12+exitCarry J.reverse 1)%10) 4 ∧
        D=paddedScan J 1 1 (2+exitCarry J.reverse 1) 4 ∧
        r=exitCarry N.reverse 1 ∧ r≤1 ∧
        D=(2+r)::K ∧ K=paddedScan N 1 1 ((9+r)%10) 4 ∧
        A=aligned T 1 1 ∧ exitCarry A.reverse 0=0 ∧
        A=5::G ∧ G=aligned D 0 1 ∧ W=15::Z ∧
        Z++[4]=paddedScan G 0 0 ((5+exitCarry G.reverse 0)%10) 2 ∧
        17::18::9::T=paddedScan P 1 1 (8+exitCarry P.reverse 1) 4 ∧
        W++[4]=paddedScan A 1 0 9 2 ∧
        Q 21=7::10::3::0::8::9::4::4::9::16::9::C0 ∧
        Q 23=6::7::7::7::16::17::18::9::2::D ∧
        Q 25=5::9::10::11::10::11::15::7::15::Z ∧
        Q 27=1::1::11::5::6::6::6::9::Y ∧ exitCarry Y.reverse 1=0 ∧
        FifteenSevenLateSuffix W Y ∧
        R++[10]=paddedScan (aligned Y 0 1) 1 1
          (8+exitCarry (aligned Y 0 1).reverse 1) 4
    ) ∧
    ∀ B H Z0 : List Nat,
      Q 21=7::10::3::0::8::B →
      Q 23=6::7::7::7::16::17::18::H →
      Q 25=5::9::10::11::10::11::15::7::14::Z0 →
      ∃ C P S F T A W Y E J D G C0 N K O V,
        bounded C ∧ bounded P ∧ bounded S ∧ bounded F ∧ bounded T ∧
        bounded A ∧ bounded W ∧ bounded Y ∧ bounded E ∧ bounded J ∧
        bounded D ∧ bounded G ∧ bounded Z0 ∧ bounded C0 ∧ bounded N ∧
        bounded K ∧ bounded O ∧ bounded V ∧
        B=9::C ∧ C=4::4::9::S ∧ S=15::E ∧ E=13::C0 ∧
        exitCarry C.reverse 1=0 ∧ exitCarry S.reverse 1=1 ∧
        exitCarry E.reverse 1=1 ∧ exitCarry C0.reverse 1=0 ∧
        Terminal16State C 1 ∧ Terminal16State S 8 ∧
        Terminal16State E 7 ∧ Terminal16State C0 6 ∧
        P=aligned C 0 1 ∧ F=aligned S 0 1 ∧
        exitCarry F.reverse 1=1 ∧ F=11::J ∧ J=aligned E 1 1 ∧
        J=7::N ∧ N=aligned C0 1 1 ∧
        H=9::T ∧ exitCarry H.reverse 1=0 ∧ exitCarry T.reverse 1=0 ∧
        T=paddedScan F 0 1 0 4 ∧ T=1::D ∧ exitCarry D.reverse 1=1 ∧
        D=paddedScan J 1 1 ((11+exitCarry J.reverse 1)%10) 4 ∧
        D=9::K ∧ exitCarry K.reverse 1=1 ∧
        K=paddedScan N 0 1 (7+exitCarry N.reverse 1) 4 ∧
        A=aligned T 1 1 ∧ exitCarry A.reverse 0=0 ∧
        A=4::G ∧ G=aligned D 0 1 ∧ G=9::O ∧ O=aligned K 0 1 ∧
        W=14::Z0 ∧ exitCarry Z0.reverse 0=1 ∧
        Z0++[4]=paddedScan G 0 0 ((4+exitCarry G.reverse 0)%10) 2 ∧
        Z0=(13+exitCarry O.reverse 0)::V ∧
        V++[4]=paddedScan O 0 0 ((9+exitCarry O.reverse 0)%10) 2 ∧
        17::18::9::T=paddedScan P 1 1 (8+exitCarry P.reverse 1) 4 ∧
        W++[4]=paddedScan A 1 0 9 2 ∧
        Q 21=7::10::3::0::8::9::4::4::9::15::13::C0 ∧
        Q 23=6::7::7::7::16::17::18::9::1::9::K ∧
        Q 25=5::9::10::11::10::11::15::7::14::(13+exitCarry O.reverse 0)::V ∧
        Q 27=1::1::11::5::6::6::6::9::Y ∧ exitCarry Y.reverse 1=0 ∧
        FifteenSevenLateSuffix W Y ∧
        R++[10]=paddedScan (aligned Y 0 1) 1 1
          (8+exitCarry (aligned Y 0 1).reverse 1) 4
    ) ∧
    ∀ B H E0 : List Nat,
      Q 21=7::10::3::0::8::B →
      Q 23=6::7::7::7::16::17::18::H →
      Q 21=7::10::3::0::8::9::4::4::9::17::E0 →
      ∃ C P S F T A W Y J D G Z C0 N K O V,
        bounded C ∧ bounded P ∧ bounded S ∧ bounded F ∧ bounded T ∧
        bounded A ∧ bounded W ∧ bounded Y ∧ bounded E0 ∧
        bounded J ∧ bounded D ∧ bounded G ∧ bounded Z ∧
        bounded C0 ∧ bounded N ∧ bounded K ∧ bounded O ∧ bounded V ∧
        B=9::C ∧ C=4::4::9::S ∧ S=17::E0 ∧ E0=9::C0 ∧
        exitCarry C.reverse 1=0 ∧ exitCarry S.reverse 1=1 ∧
        exitCarry E0.reverse 1=0 ∧ exitCarry C0.reverse 1=0 ∧
        Terminal16State C 1 ∧ Terminal16State S 8 ∧
        Terminal16State E0 9 ∧ Terminal16State C0 0 ∧
        P=aligned C 0 1 ∧ F=aligned S 0 1 ∧ exitCarry F.reverse 1=1 ∧
        F=14::J ∧ J=aligned E0 1 1 ∧ J=9::N ∧
        N=aligned C0 1 1 ∧ exitCarry N.reverse 1=0 ∧
        H=9::T ∧ exitCarry H.reverse 1=0 ∧ exitCarry T.reverse 1=0 ∧
        T=paddedScan F 0 1 0 4 ∧ T=4::D ∧ exitCarry D.reverse 1=0 ∧
        D=paddedScan J 1 1 ((14+exitCarry J.reverse 1)%10) 4 ∧
        D=4::K ∧ exitCarry K.reverse 1=1 ∧ K=paddedScan N 1 1 9 4 ∧
        A=aligned T 1 1 ∧ exitCarry A.reverse 0=0 ∧ A=9::G ∧
        G=aligned D 0 1 ∧ exitCarry G.reverse 0=0 ∧
        G=9::O ∧ O=aligned K 0 1 ∧ exitCarry O.reverse 0=0 ∧
        W=9::Z ∧ exitCarry Z.reverse 0=1 ∧
        Z++[4]=paddedScan G 1 0 9 2 ∧
        Z=9::V ∧ exitCarry V.reverse 0=1 ∧ V++[4]=paddedScan O 1 0 9 2 ∧
        17::18::9::T=paddedScan P 1 1 (8+exitCarry P.reverse 1) 4 ∧
        W++[4]=paddedScan A 1 0 9 2 ∧
        Q 21=7::10::3::0::8::9::4::4::9::17::9::C0 ∧
        Q 23=6::7::7::7::16::17::18::9::4::4::K ∧
        Q 25=5::9::10::11::10::11::15::7::9::9::V ∧
        Q 27=1::1::11::5::6::6::6::9::Y ∧ exitCarry Y.reverse 1=0 ∧
        FifteenSevenLateSuffix W Y ∧
        R++[10]=paddedScan (aligned Y 0 1) 1 1
          (8+exitCarry (aligned Y 0 1).reverse 1) 4
    ) ∧
    ∀ B H E : List Nat,
      Q 21=7::10::3::0::8::B →
      Q 23=6::7::7::7::16::17::18::H →
      Q 21=7::10::3::0::8::9::4::4::9::16::E →
      ∃ C P S F T A W Y J D G Z C0 N K r g O z V,
        bounded C ∧ bounded P ∧ bounded S ∧ bounded F ∧ bounded T ∧
        bounded A ∧ bounded W ∧ bounded Y ∧ bounded E ∧
        bounded J ∧ bounded D ∧ bounded G ∧ bounded Z ∧
        bounded C0 ∧ bounded N ∧ bounded K ∧ bounded O ∧ bounded V ∧
        B=9::C ∧ C=4::4::9::S ∧ S=16::E ∧ E=9::C0 ∧
        exitCarry C.reverse 1=0 ∧ exitCarry S.reverse 1=1 ∧
        exitCarry E.reverse 1=0 ∧ exitCarry C0.reverse 1=0 ∧
        Terminal16State C 1 ∧ Terminal16State S 8 ∧
        Terminal16State E 8 ∧ Terminal16State C0 1 ∧
        P=aligned C 0 1 ∧ F=aligned S 0 1 ∧
        exitCarry F.reverse 1=1 ∧ F=12::J ∧ J=aligned E 1 1 ∧
        J=9::N ∧ N=aligned C0 1 1 ∧
        H=9::T ∧ exitCarry H.reverse 1=0 ∧ exitCarry T.reverse 1=0 ∧
        T=paddedScan F 0 1 0 4 ∧ T=2::D ∧ exitCarry D.reverse 1=0 ∧
        D=paddedScan J 1 1 ((12+exitCarry J.reverse 1)%10) 4 ∧
        D=paddedScan J 1 1 (2+exitCarry J.reverse 1) 4 ∧
        r=exitCarry N.reverse 1 ∧ r≤1 ∧
        D=(2+r)::K ∧ K=paddedScan N 1 1 ((9+r)%10) 4 ∧
        A=aligned T 1 1 ∧ exitCarry A.reverse 0=0 ∧
        A=5::G ∧ G=aligned D 0 1 ∧ W=15::Z ∧
        Z++[4]=paddedScan G 0 0 ((5+exitCarry G.reverse 0)%10) 2 ∧
        17::18::9::T=paddedScan P 1 1 (8+exitCarry P.reverse 1) 4 ∧
        W++[4]=paddedScan A 1 0 9 2 ∧
        Q 21=7::10::3::0::8::9::4::4::9::16::9::C0 ∧
        Q 23=6::7::7::7::16::17::18::9::2::D ∧
        Q 25=5::9::10::11::10::11::15::7::15::Z ∧
        Q 27=1::1::11::5::6::6::6::9::Y ∧ exitCarry Y.reverse 1=0 ∧
        FifteenSevenLateSuffix W Y ∧
        R++[10]=paddedScan (aligned Y 0 1) 1 1
          (8+exitCarry (aligned Y 0 1).reverse 1) 4 ∧
        exitCarry G.reverse 0=0 ∧ exitCarry Z.reverse 0=1 ∧
        (Z.headD 0=10 ∨ Z.headD 0=11 ∨ Z.headD 0=12) ∧
        G=g::O ∧ O=aligned K 0 1 ∧
        g=4+2*r+exitCarry K.reverse 1 ∧ (g=5 ∨ g=6 ∨ g=7) ∧
        Z=z::V ∧ z=g+5 ∧ (z=10 ∨ z=11 ∨ z=12) ∧
        V++[4]=paddedScan O 0 0 (g+exitCarry O.reverse 0) 2 ∧
        Q 25=5::9::10::11::10::11::15::7::15::z::V ∧
        Y.headD 0=9 ∧ bounded R ∧ bounded (aligned Y 0 1) ∧
        R≠[] ∧ exitCarry R.reverse 1=1 ∧ R.headD 0=18 ∧
        (∃ y Y0 L k R0, bounded Y0 ∧ bounded L ∧ bounded R0 ∧
          Y=y::Y0 ∧ L=aligned Y0 0 1 ∧ aligned Y 0 1=k::L ∧ R=k::R0 ∧
          k=2*y+exitCarry Y0.reverse 1 ∧
          EightNinePhase28HeadRows y (exitCarry Y0.reverse 1) k ∧
          R0++[10]=paddedScan L 1 1 (k-10+exitCarry L.reverse 1) 4)
    ) ∧
    ∀ B H E0 : List Nat,
      Q 21=7::10::3::0::8::B →
      Q 23=6::7::7::7::16::17::18::H →
      Q 21=7::10::3::0::8::9::4::4::9::17::E0 →
      ∃ C P S F T A W Y J D G Z C0 N K O V N2 Y0 s L R0,
        bounded C ∧ bounded P ∧ bounded S ∧ bounded F ∧ bounded T ∧
        bounded A ∧ bounded W ∧ bounded Y ∧ bounded E0 ∧
        bounded J ∧ bounded D ∧ bounded G ∧ bounded Z ∧
        bounded C0 ∧ bounded N ∧ bounded K ∧ bounded O ∧ bounded V ∧
        B=9::C ∧ C=4::4::9::S ∧ S=17::E0 ∧ E0=9::C0 ∧
        exitCarry C.reverse 1=0 ∧ exitCarry S.reverse 1=1 ∧
        exitCarry E0.reverse 1=0 ∧ exitCarry C0.reverse 1=0 ∧
        Terminal16State C 1 ∧ Terminal16State S 8 ∧
        Terminal16State E0 9 ∧ Terminal16State C0 0 ∧
        P=aligned C 0 1 ∧ F=aligned S 0 1 ∧ exitCarry F.reverse 1=1 ∧
        F=14::J ∧ J=aligned E0 1 1 ∧ J=9::N ∧
        N=aligned C0 1 1 ∧ exitCarry N.reverse 1=0 ∧
        H=9::T ∧ exitCarry H.reverse 1=0 ∧ exitCarry T.reverse 1=0 ∧
        T=paddedScan F 0 1 0 4 ∧ T=4::D ∧ exitCarry D.reverse 1=0 ∧
        D=paddedScan J 1 1 ((14+exitCarry J.reverse 1)%10) 4 ∧
        D=4::K ∧ exitCarry K.reverse 1=1 ∧ K=paddedScan N 1 1 9 4 ∧
        A=aligned T 1 1 ∧ exitCarry A.reverse 0=0 ∧ A=9::G ∧
        G=aligned D 0 1 ∧ exitCarry G.reverse 0=0 ∧
        G=9::O ∧ O=aligned K 0 1 ∧ exitCarry O.reverse 0=0 ∧
        W=9::Z ∧ exitCarry Z.reverse 0=1 ∧
        Z++[4]=paddedScan G 1 0 9 2 ∧
        Z=9::V ∧ exitCarry V.reverse 0=1 ∧ V++[4]=paddedScan O 1 0 9 2 ∧
        17::18::9::T=paddedScan P 1 1 (8+exitCarry P.reverse 1) 4 ∧
        W++[4]=paddedScan A 1 0 9 2 ∧
        Q 21=7::10::3::0::8::9::4::4::9::17::9::C0 ∧
        Q 23=6::7::7::7::16::17::18::9::4::4::K ∧
        Q 25=5::9::10::11::10::11::15::7::9::9::V ∧
        Q 27=1::1::11::5::6::6::6::9::Y ∧ exitCarry Y.reverse 1=0 ∧
        FifteenSevenLateSuffix W Y ∧
        R++[10]=paddedScan (aligned Y 0 1) 1 1
          (8+exitCarry (aligned Y 0 1).reverse 1) 4 ∧
        bounded R ∧ bounded (aligned Y 0 1) ∧ W=9::9::V ∧
        R≠[] ∧ exitCarry R.reverse 1=1 ∧ (R.headD 0=13 ∨ R.headD 0=14) ∧
        bounded N2 ∧ bounded Y0 ∧ bounded L ∧ bounded R0 ∧
        N2=aligned V 0 0 ∧ s=exitCarry N2.reverse 0 ∧ s≤1 ∧
        aligned W 0 0=9::9::N2 ∧
        Y=(6+s)::((9+s)%10)::Y0 ∧
        Y0++[16]=phase38Scan N2 1 ((9+s)%10) ∧
        ((s=0 ∧ exitCarry Y0.reverse 1=1) ∨ s=1) ∧
        L=aligned (((9+s)%10)::Y0) 0 1 ∧
        aligned Y 0 1=(13+s)::L ∧ R=(13+s)::R0 ∧
        R0++[10]=paddedScan L 1 1 (3+s+exitCarry L.reverse 1) 4 ∧
        Q 27=1::1::11::5::6::6::6::9::(6+s)::((9+s)%10)::Y0 ∧
        Q 29=highThreeTargetPrefix++((13+s)::R0)
    ) ∧
    ∀ B H E0 : List Nat,
      Q 21=7::10::3::0::8::B →
      Q 23=6::7::7::7::16::17::18::H →
      Q 21=7::10::3::0::8::9::4::4::9::9::E0 →
      ∃ C P S F T A W Y J D G Z C0 N K O V N2 Y0 s L R0,
        bounded C ∧ bounded P ∧ bounded S ∧ bounded F ∧ bounded T ∧
        bounded A ∧ bounded W ∧ bounded Y ∧ bounded E0 ∧
        bounded J ∧ bounded D ∧ bounded G ∧ bounded Z ∧
        bounded C0 ∧ bounded N ∧ bounded K ∧ bounded O ∧ bounded V ∧
        B=9::C ∧ C=4::4::9::S ∧ S=9::E0 ∧ E0=9::C0 ∧
        exitCarry C.reverse 1=0 ∧ exitCarry S.reverse 1=1 ∧
        exitCarry E0.reverse 1=1 ∧ exitCarry C0.reverse 1=1 ∧
        Terminal16State C 1 ∧ Terminal16State S 8 ∧
        Terminal16State E0 1 ∧ Terminal16State C0 8 ∧
        P=aligned C 0 1 ∧ F=aligned S 0 1 ∧ exitCarry F.reverse 1=1 ∧
        F=9::J ∧ J=aligned E0 0 1 ∧ exitCarry J.reverse 1=1 ∧
        J=9::N ∧ N=aligned C0 0 1 ∧ exitCarry N.reverse 1=1 ∧
        H=9::T ∧ exitCarry H.reverse 1=0 ∧ exitCarry T.reverse 1=0 ∧
        T=paddedScan F 0 1 0 4 ∧ T=9::D ∧ exitCarry D.reverse 1=0 ∧
        D=paddedScan J 0 1 0 4 ∧
        D=9::K ∧ exitCarry K.reverse 1=0 ∧ K=paddedScan N 0 1 0 4 ∧
        A=aligned T 1 1 ∧ exitCarry A.reverse 0=0 ∧ A=9::G ∧
        G=aligned D 1 1 ∧ exitCarry G.reverse 0=0 ∧
        G=9::O ∧ O=aligned K 1 1 ∧ exitCarry O.reverse 0=0 ∧
        W=9::Z ∧ exitCarry Z.reverse 0=1 ∧
        Z++[4]=paddedScan G 1 0 9 2 ∧
        Z=9::V ∧ exitCarry V.reverse 0=1 ∧ V++[4]=paddedScan O 1 0 9 2 ∧
        17::18::9::T=paddedScan P 1 1 (8+exitCarry P.reverse 1) 4 ∧
        W++[4]=paddedScan A 1 0 9 2 ∧
        Q 21=7::10::3::0::8::9::4::4::9::9::9::C0 ∧
        Q 23=6::7::7::7::16::17::18::9::9::9::K ∧
        Q 25=5::9::10::11::10::11::15::7::9::9::V ∧
        Q 27=1::1::11::5::6::6::6::9::Y ∧ exitCarry Y.reverse 1=0 ∧
        FifteenSevenLateSuffix W Y ∧
        R++[10]=paddedScan (aligned Y 0 1) 1 1
          (8+exitCarry (aligned Y 0 1).reverse 1) 4 ∧
        bounded R ∧ bounded (aligned Y 0 1) ∧ W=9::9::V ∧
        R≠[] ∧ exitCarry R.reverse 1=1 ∧ (R.headD 0=13 ∨ R.headD 0=14) ∧
        bounded N2 ∧ bounded Y0 ∧ bounded L ∧ bounded R0 ∧
        N2=aligned V 0 0 ∧ s=exitCarry N2.reverse 0 ∧ s≤1 ∧
        aligned W 0 0=9::9::N2 ∧
        Y=(6+s)::((9+s)%10)::Y0 ∧
        Y0++[16]=phase38Scan N2 1 ((9+s)%10) ∧
        ((s=0 ∧ exitCarry Y0.reverse 1=1) ∨ s=1) ∧
        L=aligned (((9+s)%10)::Y0) 0 1 ∧
        aligned Y 0 1=(13+s)::L ∧ R=(13+s)::R0 ∧
        R0++[10]=paddedScan L 1 1 (3+s+exitCarry L.reverse 1) 4 ∧
        Q 27=1::1::11::5::6::6::6::9::(6+s)::((9+s)%10)::Y0 ∧
        Q 29=highThreeTargetPrefix++((13+s)::R0) := by
  have hWhole := returning_high_three_six_zero_eight_seventeen_late_thirteen_fourteen_sources
    Q h R h29 h23head
  refine ⟨hWhole,?_⟩
  intro B H E0 hQ hHigh hSource
  obtain ⟨C,P,S,F,T,A,W,Y,hC,hP,hS,hF,hT,hA,hW,hY,hB9,hC449,hCr,hSr,
    hCstate,hSstate,hPword,hFword,hFr,hH9,hHr,hTr,hTmap,hAword,hAr,
    hMap,hFinal,hQ21,hQ23,hQ25,hQ27,hYr,hFifteen,h28,hRefined,hShared⟩ :=
    hWhole.1.1.1.1.1.2 B H hQ hHigh
  obtain ⟨f,J,t,D,a,G,w,Z,hJ,hD,hG,hZ,hFshape,hTshape,hAshape,hWshape,
    hDcut,hGword,hG9r,hZcut,s0,E,hE,hSshape,hJword,hEstate,hRows⟩ := hRefined
  have hS9 : S=9::E0 := by
    exact (List.cons.inj ((List.cons.inj ((List.cons.inj ((List.cons.inj ((List.cons.inj ((List.cons.inj ((List.cons.inj ((List.cons.inj ((List.cons.inj (hQ21.symm.trans hSource)).2)).2)).2)).2)).2)).2)).2)).2)).2
  have hParts : s0=9 ∧ E=E0 := List.cons.inj (hSshape.symm.trans hS9)
  have hSelected : s0=9 ∧ f=9 ∧ t=9 ∧ a=9 ∧ w=9 ∧
      exitCarry E.reverse 1=1 ∧ exitCarry D.reverse 1=0 := by
    rcases hRows with h17|h9|h14|h150|h151|h16
    · exact False.elim ((by decide : (9:Nat)≠17) (hParts.1.symm.trans h17.1))
    · exact h9
    · exact False.elim ((by decide : (9:Nat)≠14) (hParts.1.symm.trans h14.1))
    · exact False.elim ((by decide : (9:Nat)≠15) (hParts.1.symm.trans h150.1))
    · exact False.elim ((by decide : (9:Nat)≠15) (hParts.1.symm.trans h151.1))
    · exact False.elim ((by decide : (9:Nat)≠16) (hParts.1.symm.trans h16.1))
  obtain ⟨hs9,hf9,ht9,ha9,hw9,hEr,hDr⟩ := hSelected
  have hW9 : W=9::Z := by simpa only [hw9] using hWshape
  obtain ⟨_,_,_,_,w0,Z1,y,Y1,N0,a0,hZ1,hY1,hN0,hW0,
    hY0,hNword0,hAW,hCoeff,hSeven,hYtail⟩ := hShared
  have hLateParts : w0=9 ∧ Z1=Z := List.cons.inj (hW0.symm.trans hW9)
  have hZ1r : exitCarry Z1.reverse 0=1 := by
    rcases hSeven with h9|h100|h101|h11|h14|h150|h151
    · exact h9.2.1
    · exact False.elim ((by decide : (9:Nat)≠10) (hLateParts.1.symm.trans h100.1))
    · exact False.elim ((by decide : (9:Nat)≠10) (hLateParts.1.symm.trans h101.1))
    · exact False.elim ((by decide : (9:Nat)≠11) (hLateParts.1.symm.trans h11.1))
    · exact False.elim ((by decide : (9:Nat)≠14) (hLateParts.1.symm.trans h14.1))
    · exact False.elim ((by decide : (9:Nat)≠15) (hLateParts.1.symm.trans h150.1))
    · exact False.elim ((by decide : (9:Nat)≠15) (hLateParts.1.symm.trans h151.1))
  have hZr : exitCarry Z.reverse 0=1 := by simpa only [hLateParts.2] using hZ1r
  have hE0 : bounded E0 := by simpa only [hParts.2] using hE
  have hE0r : exitCarry E0.reverse 1=1 := by simpa only [hParts.2] using hEr
  have hEState : Terminal16State E0 1 := by
    simpa only [hParts.2,hs9,Nat.reduceSub] using hEstate
  have hJ01 : J=aligned E0 0 1 := by
    simpa only [hParts.2,hs9,Nat.reduceDiv] using hJword
  have hF9 : F=9::J := by simpa only [hf9] using hFshape
  have hJrBound : exitCarry J.reverse 1≤1 := exit_bound J.reverse 1 (by decide)
    (fun x hx => hJ x (List.mem_reverse.mp hx))
  have hJquot : (9+exitCarry J.reverse 1)/10=1 := by
    simpa only [hF9,List.reverse_cons,exit_append,exitCarry] using hFr
  have hJr : exitCarry J.reverse 1=1 := by
    rcases Nat.eq_or_lt_of_le hJrBound with hEq|hLt
    · exact hEq
    · have hZero : exitCarry J.reverse 1=0 :=
        Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hLt)
      have hBad : (0:Nat)=1 := by
        simpa only [hZero,Nat.reduceAdd,Nat.reduceDiv] using hJquot
      exact False.elim ((by decide : (0:Nat)≠1) hBad)
  have hDnormal : D=paddedScan J 0 1 0 4 := by
    simpa only [hf9,hJr,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] using hDcut
  have hG11 : G=aligned D 1 1 := by
    simpa only [ht9,Nat.reduceAdd,Nat.reduceDiv] using hGword
  have hGr : exitCarry G.reverse 0=0 := hG9r ha9
  have hZ9 : Z++[4]=paddedScan G 1 0 9 2 := by
    simpa only [ha9,hGr,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hZcut
  obtain ⟨_,_,_,_,_,_,_,_,_,_,C0,N,K,O,V,hC0,hN,hK,hO,hV,
    hE9,hC0r,hC0state,hJ9,hNword,hNr,hD9,hKr,hKcut,hG9,hOword,hOr,
    hZnew,hVr,hVcut⟩ :=
    phase20_phase22_phase24_nine_nine_residual_sources E0 J D G Z
      hE0 hJ hD hG hZ hE0r hEState hJ01 hJr hDnormal hDr hG11 hGr hZ9 hZr
  have hT9 : T=9::D := by simpa only [ht9] using hTshape
  have hA9 : A=9::G := by simpa only [ha9] using hAshape
  have h21new : Q 21=7::10::3::0::8::9::4::4::9::9::9::C0 := by
    simpa only [hE9] using hSource
  have h23new : Q 23=6::7::7::7::16::17::18::9::9::9::K := by
    simpa only [hT9,hD9] using hQ23
  have h25new : Q 25=5::9::10::11::10::11::15::7::9::9::V := by
    simpa only [hW9,hZnew] using hQ25
  have hW99 : W=9::9::V := by simpa only [hZnew] using hW9
  obtain ⟨hTrace23,hTrace27,Yp,hYp,hQ270,hKYp,hYpr,h28fullp,h28tailp,
    hTenp,hFifteenp⟩ := hWhole.1.1.1.1.1.1.1.1.1.2
  have hYY : Y=Yp := (List.cons.inj ((List.cons.inj ((List.cons.inj ((List.cons.inj ((List.cons.inj ((List.cons.inj ((List.cons.inj ((List.cons.inj (hQ27.symm.trans hQ270)).2)).2)).2)).2)).2)).2)).2)).2
  have hKY : bounded (aligned Y 0 1) := by simpa only [←hYY] using hKYp
  rcases hTrace27 with ⟨_,_,_,_,_,_,_,hQ29Bound,_⟩
  have hR : bounded R := by
    intro x hx
    apply hQ29Bound x
    rw [h29]
    exact List.mem_append_right _ hx
  obtain ⟨_,hNW,h26,hWr,hWne,hWlo,hWhi,h26tail,hYstate⟩ := hFifteen
  obtain ⟨_,_,_,_,_,hRne,hRr,hRheads,N2,Y0,s,L,R0,
    _,hN2,hY0b,hL,hR0,hN2word,hsDef,hs,hN2full,hYnew,hY0cut,hNewRows,
    hLword,hKYword,hRword,hR0cut⟩ :=
    phase26_phase28_nine_nine_thirteen_fourteen_sources W V Y R
      hW hY hR hNW hKY hW99 hVr hYr h26tail h28
  have h27new : Q 27=1::1::11::5::6::6::6::9::(6+s)::((9+s)%10)::Y0 := by
    simpa only [hYnew] using hQ27
  have h29new : Q 29=highThreeTargetPrefix++((13+s)::R0) := by
    simpa only [hRword] using h29
  exact ⟨C,P,S,F,T,A,W,Y,J,D,G,Z,C0,N,K,O,V,N2,Y0,s,L,R0,
    hC,hP,hS,hF,hT,hA,hW,hY,hE0,hJ,hD,hG,hZ,hC0,hN,hK,hO,hV,
    hB9,hC449,hS9,hE9,hCr,hSr,hE0r,hC0r,hCstate,hSstate,hEState,hC0state,
    hPword,hFword,hFr,hF9,hJ01,hJr,hJ9,hNword,hNr,hH9,hHr,hTr,hTmap,
    hT9,hDr,hDnormal,hD9,hKr,hKcut,hAword,hAr,hA9,hG11,hGr,hG9,hOword,hOr,
    hW9,hZr,hZ9,hZnew,hVr,hVcut,hMap,hFinal,h21new,h23new,h25new,hQ27,hYr,
    ⟨hW,hNW,h26,hWr,hWne,hWlo,hWhi,h26tail,hYstate⟩,h28,
    hR,hKY,hW99,hRne,hRr,hRheads,hN2,hY0b,hL,hR0,hN2word,hsDef,hs,
    hN2full,hYnew,hY0cut,hNewRows,hLword,hKYword,hRword,hR0cut,h27new,h29new⟩

#print axioms returning_high_three_six_zero_eight_nine_pair_late_sources
end PhaseTwentyTwoTwentyEightHighThreeSixZeroEightNinePairLateActual
end UniformCapLeftTailDynamics

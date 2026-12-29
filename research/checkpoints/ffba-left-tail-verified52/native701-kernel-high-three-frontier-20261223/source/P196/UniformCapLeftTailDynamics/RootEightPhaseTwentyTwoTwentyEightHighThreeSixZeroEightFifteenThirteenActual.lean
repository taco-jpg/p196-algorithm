import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwoTwentyEightHighThreeSixZeroEightSixteenNineActual
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwoSeventeenEighteenFifteenThirteenSources

/-! Keep the entire current u8 parent. Its SAME17,18 / late14 row
forces the earlier following source13 with zero reflected exit. All
phase20/22/24/26/28 equations retain their actual words.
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
namespace PhaseTwentyTwoTwentyEightHighThreeSixZeroEightFifteenThirteenActual

theorem returning_high_three_six_zero_eight_fifteen_thirteen_sources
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
          (8+exitCarry (aligned Y 0 1).reverse 1) 4 := by
  have hWhole := returning_high_three_six_zero_eight_sixteen_nine_sources
    Q h R h29 h23head
  refine ⟨hWhole,?_⟩
  intro B H Z0 hQ hHigh hSource
  obtain ⟨C,P,S,F,T,A,W,Y,hC,hP,hS,hF,hT,hA,hW,hY,hB9,hC449,hCr,hSr,
    hCstate,hSstate,hPword,hFword,hFr,hH9,hHr,hTr,hTmap,hAword,hAr,
    hMap,hFinal,hQ21,hQ23,hQ25,hQ27,hYr,hFifteen,h28,hRefined,hShared⟩ :=
    hWhole.1.2 B H hQ hHigh
  obtain ⟨f,J,t,D,a,G,w,Z,hJ,hD,hG,hZ,hFshape,hTshape,hAshape,hWshape,
    hDcut,hGword,hG9r,hZcut,s,E,hE,hSshape,hJword,hEstate,hRows⟩ := hRefined
  have hW14 : W=14::Z0 := by
    exact (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (hQ25.symm.trans hSource)).2).2).2).2).2).2).2).2
  have hParts : w=14 ∧ Z=Z0 := List.cons.inj (hWshape.symm.trans hW14)
  have hSelected : s=15 ∧ f=11 ∧ t=1 ∧ a=4 ∧ w=14 ∧
      exitCarry E.reverse 1=1 ∧ exitCarry D.reverse 1=1 := by
    rcases hRows with h17|h9|h14|h150|h151|h16
    · exact False.elim ((by decide : (14:Nat)≠9)
        (hParts.1.symm.trans h17.2.2.2.2.1))
    · exact False.elim ((by decide : (14:Nat)≠9)
        (hParts.1.symm.trans h9.2.2.2.2.1))
    · exact False.elim ((by decide : (14:Nat)≠9)
        (hParts.1.symm.trans h14.2.2.2.2.1))
    · exact False.elim ((by decide : (14:Nat)≠11)
        (hParts.1.symm.trans h150.2.2.2.2.1))
    · exact h151
    · exact False.elim ((by decide : (14:Nat)≠15)
        (hParts.1.symm.trans h16.2.2.2.2.1))
  obtain ⟨hs15,hf11,ht1,ha4,hw14,hEr,hDr⟩ := hSelected
  obtain ⟨h26tail,hWr,hYr0,hCover,w0,Z1,y,Y1,N0,a0,hZ1,hY1,hN0,hW0,
    hY0,hNword0,hAW,hCoeff,hSeven,hYtail⟩ := hShared
  have hLateParts : w0=14 ∧ Z1=Z0 := List.cons.inj (hW0.symm.trans hW14)
  have hZ1r : exitCarry Z1.reverse 0=1 := by
    rcases hSeven with h9|h100|h101|h11|h14|h150|h151
    · exact False.elim ((by decide : (14:Nat)≠9) (hLateParts.1.symm.trans h9.1))
    · exact False.elim ((by decide : (14:Nat)≠10) (hLateParts.1.symm.trans h100.1))
    · exact False.elim ((by decide : (14:Nat)≠10) (hLateParts.1.symm.trans h101.1))
    · exact False.elim ((by decide : (14:Nat)≠11) (hLateParts.1.symm.trans h11.1))
    · exact h14.2.1
    · exact False.elim ((by decide : (14:Nat)≠15) (hLateParts.1.symm.trans h150.1))
    · exact False.elim ((by decide : (14:Nat)≠15) (hLateParts.1.symm.trans h151.1))
  have hZ0r : exitCarry Z0.reverse 0=1 := by simpa only [hLateParts.2] using hZ1r
  have hZ0 : bounded Z0 := by simpa only [hParts.2] using hZ
  have hEState : Terminal16State E 7 := by
    simpa only [hs15,Nat.reduceSub] using hEstate
  have hJ11 : J=aligned E 1 1 := by
    simpa only [hs15,Nat.reduceDiv] using hJword
  have hD11 : D=paddedScan J 1 1 ((11+exitCarry J.reverse 1)%10) 4 := by
    simpa only [hf11,Nat.reduceDiv] using hDcut
  have hG01 : G=aligned D 0 1 := by
    simpa only [ht1,Nat.reduceAdd,Nat.reduceDiv] using hGword
  have hZ4 : Z0++[4]=paddedScan G 0 0 ((4+exitCarry G.reverse 0)%10) 2 := by
    simpa only [hParts.2,ha4,Nat.reduceAdd,Nat.reduceDiv] using hZcut
  obtain ⟨_,_,_,_,_,_,_,_,C0,N,K,O,V,hC0,hN,hK,hO,hV,hE13,hC0r,hC0state,
    hJ7,hNword,hD9,hKr,hKcut,hG9,hOword,hZnew,hVcut⟩ :=
    phase20_phase22_phase24_fifteen_following_thirteen_sources E J D G Z0
      hE hJ hD hG hZ0 hEr hEState hJ11 hD11 hDr hG01 hZ4 hZ0r
  have hS15 : S=15::E := by simpa only [hs15] using hSshape
  have hF11 : F=11::J := by simpa only [hf11] using hFshape
  have hT1 : T=1::D := by simpa only [ht1] using hTshape
  have hA4 : A=4::G := by simpa only [ha4] using hAshape
  have h21new : Q 21=7::10::3::0::8::9::4::4::9::15::13::C0 := by
    simpa only [hS15,hE13] using hQ21
  have h23new : Q 23=6::7::7::7::16::17::18::9::1::9::K := by
    simpa only [hT1,hD9] using hQ23
  have h25new : Q 25=5::9::10::11::10::11::15::7::14::
      (13+exitCarry O.reverse 0)::V := by
    simpa only [hZnew] using hSource
  exact ⟨C,P,S,F,T,A,W,Y,E,J,D,G,C0,N,K,O,V,
    hC,hP,hS,hF,hT,hA,hW,hY,hE,hJ,hD,hG,hZ0,hC0,hN,hK,hO,hV,
    hB9,hC449,hS15,hE13,hCr,hSr,hEr,hC0r,hCstate,hSstate,hEState,hC0state,
    hPword,hFword,hFr,hF11,hJ11,hJ7,hNword,hH9,hHr,hTr,hTmap,hT1,hDr,
    hD11,hD9,hKr,hKcut,hAword,hAr,hA4,hG01,hG9,hOword,hW14,hZ0r,hZ4,hZnew,
    hVcut,hMap,hFinal,h21new,h23new,h25new,hQ27,hYr,hFifteen,h28⟩

#print axioms returning_high_three_six_zero_eight_fifteen_thirteen_sources
end PhaseTwentyTwoTwentyEightHighThreeSixZeroEightFifteenThirteenActual
end UniformCapLeftTailDynamics

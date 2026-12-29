import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwoTwentyEightHighThreeSixZeroEightThirteenLateActual
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwoSeventeenEighteenLateHeadSources

/-! Retain the entire current u8 parent. The SAME17,18 arm now has six
correlated phase20/22/24 first-source rows, joined to its actual15,7
phase25/27 suffix map. Every earlier physical parent and complete map
remains returned. No whole-arm exclusion is claimed.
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
namespace PhaseTwentyTwoTwentyEightHighThreeSixZeroEightSeventeenEighteenLateActual

theorem returning_high_three_six_zero_eight_seventeen_eighteen_late_sources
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
            ((a+exitCarry N.reverse 0)%10))) := by
  have hWhole := returning_high_three_six_zero_eight_thirteen_late_sources
    Q h R h29 h23head
  refine ⟨hWhole,?_⟩
  intro B H hQ hHigh
  obtain ⟨C,P,S,F,T,A,W,hC,hP,hS,hF,hT,hA,hB9,hC449,hCr,hSr,
    hCstate,hSstate,hPword,hFword,hFr,hH9,hHr,hTr,hTmap,hAword,hAr,
    hMap,hFinal,hQ21,hQ23,hQ25⟩ := hWhole.1.1.1.1.2 B H hQ hHigh
  obtain ⟨hTrace23,hTrace27,Y,hY,hQ27,hK,hYr,h28full,h28tail,
    hTen,hFifteen⟩ := hWhole.1.1.1.2
  have hFifteenWhole := hFifteen W hQ25
  have hQ25Bound : bounded (Q 25) := by
    rcases hTrace23 with ⟨_,_,_,_,_,_,_,_,hBound,_⟩
    exact hBound
  have hW : bounded W := by
    intro a ha
    apply hQ25Bound a
    rw [hQ25]
    change a∈([5,9,10,11,10,11,15,7] : List Nat)++W
    exact List.mem_append_right _ ha
  obtain ⟨_,hN,h26,hWr,hWne,hWlo,hWhi,h26tail,hYstate⟩ := hFifteenWhole
  have hShared := phase26_fifteen_seven_head_sources W Y hW hY hN hWr hYr h26tail
  have hWh : W.headD 0=9 ∨ W.headD 0=10 ∨ W.headD 0=11 ∨
      W.headD 0=14 ∨ W.headD 0=15 := hShared.2.2.2.1
  obtain ⟨_,_,_,_,_,_,_,_,_,hRefined⟩ :=
    phase20_phase22_phase24_seventeen_eighteen_late_sources S F T A W
      hS hF hT hA hW hSr hSstate hFword hFr hTmap hTr hAword hAr hFinal hWh
  exact ⟨C,P,S,F,T,A,W,Y,hC,hP,hS,hF,hT,hA,hW,hY,
    hB9,hC449,hCr,hSr,hCstate,hSstate,hPword,hFword,hFr,hH9,hHr,hTr,
    hTmap,hAword,hAr,hMap,hFinal,hQ21,hQ23,hQ25,hQ27,hYr,
    ⟨hW,hN,h26,hWr,hWne,hWlo,hWhi,h26tail,hYstate⟩,
    h28tail,hRefined,hShared⟩

#print axioms returning_high_three_six_zero_eight_seventeen_eighteen_late_sources
end PhaseTwentyTwoTwentyEightHighThreeSixZeroEightSeventeenEighteenLateActual
end UniformCapLeftTailDynamics

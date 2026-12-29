import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwoTwentyEightHighThreeSixZeroEightPairsActual
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwoThirteenEightFourSourceRefinement
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwoAlignedNineReverseZeroSources

/-! Retain the entire three-row actual u8 parent. In its actual13,8 row,
the SAME phase22 and phase20 words force Q21 residual2,6; the phase24
tail is retained with the same neutral suffix. No full u8 exclusion.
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
namespace PhaseTwentyTwoTwentyEightHighThreeSixZeroEightThirteenActual

theorem returning_high_three_six_zero_eight_thirteen_sources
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
        Q 25=5::9::10::11::10::11::15::7::Z) := by
  have hWhole := returning_high_three_six_zero_eight_pairs_sources Q h R h29 h23head
  refine ⟨hWhole,?_⟩
  intro B H hQ hLow
  obtain ⟨V,M,K,L,C,P,D,N,hB,hM,hK,hL,hC,hP,hD,hN,hCne,
    hBr,hBf,hMword,hKmap,hFifth,hB9,hCr,hPword,hM18,hK16,
    hQ21,hQ23,hQ25,hDmap,hDr,hNword,hL13,hVmap,hNext,
    hMap20,hQ22,hMap22,hQ24,hMap24,hCut,hRows,hActual⟩ := hWhole.2 B hQ
  have hD13 : D=13::8::H := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (hQ23.symm.trans hLow)).2).2).2).2).2
  have hDhead : D.headD 0=13 := by simpa only [hD13,List.headD_cons]
  have hCstate : Terminal16State C 1 := hCut
  obtain ⟨d,a,G,E,F,H0,A,Z,hDs,hPs,hG,hE,hF,hH0,hA,hEne,ha,hi,
    hFword,hEcut,hStep,hCases⟩ := hRows
  rcases hCases with h13|h1711|h1718
  · rcases h13 with ⟨hd,hEr,hE8,hHr,hN7,hFshape,hHword,hV,hAr,hFinal⟩
    have hDshape : D=13::8::H0 := by simpa only [hd,hE8] using hDs
    have hHH : H=H0 := (List.cons.inj (List.cons.inj
      (hD13.symm.trans hDshape)).2).2
    have hHbound : bounded H := by simpa only [←hHH] using hH0
    have hHreverse : exitCarry H.reverse 1=0 := by simpa only [←hHH] using hHr
    have hHneutral : aligned H 0 1=9::A := by simpa only [←hHH] using hHword
    obtain ⟨_,_,x,T,hHshape,hT,hx,hAword,hNeutral⟩ :=
      aligned_nine_reverse_zero_sources H A 0 hHbound (by decide) hHreverse hHneutral
    rcases hNeutral with hLowPort|hHighPort
    · rcases hLowPort with ⟨_,hx4,hTr⟩
      have hH4 : H=4::T := by simpa only [hx4] using hHshape
      have hAword0 : A=aligned T 0 1 := by
        simpa only [hx4,Nat.add_zero,Nat.reduceDiv] using hAword
      have hRawMap : 13::8::4::T=paddedScan P 1 1
          (8+exitCarry P.reverse 1) 4 := by
        simpa only [hH4] using hD13.symm.trans hDmap
      obtain ⟨_,_,_,_,S,hS,hC26,hSr,hSstate⟩ :=
        phase20_phase22_thirteen_eight_four_sources C P T hC hP hCr hPword
          hCstate hRawMap
      exact ⟨C,P,T,S,A,Z,hC,hP,hT,hS,hA,hB9,hC26,hCr,hSr,hH4,hTr,
        hPword,hAword0,hAr,hCstate,hSstate,hRawMap,hFinal,
        by simpa only [hC26] using hQ21,
        by simpa only [hH4] using hLow,
        by simpa only [hV] using hQ25⟩
    · exact False.elim ((by decide : (0:Nat)≠1) hHighPort.1)
  · have hHead17 : D.headD 0=17 := by
      simpa only [hDs,h1711.1,List.headD_cons]
    exact False.elim ((by decide : (13:Nat)≠17) (hDhead.symm.trans hHead17))
  · have hHead17 : D.headD 0=17 := by
      simpa only [hDs,h1718.1,List.headD_cons]
    exact False.elim ((by decide : (13:Nat)≠17) (hDhead.symm.trans hHead17))

#print axioms returning_high_three_six_zero_eight_thirteen_sources
end PhaseTwentyTwoTwentyEightHighThreeSixZeroEightThirteenActual
end UniformCapLeftTailDynamics

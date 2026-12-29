import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwoTwentyEightHighThreeSixZeroThreeLateSuffixActual
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourSixTenZeroThreeFifteenHighFour

/-! Apply the same actual late-suffix bound to the original correlated rows.
The whole physical parent and both complete late maps are retained first.
SOURCE_ONLY_UNCOMPILED. -/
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
open PhaseTwentyTwoTwentyEightHighThreeSixFifthTenActual
open PhaseTwentyTwoSixTenZeroThreeSevenSources
open PhaseTwentySevenTenTwoCellBounds PhaseThirtyNinePrefixFilters
open PhaseTwentyTwoTwentyEightHighThreeSixZeroFollowingActual
open PhaseTwentyTwentyFourSixTenZeroOneExclusion
open PhaseTwentyTwoTwentyEightHighThreeSixZeroOneExclusionActual
open PhaseTwentyTwentyFourSixTenZeroSixExclusion PhaseTwentyFiveHighThreeSixthElevenPrefix
open PhaseTwentyTwoTwentyEightHighThreeSixZeroThreeEightActual
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseTwentyTwentyFourSixTenZeroThreeTwelveExclusion
open PhaseTwentyFourFourThirteenElevenOneSources
open PhaseTwentyTwoTwentyEightHighThreeSixZeroThreeSixteenActual
open PhaseTwentyTwentyFourSixTenZeroThreeSixteenSources
open PhaseTwentyTwentyFourSixTenZeroThreeTenExclusion
open PhaseTwentyTwentyFourSixTenZeroThreeFifteenResidual
open PhaseTwentyTwentyFourSixTenZeroThreeFifteenLowZero
open PhaseTwentyTwoTwentyEightHighThreeSixZeroThreeFifteenActual
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
open PhaseTwentyEightPrefix
open PhaseTwentySixTwentyEightFifteenSevenSuffix
open PhaseTwentyTwoTwentyEightHighThreeSixZeroThreeFifteenResidualActual
open PhaseTwentyTwoTwentyEightHighThreeSixZeroThreeLateSuffixActual
open PhaseTwentyTwentyFourSixTenZeroThreeFifteenLowFour
open PhaseTwentyTwentyFourSixTenZeroThreeFifteenHighFour
namespace PhaseTwentyTwoTwentyEightHighThreeSixZeroThreeLateRowsActual

abbrev ZeroThreeFifteenLateRows (B X W : List Nat) : Prop :=
  (∃ T N H G P,
    bounded T ∧ bounded N ∧ bounded H ∧ bounded G ∧ bounded P ∧ T≠[] ∧
    B=9::12::6::0::4::T ∧ X=6::7::7::7::16::13::8::4::G ∧
    exitCarry T.reverse 1=1 ∧ exitCarry T 0=1 ∧ Terminal16State T 4 ∧
    N=aligned T 0 1 ∧ G=(9+exitCarry N.reverse 1)::H ∧
    H=paddedScan N 0 1 ((9+exitCarry N.reverse 1)%10) 4 ∧
    exitCarry G.reverse 1=1 ∧ P=aligned G 0 1 ∧ exitCarry P.reverse 0=0 ∧
    W++[4]=paddedScan P 1 0 9 2) ∨
  (∃ S T N K H I W1,
    bounded S ∧ bounded T ∧ bounded N ∧ bounded K ∧ bounded H ∧
    B=9::14::9::6::S ∧ X=6::7::7::7::16::17::18::4::4::H ∧ W=9::W1 ∧
    exitCarry S.reverse 1=1 ∧ exitCarry S 0=1 ∧ Terminal16State S 5 ∧
    N=aligned S 0 1 ∧ N=9::K ∧ exitCarry N.reverse 1=0 ∧
    exitCarry K.reverse 1=0 ∧
    H=paddedScan K 1 1 9 4 ∧ exitCarry H.reverse 1=1 ∧ H.headD 0≤14 ∧
    I=aligned H 0 1 ∧ exitCarry I.reverse 0=0 ∧
    W1++[4]=paddedScan I 1 0 9 2 ∧ exitCarry T.reverse 1=1 ∧
    ((S=9::T ∧ exitCarry T 0=1 ∧ Terminal16State T 4 ∧ K=aligned T 0 1) ∨
     (S=14::T ∧ exitCarry T 1=1 ∧ Terminal16State T 9 ∧ K=aligned T 1 1))) ∨
  (∃ R J G P,
    bounded R ∧ bounded J ∧ bounded G ∧ bounded P ∧ R≠[] ∧
    B=9::14::9::R ∧ X=6::7::7::7::16::17::18::9::G ∧
    exitCarry R.reverse 1=0 ∧ exitCarry R 1=1 ∧ Terminal16State R 1 ∧
    J=aligned R 1 1 ∧ exitCarry J.reverse 1=1 ∧ exitCarry G.reverse 1=0 ∧
    P=aligned G 1 1 ∧ exitCarry P.reverse 0=0 ∧
    9::G=paddedScan J 0 1 0 4 ∧ W++[4]=paddedScan P 1 0 9 2)

theorem returning_high_three_six_zero_three_late_rows
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (h29 : Q 29=highThreeTargetPrefix++R)
    (h23head : (Q 23).headD 0=6) :
    (((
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
    (∀ B : List Nat, Q 21=7::10::3::0::3::B →
      ∃ M C N V, bounded B ∧ bounded M ∧ bounded C ∧ bounded N ∧
        B≠[] ∧ C≠[] ∧ exitCarry B 0=1 ∧ exitCarry B.reverse 1=1 ∧
        Terminal16State B 3 ∧ M=aligned B 0 1 ∧
        Q 23=6::7::7::7::16::C ∧ Q 25=5::9::10::11::10::11::V ∧
        16::C=paddedScan M 0 1 (7+exitCarry M.reverse 1) 4 ∧
        exitCarry C.reverse 1=1 ∧ N=aligned C 1 1 ∧
        (11::V)++[4]=paddedScan N 1 0 (3+exitCarry N.reverse 0) 2 ∧
        ((∃ W, V=10::13::W) ∨ (∃ W, V=15::7::W)) ∧
        NextElevenOneRows C N V)
    ) ∧
    (∀ B : List Nat, Q 21=7::10::3::0::3::B →
      ∃ M C N W, bounded B ∧ bounded M ∧ bounded C ∧ bounded N ∧
        B≠[] ∧ C≠[] ∧ exitCarry B 0=1 ∧ exitCarry B.reverse 1=1 ∧
        Terminal16State B 3 ∧ M=aligned B 0 1 ∧
        Q 23=6::7::7::7::16::C ∧ Q 25=5::9::10::11::10::11::15::7::W ∧
        16::C=paddedScan M 0 1 (7+exitCarry M.reverse 1) 4 ∧
        exitCarry C.reverse 1=1 ∧ N=aligned C 1 1 ∧
        (11::15::7::W)++[4]=paddedScan N 1 0 (3+exitCarry N.reverse 0) 2 ∧
        NextElevenOneRows C N (15::7::W) ∧
        ∃ E Z, B=9::E ∧ bounded E ∧ E≠[] ∧ exitCarry E.reverse 1=1 ∧
          exitCarry E 0=1 ∧ Terminal16State E 6 ∧
          Z=aligned E 0 1 ∧ bounded Z ∧ exitCarry Z.reverse 1=0 ∧
          M=9::Z ∧ C=paddedScan Z 0 1 9 4 ∧
          (∃ A T D F, bounded A ∧ bounded T ∧ bounded D ∧ bounded F ∧
      A≠[] ∧ D≠[] ∧ exitCarry A.reverse 1=0 ∧ exitCarry A 1=1 ∧
      T=aligned A 1 1 ∧
      ((E=12::A ∧ Terminal16State A 6 ∧ Z=4::T ∧ C=13::D ∧
          exitCarry D.reverse 1=0 ∧ F=aligned D 1 1 ∧ N=7::F ∧
          D=paddedScan T 0 1 (4+exitCarry T.reverse 1) 4 ∧
          (15::7::W)++[4]=paddedScan F 0 0 (7+exitCarry F.reverse 0) 2) ∨
       (E=14::A ∧ Terminal16State A 8 ∧ Z=8::T ∧ C=17::D ∧
          exitCarry D.reverse 1=1 ∧ F=aligned D 1 1 ∧ N=16::F ∧
          D=paddedScan T 0 1 (8+exitCarry T.reverse 1) 4 ∧
          (15::7::W)++[4]=paddedScan F 1 0 (6+exitCarry F.reverse 0) 2))))
    ) ∧
    (∀ B : List Nat, Q 21=7::10::3::0::3::B →
      ∃ W, Q 25=5::9::10::11::10::11::15::7::W ∧
        ZeroThreeFifteenResidualRows B (Q 23) W)) ∧
    (∀ B : List Nat, Q 21=7::10::3::0::3::B →
      ∃ W, Q 25=5::9::10::11::10::11::15::7::W ∧
        ZeroThreeFifteenResidualRows B (Q 23) W ∧
        FifteenSevenLateSuffix Q R W)) ∧
    (∀ B : List Nat, Q 21=7::10::3::0::3::B →
      ∃ W, Q 25=5::9::10::11::10::11::15::7::W ∧
        FifteenSevenLateSuffix Q R W ∧ ZeroThreeFifteenLateRows B (Q 23) W) := by
  have hWhole := returning_high_three_six_zero_three_late_suffix Q h R h29 h23head
  refine ⟨hWhole,?_⟩
  intro B hQ
  obtain ⟨W,h25,hResidual,hLate⟩ := hWhole.2 B hQ
  refine ⟨W,h25,hLate,?_⟩
  obtain ⟨Y,h27,hW,hY,hN0,hK0,hWr,hYr,hWne,hWlo,hWhi,hLateMaps⟩ := hLate
  rcases hResidual with hLow|hHigh
  · obtain ⟨S,L,G,P,hS,hL,hG,hP,hSne,hB,hX,hSr,hSf,hStateS,
      hLword,hGr,hGmap,hPword,hPr,hWmap⟩ := hLow
    obtain ⟨T,N,H,hT,hN,hH,hTne,hS4,hTr,hTf,hStateT,hNword,
      hL9,hGword,hHmap⟩ :=
      low_zero_source_four S L G P hS hL hG hSr hSf hStateS
        hLword hGmap hGr hPword hPr
    have hB4 : B=9::12::6::0::4::T := by rw [hB,hS4]
    exact Or.inl ⟨T,N,H,G,P,hT,hN,hH,hG,hP,hTne,hB4,hX,
      hTr,hTf,hStateT,hNword,hGword,hHmap,hGr,hPword,hPr,hWmap⟩
  · obtain ⟨R0,J,G,P,hR0,hJ,hG,hP,hRne,hB,hRr,hRf,hStateR,
      hJword,hJr,hGr,hPr,hWmap,hLast⟩ := hHigh
    rcases hLast with h4|h9
    · obtain ⟨hX,hPword,hFour⟩ := h4
      obtain ⟨S,T,N,K,H,I,W1,hS,hT,hN,hK,hH,hR6,hSr,hSf,hStateS,
        hJ14,hNword,hNr,hN9,hKr,hG4,hHmap,hHr,hHhi,hIword,hIr,
        hP9,hW9,hWtail,hTr,hSources⟩ :=
        high_four_late_suffix_sources R0 J G P W hR0 hJ hG hRne hRr hRf
          hStateR hJword hJr hGr hPword hPr hFour hWmap hWne hWhi
      have hB6 : B=9::14::9::6::S := by rw [hB,hR6]
      have hX4 : Q 23=6::7::7::7::16::17::18::4::4::H := by
        simpa only [hG4] using hX
      exact Or.inr (Or.inl ⟨S,T,N,K,H,I,W1,hS,hT,hN,hK,hH,
        hB6,hX4,hW9,hSr,hSf,hStateS,hNword,hN9,hNr,hKr,hHmap,hHr,
        hHhi,hIword,hIr,hWtail,hTr,hSources⟩)
    · obtain ⟨hX,hPword,hNine⟩ := h9
      exact Or.inr (Or.inr ⟨R0,J,G,P,hR0,hJ,hG,hP,hRne,hB,hX,
        hRr,hRf,hStateR,hJword,hJr,hGr,hPword,hPr,hNine,hWmap⟩)

#print axioms returning_high_three_six_zero_three_late_rows
end PhaseTwentyTwoTwentyEightHighThreeSixZeroThreeLateRowsActual
end UniformCapLeftTailDynamics

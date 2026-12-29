import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwoTwentyEightHighThreeSixZeroThreeFifteenActual
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourSixTenZeroThreeFifteenLowZero

/-! The whole actual u3/K16 parent is retained. Its unique15,7 row now has
three correlated residual forms on the SAME B, actual Q23 and Q25 suffix.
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
namespace PhaseTwentyTwoTwentyEightHighThreeSixZeroThreeFifteenResidualActual

abbrev ZeroThreeFifteenResidualRows (B X W : List Nat) : Prop :=
  (∃ S L G P, bounded S ∧ bounded L ∧ bounded G ∧ bounded P ∧ S≠[] ∧
    B=9::12::6::0::S ∧ X=6::7::7::7::16::13::8::4::G ∧
    exitCarry S.reverse 1=0 ∧ exitCarry S 0=1 ∧ Terminal16State S 0 ∧
    L=aligned S 0 1 ∧ exitCarry G.reverse 1=1 ∧
    G=paddedScan L 0 1 (exitCarry L.reverse 1) 4 ∧
    P=aligned G 0 1 ∧ exitCarry P.reverse 0=0 ∧
    W++[4]=paddedScan P 1 0 9 2) ∨
  (∃ R J G P, bounded R ∧ bounded J ∧ bounded G ∧ bounded P ∧ R≠[] ∧
    B=9::14::9::R ∧ exitCarry R.reverse 1=0 ∧ exitCarry R 1=1 ∧
    Terminal16State R 1 ∧ J=aligned R 1 1 ∧ exitCarry J.reverse 1=1 ∧
    exitCarry G.reverse 1=0 ∧ exitCarry P.reverse 0=0 ∧
    W++[4]=paddedScan P 1 0 9 2 ∧
    ((X=6::7::7::7::16::17::18::4::G ∧
      P=aligned G 0 1 ∧ 4::G=paddedScan J 0 1 0 4) ∨
     (X=6::7::7::7::16::17::18::9::G ∧
      P=aligned G 1 1 ∧ 9::G=paddedScan J 0 1 0 4)))

theorem returning_high_three_six_zero_three_fifteen_residual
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
        ZeroThreeFifteenResidualRows B (Q 23) W) := by
  have hWhole := returning_high_three_six_zero_three_fifteen_sources Q h R h29 h23head
  refine ⟨hWhole,?_⟩
  intro B hQ
  obtain ⟨M,C,N,W,hB,hM,hC,hN,hBne,hCne,hBf,hBr,hStateB,hMword,
      h23,h25,hKmap,hCr,hNword,hVmap,hNext,
      E,Z,hB9,hE,hEne,hEr,hEf,hStateE,hZword,hZ,hZr,hM9,hCmap,hSecond⟩ :=
    hWhole.2 B hQ
  obtain ⟨A,T,D,F,hA,hT,hD,hF,hAne,hDne,hAr,hAf,hTword,hRows⟩ := hSecond
  refine ⟨W,h25,?_⟩
  rcases hRows with h13|h17
  · rcases h13 with ⟨hE12,hStateA,hZ4,hC13,hDr,hFword,hN7,hDmap,hPair⟩
    obtain ⟨R0,J,G,P,hR0,hJ,hG,hP,hRne,hA6,hT13,hD84,hF17,
        hRr,hRf,hStateR,hJword,hGr,hPword,hPr,hFour,hWmap⟩ :=
      thirteen_row_fifteen_residual A T D F W hA hT hD hF hAne hDne
        hAr hAf hStateA hTword hDr hFword hDmap hPair
    obtain ⟨S,L,hRzero,hS,hL,hSne,hSr,hSf,hStateS,hJ0,hLword,hGmap⟩ :=
      thirteen_row_leading_zero R0 J G hR0 hJ hG hRne hRr hRf hStateR
        hJword hGr hFour
    have hBprefix : B=9::12::6::0::S := by
      rw [hB9,hE12,hA6,hRzero]
    have h23prefix : Q 23=6::7::7::7::16::13::8::4::G := by
      simpa only [hC13,hD84] using h23
    exact Or.inl ⟨S,L,G,P,hS,hL,hG,hP,hSne,hBprefix,h23prefix,
      hSr,hSf,hStateS,hLword,hGr,hGmap,hPword,hPr,hWmap⟩
  · rcases h17 with ⟨hE14,hStateA,hZ8,hC17,hDr,hFword,hN16,hDmap,hPair⟩
    obtain ⟨R0,J,G,P,hR0,hJ,hG,hP,hRne,hA9,hT9,hF17,
        hRr,hRf,hStateR,hJword,hJr,hGr,hPr,hWmap,hLast⟩ :=
      seventeen_row_fifteen_residual A T D F W hA hT hD hF hAne hDne
        hAr hAf hStateA hTword hDr hFword hDmap hPair
    have hBprefix : B=9::14::9::R0 := by rw [hB9,hE14,hA9]
    refine Or.inr ⟨R0,J,G,P,hR0,hJ,hG,hP,hRne,hBprefix,hRr,hRf,
      hStateR,hJword,hJr,hGr,hPr,hWmap,?_⟩
    rcases hLast with h4|h9
    · exact Or.inl ⟨by simpa only [hC17,h4.1] using h23,h4.2.1,h4.2.2⟩
    · exact Or.inr ⟨by simpa only [hC17,h9.1] using h23,h9.2.1,h9.2.2⟩

#print axioms returning_high_three_six_zero_three_fifteen_residual
end PhaseTwentyTwoTwentyEightHighThreeSixZeroThreeFifteenResidualActual
end UniformCapLeftTailDynamics

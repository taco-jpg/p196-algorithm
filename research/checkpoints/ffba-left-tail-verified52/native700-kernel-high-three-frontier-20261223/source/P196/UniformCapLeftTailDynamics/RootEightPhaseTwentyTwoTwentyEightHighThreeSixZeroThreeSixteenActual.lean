import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwoTwentyEightHighThreeSixZeroThreeEightActual
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourSixTenZeroThreeTwelveExclusion
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyFourFourThirteenElevenOneSources

/-! Retain the complete actual u3/u8 parent and remove only the u3/K12
arm using the SAME seventh/eighth low pair. SOURCE_ONLY_UNCOMPILED. -/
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
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseTwentyTwentyFourSixTenZeroThreeTwelveExclusion
open PhaseTwentyFourFourThirteenElevenOneSources
namespace PhaseTwentyTwoTwentyEightHighThreeSixZeroThreeSixteenActual

theorem seventh_eighth_from_take_eight
    (X V : List Nat) (a b : Nat)
    (hX : X=5::9::10::11::10::11::V)
    (hTake : X.take 8=[5,9,10,11,10,11,a,b]) :
    ∃ W, V=a::b::W := by
  have ht : V.take 2=[a,b] := by
    have hh := hTake
    rw [hX] at hh
    change 5::9::10::11::10::11::V.take 2=[5,9,10,11,10,11,a,b] at hh
    exact (List.cons.inj ((List.cons.inj ((List.cons.inj ((List.cons.inj ((List.cons.inj ((List.cons.inj (hh)).2)).2)).2)).2)).2)).2
  cases V with
  | nil =>
    change []=a::b::[] at ht
    exact False.elim (List.noConfusion ht)
  | cons c V =>
    cases V with
    | nil =>
      change c::[]=a::b::[] at ht
      exact False.elim (List.noConfusion (List.cons.inj ht).2)
    | cons d W =>
      have hh : c::d::[]=a::b::[] := ht
      have hc : c=a := (List.cons.inj hh).1
      have hd : d=b := (List.cons.inj (List.cons.inj hh).2).1
      exact ⟨W,by simp only [hc,hd]⟩

theorem returning_high_three_six_zero_three_sixteen_sources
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
        NextElevenOneRows C N V) := by
  have hWhole := returning_high_three_six_zero_three_eight_sources Q h R h29 h23head
  refine ⟨hWhole,?_⟩
  intro B hQ
  have hParent := hWhole.1.1
  have hBefore := hParent.1.1.1
  have hPair := hBefore.1.1.2.1.2
  obtain ⟨S1,_,hNew⟩ := hBefore.1.1.2.2
  have hW : bounded (Q 20) := hNew.2.1.1
  obtain ⟨S0,S,T,v,t,U,J,A,z,K,L,hSfour,hSfive,h25word,h25fifth,
    h21word,h23word,hJshape,hU,hJ,hA,hK,hL,hUne,hJne,hJr,hJf,
    hSurvives,hLword,hPhase24Rows,hFifthFull,hHigh,
    hMap20,hDword,hMap22,hEword,hMap24,hZero,hOneSix,hZeroCut⟩ := hParent.2
  have hh : 7::10::v::t::U=7::10::3::0::3::B := h21word.symm.trans hQ
  have htail : v::t::U=3::0::3::B := (List.cons.inj (List.cons.inj hh).2).2
  have hv : v=3 := (List.cons.inj htail).1
  have htail2 : t::U=0::3::B := (List.cons.inj htail).2
  have ht : t=0 := (List.cons.inj htail2).1
  have hU3 : U=3::B := (List.cons.inj htail2).2
  simp only [highThreePhase22LowPairs,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at hPair
  obtain ⟨V,hTshape⟩ : ∃ V, T=11::V := by
    rcases hPair with ⟨_,hTake⟩|⟨_,hTake⟩
    · exact sixth_eleven_from_take_eight (Q 25) T [10,13] h25fifth hTake
    · exact sixth_eleven_from_take_eight (Q 25) T [15,7] h25fifth hTake
  have h25six : Q 25=5::9::10::11::10::11::V := by
    simpa only [hTshape] using h25fifth
  have hVpairs : (∃ W, V=10::13::W) ∨ (∃ W, V=15::7::W) := by
    rcases hPair with ⟨_,hTake⟩|⟨_,hTake⟩
    · exact Or.inl (seventh_eighth_from_take_eight (Q 25) V 10 13 h25six hTake)
    · exact Or.inr (seventh_eighth_from_take_eight (Q 25) V 15 7 h25six hTake)
  obtain ⟨u,B0,M,hUshape,hB,hM,hBne,hBf,hMword,hRows⟩ := hZero ht
  have hCons : u::B0=3::B := hUshape.symm.trans hU3
  have hu3 : u=3 := (List.cons.inj hCons).1
  have hB0 : B0=B := (List.cons.inj hCons).2
  subst B0
  have hRow : z=7 ∧ exitCarry B.reverse 1=1 ∧
      K=paddedScan M 0 1 (7+exitCarry M.reverse 1) 4 := by
    rcases hRows with h31|h36|h73|h78
    · exact False.elim ((by decide : (3:Nat)≠1) (hu3.symm.trans h31.2.1))
    · exact False.elim ((by decide : (3:Nat)≠6) (hu3.symm.trans h36.2.1))
    · exact ⟨h73.1,h73.2.2.1,h73.2.2.2.2⟩
    · exact False.elim ((by decide : (3:Nat)≠8) (hu3.symm.trans h78.2.1))
  obtain ⟨hz7,hBr,hKmap⟩ := hRow
  have h20actual : phase20Prefix (Q 20)=(7::10::3::0::3::B)++[16] := by
    simpa only [hQ] using hMap20
  have hStateU := phase20_zero_third_state (Q 20) (3::B) hW h20actual
  have hState : Terminal16State B 3 := by
    have hh := terminal16_normal_step B 0 3 hStateU (by decide) (by decide)
    simpa only [Nat.sub_zero] using hh
  have hFifth : FifthTenRows K L (11::V) 7 := by
    simpa only [hTshape,hz7] using hFifthFull.2.2
  obtain ⟨k,C,N,hKword,hC,hN,hCne,hFifthRows⟩ := hFifth
  rcases hFifthRows with h32|h36|h712|h716
  · exact False.elim ((by decide : (7:Nat)≠3) h32.1)
  · exact False.elim ((by decide : (7:Nat)≠3) h36.1)
  · rcases h712 with ⟨_,hk12,hCr,hNword,_,hVmap⟩
    have hK12 : K=12::C := by simpa only [hk12] using hKword
    have h12map : 12::C=paddedScan M 0 1 (7+exitCarry M.reverse 1) 4 := by
      simpa only [hK12] using hKmap
    exact False.elim (phase20_phase22_six_ten_zero_three_twelve_impossible
      B M C N V hB hM hC hN hState hBr hMword h12map hCr hNword hVmap hVpairs)
  · rcases h716 with ⟨_,hk16,hCr,hNword,_,hVmap⟩
    have hK16 : K=16::C := by simpa only [hk16] using hKword
    have h16map : 16::C=paddedScan M 0 1 (7+exitCarry M.reverse 1) 4 := by
      simpa only [hK16] using hKmap
    have h23six : Q 23=6::7::7::7::16::C := by
      simpa only [hJshape,hz7,hK16] using h23word
    have hSix := phase24_four_thirteen_eleven_one_sources C N V hC hN hNword
      (Or.inr ⟨hCr,hVmap⟩)
    exact ⟨M,C,N,V,hB,hM,hC,hN,hBne,hCne,hBf,hBr,hState,hMword,
      h23six,h25six,h16map,hCr,hNword,hVmap,hVpairs,hSix.2.2⟩

#print axioms seventh_eighth_from_take_eight
#print axioms returning_high_three_six_zero_three_sixteen_sources
end PhaseTwentyTwoTwentyEightHighThreeSixZeroThreeSixteenActual
end UniformCapLeftTailDynamics

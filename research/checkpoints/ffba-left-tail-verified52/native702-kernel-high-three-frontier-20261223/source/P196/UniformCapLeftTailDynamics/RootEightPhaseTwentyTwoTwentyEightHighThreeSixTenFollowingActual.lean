import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwoTwentyEightHighThreeSixTenSevenActual
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwoSixTenSevenFollowingSources

/-! The complete next-cell result on the SAME ReturningLeftCap0 orbit.
The entire preceding actual return is retained literally first. Original
phase20/22/24 maps and terminal pads are retained. Forward ports below
come from the same complete physical traces, not from peeled-word
Returning assumptions.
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
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseTwentyTwoTwentyEightHighThreeSixTenFollowingActual

theorem returning_high_three_six_ten_following_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (h29 : Q 29=highThreeTargetPrefix++R)
    (h23head : (Q 23).headD 0=6) :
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
        Q 24=aligned (Q 23) 1 1 ∧ phase24Prefix (Q 24)=Q 25++[4] := by
  have hParent := returning_high_three_six_ten_seven_sources Q h R h29 h23head
  obtain ⟨S,v,T,J,h25word,h21word,h23word,hT,hJ,hJr,hRows,
    hMap20,hDword,hMap22,hEword,hMap24⟩ := hParent.2
  obtain ⟨S0,_,hNew⟩ := hParent.1.2.2
  have h20 := hNew.2.1
  have h23 := hNew.1.1.2.1
  rcases h20 with ⟨hW,_,_,_,_,hAf,_,hD,_⟩
  rcases h23 with ⟨_,_,hCf,_⟩
  have hRaw := phase20_phase22_six_ten_seven_following_sources
    (Q 20) T (Q 22) J v hW hT hD hRows
    (by simpa only [h21word] using hMap20)
    (by simpa only [h21word] using hDword)
    (by simpa only [h23word] using hMap22)
  obtain ⟨_,_,_,t,U,A,hTshape,hU,hA,hRawRows⟩ := hRaw
  have hJf : exitCarry J 0=1 := by
    simpa only [h23word,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hCf
  have hJne : J≠[] := by
    intro hz
    have hbad : (0:Nat)=1 := by simpa only [hz,exitCarry] using hJf
    exact (by decide : (0:Nat)≠1) hbad
  have hFullRows :
      (v=3 ∧ t=0 ∧ exitCarry U.reverse 1=0 ∧ exitCarry U 0=1 ∧
        A=aligned U 0 1 ∧ J=paddedScan A 0 1 (exitCarry A.reverse 1) 4) ∨
      (v=7 ∧ t=10 ∧ exitCarry U.reverse 1=0 ∧ exitCarry U 1=1 ∧
        A=aligned U 1 1 ∧ J=paddedScan A 0 1 (exitCarry A.reverse 1) 4) ∨
      (v=7 ∧ t=9 ∧ exitCarry U.reverse 1=1 ∧ exitCarry U 0=1 ∧
        A=aligned U 0 1 ∧ exitCarry A.reverse 1=1 ∧
        J=paddedScan A 1 1 0 4) := by
    rcases hRawRows with h3|h10|h9
    · have hUf : exitCarry U 0=1 := by
        simpa only [h21word,hTshape,h3.1,h3.2.1,exitCarry,
          Nat.reduceAdd,Nat.reduceDiv] using hAf
      exact Or.inl ⟨h3.1,h3.2.1,h3.2.2.1,hUf,h3.2.2.2⟩
    · have hUf : exitCarry U 1=1 := by
        simpa only [h21word,hTshape,h10.1,h10.2.1,exitCarry,
          Nat.reduceAdd,Nat.reduceDiv] using hAf
      exact Or.inr (Or.inl ⟨h10.1,h10.2.1,h10.2.2.1,hUf,h10.2.2.2⟩)
    · have hUf : exitCarry U 0=1 := by
        simpa only [h21word,hTshape,h9.1,h9.2.1,exitCarry,
          Nat.reduceAdd,Nat.reduceDiv] using hAf
      exact Or.inr (Or.inr ⟨h9.1,h9.2.1,h9.2.2.1,hUf,h9.2.2.2⟩)
  have hUne : U≠[] := by
    intro hz
    rcases hFullRows with h3|h10|h9
    · have hbad : (1:Nat)=0 := by
        simpa only [hz,List.reverse_nil,exitCarry] using h3.2.2.1
      exact (by decide : (1:Nat)≠0) hbad
    · have hbad : (1:Nat)=0 := by
        simpa only [hz,List.reverse_nil,exitCarry] using h10.2.2.1
      exact (by decide : (1:Nat)≠0) hbad
    · have hbad : (0:Nat)=1 := by
        simpa only [hz,exitCarry] using h9.2.2.2.1
      exact (by decide : (0:Nat)≠1) hbad
  exact ⟨hParent,S,v,t,U,J,A,h25word,by simpa only [hTshape] using h21word,
    h23word,hU,hJ,hA,hUne,hJne,hJr,hJf,hFullRows,
    hMap20,hDword,hMap22,hEword,hMap24⟩

#print axioms returning_high_three_six_ten_following_sources
end PhaseTwentyTwoTwentyEightHighThreeSixTenFollowingActual
end UniformCapLeftTailDynamics

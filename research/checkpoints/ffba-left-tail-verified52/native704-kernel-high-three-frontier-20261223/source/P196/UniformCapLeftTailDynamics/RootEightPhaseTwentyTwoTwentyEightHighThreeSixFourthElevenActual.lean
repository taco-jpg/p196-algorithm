import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwoTwentyEightHighThreeSixTenFollowingActual
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourSixTenNineExclusion
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourSixTenTenSources

/-! The fourth phase25 cell is projected from the two existing low pairs.
The complete preceding actual return is retained literally first.
All cuts use the same Q20/Q21/Q23/Q24/Q25 witnesses, with original
terminal16/4 pads. The v7/t9 row is excluded; the v7/t10 row retains
both complete next-cell maps and its true residual ports.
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
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseTwentyTwoTwentyEightHighThreeSixFourthElevenActual

private theorem fourth_from_take_eight
    (X S T : List Nat) (hX : X=5::9::10::S)
    (hTake : X.take 8=5::9::10::11::T) :
    ∃ R, S=11::R := by
  have hh : (5::9::10::S).take 8=5::9::10::11::T := by
    simpa only [hX] using hTake
  have h1 : (9::10::S).take 7=9::10::11::T := (List.cons.inj hh).2
  have h2 : (10::S).take 6=10::11::T := (List.cons.inj h1).2
  have h3 : S.take 5=11::T := (List.cons.inj h2).2
  cases S with
  | nil => cases h3
  | cons s R =>
    have hs : s=11 := (List.cons.inj h3).1
    exact ⟨R,by rw [hs]⟩

theorem returning_high_three_six_fourth_eleven_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (h29 : Q 29=highThreeTargetPrefix++R)
    (h23head : (Q 23).headD 0=6) :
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
        Q 24=aligned (Q 23) 1 1 ∧ phase24Prefix (Q 24)=Q 25++[4] := by
  have hParent := returning_high_three_six_ten_following_sources Q h R h29 h23head
  have hLow := hParent.1.1.2.1
  obtain ⟨S0,v,t,U,J,A,h25word,h21word,h23word,hU,hJ,hA,
    hUne,hJne,hJr,hJf,hRows,hMap20,hDword,hMap22,hEword,hMap24⟩ := hParent.2
  have hPair := hLow.2
  simp only [highThreePhase22LowPairs,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at hPair
  obtain ⟨S,hSshape⟩ : ∃ S, S0=11::S := by
    rcases hPair with ⟨_,hTake⟩|⟨_,hTake⟩
    · exact fourth_from_take_eight (Q 25) S0 [10,11,10,13] h25word hTake
    · exact fourth_from_take_eight (Q 25) S0 [10,11,15,7] h25word hTake
  have h25fourth : Q 25=5::9::10::11::S := by
    simpa only [hSshape] using h25word
  obtain ⟨S1,_,hNew⟩ := hParent.1.1.2.2
  have h20 := hNew.2.1
  have h23 := hNew.1.1.2.1
  have hW : bounded (Q 20) := h20.1
  rcases h23 with ⟨_,_,_,_,_,_,hE,_⟩
  have hEactual : Q 24=aligned (6::7::7::J) 1 1 := by
    simpa only [h23word] using hEword
  have h24actual : phase24Prefix (Q 24)=(5::9::10::11::S)++[4] := by
    simpa only [h25fourth] using hMap24
  obtain ⟨_,_,z,K,L,hJshape,hK,hL,hLword,hPhase24Rows⟩ :=
    phase24_six_seven_seven_eleven_sources J (Q 24) S hJ hE hJr hEactual h24actual
  have hSurvives :
      (v=3 ∧ t=0 ∧ exitCarry U.reverse 1=0 ∧ exitCarry U 0=1 ∧
        A=aligned U 0 1 ∧ J=paddedScan A 0 1 (exitCarry A.reverse 1) 4) ∨
      (v=7 ∧ t=10 ∧ exitCarry U.reverse 1=0 ∧ exitCarry U 1=1 ∧
        A=aligned U 1 1 ∧ J=paddedScan A 0 1 (exitCarry A.reverse 1) 4) := by
    rcases hRows with h3|h10|h9
    · exact Or.inl h3
    · exact Or.inr h10
    · rcases h9 with ⟨hv,ht,hUr,hUf,hAw,hAr,hJm⟩
      exact False.elim (phase20_phase22_phase24_six_ten_nine_impossible
        (Q 20) U A J (Q 24) S hW hU hA hJ hE hUr hAr hAw hJm hJr
        (by simpa only [h21word,hv,ht] using hMap20) hEactual h24actual)
  have hHigh : t=10 → ∃ u B M, U=u::B ∧ bounded B ∧ bounded M ∧ B≠[] ∧
      exitCarry B.reverse 1=1 ∧ exitCarry B 0=1 ∧ M=aligned B 0 1 ∧
      ((z=3 ∧ u=5 ∧ A=12::M ∧
        K=paddedScan M 1 1 (2+exitCarry M.reverse 1) 4) ∨
       (z=7 ∧ u=7 ∧ A=16::M ∧
        K=paddedScan M 1 1 (6+exitCarry M.reverse 1) 4)) := by
    intro ht
    rcases hSurvives with h3|h10
    · exact False.elim ((by decide : (0:Nat)≠10) (h3.2.1.symm.trans ht))
    · rcases h10 with ⟨hv,ht0,hUr,hUf,hAw,hJm⟩
      have hz : z=3 ∨ z=7 :=
        hPhase24Rows.elim (fun hz3 => Or.inl hz3.1) (fun hz7 => Or.inr hz7.1)
      exact (phase20_phase22_six_ten_ten_three_seven_sources
        (Q 20) U A J K z hW hU hA hUr hUf hAw hJm hJshape hz
        (by simpa only [h21word,hv,ht0] using hMap20)).2.2.2
  exact ⟨hParent,S0,S,v,t,U,J,A,z,K,L,hSshape,h25word,h25fourth,
    h21word,h23word,hJshape,hU,hJ,hA,hK,hL,hUne,hJne,hJr,hJf,
    hSurvives,hLword,hPhase24Rows,hHigh,hMap20,hDword,hMap22,hEword,hMap24⟩

#print axioms fourth_from_take_eight
#print axioms returning_high_three_six_fourth_eleven_sources
end PhaseTwentyTwoTwentyEightHighThreeSixFourthElevenActual
end UniformCapLeftTailDynamics

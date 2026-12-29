import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwoTwentyEightHighThreeSixSecondTen
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourSixTenSevenSources

/-! Actual same-Q specialization of the complete second10 continuation.
The entire supplied high-three physical return is a literal first conjunct.
Both original phase22 low rows and the actual phase25 suffix remain.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting PhaseTwentyPrefix PhaseTwentyFourPrefix
open PhaseTwentySixTwentyEightHighThreePrefixRows
open PhaseTwentyFourTwentyEightHighThreeRows
open PhaseTwentyTwoTwentyEightHighThreeRows
open PhaseTwentyTwoTwentyEightHighThreePhysical
open PhaseTwentyTwoTwentyEightHighThreeActualHeads
open PhaseThirteenActualTwentyThreeSixSecondTen
open PhaseTwentyTwoTwentyEightHighThreeSixSecondTen
open PhaseTwentyTwentyFourSixTenSevenSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseTwentyTwoTwentyEightHighThreeSixTenSevenActual

theorem returning_high_three_six_ten_seven_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (h29 : Q 29=highThreeTargetPrefix++R)
    (h23head : (Q 23).headD 0=6) :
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
        Q 24=aligned (Q 23) 1 1 ∧ phase24Prefix (Q 24)=Q 25++[4] := by
  have hParent := returning_high_three_six_second_ten_sources Q h R h29 h23head
  obtain ⟨S,h25word,hNew⟩ := hParent.2.2
  have hCurrent := hNew.1.1.1
  have h21head : (Q 21).headD 0=7 := hCurrent.2.2.2.2
  have hSecond : (Q 21).tail.headD 0=10 := hNew.2.2.2.1
  have hVrActual : exitCarry (Q 21).tail.tail.reverse 1=0 := hNew.2.2.2.2
  have h23tail : exitCarry (Q 23).tail.reverse 1=0 := by
    rcases hParent.1.2.2 with hSix|hSeven
    · exact hSix.2.1
    · exact hSeven.2.1
  have h20 := hNew.2.1
  have h23 := hNew.1.1.2.1
  rcases h20 with ⟨hW,_,hA,hMap20,hDword,_,_,hD,hMap22,_⟩
  rcases h23 with ⟨hC,_,_,_,_,hEword,hE,hMap24,_⟩
  obtain ⟨V,hAword⟩ : ∃ V, Q 21=7::10::V := by
    cases hAshape : Q 21 with
    | nil =>
      have hb : (0 : Nat)=7 := by
        simpa only [hAshape,List.headD_nil] using h21head
      exact False.elim ((by decide : (0 : Nat)≠7) hb)
    | cons a U =>
      have ha : a=7 := by simpa only [hAshape,List.headD_cons] using h21head
      cases U with
      | nil =>
        have hb : (0 : Nat)=10 := by
          simpa only [hAshape,List.tail_cons,List.headD_nil] using hSecond
        exact False.elim ((by decide : (0 : Nat)≠10) hb)
      | cons t V =>
        have ht : t=10 := by
          simpa only [hAshape,List.tail_cons,List.headD_cons] using hSecond
        exact ⟨V,by simpa only [ha,ht] using hAshape⟩
  have hV : bounded V := by
    intro x hx
    apply hA x
    rw [hAword]
    exact List.mem_cons_of_mem 7 (List.mem_cons_of_mem 10 hx)
  have hVr : exitCarry V.reverse 1=0 := by
    simpa only [hAword,List.tail_cons] using hVrActual
  have hRaw := phase20_phase22_phase24_six_ten_seven_sources
    (Q 20) V (Q 22) (Q 23) (Q 24) S hW hV hD hC hE hVr
    (by simpa only [hAword] using hMap20)
    (by simpa only [hAword] using hDword) hMap22 h23head h23tail
    hEword (by simpa only [h25word] using hMap24)
  obtain ⟨_,_,_,_,_,v,T,J,hVshape,hCshape,hT,hJ,hJr,hRows⟩ := hRaw
  exact ⟨hParent,S,v,T,J,h25word,by simpa only [hVshape] using hAword,
    hCshape,hT,hJ,hJr,hRows,hMap20,hDword,hMap22,hEword,hMap24⟩

#print axioms returning_high_three_six_ten_seven_sources
end PhaseTwentyTwoTwentyEightHighThreeSixTenSevenActual
end UniformCapLeftTailDynamics

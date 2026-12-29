import P196.UniformCapLeftTailDynamics.RootEightPhaseThirteenActualTwentyThreeSixSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourSixFourteenExclusion

/-! Actual same-Q refinement of the complete accepted head-six support.
The entire earlier global parent remains the first conjunct, together
with the whole actual phase20 trace and the supplied phase25 prefix.
The second14 alternative is excluded using its original residual ports.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting PhaseTwentyPrefix PhaseTwentyFourPrefix
open PhaseThirteenActualTwentyThreeSixSources
open PhaseTwentyTwentyFourSixFourteenExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirteenActualTwentyThreeSixSecondTen

theorem returning_phase23_six_nine_ten_second_ten_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (h29head : (Q 29).headD 0=10)
    (h23head : (Q 23).headD 0=6)
    (R : List Nat) (h25word : Q 25=5::9::10::R) :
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
      ∃ B, PhaseFifteenNineteenHeadTrace Q (Q 13) B ∧
        PhaseTwentyThreeTwentySevenTrace Q (Q 23) ∧
        PhaseTwentyOneSixSecondState (Q 21) (Q 22)) ∧
      PhaseTwentyTwentyThreeTrace Q (Q 20) ∧
      Q 25=5::9::10::R ∧
      (Q 21).tail.headD 0=10 ∧ exitCarry (Q 21).tail.tail.reverse 1=0 := by
  have hParent := returning_phase23_six_actual_second_sources Q h h29head h23head
  have h20 := returning_phase20_twenty_three_prefix Q h (Q 20) rfl
  have hCurrent := hParent.1.1
  have h21head := hCurrent.2.2.2.2
  have hData := hParent.1
  rcases hData with ⟨_,_,_,_,_,_,_,_,_,hState,_,_⟩
  have h23tail : exitCarry (Q 23).tail.reverse 1=0 := by
    simp only [PhaseTwentyThreeHeadState,List.mem_cons,List.not_mem_nil,
      or_false,Prod.mk.injEq] at hState
    rcases hState with ⟨_,ht,_,_,_,_,_⟩|⟨_,_,_,_,_,_,h14⟩|
      ⟨_,ht,_,_,_,_,_⟩|⟨_,_,_,_,_,_,h14⟩
    · exact ht
    · exact False.elim ((by decide : (10 : Nat)≠14) (h29head.symm.trans h14))
    · exact ht
    · exact False.elim ((by decide : (10 : Nat)≠14) (h29head.symm.trans h14))
  have hSecond : (Q 21).tail.headD 0=10 ∧
      exitCarry (Q 21).tail.tail.reverse 1=0 := by
    obtain ⟨B,hTrace,h23,hSupport⟩ := hParent.2
    rcases hSupport with ⟨hSecondNe,h10|h14⟩
    · exact h10
    · rcases h20 with ⟨hW,_,hA,hMap20,hDword,_,_,hD,hMap22,_⟩
      rcases h23 with ⟨hC,_,_,_,_,hEword,hE,hMap24,_⟩
      obtain ⟨V,hAword⟩ : ∃ V, Q 21=7::14::V := by
        cases hAshape : Q 21 with
        | nil =>
          have hb : (0 : Nat)=7 := by
            simpa only [hAshape,List.headD_nil] using h21head
          exact False.elim ((by decide : (0 : Nat)≠7) hb)
        | cons a U =>
          have ha : a=7 := by simpa only [hAshape,List.headD_cons] using h21head
          cases U with
          | nil =>
            have hb : (0 : Nat)=14 := by
              simpa only [hAshape,List.tail_cons,List.headD_nil] using h14.1
            exact False.elim ((by decide : (0 : Nat)≠14) hb)
          | cons t V =>
            have ht : t=14 := by
              simpa only [hAshape,List.tail_cons,List.headD_cons] using h14.1
            exact ⟨V,by simpa only [ha,ht] using hAshape⟩
      have hV : bounded V := by
        intro x hx
        apply hA x
        rw [hAword]
        exact List.mem_cons_of_mem 7 (List.mem_cons_of_mem 14 hx)
      have hVr : exitCarry V.reverse 1=1 := by
        simpa only [hAword,List.tail_cons] using h14.2.1
      obtain ⟨T,hVshape,hT,hTr⟩ :=
        phase22_phase24_six_fourteen_third V (Q 22) (Q 23) (Q 24) R
          hV hD hC hE hVr h14.2.2
          (by simpa only [hAword] using hDword) hMap22 h23head h23tail
          hEword (by simpa only [h25word] using hMap24)
      have hFull : phase20Prefix (Q 20)=(7::14::17::T)++[16] := by
        simpa only [hAword,hVshape] using hMap20
      exact False.elim
        (phase20_seven_fourteen_seventeen_reverse_impossible (Q 20) T hW hT hTr hFull)
  exact ⟨hParent,h20,h25word,hSecond⟩

#print axioms returning_phase23_six_nine_ten_second_ten_sources
end PhaseThirteenActualTwentyThreeSixSecondTen
end UniformCapLeftTailDynamics

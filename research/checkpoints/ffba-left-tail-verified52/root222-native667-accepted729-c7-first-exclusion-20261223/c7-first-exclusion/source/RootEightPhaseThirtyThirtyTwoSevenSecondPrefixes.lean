import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThirtyTwoSevenLowPrefixes
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyEightThirtySevenFirstExclusion
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyOneHeads

/-! Exclude only the first corrected c7 low row. The entire original
two-row physical return remains the first conjunct. All maps and ports
refer to the same Q and the same actual P/V witnesses.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting PhaseTwentyEightPrefix
open PhaseThirtyThreeTwelvePreimage PhaseThirtyTwoSeventeenNineFollowingUpper
open PhaseThirtyThirtyTwoSevenLowPrefixes
open PhaseTwentyEightThirtyLowSources PhaseTwentyEightThirtySevenFirstExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtyThirtyTwoSevenSecondPrefixes

abbrev C7LowTwoPhysicalTrace (Q : Nat → List Nat) (B : List Nat) : Prop :=
  C7FirstFourPhysicalTrace Q B ∧
    ∃ P V, bounded P ∧ bounded V ∧ exitCarry V.reverse 0=1 ∧
      phase32AfterSecond V 9 0=B++[16] ∧
      ((Q 31=4::5::9::9::4::3::0::9::P ∧
        Q 32=8::10::18::18::8::6::1::9::V ∧
        exitCarry P.reverse 0=1 ∧ exitCarry P 0=0 ∧ V=aligned P 0 0) ∨
       (Q 31=4::5::9::9::4::7::10::14::P ∧
        Q 32=8::10::18::18::8::15::1::9::V ∧
        exitCarry P.reverse 0=0 ∧ exitCarry P 1=0 ∧ V=aligned P 1 0))

theorem returning_phase31_c7_second_row
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (B : List Nat)
    (h33 : Q 33=12::9::10::18::17::14::7::11::B) :
    C7LowTwoPhysicalTrace Q B ∧
    ∃ P V, bounded P ∧ bounded V ∧ exitCarry V.reverse 0=1 ∧
      phase32AfterSecond V 9 0=B++[16] ∧
      Q 31=4::5::9::9::4::7::10::14::P ∧
      Q 32=8::10::18::18::8::15::1::9::V ∧
      exitCarry P.reverse 0=0 ∧ exitCarry P 1=0 ∧ V=aligned P 1 0 := by
  have hAll : C7LowTwoPhysicalTrace Q B :=
    returning_phase31_c7_low_two Q h B h33
  refine ⟨hAll,?_⟩
  obtain ⟨hKeep,P,V,hP,hV,hVr,hVcut,hRows⟩ := hAll
  rcases hRows with ⟨h31,h32,hPr,hPf,hVword⟩ |
    ⟨h31,h32,hPr,hPf,hVword⟩
  · have hTrace : PhaseThirtyOneThirtyEightTrace Q := hKeep.1
    have hEarlier : PhaseTwentySevenThirtyOneTrace Q (Q 27) := hKeep.2.1.1
    obtain ⟨hQ31,h31f,h31r,hQ32word,hQ32,hQ32cut,hLater⟩ := hTrace
    have hHead : (Q 33).headD 0=9 ∨ (Q 33).headD 0=10 ∨
        (Q 33).headD 0=12 :=
      Or.inr (Or.inr (by simp only [h33,List.headD_cons]))
    have hState : PhaseThirtyOneHeadState ((Q 31).headD 0)
        (exitCarry (Q 31).tail.reverse 0) ((Q 33).headD 0) :=
      (phase32_nine_ten_twelve_head_pullback
        (Q 31) (Q 32) (Q 33) hQ31 hQ32 h31r hQ32word hQ32cut hHead).2
    obtain ⟨hEarlierKeep,hStateKeep,T,U,h29,h30,hT,hU,hTf,hTr,hUword,h28,hScan⟩ :=
      phase28_phase30_four_five_sources Q (9::9::4::3::0::9::P)
        hEarlier hState (List.cons_ne_nil 9 (9::4::3::0::9::P)) h31
    have hD : bounded (Q 28) := hEarlier.2.2.2.2.2.1
    have hPne : P≠[] := by
      intro hnil
      have hBad : (0:Nat)=1 := by
        simpa only [hnil,List.reverse_nil,exitCarry] using hPr
      exact (by decide : (0:Nat)≠1) hBad
    exact False.elim (phase28_phase30_c7_first_row_impossible
      (Q 28) T U P hD hT hU hPne hTr hUword h28 hScan)
  · exact ⟨P,V,hP,hV,hVr,hVcut,h31,h32,hPr,hPf,hVword⟩

#print axioms returning_phase31_c7_second_row

end PhaseThirtyThirtyTwoSevenSecondPrefixes
end UniformCapLeftTailDynamics

import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThirtyTwoSevenSecondPrefixes
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyEightThirtySevenSecondSources

/-! Necessary earlier sources for the actual surviving c7 row. The entire
old physical return is retained first. All seven words are actual same-Q
witnesses; no new caller premise or replacement suffix is introduced.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting PhaseTwentyEightPrefix
open PhaseThirtyThreeTwelvePreimage PhaseThirtyTwoSeventeenNineFollowingUpper
open PhaseThirtyThirtyTwoSevenLowPrefixes PhaseThirtyThirtyTwoSevenSecondPrefixes
open PhaseTwentyEightThirtyLowSources PhaseTwentyEightThirtySevenSecondSources
open PhaseThirtyFourThirtySixCommonSources
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtyThirtyTwoSevenSecondEarlier

abbrev C7SecondPhysicalTrace (Q : Nat → List Nat) (B : List Nat) : Prop :=
  C7LowTwoPhysicalTrace Q B ∧
    ∃ P V, bounded P ∧ bounded V ∧ exitCarry V.reverse 0=1 ∧
      phase32AfterSecond V 9 0=B++[16] ∧
      Q 31=4::5::9::9::4::7::10::14::P ∧
      Q 32=8::10::18::18::8::15::1::9::V ∧
      exitCarry P.reverse 0=0 ∧ exitCarry P 1=0 ∧ V=aligned P 1 0

abbrev C7SecondEarlierTrace (Q : Nat → List Nat) (B : List Nat) : Prop :=
  C7SecondPhysicalTrace Q B ∧
  ∃ P V T U S L K,
    bounded P ∧ bounded V ∧ bounded T ∧ bounded U ∧
    bounded S ∧ bounded L ∧ bounded K ∧ bounded (Q 28) ∧
    P≠[] ∧ S≠[] ∧ L≠[] ∧
    Q 31=4::5::9::9::4::7::10::14::P ∧
    Q 32=8::10::18::18::8::15::1::9::V ∧
    Q 29=10::6::5::T ∧ Q 30=0::13::10::U ∧
    exitCarry P.reverse 0=0 ∧ exitCarry P 1=0 ∧
    V=aligned P 1 0 ∧ exitCarry V.reverse 0=1 ∧
    phase32AfterSecond V 9 0=B++[16] ∧
    exitCarry T 0=1 ∧ exitCarry T.reverse 1=0 ∧ U=aligned T 0 1 ∧
    phase28Prefix (Q 28)=(10::6::5::T)++[10] ∧
    phase36Scan U 1 (exitCarry U.reverse 0)=9::9::4::7::10::14::P ∧
    T=4::5::6::6::13::S ∧ U=8::10::12::13::6::L ∧
    exitCarry S 1=1 ∧ exitCarry S.reverse 1=0 ∧ L=aligned S 1 1 ∧
    phase36Scan L 0 (6+exitCarry L.reverse 0)=14::P ∧
    exitCarry K.reverse 1=1 ∧ phase34Scan K 0 0=S++[10]

theorem returning_phase31_c7_second_earlier_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (B : List Nat)
    (h33 : Q 33=12::9::10::18::17::14::7::11::B) :
    C7SecondEarlierTrace Q B := by
  have hKeep : C7SecondPhysicalTrace Q B :=
    returning_phase31_c7_second_row Q h B h33
  obtain ⟨hLow,P,V,hP,hV,hVr,hVcut,h31,h32,hPr,hPf,hVword⟩ := hKeep
  have hTrace : PhaseThirtyOneThirtyEightTrace Q := hLow.1.1
  have hEarlier : PhaseTwentySevenThirtyOneTrace Q (Q 27) := hLow.1.2.1.1
  obtain ⟨hQ31,h31f,h31r,hQ32word,hQ32,hQ32cut,hLater⟩ := hTrace
  have hHead : (Q 33).headD 0=9 ∨ (Q 33).headD 0=10 ∨
      (Q 33).headD 0=12 :=
    Or.inr (Or.inr (by simp only [h33,List.headD_cons]))
  have hState : PhaseThirtyOneHeadState ((Q 31).headD 0)
      (exitCarry (Q 31).tail.reverse 0) ((Q 33).headD 0) :=
    (phase32_nine_ten_twelve_head_pullback
      (Q 31) (Q 32) (Q 33) hQ31 hQ32 h31r hQ32word hQ32cut hHead).2
  obtain ⟨hEarlierKeep,hStateKeep,T,U,h29,h30,hT,hU,hTf,hTr,hUword,h28,hScan⟩ :=
    phase28_phase30_four_five_sources Q (9::9::4::7::10::14::P)
      hEarlier hState (List.cons_ne_nil 9 (9::4::7::10::14::P)) h31
  have hD : bounded (Q 28) := hEarlier.2.2.2.2.2.1
  obtain ⟨h28Keep,hWordKeep,hScanKeep,S,L,K,hS,hL,hK,hTshape,hUshape,
    hSr,hLword,hSmallScan,hKr,hKcut⟩ :=
    phase28_phase30_c7_second_complete_sources (Q 28) T U (14::P)
      hD hT hU (List.cons_ne_nil 14 P) hTr hUword h28 hScan
  have hPne : P≠[] := by
    intro hnil
    have hBad : (1:Nat)=0 := by
      simpa only [hnil,exitCarry] using hPf
    exact (by decide : (1:Nat)≠0) hBad
  have hLne : L≠[] := by
    intro hnil
    have hBad : (8:Nat)=14 := by
      simpa only [hnil,phase36Scan,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        List.headD_cons,Nat.reduceAdd]
        using congrArg (fun W : List Nat => W.headD 0) hSmallScan
    exact (by decide : (8:Nat)≠14) hBad
  have hSne : S≠[] := by
    intro hnil
    apply hLne
    simpa only [hnil,N152CarrySeparation.NeutralRunInverse.aligned,
      digits,List.reverse_nil,List.zipWith_nil_left] using hLword
  have hSf : exitCarry S 1=1 := by
    simpa only [hTshape,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hTf
  exact ⟨hKeep,P,V,T,U,S,L,K,hP,hV,hT,hU,hS,hL,hK,hD,hPne,hSne,hLne,
    h31,h32,h29,h30,hPr,hPf,hVword,hVr,hVcut,hTf,hTr,hUword,h28,hScan,
    hTshape,hUshape,hSf,hSr,hLword,hSmallScan,hKr,hKcut⟩

#print axioms returning_phase31_c7_second_earlier_sources

end PhaseThirtyThirtyTwoSevenSecondEarlier
end UniformCapLeftTailDynamics

import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThirtyTwoSevenSecondRightPeel

/-! The same shorter R0 in the complete right-peel state is nonempty.
Both actual phase32 alternatives are retained. This is a forced nil-border
exclusion, not an assertion that the shortened words inherit a physical
parent or that the right-peel family is recursively closed.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting PhaseThirtyThreeTwelvePreimage PhaseTwentyEightPrefix
open PhaseThirtyFourThirtySixCommonSources
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
open PhaseThirtyThirtyTwoSevenSecondTailSources
open PhaseThirtyThirtyTwoSevenSecondRightPeel
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtyThirtyTwoSevenSecondRightPeelNonempty

private theorem terminal_prefix_value (a b p : Nat)
    (h : 2+a+b=p) : (b+(1+a))+1=p := by omega

theorem c7_right_peel_R0_nonempty
    (S L K P V B R H A P1 : List Nat) (r : Nat)
    (R0 H0 A0 P10 S0 L0 K0 P0 V0 C : List Nat)
    (k s l p v b : Nat)
    (hState : C7RightPeelState S L K P V B R H A P1 r
      R0 H0 A0 P10 S0 L0 K0 P0 V0 C k s l p v b) :
    R0≠[] := by
  intro hNil
  obtain ⟨hr,hRf,hSr,hKr,hPr,hVr,hCne,hCr,hCf⟩ := hState.ports
  have hr1 : r=1 := by
    simpa only [hNil,List.reverse_nil,exitCarry] using hr
  have hHnil : H0=[] := by
    simpa only [hNil,N152CarrySeparation.NeutralRunInverse.aligned,digits,
      List.reverse_nil,List.zipWith_nil_left] using hState.aligned_words.1
  have hP10 : P10=[l%10+(1+l/10)] := by
    simpa only [hHnil,hr1,boundaryScan,digits,exitCarry,List.reverse_nil,
      List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,Nat.add_zero]
      using hState.phase36_residual.symm
  have hTerminal : 2+l/10+l%10=p := by
    simpa only [hHnil,exitCarry,Nat.add_zero]
      using hState.terminal_equations.2.1
  have hValue : (l%10+(1+l/10))+1=p :=
    terminal_prefix_value (l/10) (l%10) p hTerminal
  have hP0word : P0=(8+r)::P10 := hState.prefixes.2.2.2
  have hV0word : V0=N152CarrySeparation.NeutralRunInverse.aligned P0 1 0 :=
    hState.aligned_words.2.2
  obtain ⟨hk,hsLow,hsHigh,hl,hRows,hb⟩ := hState.terminal_choices
  rcases hRows with ⟨hp,hPf,hv⟩ | ⟨hp,hPf,hv⟩
  · have hThree : l%10+(1+l/10)=3 :=
      Nat.add_right_cancel
        (show (l%10+(1+l/10))+1=3+1 from hValue.trans hp)
    have hP10three : P10=[3] := by simpa only [hThree] using hP10
    have hP0three : P0=[9,3] := by
      simpa only [hr1,hP10three,Nat.reduceAdd] using hP0word
    have hV0seven : V0=[9,7] := by
      rw [hP0three] at hV0word
      exact hV0word.trans (by rfl)
    have hVrOne : exitCarry V0.reverse 0=1 := by
      simpa only [hv,Nat.reduceDiv] using hVr
    have hVrZero : exitCarry V0.reverse 0=0 := by rw [hV0seven]; rfl
    exact (by decide : (0:Nat)≠1) (hVrZero.symm.trans hVrOne)
  · have hSeven : l%10+(1+l/10)=7 :=
      Nat.add_right_cancel
        (show (l%10+(1+l/10))+1=7+1 from hValue.trans hp)
    have hP10seven : P10=[7] := by simpa only [hSeven] using hP10
    have hP0seven : P0=[9,7] := by
      simpa only [hr1,hP10seven,Nat.reduceAdd] using hP0word
    have hPfZero : exitCarry P0 1=0 := by rw [hP0seven]; rfl
    exact (by decide : (0:Nat)≠1) (hPfZero.symm.trans hPf)

abbrev C7RightPeelNonemptyData (S L K P V B : List Nat) : Prop :=
  ∃ R H A r P1,
    bounded R ∧ bounded H ∧ bounded A ∧ bounded P1 ∧
    S=3::10::R ∧ L=8::r::H ∧ K=13::A ∧
    r=exitCarry R.reverse 1 ∧ r≤1 ∧ H=N152CarrySeparation.NeutralRunInverse.aligned R 1 1 ∧
    exitCarry R 1=1 ∧
    phase34Scan A 1 (3+exitCarry A.reverse 1)=(10::R)++[10] ∧
    P=(8+r)::P1 ∧ P1=phase36Scan H 0 (r+exitCarry H.reverse 0) ∧
    exitCarry P1 r=0 ∧ (r=1 → exitCarry P1.reverse 0=0) ∧
    ∃ R0 H0 A0 P10 S0 L0 K0 P0 V0 C k s l p v b,
      C7RightPeelState S L K P V B R H A P1 r
        R0 H0 A0 P10 S0 L0 K0 P0 V0 C k s l p v b ∧ R0≠[]

theorem c7_right_peel_nonempty_data (S L K P V B : List Nat)
    (hData : C7RightPeelData S L K P V B) :
    C7RightPeelNonemptyData S L K P V B := by
  obtain ⟨R,H,A,r,P1,hR,hH,hA,hP1,hSshape,hLshape,hKshape,
    hrDef,hr,hHword,hRf,hAcut,hPshape,hHcut,hP1f,hP1r,
    R0,H0,A0,P10,S0,L0,K0,P0,V0,C,k,s,l,p,v,b,hState⟩ := hData
  exact ⟨R,H,A,r,P1,hR,hH,hA,hP1,hSshape,hLshape,hKshape,
    hrDef,hr,hHword,hRf,hAcut,hPshape,hHcut,hP1f,hP1r,
    R0,H0,A0,P10,S0,L0,K0,P0,V0,C,k,s,l,p,v,b,hState,
    c7_right_peel_R0_nonempty S L K P V B R H A P1 r
      R0 H0 A0 P10 S0 L0 K0 P0 V0 C k s l p v b hState⟩

abbrev C7SecondRightPeelNonemptyTrace (Q : Nat → List Nat) (B : List Nat) : Prop :=
  C7SecondRightPeelTrace Q B ∧
  ∃ P V T U S L K,
    bounded P ∧ bounded V ∧ bounded T ∧ bounded U ∧
    bounded S ∧ bounded L ∧ bounded K ∧ bounded (Q 28) ∧
    P≠[] ∧ S≠[] ∧ L≠[] ∧
    Q 31=4::5::9::9::4::7::10::14::P ∧
    Q 32=8::10::18::18::8::15::1::9::V ∧
    Q 29=10::6::5::T ∧ Q 30=0::13::10::U ∧
    exitCarry P.reverse 0=0 ∧ exitCarry P 1=0 ∧
    V=N152CarrySeparation.NeutralRunInverse.aligned P 1 0 ∧ exitCarry V.reverse 0=1 ∧
    phase32AfterSecond V 9 0=B++[16] ∧
    exitCarry T 0=1 ∧ exitCarry T.reverse 1=0 ∧ U=N152CarrySeparation.NeutralRunInverse.aligned T 0 1 ∧
    phase28Prefix (Q 28)=(10::6::5::T)++[10] ∧
    phase36Scan U 1 (exitCarry U.reverse 0)=9::9::4::7::10::14::P ∧
    T=4::5::6::6::13::S ∧ U=8::10::12::13::6::L ∧
    exitCarry S 1=1 ∧ exitCarry S.reverse 1=0 ∧ L=N152CarrySeparation.NeutralRunInverse.aligned S 1 1 ∧
    phase36Scan L 0 (6+exitCarry L.reverse 0)=14::P ∧
    exitCarry K.reverse 1=1 ∧ phase34Scan K 0 0=S++[10]
      ∧ C7SecondTerminalShape S L K P ∧ C7RightPeelNonemptyData S L K P V B

theorem returning_phase31_c7_right_peel_nonempty
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (B : List Nat)
    (h33 : Q 33=12::9::10::18::17::14::7::11::B) :
    C7SecondRightPeelNonemptyTrace Q B := by
  have hKeep : C7SecondRightPeelTrace Q B :=
    returning_phase31_c7_right_peel Q h B h33
  have hParts : C7SecondRightPeelTrace Q B := hKeep
  obtain ⟨hOld,P,V,T,U,S,L,K,hP,hV,hT,hU,hS,hL,hK,hD,hPne,hSne,hLne,
    h31,h32,h29,h30,hPr,hPf,hVword,hVr,hVcut,hTf,hTr,hUword,h28,hScan,
    hTshape,hUshape,hSf,hSr,hLword,hSmallScan,hKr,hKcut,hShape,hData⟩ := hParts
  exact ⟨hKeep,P,V,T,U,S,L,K,hP,hV,hT,hU,hS,hL,hK,hD,hPne,hSne,hLne,
    h31,h32,h29,h30,hPr,hPf,hVword,hVr,hVcut,hTf,hTr,hUword,h28,hScan,
    hTshape,hUshape,hSf,hSr,hLword,hSmallScan,hKr,hKcut,hShape,
    c7_right_peel_nonempty_data S L K P V B hData⟩

#print axioms c7_right_peel_R0_nonempty
#print axioms c7_right_peel_nonempty_data
#print axioms returning_phase31_c7_right_peel_nonempty
end PhaseThirtyThirtyTwoSevenSecondRightPeelNonempty
end UniformCapLeftTailDynamics

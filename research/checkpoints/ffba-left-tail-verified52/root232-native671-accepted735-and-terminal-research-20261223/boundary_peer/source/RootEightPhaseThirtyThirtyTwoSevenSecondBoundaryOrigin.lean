import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThirtyTwoSevenSecondBoundaryTransport
import Lean.PrivateName

/-! Aligned terminal origins for the same five coupled boundary cuts.
The initial embedding keeps its complete physical parent. Every successor
uses the same shorter words returned by the complete boundary transport.
A closed r=1 empty-boundary model satisfies the additional origin relation;
therefore this relation alone does not prove a nonempty descent.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting PhaseThirtyThreeTwelvePreimage PhaseTwentyEightPrefix
open PhaseThirtyFourThirtySixCommonSources
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseThirtyThirtyTwoSevenSecondTailSources
open PhaseThirtyThirtyTwoSevenSecondRightPeel
open PhaseThirtyThirtyTwoSevenSecondRightPeelNonempty
open PhaseThirtyThirtyTwoSevenSecondBoundaryTransport
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "c7_origin_last_one_bounds" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThirtyTwoSevenSecondRightPeel
    `UniformCapLeftTailDynamics.PhaseThirtyThirtyTwoSevenSecondRightPeel.last_one_bounds))

namespace PhaseThirtyThirtyTwoSevenSecondBoundaryOrigin

abbrev C7AlignedTerminalOrigin
    (H : List Nat) (s fR jR jL qL : Nat) : Prop :=
  ∃ eR eL l,
    eR≤1 ∧ eL≤1 ∧ l≤18 ∧
    jR=(s+eR)/10 ∧
    l=(s+fR)%10+(s+eR)%10 ∧
    jL=(l+eL)/10 ∧ qL=(l+exitCarry H 0)%10

abbrev C7CoupledBoundaryOriginState
    (R H A P1 S L K P V B : List Nat)
    (r jR jK jL jP jV jB fR fP fB qK qL qV s b : Nat) : Prop :=
  C7CoupledBoundaryState R H A P1 S L K P V B
    r jR jK jL jP jV jB fR fP fB qK qL qV s b ∧
  C7AlignedTerminalOrigin H s fR jR jL qL

abbrev C7CoupledBoundaryOriginSuccessor
    (R H A P1 S L K P V B : List Nat)
    (r jR jK jL jP jV jB fR fP fB qK qL qV s b : Nat) : Prop :=
  ∃ R1 A1 P11 B1 s1 k1 p1 b1,
    R=R1++[s1] ∧ A=A1++[k1] ∧ P1=P11++[p1] ∧ B=B1++[b1] ∧
    ∃ H1 S1 L1 K1 P01 V1 l1 v1,
      H=H1++[l1] ∧ S=S1++[s1] ∧ L=L1++[l1] ∧
      K=K1++[k1] ∧ P=P01++[p1] ∧ V=V1++[v1] ∧
      l1=(s1+exitCarry R1 1)%10+(s1+jR)%10 ∧
      v1=(p1+exitCarry P01 1)%10+(p1+jP)%10 ∧
      qK+(k1+jK)%10=s ∧ qL+(l1+jL)%10=p1 ∧ qV+(v1+jV)%10=b ∧
      fR=(s1+exitCarry R1 1)/10 ∧
      fP=(p1+exitCarry P01 1)/10 ∧ fB=(b1+exitCarry B1 1)/10 ∧
      C7CoupledBoundaryOriginState R1 H1 A1 P11 S1 L1 K1 P01 V1 B1
        r ((s1+jR)/10) ((k1+jK)/10) ((l1+jL)/10)
        ((p1+jP)/10) ((v1+jV)/10) ((b1+jB)/10)
        (exitCarry R1 1) (exitCarry P01 1) (exitCarry B1 1)
        ((k1+exitCarry K1 0)%10) ((l1+exitCarry H1 0)%10)
        ((v1+exitCarry V1 0)%10) s1 b1 ∧
      R1.length<R.length ∧ A1.length<A.length ∧
      P11.length<P1.length ∧ B1.length<B.length

theorem first_right_peel_aligned_origin
    (S L K P V B R H A P1 : List Nat) (r : Nat)
    (R0 H0 A0 P10 S0 L0 K0 P0 V0 C : List Nat)
    (k s l p v b : Nat)
    (hHword : H=N152CarrySeparation.NeutralRunInverse.aligned R 1 1)
    (hRf : exitCarry R 1=1)
    (hState : C7RightPeelState S L K P V B R H A P1 r
      R0 H0 A0 P10 S0 L0 K0 P0 V0 C k s l p v b) :
    C7AlignedTerminalOrigin H0 s (exitCarry R0 1) 1 (l/10)
      ((l+exitCarry H0 0)%10) := by
  have hRsplit : R=R0++[s] := hState.splits.1
  have hHsplit : H=H0++[l] := hState.splits.2.1
  have hs : s≤18 := hState.terminal_choices.2.2.1
  have hl : l≤18 := hState.terminal_choices.2.2.2.1
  have hRf0 : exitCarry R0 1≤1 := hState.ports.2.1
  have hPort : (s+exitCarry R0 1)/10=1 := by
    simpa only [hRsplit,exit_append,exitCarry] using hRf
  have hShift : (s+1)/10=1 :=
    (c7_origin_last_one_bounds s (exitCarry R0 1) hs hRf0 hPort).2
  have hWhole :
      H=N152CarrySeparation.NeutralRunInverse.aligned R0 1 ((s+1)/10)++
        [(s+exitCarry R0 1)%10+(s+1)%10] := by
    rw [hHword,hRsplit,aligned_append]
    simp only [List.reverse_cons,List.reverse_nil,List.nil_append,exitCarry,
      N152CarrySeparation.NeutralRunInverse.aligned,digits,
      List.zipWith_cons_cons,List.zipWith_nil_left]
  have hParts := List.append_inj' (hHsplit.symm.trans hWhole)
    (show ([l] : List Nat).length=
      [(s+exitCarry R0 1)%10+(s+1)%10].length from rfl)
  exact ⟨1,0,l,by decide,by decide,hl,hShift.symm,
    List.singleton_inj.mp hParts.2,by simp only [Nat.add_zero],rfl⟩

theorem coupled_boundary_step_aligned_origin
    (R H A P1 S L K P V B : List Nat)
    (r jR jK jL jP jV jB fR fP fB qK qL qV s b : Nat)
    (hState : C7CoupledBoundaryState R H A P1 S L K P V B
      r jR jK jL jP jV jB fR fP fB qK qL qV s b)
    (R1 H1 : List Nat) (s1 l1 : Nat)
    (hHsplit : H=H1++[l1])
    (hl1 : l1=(s1+exitCarry R1 1)%10+(s1+jR)%10) :
    C7AlignedTerminalOrigin H1 s1 (exitCarry R1 1)
      ((s1+jR)/10) ((l1+jL)/10) ((l1+exitCarry H1 0)%10) := by
  have hjR : jR≤1 := hState.bits.2.1
  have hjL : jL≤1 := hState.bits.2.2.2.1
  have hH : bounded H := hState.bounds.2.1
  have hLast : l1≤18 := c7_boundary_bounded_last H H1 l1 hH hHsplit
  exact ⟨jR,jL,l1,hjR,hjL,hLast,rfl,hl1,rfl,rfl⟩

theorem coupled_boundary_origin_has_successor
    (R H A P1 S L K P V B : List Nat)
    (r jR jK jL jP jV jB fR fP fB qK qL qV s b : Nat)
    (hState : C7CoupledBoundaryOriginState R H A P1 S L K P V B
      r jR jK jL jP jV jB fR fP fB qK qL qV s b)
    (hRne : R≠[]) :
    C7CoupledBoundaryOriginSuccessor R H A P1 S L K P V B
      r jR jK jL jP jV jB fR fP fB qK qL qV s b := by
  obtain ⟨R1,A1,P11,B1,s1,k1,p1,b1,hRsplit,hAsplit,hP1split,hBsplit,
    H1,S1,L1,K1,P01,V1,l1,v1,hHsplit,hSsplit,hLsplit,hKsplit,hPsplit,hVsplit,
    hl1,hv1,hKend,hHend,hVend,hRf,hPf,hBf,hNext,hRlen,hAlen,hP1len,hBlen⟩ :=
    coupled_boundary_has_successor R H A P1 S L K P V B
      r jR jK jL jP jV jB fR fP fB qK qL qV s b hState.1 hRne
  have hOrigin : C7AlignedTerminalOrigin H1 s1 (exitCarry R1 1)
      ((s1+jR)/10) ((l1+jL)/10) ((l1+exitCarry H1 0)%10) :=
    coupled_boundary_step_aligned_origin R H A P1 S L K P V B
      r jR jK jL jP jV jB fR fP fB qK qL qV s b hState.1
      R1 H1 s1 l1 hHsplit hl1
  exact ⟨R1,A1,P11,B1,s1,k1,p1,b1,hRsplit,hAsplit,hP1split,hBsplit,
    H1,S1,L1,K1,P01,V1,l1,v1,hHsplit,hSsplit,hLsplit,hKsplit,hPsplit,hVsplit,
    hl1,hv1,hKend,hHend,hVend,hRf,hPf,hBf,⟨hNext,hOrigin⟩,
    hRlen,hAlen,hP1len,hBlen⟩

theorem old_nil_border_origin_impossible :
    ¬ C7AlignedTerminalOrigin [] 9 1 1 1 4 := by
  rintro ⟨eR,eL,l,heR,heL,hl,hjR,hLast,hjL,hqL⟩
  have heRone : eR=1 := by omega
  subst eR
  change l=0 at hLast
  subst l
  change (4:Nat)=0 at hqL
  exact (by decide : (4:Nat)≠0) hqL

theorem coupled_boundary_origin_nil_border :
    C7CoupledBoundaryOriginState [] [] [6] [7] [3,10] [8,1]
      [13,6] [9,7] [9,15] [9,5]
      1 1 0 0 0 1 0 1 0 0 6 6 3 12 9 := by
  refine ⟨?_,?_⟩
  · exact {
      bounds := by simp [bounded]
      bits := by decide
      boundary_digits := by decide
      target_terminals := by decide
      prefixes := ⟨rfl,rfl,rfl,rfl⟩
      aligned_words := ⟨rfl,rfl,rfl⟩
      ports := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
      r_one_reverse := by intro _; rfl
      phase34_whole := rfl
      phase34_residual := rfl
      phase36_whole := rfl
      phase36_residual := rfl
      phase32_whole := rfl }
  · exact ⟨1,0,6,by decide,by decide,by decide,rfl,rfl,rfl,rfl⟩

theorem not_all_origin_coupled_states_nonempty :
    ¬(∀ (R H A P1 S L K P V B : List Nat)
      (r jR jK jL jP jV jB fR fP fB qK qL qV s b : Nat),
      C7CoupledBoundaryOriginState R H A P1 S L K P V B
        r jR jK jL jP jV jB fR fP fB qK qL qV s b → R≠[]) := by
  intro hAll
  exact (hAll [] [] [6] [7] [3,10] [8,1] [13,6] [9,7] [9,15] [9,5]
    1 1 0 0 0 1 0 1 0 0 6 6 3 12 9 coupled_boundary_origin_nil_border) rfl

abbrev C7BoundaryOriginInitialData (S L K P V B : List Nat) : Prop :=
  C7FiniteBoundaryInitialData S L K P V B ∧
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
        R0 H0 A0 P10 S0 L0 K0 P0 V0 C k s l p v b ∧ R0≠[] ∧
      C7CoupledBoundaryOriginState R0 H0 A0 P10 S0 L0 K0 P0 V0 C
      r 1 ((k+1)/10) (l/10) 0 (v/10) 1
      (exitCarry R0 1) (exitCarry P0 1) (exitCarry C 1)
      ((k+exitCarry K0 0)%10) ((l+exitCarry H0 0)%10)
      ((v+exitCarry V0 0)%10) s b ∧
      C7CoupledBoundaryOriginSuccessor R0 H0 A0 P10 S0 L0 K0 P0 V0 C
      r 1 ((k+1)/10) (l/10) 0 (v/10) 1
      (exitCarry R0 1) (exitCarry P0 1) (exitCarry C 1)
      ((k+exitCarry K0 0)%10) ((l+exitCarry H0 0)%10)
      ((v+exitCarry V0 0)%10) s b

theorem c7_boundary_origin_initial_data (S L K P V B : List Nat)
    (hData : C7FiniteBoundaryInitialData S L K P V B) :
    C7BoundaryOriginInitialData S L K P V B := by
  have hKeep : C7FiniteBoundaryInitialData S L K P V B := hData
  obtain ⟨R,H,A,r,P1,hR,hH,hA,hP1,hSshape,hLshape,hKshape,
    hrDef,hr,hHword,hRf,hAcut,hPshape,hHcut,hP1f,hP1r,
    R0,H0,A0,P10,S0,L0,K0,P0,V0,C,k,s,l,p,v,b,hState,hRne,hFinite,hOldNext⟩ := hData
  have hOrigin : C7AlignedTerminalOrigin H0 s (exitCarry R0 1) 1 (l/10)
      ((l+exitCarry H0 0)%10) :=
    first_right_peel_aligned_origin S L K P V B R H A P1 r
      R0 H0 A0 P10 S0 L0 K0 P0 V0 C k s l p v b hHword hRf hState
  have hCurrent : C7CoupledBoundaryOriginState R0 H0 A0 P10 S0 L0 K0 P0 V0 C
      r 1 ((k+1)/10) (l/10) 0 (v/10) 1
      (exitCarry R0 1) (exitCarry P0 1) (exitCarry C 1)
      ((k+exitCarry K0 0)%10) ((l+exitCarry H0 0)%10)
      ((v+exitCarry V0 0)%10) s b := ⟨hFinite,hOrigin⟩
  have hNext : C7CoupledBoundaryOriginSuccessor R0 H0 A0 P10 S0 L0 K0 P0 V0 C
      r 1 ((k+1)/10) (l/10) 0 (v/10) 1
      (exitCarry R0 1) (exitCarry P0 1) (exitCarry C 1)
      ((k+exitCarry K0 0)%10) ((l+exitCarry H0 0)%10)
      ((v+exitCarry V0 0)%10) s b :=
    coupled_boundary_origin_has_successor R0 H0 A0 P10 S0 L0 K0 P0 V0 C
      r 1 ((k+1)/10) (l/10) 0 (v/10) 1
      (exitCarry R0 1) (exitCarry P0 1) (exitCarry C 1)
      ((k+exitCarry K0 0)%10) ((l+exitCarry H0 0)%10)
      ((v+exitCarry V0 0)%10) s b hCurrent hRne
  exact ⟨hKeep,R,H,A,r,P1,hR,hH,hA,hP1,hSshape,hLshape,hKshape,
    hrDef,hr,hHword,hRf,hAcut,hPshape,hHcut,hP1f,hP1r,
    R0,H0,A0,P10,S0,L0,K0,P0,V0,C,k,s,l,p,v,b,hState,hRne,hCurrent,hNext⟩

abbrev C7SecondBoundaryOriginTrace (Q : Nat → List Nat) (B : List Nat) : Prop :=
  C7SecondFiniteBoundaryInitialTrace Q B ∧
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
      ∧ C7SecondTerminalShape S L K P ∧ C7BoundaryOriginInitialData S L K P V B

theorem returning_phase31_c7_boundary_origin
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (B : List Nat)
    (h33 : Q 33=12::9::10::18::17::14::7::11::B) :
    C7SecondBoundaryOriginTrace Q B := by
  have hKeep : C7SecondFiniteBoundaryInitialTrace Q B :=
    returning_phase31_c7_finite_boundary_initial Q h B h33
  have hParts : C7SecondFiniteBoundaryInitialTrace Q B := hKeep
  obtain ⟨hOld,P,V,T,U,S,L,K,hP,hV,hT,hU,hS,hL,hK,hD,hPne,hSne,hLne,
    h31,h32,h29,h30,hPr,hPf,hVword,hVr,hVcut,hTf,hTr,hUword,h28,hScan,
    hTshape,hUshape,hSf,hSr,hLword,hSmallScan,hKr,hKcut,hShape,hData⟩ := hParts
  exact ⟨hKeep,P,V,T,U,S,L,K,hP,hV,hT,hU,hS,hL,hK,hD,hPne,hSne,hLne,
    h31,h32,h29,h30,hPr,hPf,hVword,hVr,hVcut,hTf,hTr,hUword,h28,hScan,
    hTshape,hUshape,hSf,hSr,hLword,hSmallScan,hKr,hKcut,hShape,
    c7_boundary_origin_initial_data S L K P V B hData⟩

end PhaseThirtyThirtyTwoSevenSecondBoundaryOrigin
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseThirtyThirtyTwoSevenSecondBoundaryOrigin.first_right_peel_aligned_origin
#print axioms UniformCapLeftTailDynamics.PhaseThirtyThirtyTwoSevenSecondBoundaryOrigin.coupled_boundary_step_aligned_origin
#print axioms UniformCapLeftTailDynamics.PhaseThirtyThirtyTwoSevenSecondBoundaryOrigin.coupled_boundary_origin_has_successor
#print axioms UniformCapLeftTailDynamics.PhaseThirtyThirtyTwoSevenSecondBoundaryOrigin.old_nil_border_origin_impossible
#print axioms UniformCapLeftTailDynamics.PhaseThirtyThirtyTwoSevenSecondBoundaryOrigin.coupled_boundary_origin_nil_border
#print axioms UniformCapLeftTailDynamics.PhaseThirtyThirtyTwoSevenSecondBoundaryOrigin.not_all_origin_coupled_states_nonempty
#print axioms UniformCapLeftTailDynamics.PhaseThirtyThirtyTwoSevenSecondBoundaryOrigin.c7_boundary_origin_initial_data
#print axioms UniformCapLeftTailDynamics.PhaseThirtyThirtyTwoSevenSecondBoundaryOrigin.returning_phase31_c7_boundary_origin

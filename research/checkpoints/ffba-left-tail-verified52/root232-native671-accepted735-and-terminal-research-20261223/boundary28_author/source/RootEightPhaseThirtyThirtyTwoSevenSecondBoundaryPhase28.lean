import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThirtyTwoSevenSecondBoundaryOrigin

/-! The same phase28 predecessor cut is carried with every boundary peel.
The actual initial Q28 is retained with its exact split. A separate prefix
lifting theorem supplies a compatible constructed predecessor for any
qualifying K cut; that constructed word is never identified with Q28.
The enlarged abstract family still has a closed r=1 nil-boundary model.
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
open PhaseThirtyThirtyTwoSevenSecondBoundaryOrigin
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtyThirtyTwoSevenSecondBoundaryPhase28

def c7Phase28Predecessor (K : List Nat) : List Nat :=
  [3,3,2,2,3,3,3,9]++K

def c7Phase28Target (R : List Nat) : List Nat :=
  10::6::5::4::5::6::6::13::3::10::R

abbrev C7Phase28PredecessorCut (D R : List Nat) (jD qD s : Nat) : Prop :=
  bounded D ∧ jD≤1 ∧ qD≤9 ∧
    boundaryScan D 0 jD (7+exitCarry D.reverse jD) qD=
      c7Phase28Target R++[s]

theorem boundary_scan_cons_any_reverse (a : Nat) (A : List Nat)
    (i j p q : Nat) :
    boundaryScan (a::A) i j p q=
      ((a+i)%10+p)::boundaryScan A ((a+i)/10) j
        ((a+exitCarry A.reverse j)%10) q := by
  have hh : (digits (a::A).reverse j).reverse=
      ((a+exitCarry A.reverse j)%10)::(digits A.reverse j).reverse := by
    simp only [List.reverse_cons,digits_append,digits,List.reverse_append,
      List.reverse_cons,List.reverse_nil,List.nil_append]
  unfold boundaryScan
  rw [hh]
  rfl

theorem c7_phase28_predecessor_bounded (K : List Nat) (hK : bounded K) :
    bounded (c7Phase28Predecessor K) := by
  have hPrefix : bounded [3,3,2,2,3,3,3,9] := by simp [bounded]
  intro x hx
  change x∈[3,3,2,2,3,3,3,9]++K at hx
  rcases List.mem_append.mp hx with hLeft | hRight
  · exact hPrefix x hLeft
  · exact hK x hRight

theorem c7_phase28_boundary_lift (K : List Nat) (j q : Nat)
    (hKr : exitCarry K.reverse j=1) :
    boundaryScan (c7Phase28Predecessor K) 0 j
      (7+exitCarry (c7Phase28Predecessor K).reverse j) q=
      [10,6,5,4,5,6,6,13]++boundaryScan K 0 j 0 q := by
  simp only [c7Phase28Predecessor,List.cons_append,List.nil_append,
    boundary_scan_cons_any_reverse,List.reverse_cons,exit_append,exitCarry,
    hKr,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]

theorem c7_phase28_full_prefix_lift (K S : List Nat)
    (hK : bounded K) (hKr : exitCarry K.reverse 1=1)
    (hMap : phase34Scan K 0 0=S++[10]) :
    bounded (c7Phase28Predecessor K) ∧
    phase28Prefix (c7Phase28Predecessor K)=
      (10::6::5::4::5::6::6::13::S)++[10] := by
  have hForward : exitCarry (c7Phase28Predecessor K) 0=exitCarry K 0 := rfl
  have hLift := c7_phase28_boundary_lift K 1 (4+exitCarry K 0) hKr
  have hWhole : phase28Prefix (c7Phase28Predecessor K)=
      [10,6,5,4,5,6,6,13]++phase34Scan K 0 0 := by
    simpa only [phase28Prefix,phase34Scan,boundaryScan,hForward] using hLift
  refine ⟨c7_phase28_predecessor_bounded K hK,?_⟩
  rw [hMap] at hWhole
  simpa only [List.cons_append,List.nil_append] using hWhole

theorem c7_phase28_boundary_from_same_K
    (R H A P1 S L K P V B : List Nat)
    (r jR jK jL jP jV jB fR fP fB qK qL qV s b : Nat)
    (hState : C7CoupledBoundaryState R H A P1 S L K P V B
      r jR jK jL jP jV jB fR fP fB qK qL qV s b) :
    C7Phase28PredecessorCut (c7Phase28Predecessor K) R jK qK s := by
  have hK : bounded K := hState.bounds.2.2.2.2.2.2.1
  have hKr : exitCarry K.reverse jK=1 := hState.ports.2.2.2.1
  have hLift := c7_phase28_boundary_lift K jK qK hKr
  rw [hState.phase34_whole,hState.prefixes.1] at hLift
  exact ⟨c7_phase28_predecessor_bounded K hK,hState.bits.2.2.1,
    hState.boundary_digits.1,
    by simpa only [c7Phase28Target,List.cons_append,List.nil_append] using hLift⟩

theorem c7_phase28_initial_cut (D R : List Nat)
    (hD : bounded D)
    (hMap : phase28Prefix D=c7Phase28Target R++[10]) :
    C7Phase28PredecessorCut D R 1 (4+exitCarry D 0) 10 := by
  have hExit : exitCarry D 0≤1 := exit_bound D 0 (by decide) hD
  have hPad : 4+exitCarry D 0≤9 :=
    Nat.le_trans (Nat.add_le_add_left hExit 4) (by decide)
  exact ⟨hD,by decide,hPad,
    by simpa only [phase28Prefix,boundaryScan] using hMap⟩

theorem c7_phase28_predecessor_cut_step
    (D R : List Nat) (jD qD s : Nat)
    (hCut : C7Phase28PredecessorCut D R jD qD s)
    (R1 : List Nat) (s1 : Nat) (hRsplit : R=R1++[s1]) :
    ∃ D1 d, D=D1++[d] ∧ d≤18 ∧
      C7Phase28PredecessorCut D1 R1 ((d+jD)/10)
        ((d+exitCarry D1 0)%10) s1 ∧
      qD+(d+jD)%10=s ∧ D1.length<D.length := by
  obtain ⟨hD,hjD,hqD,hMap⟩ := hCut
  have hDne : D≠[] := by
    intro hNil
    have hLen := congrArg List.length hMap
    simp only [hNil,boundary_scan_length,c7Phase28Target,
      List.length_append,List.length_cons,List.length_nil] at hLen
    omega
  obtain ⟨D1,d,hDsplit⟩ := c7_next34_split_last D hDne
  have hD1 : bounded D1 := c7_boundary_bounded_left D D1 d hD hDsplit
  have hd : d≤18 := c7_boundary_bounded_last D D1 d hD hDsplit
  have hSingleton : bounded [d] := by
    intro x hx
    have hx' : x=d := List.mem_singleton.mp hx
    subst x
    exact hd
  have hNewInlet : (d+jD)/10≤1 := by
    simpa only [exitCarry] using exit_bound [d] jD hjD hSingleton
  have hNewPad : (d+exitCarry D1 0)%10≤9 :=
    Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have hMapD :
      boundaryScan (D1++[d]) 0 jD (7+exitCarry D.reverse jD) qD=
        (c7Phase28Target R1++[s1])++[s] := by
    simpa only [hDsplit,hRsplit,c7Phase28Target,List.cons_append] using hMap
  have hPeel := boundary_scan_right_cut D1 (c7Phase28Target R1++[s1])
    d 0 jD (7+exitCarry D.reverse jD) qD s hMapD
  have hReverse : exitCarry D.reverse jD=
      exitCarry D1.reverse ((d+jD)/10) := by
    simp only [hDsplit,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,exitCarry]
  have hNewMap :
      boundaryScan D1 0 ((d+jD)/10)
        (7+exitCarry D1.reverse ((d+jD)/10)) ((d+exitCarry D1 0)%10)=
      c7Phase28Target R1++[s1] := by
    simpa only [hReverse] using hPeel.1
  have hLength : D1.length<D.length := by
    rw [hDsplit,List.length_append]
    exact Nat.lt_succ_self D1.length
  exact ⟨D1,d,hDsplit,hd,⟨hD1,hNewInlet,hNewPad,hNewMap⟩,hPeel.2,hLength⟩

abbrev C7CoupledPhase28Successor
    (D : List Nat) (jD qD : Nat)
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
      (∃ D1 d, D=D1++[d] ∧ d≤18 ∧
        C7Phase28PredecessorCut D1 R1 ((d+jD)/10)
          ((d+exitCarry D1 0)%10) s1 ∧
        qD+(d+jD)%10=s ∧ D1.length<D.length) ∧
      R1.length<R.length ∧ A1.length<A.length ∧
      P11.length<P1.length ∧ B1.length<B.length

theorem coupled_phase28_has_successor
    (D : List Nat) (jD qD : Nat)
    (R H A P1 S L K P V B : List Nat)
    (r jR jK jL jP jV jB fR fP fB qK qL qV s b : Nat)
    (hState : C7CoupledBoundaryOriginState R H A P1 S L K P V B
      r jR jK jL jP jV jB fR fP fB qK qL qV s b)
    (hPredecessor : C7Phase28PredecessorCut D R jD qD s)
    (hRne : R≠[]) :
    C7CoupledPhase28Successor D jD qD R H A P1 S L K P V B
      r jR jK jL jP jV jB fR fP fB qK qL qV s b := by
  obtain ⟨R1,A1,P11,B1,s1,k1,p1,b1,hRsplit,hAsplit,hP1split,hBsplit,
    H1,S1,L1,K1,P01,V1,l1,v1,hHsplit,hSsplit,hLsplit,hKsplit,hPsplit,hVsplit,
    hl1,hv1,hKend,hHend,hVend,hRf,hPf,hBf,hNext,hRlen,hAlen,hP1len,hBlen⟩ :=
    coupled_boundary_origin_has_successor R H A P1 S L K P V B
      r jR jK jL jP jV jB fR fP fB qK qL qV s b hState hRne
  have hDnext := c7_phase28_predecessor_cut_step D R jD qD s
    hPredecessor R1 s1 hRsplit
  exact ⟨R1,A1,P11,B1,s1,k1,p1,b1,hRsplit,hAsplit,hP1split,hBsplit,
    H1,S1,L1,K1,P01,V1,l1,v1,hHsplit,hSsplit,hLsplit,hKsplit,hPsplit,hVsplit,
    hl1,hv1,hKend,hHend,hVend,hRf,hPf,hBf,hNext,hDnext,
    hRlen,hAlen,hP1len,hBlen⟩

theorem origin_nil_with_phase28_predecessor :
    C7CoupledBoundaryOriginState [] [] [6] [7] [3,10] [8,1]
      [13,6] [9,7] [9,15] [9,5]
      1 1 0 0 0 1 0 1 0 0 6 6 3 12 9 ∧
    C7Phase28PredecessorCut [3,3,2,2,3,3,3,9,13,6] [] 0 6 12 := by
  have hState := coupled_boundary_origin_nil_border
  exact ⟨hState,
    c7_phase28_boundary_from_same_K [] [] [6] [7] [3,10] [8,1]
      [13,6] [9,7] [9,15] [9,5]
      1 1 0 0 0 1 0 1 0 0 6 6 3 12 9 hState.1⟩

theorem not_all_phase28_coupled_states_nonempty :
    ¬(∀ (D R H A P1 S L K P V B : List Nat)
      (jD qD r jR jK jL jP jV jB fR fP fB qK qL qV s b : Nat),
      C7CoupledBoundaryOriginState R H A P1 S L K P V B
        r jR jK jL jP jV jB fR fP fB qK qL qV s b →
      C7Phase28PredecessorCut D R jD qD s → R≠[]) := by
  intro hAll
  exact (hAll [3,3,2,2,3,3,3,9,13,6] [] [] [6] [7] [3,10] [8,1]
    [13,6] [9,7] [9,15] [9,5]
    0 6 1 1 0 0 0 1 0 1 0 0 6 6 3 12 9
    origin_nil_with_phase28_predecessor.1
    origin_nil_with_phase28_predecessor.2) rfl

abbrev C7BoundaryPhase28InitialData (D S L K P V B : List Nat) : Prop :=
  C7BoundaryOriginInitialData S L K P V B ∧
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
      ∃ D0 d, D=D0++[d] ∧ d≤18 ∧
        C7Phase28PredecessorCut D0 R0 ((d+1)/10)
          ((d+exitCarry D0 0)%10) s ∧
        (4+exitCarry D 0)+(d+1)%10=10 ∧ D0.length<D.length ∧
        C7CoupledPhase28Successor D0 ((d+1)/10) ((d+exitCarry D0 0)%10) R0 H0 A0 P10 S0 L0 K0 P0 V0 C
      r 1 ((k+1)/10) (l/10) 0 (v/10) 1
      (exitCarry R0 1) (exitCarry P0 1) (exitCarry C 1)
      ((k+exitCarry K0 0)%10) ((l+exitCarry H0 0)%10)
      ((v+exitCarry V0 0)%10) s b

theorem c7_boundary_phase28_initial_data
    (D S L K P V B : List Nat)
    (hD : bounded D)
    (hMap : phase28Prefix D=(10::6::5::4::5::6::6::13::S)++[10])
    (hData : C7BoundaryOriginInitialData S L K P V B) :
    C7BoundaryPhase28InitialData D S L K P V B := by
  have hKeep : C7BoundaryOriginInitialData S L K P V B := hData
  obtain ⟨hOld,R,H,A,r,P1,hR,hH,hA,hP1,hSshape,hLshape,hKshape,
    hrDef,hr,hHword,hRf,hAcut,hPshape,hHcut,hP1f,hP1r,
    R0,H0,A0,P10,S0,L0,K0,P0,V0,C,k,s,l,p,v,b,hState,hRne,hFinite,hOldNext⟩ := hData
  have hWhole : phase28Prefix D=c7Phase28Target R++[10] := by
    simpa only [hSshape,c7Phase28Target] using hMap
  have hFirst : C7Phase28PredecessorCut D R 1 (4+exitCarry D 0) 10 :=
    c7_phase28_initial_cut D R hD hWhole
  obtain ⟨D0,d,hDsplit,hd,hCut,hEnd,hLength⟩ :=
    c7_phase28_predecessor_cut_step D R 1 (4+exitCarry D 0) 10
      hFirst R0 s hState.splits.1
  have hNext : C7CoupledPhase28Successor D0 ((d+1)/10)
      ((d+exitCarry D0 0)%10) R0 H0 A0 P10 S0 L0 K0 P0 V0 C
      r 1 ((k+1)/10) (l/10) 0 (v/10) 1
      (exitCarry R0 1) (exitCarry P0 1) (exitCarry C 1)
      ((k+exitCarry K0 0)%10) ((l+exitCarry H0 0)%10)
      ((v+exitCarry V0 0)%10) s b :=
    coupled_phase28_has_successor D0 ((d+1)/10) ((d+exitCarry D0 0)%10)
      R0 H0 A0 P10 S0 L0 K0 P0 V0 C
      r 1 ((k+1)/10) (l/10) 0 (v/10) 1
      (exitCarry R0 1) (exitCarry P0 1) (exitCarry C 1)
      ((k+exitCarry K0 0)%10) ((l+exitCarry H0 0)%10)
      ((v+exitCarry V0 0)%10) s b hFinite hCut hRne
  exact ⟨hKeep,R,H,A,r,P1,hR,hH,hA,hP1,hSshape,hLshape,hKshape,
    hrDef,hr,hHword,hRf,hAcut,hPshape,hHcut,hP1f,hP1r,
    R0,H0,A0,P10,S0,L0,K0,P0,V0,C,k,s,l,p,v,b,hState,hRne,hFinite,
    D0,d,hDsplit,hd,hCut,hEnd,hLength,hNext⟩

abbrev C7SecondBoundaryPhase28Trace (Q : Nat → List Nat) (B : List Nat) : Prop :=
  C7SecondBoundaryOriginTrace Q B ∧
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
      ∧ C7SecondTerminalShape S L K P ∧ C7BoundaryPhase28InitialData (Q 28) S L K P V B

theorem returning_phase31_c7_boundary_phase28
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (B : List Nat)
    (h33 : Q 33=12::9::10::18::17::14::7::11::B) :
    C7SecondBoundaryPhase28Trace Q B := by
  have hKeep : C7SecondBoundaryOriginTrace Q B :=
    returning_phase31_c7_boundary_origin Q h B h33
  have hParts : C7SecondBoundaryOriginTrace Q B := hKeep
  obtain ⟨hOld,P,V,T,U,S,L,K,hP,hV,hT,hU,hS,hL,hK,hD,hPne,hSne,hLne,
    h31,h32,h29,h30,hPr,hPf,hVword,hVr,hVcut,hTf,hTr,hUword,h28,hScan,
    hTshape,hUshape,hSf,hSr,hLword,hSmallScan,hKr,hKcut,hShape,hData⟩ := hParts
  have hMap : phase28Prefix (Q 28)=(10::6::5::4::5::6::6::13::S)++[10] := by
    simpa only [hTshape] using h28
  exact ⟨hKeep,P,V,T,U,S,L,K,hP,hV,hT,hU,hS,hL,hK,hD,hPne,hSne,hLne,
    h31,h32,h29,h30,hPr,hPf,hVword,hVr,hVcut,hTf,hTr,hUword,h28,hScan,
    hTshape,hUshape,hSf,hSr,hLword,hSmallScan,hKr,hKcut,hShape,
    c7_boundary_phase28_initial_data (Q 28) S L K P V B hD hMap hData⟩

end PhaseThirtyThirtyTwoSevenSecondBoundaryPhase28
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseThirtyThirtyTwoSevenSecondBoundaryPhase28.boundary_scan_cons_any_reverse
#print axioms UniformCapLeftTailDynamics.PhaseThirtyThirtyTwoSevenSecondBoundaryPhase28.c7_phase28_predecessor_bounded
#print axioms UniformCapLeftTailDynamics.PhaseThirtyThirtyTwoSevenSecondBoundaryPhase28.c7_phase28_boundary_lift
#print axioms UniformCapLeftTailDynamics.PhaseThirtyThirtyTwoSevenSecondBoundaryPhase28.c7_phase28_full_prefix_lift
#print axioms UniformCapLeftTailDynamics.PhaseThirtyThirtyTwoSevenSecondBoundaryPhase28.c7_phase28_boundary_from_same_K
#print axioms UniformCapLeftTailDynamics.PhaseThirtyThirtyTwoSevenSecondBoundaryPhase28.c7_phase28_initial_cut
#print axioms UniformCapLeftTailDynamics.PhaseThirtyThirtyTwoSevenSecondBoundaryPhase28.c7_phase28_predecessor_cut_step
#print axioms UniformCapLeftTailDynamics.PhaseThirtyThirtyTwoSevenSecondBoundaryPhase28.coupled_phase28_has_successor
#print axioms UniformCapLeftTailDynamics.PhaseThirtyThirtyTwoSevenSecondBoundaryPhase28.origin_nil_with_phase28_predecessor
#print axioms UniformCapLeftTailDynamics.PhaseThirtyThirtyTwoSevenSecondBoundaryPhase28.not_all_phase28_coupled_states_nonempty
#print axioms UniformCapLeftTailDynamics.PhaseThirtyThirtyTwoSevenSecondBoundaryPhase28.c7_boundary_phase28_initial_data
#print axioms UniformCapLeftTailDynamics.PhaseThirtyThirtyTwoSevenSecondBoundaryPhase28.returning_phase31_c7_boundary_phase28

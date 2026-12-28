import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThirtyTwoSevenSecondPhase27Origin

/-! Transport the true phase25, phase26 and phase27 words with the same
phase28 right cut. All reflected inlets, forward exits, whole maps and
actual last-cell identities are retained. The joint successor contains
the existing six-cut successor at the same D1 and R1. It does not assert
that every nil boundary is excluded or that a shorter word has a physical
parent. SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseTwentyFourPrefix
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseThirtyThirtyTwoSevenSecondRightPeel
open PhaseThirtyThirtyTwoSevenSecondBoundaryTransport
open PhaseThirtyThirtyTwoSevenSecondBoundaryOrigin
open PhaseThirtyThirtyTwoSevenSecondBoundaryPhase28
open PhaseThirtyThirtyTwoSevenSecondPhase27Origin
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtyThirtyTwoSevenSecondEarlierTransport

structure C7EarlierBoundaryState
    (X G W D : List Nat)
    (jX jG jW fX fW qG w : Nat) : Prop where
  bounds : bounded X ∧ bounded G ∧ bounded W ∧ bounded D
  bits : jX≤1 ∧ jG≤1 ∧ jW≤1 ∧ fX≤1 ∧ fW≤1
  pad : qG≤9
  terminal : w≤18
  phase25_aligned : G=aligned X 0 jX
  phase27_aligned : D=aligned W 1 jW
  reverse_ports :
    exitCarry X.reverse jX=0 ∧ exitCarry G.reverse jG=1 ∧
    exitCarry W.reverse jW=0
  forward_ports : exitCarry X 0=fX ∧ exitCarry W 1=fW
  phase26_whole : boundaryScan G 0 jG 0 qG=W++[w]

abbrev C7EarlierBoundarySuccessor
    (X G W D : List Nat)
    (jX jG jW fX fW qG w : Nat)
    (D1 : List Nat) (d : Nat) : Prop :=
  D=D1++[d] ∧
  ∃ X1 G1 W1 x g w1,
    X=X1++[x] ∧ G=G1++[g] ∧ W=W1++[w1] ∧
    x≤18 ∧ g≤18 ∧ w1≤18 ∧ d≤18 ∧
    g=(x+exitCarry X1 0)%10+(x+jX)%10 ∧
    d=(w1+exitCarry W1 1)%10+(w1+jW)%10 ∧
    qG+(g+jG)%10=w ∧
    fX=(x+exitCarry X1 0)/10 ∧ fW=(w1+exitCarry W1 1)/10 ∧
    C7EarlierBoundaryState X1 G1 W1 D1
      ((x+jX)/10) ((g+jG)/10) ((w1+jW)/10)
      (exitCarry X1 0) (exitCarry W1 1) ((g+exitCarry G1 0)%10) w1 ∧
    X1.length<X.length ∧ G1.length<G.length ∧ W1.length<W.length ∧
    D1.length<D.length

theorem earlier_boundary_right_step
    (X G W D : List Nat)
    (jX jG jW fX fW qG w : Nat)
    (hState : C7EarlierBoundaryState X G W D jX jG jW fX fW qG w)
    (D1 : List Nat) (d : Nat) (hDsplit : D=D1++[d]) :
    C7EarlierBoundarySuccessor X G W D jX jG jW fX fW qG w D1 d := by
  obtain ⟨hX,hG,hW,hD⟩ := hState.bounds
  obtain ⟨hjX,hjG,hjW,hfX,hfW⟩ := hState.bits
  obtain ⟨hXr,hGr,hWr⟩ := hState.reverse_ports
  obtain ⟨hXf,hWf⟩ := hState.forward_ports
  have hWlength : W.length=D1.length+1 := by
    have hLen := congrArg List.length (hState.phase27_aligned.symm.trans hDsplit)
    simpa only [aligned_length,List.length_append,List.length_cons,
      List.length_nil] using hLen
  have hGW : G.length=W.length := by
    have hLen := congrArg List.length hState.phase26_whole
    exact Nat.add_right_cancel
      (by simpa only [boundary_scan_length,List.length_append,
        List.length_cons,List.length_nil] using hLen)
  have hXG : X.length=G.length := by
    rw [hState.phase25_aligned,aligned_length]
  have hWne : W≠[] := by
    intro hNil
    have hBad : (0:Nat)=D1.length+1 := by
      simpa only [hNil,List.length_nil] using hWlength
    exact Nat.noConfusion hBad
  have hGne : G≠[] := by
    intro hNil
    have hBad : (0:Nat)=D1.length+1 := by
      simpa only [hNil,List.length_nil] using hGW.trans hWlength
    exact Nat.noConfusion hBad
  have hXne : X≠[] := by
    intro hNil
    have hBad : (0:Nat)=D1.length+1 := by
      simpa only [hNil,List.length_nil] using hXG.trans (hGW.trans hWlength)
    exact Nat.noConfusion hBad
  obtain ⟨W1,w1,hWsplit⟩ := c7_next34_split_last W hWne
  obtain ⟨G1,g,hGsplit⟩ := c7_next34_split_last G hGne
  obtain ⟨X1,x,hXsplit⟩ := c7_next34_split_last X hXne
  have hDalt : D=aligned W1 1 ((w1+jW)/10)++
      [(w1+exitCarry W1 1)%10+(w1+jW)%10] := by
    rw [hState.phase27_aligned,hWsplit,aligned_append]
    simp only [List.reverse_cons,List.reverse_nil,List.nil_append,exitCarry,
      aligned,digits,List.zipWith_cons_cons,List.zipWith_nil_left]
  have hDparts := List.append_inj' (hDsplit.symm.trans hDalt)
    (show ([d] : List Nat).length=
      [(w1+exitCarry W1 1)%10+(w1+jW)%10].length from rfl)
  have hD1word : D1=aligned W1 1 ((w1+jW)/10) := hDparts.1
  have hd : d=(w1+exitCarry W1 1)%10+(w1+jW)%10 :=
    List.singleton_inj.mp hDparts.2
  have hGalt : G=aligned X1 0 ((x+jX)/10)++
      [(x+exitCarry X1 0)%10+(x+jX)%10] := by
    rw [hState.phase25_aligned,hXsplit,aligned_append]
    simp only [List.reverse_cons,List.reverse_nil,List.nil_append,exitCarry,
      aligned,digits,List.zipWith_cons_cons,List.zipWith_nil_left]
  have hGparts := List.append_inj' (hGsplit.symm.trans hGalt)
    (show ([g] : List Nat).length=
      [(x+exitCarry X1 0)%10+(x+jX)%10].length from rfl)
  have hG1word : G1=aligned X1 0 ((x+jX)/10) := hGparts.1
  have hg : g=(x+exitCarry X1 0)%10+(x+jX)%10 :=
    List.singleton_inj.mp hGparts.2
  have hX1 : bounded X1 := c7_boundary_bounded_left X X1 x hX hXsplit
  have hG1 : bounded G1 := c7_boundary_bounded_left G G1 g hG hGsplit
  have hW1 : bounded W1 := c7_boundary_bounded_left W W1 w1 hW hWsplit
  have hD1 : bounded D1 := c7_boundary_bounded_left D D1 d hD hDsplit
  have hx : x≤18 := c7_boundary_bounded_last X X1 x hX hXsplit
  have hg18 : g≤18 := c7_boundary_bounded_last G G1 g hG hGsplit
  have hw1 : w1≤18 := c7_boundary_bounded_last W W1 w1 hW hWsplit
  have hd18 : d≤18 := c7_boundary_bounded_last D D1 d hD hDsplit
  have hMap : boundaryScan (G1++[g]) 0 jG 0 qG=(W1++[w1])++[w] := by
    simpa only [hGsplit,hWsplit] using hState.phase26_whole
  have hCut := boundary_scan_right_cut G1 (W1++[w1]) g 0 jG 0 qG w hMap
  have hXrNew : exitCarry X1.reverse ((x+jX)/10)=0 := by
    simpa only [hXsplit,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,exitCarry] using hXr
  have hGrNew : exitCarry G1.reverse ((g+jG)/10)=1 := by
    simpa only [hGsplit,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,exitCarry] using hGr
  have hWrNew : exitCarry W1.reverse ((w1+jW)/10)=0 := by
    simpa only [hWsplit,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,exitCarry] using hWr
  have hXfStep : fX=(x+exitCarry X1 0)/10 := by
    simpa only [hXsplit,exit_append,exitCarry] using hXf.symm
  have hWfStep : fW=(w1+exitCarry W1 1)/10 := by
    simpa only [hWsplit,exit_append,exitCarry] using hWf.symm
  have hNew : C7EarlierBoundaryState X1 G1 W1 D1
      ((x+jX)/10) ((g+jG)/10) ((w1+jW)/10)
      (exitCarry X1 0) (exitCarry W1 1) ((g+exitCarry G1 0)%10) w1 := {
    bounds := ⟨hX1,hG1,hW1,hD1⟩
    bits := ⟨six_exclusion_carry_bit x jX hx hjX,
      six_exclusion_carry_bit g jG hg18 hjG,
      six_exclusion_carry_bit w1 jW hw1 hjW,
      exit_bound X1 0 (by decide) hX1,
      exit_bound W1 1 (by decide) hW1⟩
    pad := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : (0:Nat)<10))
    terminal := hw1
    phase25_aligned := hG1word
    phase27_aligned := hD1word
    reverse_ports := ⟨hXrNew,hGrNew,hWrNew⟩
    forward_ports := ⟨rfl,rfl⟩
    phase26_whole := hCut.1 }
  have hProper : X1.length<X.length ∧ G1.length<G.length ∧
      W1.length<W.length ∧ D1.length<D.length := by
    simpa only [hXsplit,hGsplit,hWsplit,hDsplit,List.length_append,
      List.length_cons,List.length_nil] using
      (show X1.length<X1.length+1 ∧ G1.length<G1.length+1 ∧
        W1.length<W1.length+1 ∧ D1.length<D1.length+1 from
        ⟨Nat.lt_add_one _,Nat.lt_add_one _,Nat.lt_add_one _,Nat.lt_add_one _⟩)
  exact ⟨hDsplit,X1,G1,W1,x,g,w1,hXsplit,hGsplit,hWsplit,
    hx,hg18,hw1,hd18,hg,hd,hCut.2,hXfStep,hWfStep,hNew,hProper⟩

abbrev C7CoupledEarlierSuccessor
    (X G W : List Nat) (jX jG jW fX fW qG w : Nat)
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
        qD+(d+jD)%10=s ∧ D1.length<D.length ∧
        C7EarlierBoundarySuccessor X G W D jX jG jW fX fW qG w D1 d) ∧
      R1.length<R.length ∧ A1.length<A.length ∧
      P11.length<P1.length ∧ B1.length<B.length

theorem coupled_earlier_has_successor
    (X G W : List Nat) (jX jG jW fX fW qG w : Nat)
    (D : List Nat) (jD qD : Nat)
    (R H A P1 S L K P V B : List Nat)
    (r jR jK jL jP jV jB fR fP fB qK qL qV s b : Nat)
    (hState : C7CoupledBoundaryOriginState R H A P1 S L K P V B
      r jR jK jL jP jV jB fR fP fB qK qL qV s b)
    (hPredecessor : C7Phase28PredecessorCut D R jD qD s)
    (hEarlier : C7EarlierBoundaryState X G W D jX jG jW fX fW qG w)
    (hRne : R≠[]) :
    C7CoupledEarlierSuccessor X G W jX jG jW fX fW qG w
      D jD qD R H A P1 S L K P V B
      r jR jK jL jP jV jB fR fP fB qK qL qV s b := by
  obtain ⟨R1,A1,P11,B1,s1,k1,p1,b1,hRsplit,hAsplit,hP1split,hBsplit,
    H1,S1,L1,K1,P01,V1,l1,v1,hHsplit,hSsplit,hLsplit,hKsplit,hPsplit,hVsplit,
    hl1,hv1,hKend,hHend,hVend,hRf,hPf,hBf,hNext,hDnext,
    hRlen,hAlen,hP1len,hBlen⟩ :=
    coupled_phase28_has_successor D jD qD R H A P1 S L K P V B
      r jR jK jL jP jV jB fR fP fB qK qL qV s b
      hState hPredecessor hRne
  obtain ⟨D1,d,hDsplit,hd,hDcut,hDend,hDlen⟩ := hDnext
  have hUpstream := earlier_boundary_right_step X G W D
    jX jG jW fX fW qG w hEarlier D1 d hDsplit
  exact ⟨R1,A1,P11,B1,s1,k1,p1,b1,hRsplit,hAsplit,hP1split,hBsplit,
    H1,S1,L1,K1,P01,V1,l1,v1,hHsplit,hSsplit,hLsplit,hKsplit,hPsplit,hVsplit,
    hl1,hv1,hKend,hHend,hVend,hRf,hPf,hBf,hNext,
    ⟨D1,d,hDsplit,hd,hDcut,hDend,hDlen,hUpstream⟩,
    hRlen,hAlen,hP1len,hBlen⟩

theorem returning_phase25_twenty_eight_boundary
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    C7EarlierBoundaryState (Q 25) (Q 26) (Q 27) (Q 28)
      0 0 1 0 1 (8+exitCarry (Q 26) 0) 16 := by
  have h23 := returning_phase23_twenty_seven_prefix Q h (Q 23) rfl
  obtain ⟨h23b,h23word,h23f,h23r,h23ne,h24word,h24b,h24map,
    hX,hXf,hXr,hGword,hG,hGr,h26map,hMore⟩ := h23
  have h27 := returning_phase27_thirty_one_prefix Q h (Q 27) rfl
  have hW : bounded (Q 27) := h27.1
  have hWf : exitCarry (Q 27) 1=1 := h27.2.2.1
  have hWr : exitCarry (Q 27).reverse 1=0 := h27.2.2.2.1
  have hDword : Q 28=aligned (Q 27) 1 1 := h27.2.2.2.2.1
  have hD : bounded (Q 28) := h27.2.2.2.2.2.1
  have hPad : 8+exitCarry (Q 26) 0≤9 := by
    simpa only [Nat.reduceAdd] using
      Nat.add_le_add_left (exit_bound (Q 26) 0 (by decide) hG) 8
  exact {
    bounds := ⟨hX,hG,hW,hD⟩
    bits := ⟨by decide,by decide,by decide,by decide,by decide⟩
    pad := hPad
    terminal := by decide
    phase25_aligned := hGword
    phase27_aligned := hDword
    reverse_ports := ⟨hXr,hGr,hWr⟩
    forward_ports := ⟨hXf,hWf⟩
    phase26_whole := by
      simpa only [phase26Prefix,boundaryScan] using h26map }

abbrev C7SecondEarlierTransportTrace (Q : Nat → List Nat) (B : List Nat) : Prop :=
  C7SecondPhase27OriginTrace Q B ∧
    PhaseTwentyThreeTwentySevenTrace Q (Q 23) ∧
    C7EarlierBoundaryState (Q 25) (Q 26) (Q 27) (Q 28)
      0 0 1 0 1 (8+exitCarry (Q 26) 0) 16 ∧
    (∀ D0 d, Q 28=D0++[d] →
      C7EarlierBoundarySuccessor (Q 25) (Q 26) (Q 27) (Q 28)
        0 0 1 0 1 (8+exitCarry (Q 26) 0) 16 D0 d)

theorem returning_phase31_c7_earlier_transport
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (B : List Nat)
    (h33 : Q 33=12::9::10::18::17::14::7::11::B) :
    C7SecondEarlierTransportTrace Q B := by
  have hEarlier := returning_phase25_twenty_eight_boundary Q h
  refine ⟨returning_phase31_c7_phase27_origin Q h B h33,
    returning_phase23_twenty_seven_prefix Q h (Q 23) rfl,hEarlier,?_⟩
  intro D0 d hDsplit
  exact earlier_boundary_right_step (Q 25) (Q 26) (Q 27) (Q 28)
    0 0 1 0 1 (8+exitCarry (Q 26) 0) 16 hEarlier D0 d hDsplit

#print axioms earlier_boundary_right_step
#print axioms coupled_earlier_has_successor
#print axioms returning_phase25_twenty_eight_boundary
#print axioms returning_phase31_c7_earlier_transport
end PhaseThirtyThirtyTwoSevenSecondEarlierTransport
end UniformCapLeftTailDynamics

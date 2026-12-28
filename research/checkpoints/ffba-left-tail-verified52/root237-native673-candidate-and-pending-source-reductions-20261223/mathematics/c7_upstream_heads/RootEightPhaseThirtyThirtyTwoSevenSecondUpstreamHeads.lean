import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThirtyTwoSevenSecondPhase23Origin
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyOneCompleteHeadStates

/-! The actual phase21--29 head relation is retained through the same
right-hand splits used by the complete c7 upstream cuts. The reflected
inlets change with the removed cells; the head values and corresponding
tail exits are transported literally. This closes a missing reachable
head invariant. It does not assert that every nil boundary is impossible.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseTwentyEightPrefix PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyOneCompleteHeadStates
open PhaseThirtyThirtyTwoSevenSecondBoundaryTransport
open PhaseThirtyThirtyTwoSevenSecondBoundaryPhase28
open PhaseThirtyThirtyTwoSevenSecondPhase27Origin
open PhaseThirtyThirtyTwoSevenSecondEarlierTransport
open PhaseThirtyThirtyTwoSevenSecondEarlierInvariant
open PhaseThirtyThirtyTwoSevenSecondPhase24Origin
open PhaseThirtyThirtyTwoSevenSecondPhase23Origin

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtyThirtyTwoSevenSecondUpstreamHeads

abbrev C7UpstreamHeadState
    (Y X W : List Nat) (jY jX jW : Nat) : Prop :=
  PhaseTwentyThreeHeadState
    (Y.headD 0) (exitCarry Y.tail.reverse jY)
    (X.headD 0) (exitCarry X.tail.reverse jX)
    (W.headD 0) (exitCarry W.tail.reverse jW) 10

theorem upstream_head_state_two_rows
    (Y X W : List Nat) (jY jX jW : Nat)
    (hHeads : C7UpstreamHeadState Y X W jY jX jW) :
    (Y.headD 0=6 ∧ exitCarry Y.tail.reverse jY=0 ∧
      X.headD 0=5 ∧ exitCarry X.tail.reverse jX=1 ∧
      W.headD 0=1 ∧ exitCarry W.tail.reverse jW=0) ∨
    (Y.headD 0=7 ∧ exitCarry Y.tail.reverse jY=0 ∧
      X.headD 0=7 ∧ exitCarry X.tail.reverse jX=1 ∧
      W.headD 0=5 ∧ exitCarry W.tail.reverse jW=1) := by
  simpa [C7UpstreamHeadState,PhaseTwentyThreeHeadState] using hHeads

private theorem right_split_head_tail_port
    (A A1 : List Nat) (a j : Nat)
    (hSplit : A=A1++[a]) (hA1 : A1≠[]) :
    A.headD 0=A1.headD 0 ∧
      exitCarry A.tail.reverse j=exitCarry A1.tail.reverse ((a+j)/10) := by
  cases A1 with
  | nil => exact False.elim (hA1 rfl)
  | cons b T =>
    rw [hSplit]
    constructor
    · rfl
    · simp only [List.cons_append,List.tail_cons,List.reverse_append,
        List.reverse_cons,List.reverse_nil,List.nil_append,
        List.singleton_append,exitCarry]

theorem upstream_head_state_right_split
    (Y X W Y1 X1 W1 : List Nat) (y x w jY jX jW : Nat)
    (hHeads : C7UpstreamHeadState Y X W jY jX jW)
    (hYsplit : Y=Y1++[y]) (hXsplit : X=X1++[x])
    (hWsplit : W=W1++[w])
    (hY1 : Y1≠[]) (hX1 : X1≠[]) (hW1 : W1≠[]) :
    C7UpstreamHeadState Y1 X1 W1
      ((y+jY)/10) ((x+jX)/10) ((w+jW)/10) := by
  have hY := right_split_head_tail_port Y Y1 y jY hYsplit hY1
  have hX := right_split_head_tail_port X X1 x jX hXsplit hX1
  have hW := right_split_head_tail_port W W1 w jW hWsplit hW1
  simpa only [C7UpstreamHeadState,hY.1,hY.2,hX.1,hX.2,hW.1,hW.2] using hHeads

private theorem earlier_equal_lengths
    (X G W D : List Nat) (jX jG jW fX fW qG w : Nat)
    (hState : C7EarlierBoundaryState X G W D jX jG jW fX fW qG w) :
    X.length=D.length ∧ W.length=D.length := by
  have hXG : X.length=G.length := by
    rw [hState.phase25_aligned,aligned_length]
  have hGW : G.length=W.length :=
    Nat.add_right_cancel (by
      simpa only [boundary_scan_length,List.length_append,
        List.length_cons,List.length_nil] using congrArg List.length hState.phase26_whole)
  have hWD : W.length=D.length := by
    rw [hState.phase27_aligned,aligned_length]
  exact ⟨hXG.trans (hGW.trans hWD),hWD⟩

private theorem phase23_equal_lengths
    (Y E X : List Nat) (jY fY jE qE x : Nat)
    (hState : C7Phase23BoundaryState Y E X jY fY jE qE x) :
    Y.length=X.length := by
  obtain ⟨hY,hjY,hfY,hEword,hYr,hYf,hCut⟩ := hState
  obtain ⟨hE,hX,hjE,hqE,hx,hMap⟩ := hCut
  have hEY : E.length=Y.length := by
    simpa only [aligned_length] using congrArg List.length hEword
  have hEX : E.length=X.length :=
    Nat.add_right_cancel (by
      simpa only [boundary_scan_length,List.length_append,
        List.length_cons,List.length_nil] using congrArg List.length hMap)
  exact hEY.symm.trans hEX

abbrev C7HeadedEarlierBoundaryState
    (Y E X G W D : List Nat)
    (jY fY jE qE x : Nat) (jX jG jW fX fW qG w : Nat) : Prop :=
  C7EarlierBoundaryState X G W D jX jG jW fX fW qG w ∧
    C7Phase23BoundaryState Y E X jY fY jE qE x ∧
    C7UpstreamHeadState Y X W jY jX jW

/-- Every quantified shorter triple must be an actual split of these
same X/G/W words and satisfy the full earlier state. The corresponding
Y1/E1 comes from the full phase23/24 cut on that exact X1. -/
abbrev C7HeadedEarlierBoundarySuccessor
    (Y E X G W D : List Nat)
    (jY fY jE qE x : Nat) (jX jG jW fX fW qG w : Nat)
    (D1 : List Nat) (d : Nat) : Prop :=
  C7EarlierBoundarySuccessor X G W D jX jG jW fX fW qG w D1 d ∧
    ∀ X1 G1 W1 x1 g1 w1,
      X=X1++[x1] → G=G1++[g1] → W=W1++[w1] →
      C7EarlierBoundaryState X1 G1 W1 D1
        ((x1+jX)/10) ((g1+jG)/10) ((w1+jW)/10)
        (exitCarry X1 0) (exitCarry W1 1)
        ((g1+exitCarry G1 0)%10) w1 →
      C7Phase23BoundarySuccessor Y E X jY fY jE qE x X1 x1 ∧
      ∃ Y1 E1 y e,
        Y=Y1++[y] ∧ E=E1++[e] ∧ y≤18 ∧ e≤18 ∧
        e=(y+exitCarry Y1 1)%10+(y+jY)%10 ∧
        fY=(y+exitCarry Y1 1)/10 ∧
        C7HeadedEarlierBoundaryState Y1 E1 X1 G1 W1 D1
          ((y+jY)/10) (exitCarry Y1 1)
          ((e+jE)/10) ((e+exitCarry E1 0)%10) x1
          ((x1+jX)/10) ((g1+jG)/10) ((w1+jW)/10)
          (exitCarry X1 0) (exitCarry W1 1)
          ((g1+exitCarry G1 0)%10) w1 ∧
        qE+(e+jE)%10=x ∧
        Y1.length<Y.length ∧ E1.length<E.length ∧ X1.length<X.length ∧
        (∀ Z, X1≠7::12::12::4::Z)

/-- The complete head relation survives the same cut. Nonempty shorter
words follow from the common length, rather than a new caller origin. -/
theorem headed_earlier_right_step
    (Y E X G W D : List Nat)
    (jY fY jE qE x : Nat) (jX jG jW fX fW qG w : Nat)
    (hState : C7HeadedEarlierBoundaryState Y E X G W D
      jY fY jE qE x jX jG jW fX fW qG w)
    (hLong : 2≤D.length)
    (D1 : List Nat) (d : Nat) (hDsplit : D=D1++[d]) :
    C7HeadedEarlierBoundarySuccessor Y E X G W D
      jY fY jE qE x jX jG jW fX fW qG w D1 d := by
  obtain ⟨hEarlier,hPhase23,hHeads⟩ := hState
  have hD1 : D1≠[] := by
    intro hNil
    have hLen : D.length=1 := by
      simp only [hDsplit,hNil,List.nil_append,List.length_cons,List.length_nil]
    omega
  refine ⟨earlier_boundary_right_step X G W D
    jX jG jW fX fW qG w hEarlier D1 d hDsplit,?_⟩
  intro X1 G1 W1 x1 g1 w1 hXsplit hGsplit hWsplit hEarlier1
  have hLengths := earlier_equal_lengths X1 G1 W1 D1
    ((x1+jX)/10) ((g1+jG)/10) ((w1+jW)/10)
    (exitCarry X1 0) (exitCarry W1 1)
    ((g1+exitCarry G1 0)%10) w1 hEarlier1
  have hX1 : X1≠[] := by
    intro hNil
    have hZero : D1.length=0 := by
      simpa only [hNil,List.length_nil] using hLengths.1.symm
    exact hD1 (List.length_eq_zero.mp hZero)
  have hW1 : W1≠[] := by
    intro hNil
    have hZero : D1.length=0 := by
      simpa only [hNil,List.length_nil] using hLengths.2.symm
    exact hD1 (List.length_eq_zero.mp hZero)
  have hNext := phase23_predecessor_right_step
    Y E X jY fY jE qE x hPhase23 X1 x1 hXsplit
  have hNextKeep : C7Phase23BoundarySuccessor
      Y E X jY fY jE qE x X1 x1 := hNext
  obtain ⟨hXsplit0,Y1,E1,y,e,hYsplit,hEsplit,hy,he,hCell,hForward,
    hPhase231,hTerminal,hYLen,hELen,hXLen,hExcluded⟩ := hNext
  have hYX := phase23_equal_lengths Y1 E1 X1
    ((y+jY)/10) (exitCarry Y1 1) ((e+jE)/10)
    ((e+exitCarry E1 0)%10) x1 hPhase231
  have hY1 : Y1≠[] := by
    intro hNil
    have hZero : X1.length=0 := by
      simpa only [hNil,List.length_nil] using hYX.symm
    exact hX1 (List.length_eq_zero.mp hZero)
  have hHeads1 := upstream_head_state_right_split
    Y X W Y1 X1 W1 y x1 w1 jY jX jW hHeads
    hYsplit hXsplit hWsplit hY1 hX1 hW1
  exact ⟨hNextKeep,Y1,E1,y,e,hYsplit,hEsplit,hy,he,hCell,hForward,
    ⟨hEarlier1,hPhase231,hHeads1⟩,hTerminal,hYLen,hELen,hXLen,hExcluded⟩

theorem phase28_predecessor_length
    (D R : List Nat) (jD qD s : Nat)
    (hCut : C7Phase28PredecessorCut D R jD qD s) :
    D.length=R.length+10 := by
  have hLen := congrArg List.length hCut.2.2.2
  simp only [boundary_scan_length,c7Phase28Target,List.length_append,
    List.length_cons,List.length_nil] at hLen
  omega

/-- This applies even at R=[]: the ten-cell fixed prefix keeps all
upstream head-bearing words nonempty. It makes no claim that R is nonempty. -/
theorem headed_phase28_earlier_right_step
    (Y E X G W D R : List Nat)
    (jY fY jE qE x : Nat) (jX jG jW fX fW qG w : Nat)
    (jD qD s : Nat)
    (hState : C7HeadedEarlierBoundaryState Y E X G W D
      jY fY jE qE x jX jG jW fX fW qG w)
    (hCut : C7Phase28PredecessorCut D R jD qD s)
    (D1 : List Nat) (d : Nat) (hDsplit : D=D1++[d]) :
    C7HeadedEarlierBoundarySuccessor Y E X G W D
      jY fY jE qE x jX jG jW fX fW qG w D1 d := by
  have hLen := phase28_predecessor_length D R jD qD s hCut
  have hLong : 2≤D.length := by omega
  exact headed_earlier_right_step Y E X G W D
    jY fY jE qE x jX jG jW fX fW qG w hState hLong D1 d hDsplit

abbrev C7SecondUpstreamHeadTrace
    (Q : Nat → List Nat) (B : List Nat) : Prop :=
  C7SecondPhase23OriginTrace Q B ∧
    PhaseNineteenHeadTrace Q (Q 18) ∧
    C7HeadedEarlierBoundaryState (Q 23) (Q 24) (Q 25) (Q 26) (Q 27) (Q 28)
      1 1 0 (2+exitCarry (Q 24) 0) 4
      0 0 1 0 1 (8+exitCarry (Q 26) 0) 16 ∧
    (∀ D1 d, Q 28=D1++[d] →
      C7HeadedEarlierBoundarySuccessor
        (Q 23) (Q 24) (Q 25) (Q 26) (Q 27) (Q 28)
        1 1 0 (2+exitCarry (Q 24) 0) 4
        0 0 1 0 1 (8+exitCarry (Q 26) 0) 16 D1 d)

/-- The complete previous physical trace is the first field. The phase21
head-three and head-seven arms are both covered by the existing classifier.
No new head premise or surrogate predecessor is supplied by the caller. -/
theorem returning_phase31_c7_upstream_heads
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (B : List Nat)
    (h33 : Q 33=12::9::10::18::17::14::7::11::B) :
    C7SecondUpstreamHeadTrace Q B := by
  have hKeep : C7SecondPhase23OriginTrace Q B :=
    returning_phase31_c7_phase23_origin Q h B h33
  have h19 : PhaseNineteenHeadTrace Q (Q 18) :=
    returning_phase18_twenty_three_head Q h (Q 18) rfl
  have h23 : PhaseTwentyThreeTwentySevenTrace Q (Q 23) := hKeep.1.2.1
  have h27 : PhaseTwentySevenThirtyOneTrace Q (Q 27) :=
    hKeep.1.1.1.1.2.1
  have hEarlier : C7EarlierBoundaryState (Q 25) (Q 26) (Q 27) (Q 28)
      0 0 1 0 1 (8+exitCarry (Q 26) 0) 16 := hKeep.1.1.1.2.2.1
  have hBoundary : C7SecondBoundaryPhase28Trace Q B := hKeep.1.1.1.1.1
  obtain ⟨P,V,T,U,S,L,K,hP,hV,hT,hU,hS,hL,hK,hD,hPne,hSne,hLne,
    h31,h32,h29,h30,hPr,hPf,hVword,hVr,hVcut,hTf,hTr,hUword,h28,hMore⟩ :=
    hBoundary.2
  have h29head : (Q 29).headD 0=10 := by
    simp only [h29,List.headD_cons]
  have h29ne : (Q 29).headD 0≠9 := by
    rw [h29head]
    decide
  have hAllHeads := phase21_twenty_nine_complete_correlated_head_states
    Q (aligned (Q 19) 1 0) h19.2.1 h23 h27 h29ne
  have hHeads : C7UpstreamHeadState (Q 23) (Q 25) (Q 27) 1 0 1 := by
    simpa only [C7UpstreamHeadState,h29head] using hAllHeads.2.2.2
  have hState : C7HeadedEarlierBoundaryState
      (Q 23) (Q 24) (Q 25) (Q 26) (Q 27) (Q 28)
      1 1 0 (2+exitCarry (Q 24) 0) 4
      0 0 1 0 1 (8+exitCarry (Q 26) 0) 16 :=
    ⟨hEarlier,hKeep.2.1,hHeads⟩
  have hMap : boundaryScan (Q 28) 0 1
      (7+exitCarry (Q 28).reverse 1) (4+exitCarry (Q 28) 0)=
        (10::6::5::T)++[10] := h28
  have hLen := congrArg List.length hMap
  simp only [boundary_scan_length,List.length_append,
    List.length_cons,List.length_nil] at hLen
  have hLong : 2≤(Q 28).length := by omega
  refine ⟨hKeep,h19,hState,?_⟩
  intro D1 d hSplit
  exact headed_earlier_right_step (Q 23) (Q 24) (Q 25) (Q 26) (Q 27) (Q 28)
    1 1 0 (2+exitCarry (Q 24) 0) 4
    0 0 1 0 1 (8+exitCarry (Q 26) 0) 16 hState hLong D1 d hSplit

#print axioms upstream_head_state_two_rows
#print axioms upstream_head_state_right_split
#print axioms headed_earlier_right_step
#print axioms phase28_predecessor_length
#print axioms headed_phase28_earlier_right_step
#print axioms returning_phase31_c7_upstream_heads
end PhaseThirtyThirtyTwoSevenSecondUpstreamHeads
end UniformCapLeftTailDynamics

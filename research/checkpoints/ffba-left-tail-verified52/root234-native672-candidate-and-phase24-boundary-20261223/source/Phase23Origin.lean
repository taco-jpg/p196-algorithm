import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThirtyTwoSevenSecondPhase24Origin

/-! Keep the actual phase23 source of the complete phase24 cut. The source,
its aligned image, and the phase25 target are split together. The reflected
inlets and the actual shorter forward exit are retained explicitly.
This transports a necessary physical origin; it does not exclude every nil
boundary or identify an arbitrary compatible predecessor with an actual Q word.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseThirtyThirtyTwoSevenSecondRightPeel
open PhaseThirtyThirtyTwoSevenSecondBoundaryTransport
open PhaseThirtyThirtyTwoSevenSecondBoundaryOrigin
open PhaseThirtyThirtyTwoSevenSecondBoundaryPhase28
open PhaseThirtyThirtyTwoSevenSecondEarlierTransport
open PhaseThirtyThirtyTwoSevenSecondEarlierInvariant
open PhaseThirtyThirtyTwoSevenSecondPhase24Origin

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtyThirtyTwoSevenSecondPhase23Origin

abbrev C7Phase23BoundaryState
    (Y E X : List Nat) (jY fY jE qE x : Nat) : Prop :=
  bounded Y ∧ jY≤1 ∧ fY≤1 ∧
    E=aligned Y 1 jY ∧ exitCarry Y.reverse jY=0 ∧
    exitCarry Y 1=fY ∧ C7Phase24PredecessorCut E X jE qE x

abbrev C7Phase23BoundarySuccessor
    (Y E X : List Nat) (jY fY jE qE x : Nat)
    (X1 : List Nat) (x1 : Nat) : Prop :=
  X=X1++[x1] ∧
  ∃ Y1 E1 y e, Y=Y1++[y] ∧ E=E1++[e] ∧ y≤18 ∧ e≤18 ∧
    e=(y+exitCarry Y1 1)%10+(y+jY)%10 ∧
    fY=(y+exitCarry Y1 1)/10 ∧
    C7Phase23BoundaryState Y1 E1 X1 ((y+jY)/10)
      (exitCarry Y1 1) ((e+jE)/10) ((e+exitCarry E1 0)%10) x1 ∧
    qE+(e+jE)%10=x ∧
    Y1.length<Y.length ∧ E1.length<E.length ∧ X1.length<X.length ∧
    (∀ Z, X1≠7::12::12::4::Z)

/-- Y1 is obtained from the same Y, and its image is the exact E1 returned
by the full phase24 cut. Its forward-one exit remains an actual value. -/
theorem phase23_predecessor_right_step
    (Y E X : List Nat) (jY fY jE qE x : Nat)
    (hState : C7Phase23BoundaryState Y E X jY fY jE qE x)
    (X1 : List Nat) (x1 : Nat) (hXsplit : X=X1++[x1]) :
    C7Phase23BoundarySuccessor Y E X jY fY jE qE x X1 x1 := by
  obtain ⟨hY,hjY,hfY,hEword,hYr,hYf,hCut⟩ := hState
  obtain ⟨E1,e,hEsplit,he,hCut1,hTerminal,hELen,hXLen,hExcluded⟩ :=
    phase24_predecessor_right_step E X jE qE x hCut X1 x1 hXsplit
  have hYne : Y≠[] := by
    intro hNil
    have hLen := congrArg List.length (hEword.symm.trans hEsplit)
    simp only [hNil,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length,
      List.length_nil,List.length_append,List.length_cons] at hLen
    omega
  obtain ⟨Y1,y,hYsplit⟩ := c7_next34_split_last Y hYne
  have hY1 : bounded Y1 := c7_boundary_bounded_left Y Y1 y hY hYsplit
  have hy : y≤18 := c7_boundary_bounded_last Y Y1 y hY hYsplit
  have hEalt : E=aligned Y1 1 ((y+jY)/10)++
      [(y+exitCarry Y1 1)%10+(y+jY)%10] := by
    rw [hEword,hYsplit,aligned_append]
    simp only [List.reverse_cons,List.reverse_nil,List.nil_append,exitCarry,
      aligned,digits,List.zipWith_cons_cons,List.zipWith_nil_left]
  have hParts := List.append_inj' (hEsplit.symm.trans hEalt)
    (show ([e] : List Nat).length=
      [(y+exitCarry Y1 1)%10+(y+jY)%10].length from rfl)
  have hE1word : E1=aligned Y1 1 ((y+jY)/10) := hParts.1
  have heCell : e=(y+exitCarry Y1 1)%10+(y+jY)%10 :=
    List.singleton_inj.mp hParts.2
  have hY1r : exitCarry Y1.reverse ((y+jY)/10)=0 := by
    simpa only [hYsplit,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,exitCarry] using hYr
  have hYfStep : fY=(y+exitCarry Y1 1)/10 := by
    simpa only [hYsplit,exit_append,exitCarry] using hYf.symm
  have hNext : C7Phase23BoundaryState Y1 E1 X1 ((y+jY)/10)
      (exitCarry Y1 1) ((e+jE)/10) ((e+exitCarry E1 0)%10) x1 :=
    ⟨hY1,six_exclusion_carry_bit y jY hy hjY,
      exit_bound Y1 1 (by decide) hY1,hE1word,hY1r,rfl,hCut1⟩
  have hYLen : Y1.length<Y.length := by
    rw [hYsplit,List.length_append]
    exact Nat.lt_succ_self Y1.length
  exact ⟨hXsplit,Y1,E1,y,e,hYsplit,hEsplit,hy,he,heCell,hYfStep,
    hNext,hTerminal,hYLen,hELen,hXLen,hExcluded⟩

/-- The same X1 selected by the complete earlier successor has the
transported phase23 source. Every previous coupled word and port is retained. -/
theorem coupled_earlier_phase23_has_successor
    (Y E X G W : List Nat) (jY fY jE qE x : Nat)
    (jX jG jW fX fW qG w : Nat)
    (D : List Nat) (jD qD : Nat)
    (R H A P1 S L K P V B : List Nat)
    (r jR jK jL jP jV jB fR fP fB qK qL qV s b : Nat)
    (hState : C7CoupledBoundaryOriginState R H A P1 S L K P V B
      r jR jK jL jP jV jB fR fP fB qK qL qV s b)
    (hPredecessor : C7Phase28PredecessorCut D R jD qD s)
    (hEarlier : C7EarlierBoundaryState X G W D jX jG jW fX fW qG w)
    (hPhase23 : C7Phase23BoundaryState Y E X jY fY jE qE x)
    (hRne : R≠[]) :
    C7CoupledEarlierSuccessor X G W jX jG jW fX fW qG w
      D jD qD R H A P1 S L K P V B
      r jR jK jL jP jV jB fR fP fB qK qL qV s b ∧
    (∀ X1 x1, X=X1++[x1] →
      C7Phase23BoundarySuccessor Y E X jY fY jE qE x X1 x1) := by
  refine ⟨coupled_earlier_has_successor X G W jX jG jW fX fW qG w
    D jD qD R H A P1 S L K P V B
    r jR jK jL jP jV jB fR fP fB qK qL qV s b
    hState hPredecessor hEarlier hRne,?_⟩
  intro X1 x1 hSplit
  exact phase23_predecessor_right_step
    Y E X jY fY jE qE x hPhase23 X1 x1 hSplit

abbrev C7SecondPhase23OriginTrace
    (Q : Nat → List Nat) (B : List Nat) : Prop :=
  C7SecondPhase24OriginTrace Q B ∧
    C7Phase23BoundaryState (Q 23) (Q 24) (Q 25)
      1 1 0 (2+exitCarry (Q 24) 0) 4 ∧
    (∀ X1 x1, Q 25=X1++[x1] →
      C7Phase23BoundarySuccessor (Q 23) (Q 24) (Q 25)
        1 1 0 (2+exitCarry (Q 24) 0) 4 X1 x1)

/-- The whole physical parent is the first field. The source of the new
alignment is exactly Q23; no additional caller premise is introduced. -/
theorem returning_phase31_c7_phase23_origin
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (B : List Nat)
    (h33 : Q 33=12::9::10::18::17::14::7::11::B) :
    C7SecondPhase23OriginTrace Q B := by
  have hKeep := returning_phase31_c7_phase24_origin Q h B h33
  have h23 : PhaseTwentyThreeTwentySevenTrace Q (Q 23) := hKeep.2.1
  have hCut : C7Phase24PredecessorCut (Q 24) (Q 25)
      0 (2+exitCarry (Q 24) 0) 4 := hKeep.2.2.1
  obtain ⟨h23b,h23word,h23f,h23r,h23ne,h24word,h24b,h24map,
    h25b,h25f,h25r,h26word,h26b,h26r,h26map,hMore⟩ := h23
  have hState : C7Phase23BoundaryState (Q 23) (Q 24) (Q 25)
      1 1 0 (2+exitCarry (Q 24) 0) 4 :=
    ⟨h23b,by decide,by decide,h24word,h23r,h23f,hCut⟩
  refine ⟨hKeep,hState,?_⟩
  intro X1 x1 hSplit
  exact phase23_predecessor_right_step (Q 23) (Q 24) (Q 25)
    1 1 0 (2+exitCarry (Q 24) 0) 4 hState X1 x1 hSplit

#print axioms phase23_predecessor_right_step
#print axioms coupled_earlier_phase23_has_successor
#print axioms returning_phase31_c7_phase23_origin
end PhaseThirtyThirtyTwoSevenSecondPhase23Origin
end UniformCapLeftTailDynamics

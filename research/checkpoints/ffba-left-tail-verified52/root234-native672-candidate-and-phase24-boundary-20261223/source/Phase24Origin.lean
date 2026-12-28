import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThirtyTwoSevenSecondEarlierInvariant

/-! A different same-word nil boundary survives the phase25--28 state and
the no-3,3,2,2 invariant. Its candidate X starts 7,12,12,4. The complete
preceding phase24 cut excludes that prefix and transports on the exact X1
supplied by a right split. No claim that every nil boundary is excluded or
that a shorter word inherits a physical parent is made.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting PhaseTwentyFourPrefix
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
open PhaseThirtyThirtyTwoSevenSecondRightPeel
open PhaseThirtyThirtyTwoSevenSecondBoundaryTransport
open PhaseThirtyThirtyTwoSevenSecondBoundaryOrigin
open PhaseThirtyThirtyTwoSevenSecondBoundaryPhase28
open PhaseThirtyThirtyTwoSevenSecondEarlierTransport
open PhaseThirtyThirtyTwoSevenSecondEarlierInvariant

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtyThirtyTwoSevenSecondPhase24Origin

def c7EarlierNilX : List Nat := [7,12,12,4,7,12,12,11,1,0]
def c7EarlierNilG : List Nat := [15,5,5,9,15,5,6,3,3,0]
def c7EarlierNilW : List Nat := [5,11,10,15,5,11,11,9,6,3]
def c7EarlierNilD : List Nat := [12,3,2,11,12,3,3,9,13,6]

theorem earlier_nil_complete_upstream :
    C7EarlierBoundaryState c7EarlierNilX c7EarlierNilG
      c7EarlierNilW c7EarlierNilD 0 0 0 0 0 3 3 := by
  exact {
    bounds := by simp [c7EarlierNilX,c7EarlierNilG,c7EarlierNilW,c7EarlierNilD,bounded]
    bits := by decide
    pad := by decide
    terminal := by decide
    phase25_aligned := rfl
    phase27_aligned := rfl
    reverse_ports := ⟨rfl,rfl,rfl⟩
    forward_ports := ⟨rfl,rfl⟩
    phase26_whole := rfl }

theorem earlier_nil_complete_phase28 :
    C7Phase28PredecessorCut c7EarlierNilD [] 0 6 12 := by
  exact ⟨by simp [c7EarlierNilD,bounded],by decide,by decide,rfl⟩

theorem earlier_nil_image_terminal_origin :
    C7AlignedTerminalOrigin c7EarlierNilD 3 0 0 0 6 := by
  exact ⟨0,0,6,by decide,by decide,by decide,rfl,rfl,rfl,rfl⟩

/-- An abstract complete-word countermodel, not an actual Q trace.
The old downstream r=1 nil state is retained literally. -/
theorem earlier_coupled_nil_countermodel :
    C7CoupledBoundaryOriginState [] [] [6] [7] [3,10] [8,1]
      [13,6] [9,7] [9,15] [9,5]
      1 1 0 0 0 1 0 1 0 0 6 6 3 12 9 ∧
    C7Phase28PredecessorCut c7EarlierNilD [] 0 6 12 ∧
    C7EarlierBoundaryState c7EarlierNilX c7EarlierNilG
      c7EarlierNilW c7EarlierNilD 0 0 0 0 0 3 3 ∧
    C7AlignedTerminalOrigin c7EarlierNilD 3 0 0 0 6 ∧
    (∀ Z, c7EarlierNilD≠3::3::2::2::Z) := by
  refine ⟨coupled_boundary_origin_nil_border,earlier_nil_complete_phase28,
    earlier_nil_complete_upstream,earlier_nil_image_terminal_origin,?_⟩
  intro Z hBad
  have hHead : (12:Nat)=3 := (List.cons.inj hBad).1
  exact (by decide : (12:Nat)≠3) hHead

private theorem boundary_nonterminal_step
    (G Z : List Nat) (i j p q y : Nat)
    (hG : bounded G) (hi : i≤1) (hj : j≤1)
    (hZ : Z≠[]) (hMap : boundaryScan G i j p q=y::Z) :
    ∃ a A, G=a::A ∧ a≤18 ∧ bounded A ∧
      (a+i)/10≤1 ∧ exitCarry A.reverse j≤1 ∧
      (a+i)%10+p=y ∧
      boundaryScan A ((a+i)/10) j ((a+exitCarry A.reverse j)%10) q=Z := by
  cases G with
  | nil =>
    have hTail : ([] : List Nat)=Z := by
      simpa only [boundaryScan,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        List.tail_cons] using congrArg List.tail hMap
    exact False.elim (hZ hTail.symm)
  | cons a A =>
    have ha : a≤18 := hG a List.mem_cons_self
    have hA : bounded A := fun x hx => hG x (List.mem_cons_of_mem a hx)
    have hPair := List.cons.inj
      ((boundary_scan_cons_any_reverse a A i j p q).symm.trans hMap)
    exact ⟨a,A,rfl,ha,hA,six_exclusion_carry_bit a i ha hi,
      exit_bound A.reverse j hj (fun x hx => hA x (List.mem_reverse.mp hx)),
      hPair.1,hPair.2⟩

private theorem boundary_normal_step
    (G Z : List Nat) (i j p q b y : Nat)
    (hG : bounded G) (hi : i≤1) (hj : j≤1) (hZ : Z≠[])
    (hState : p+i=b+exitCarry G.reverse j)
    (hLow : b≤y) (hHigh : y≤b+9)
    (hMap : boundaryScan G i j p q=y::Z) :
    ∃ a A, G=a::A ∧ bounded A ∧ (a+i)/10≤1 ∧
      boundaryScan A ((a+i)/10) j ((a+exitCarry A.reverse j)%10) q=Z ∧
      (a+exitCarry A.reverse j)%10+(a+i)/10=(y-b)+exitCarry A.reverse j := by
  obtain ⟨a,A,hShape,ha,hA,hiA,hr,hHead,hTail⟩ :=
    boundary_nonterminal_step G Z i j p q y hG hi hj hZ hMap
  have hCellState : p+i=b+(a+exitCarry A.reverse j)/10 := by
    simpa only [hShape,List.reverse_cons,exit_append,exitCarry] using hState
  exact ⟨a,A,hShape,hA,hiA,hTail,
    six_exclusion_normal_cell a i (exitCarry A.reverse j) p b y
      ha hi hr hCellState hHead hLow hHigh⟩

private theorem boundary_pad_lower
    (G : List Nat) (i j p q : Nat) :
    p≤(boundaryScan G i j p q).headD 0 := by
  cases G with
  | nil =>
    change p≤q+p
    exact six_exclusion_pad_lower p q
  | cons a A =>
    simpa only [boundary_scan_cons_any_reverse,List.headD_cons] using
      six_exclusion_pad_lower p ((a+i)%10)

/-- All three peels retain the same reflected inlet and complete terminal.
Only the existing normal-cell identity is reused; no prefix census is run. -/
theorem phase24_boundary_seven_twelve_twelve_four_impossible
    (E Z : List Nat) (j q x : Nat)
    (hE : bounded E) (hj : j≤1)
    (hMap : boundaryScan E 0 j (1+exitCarry E.reverse j) q=
      (7::12::12::4::Z)++[x]) : False := by
  have hScan : boundaryScan E 0 j (1+exitCarry E.reverse j) q=
      7::12::12::4::(Z++[x]) := by
    simpa only [List.cons_append] using hMap
  obtain ⟨a,A,hEshape,hA,hiA,hCutA,hStateA⟩ :=
    boundary_normal_step E (12::12::4::(Z++[x]))
      0 j (1+exitCarry E.reverse j) q 1 7
      hE (by decide) hj (by intro hNil; cases hNil)
      (by simp only [Nat.add_zero]) (by decide) (by decide) hScan
  have hStateA6 :
      (a+exitCarry A.reverse j)%10+(a+0)/10=6+exitCarry A.reverse j := by
    simpa only [Nat.reduceSub] using hStateA
  obtain ⟨c,C,hAshape,hC,hiC,hCutC,hStateC⟩ :=
    boundary_normal_step A (12::4::(Z++[x]))
      ((a+0)/10) j ((a+exitCarry A.reverse j)%10) q 6 12
      hA hiA hj (by intro hNil; cases hNil) hStateA6
      (by decide) (by decide) hCutA
  have hStateC6 :
      (c+exitCarry C.reverse j)%10+(c+(a+0)/10)/10=
        6+exitCarry C.reverse j := by
    simpa only [Nat.reduceSub] using hStateC
  obtain ⟨e,F,hCshape,hF,hiF,hCutF,hStateF⟩ :=
    boundary_normal_step C (4::(Z++[x]))
      ((c+(a+0)/10)/10) j ((c+exitCarry C.reverse j)%10) q 6 12
      hC hiC hj (by intro hNil; cases hNil) hStateC6
      (by decide) (by decide) hCutC
  have hStateF6 :
      (e+exitCarry F.reverse j)%10+(e+(c+(a+0)/10)/10)/10=
        6+exitCarry F.reverse j := by
    simpa only [Nat.reduceSub] using hStateF
  have hPad : (e+exitCarry F.reverse j)%10≤4 := by
    simpa only [hCutF,List.headD_cons] using
      boundary_pad_lower F ((e+(c+(a+0)/10)/10)/10) j
        ((e+exitCarry F.reverse j)%10) q
  have hUpper :
      (e+exitCarry F.reverse j)%10+(e+(c+(a+0)/10)/10)/10≤5 :=
    Nat.add_le_add hPad hiF
  rw [hStateF6] at hUpper
  exact (by decide : ¬((6:Nat)≤5))
    (Nat.le_trans (Nat.le_add_right 6 (exitCarry F.reverse j)) hUpper)

theorem earlier_nil_phase24_origin_impossible
    (E : List Nat) (j q x : Nat) (hE : bounded E) (hj : j≤1)
    (hMap : boundaryScan E 0 j (1+exitCarry E.reverse j) q=
      c7EarlierNilX++[x]) : False := by
  exact phase24_boundary_seven_twelve_twelve_four_impossible E
    [7,12,12,11,1,0] j q x hE hj hMap

abbrev C7Phase24PredecessorCut
    (E X : List Nat) (j q x : Nat) : Prop :=
  bounded E ∧ bounded X ∧ j≤1 ∧ q≤9 ∧ x≤18 ∧
    boundaryScan E 0 j (1+exitCarry E.reverse j) q=X++[x]

theorem phase24_predecessor_prefix_exclusion
    (E X : List Nat) (j q x : Nat)
    (hCut : C7Phase24PredecessorCut E X j q x) :
    ∀ Z, X≠7::12::12::4::Z := by
  intro Z hWord
  have hMap := hCut.2.2.2.2.2
  rw [hWord] at hMap
  exact phase24_boundary_seven_twelve_twelve_four_impossible
    E Z j q x hCut.1 hCut.2.2.1 hMap

/-- E1 comes from the same E and supplied actual X split. The terminal
cell and reflected inlet are transported with the whole word equation. -/
theorem phase24_predecessor_right_step
    (E X : List Nat) (j q x : Nat)
    (hCut : C7Phase24PredecessorCut E X j q x)
    (X1 : List Nat) (x1 : Nat) (hXsplit : X=X1++[x1]) :
    ∃ E1 e, E=E1++[e] ∧ e≤18 ∧
      C7Phase24PredecessorCut E1 X1 ((e+j)/10)
        ((e+exitCarry E1 0)%10) x1 ∧
      q+(e+j)%10=x ∧
      E1.length<E.length ∧ X1.length<X.length ∧
      (∀ Z, X1≠7::12::12::4::Z) := by
  obtain ⟨hE,hX,hj,hq,hx,hMap⟩ := hCut
  have hEne : E≠[] := by
    intro hNil
    have hLen := congrArg List.length hMap
    simp only [hNil,hXsplit,boundary_scan_length,List.length_nil,
      List.length_append,List.length_cons] at hLen
    omega
  obtain ⟨E1,e,hEsplit⟩ := c7_next34_split_last E hEne
  have hE1 : bounded E1 := c7_boundary_bounded_left E E1 e hE hEsplit
  have hX1 : bounded X1 := c7_boundary_bounded_left X X1 x1 hX hXsplit
  have he : e≤18 := c7_boundary_bounded_last E E1 e hE hEsplit
  have hx1 : x1≤18 := c7_boundary_bounded_last X X1 x1 hX hXsplit
  have hMapE :
      boundaryScan (E1++[e]) 0 j (1+exitCarry E.reverse j) q=
        (X1++[x1])++[x] := by
    simpa only [hEsplit,hXsplit] using hMap
  have hPeel := boundary_scan_right_cut E1 (X1++[x1])
    e 0 j (1+exitCarry E.reverse j) q x hMapE
  have hReverse : exitCarry E.reverse j=
      exitCarry E1.reverse ((e+j)/10) := by
    simp only [hEsplit,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,exitCarry]
  have hNew : C7Phase24PredecessorCut E1 X1 ((e+j)/10)
      ((e+exitCarry E1 0)%10) x1 := by
    refine ⟨hE1,hX1,six_exclusion_carry_bit e j he hj,
      Nat.le_of_lt_succ (Nat.mod_lt _ (by decide)),hx1,?_⟩
    simpa only [hReverse] using hPeel.1
  have hELen : E1.length<E.length := by
    rw [hEsplit,List.length_append]
    exact Nat.lt_succ_self E1.length
  have hXLen : X1.length<X.length := by
    rw [hXsplit,List.length_append]
    exact Nat.lt_succ_self X1.length
  exact ⟨E1,e,hEsplit,he,hNew,hPeel.2,hELen,hXLen,
    phase24_predecessor_prefix_exclusion E1 X1 ((e+j)/10)
      ((e+exitCarry E1 0)%10) x1 hNew⟩

/-- The new cut is supplied for every actual X1 split, including the X1
inside the complete same-word earlier successor. No projected row is used. -/
theorem coupled_earlier_phase24_has_successor
    (E X G W : List Nat) (jE qE x : Nat)
    (jX jG jW fX fW qG w : Nat)
    (D : List Nat) (jD qD : Nat)
    (R H A P1 S L K P V B : List Nat)
    (r jR jK jL jP jV jB fR fP fB qK qL qV s b : Nat)
    (hState : C7CoupledBoundaryOriginState R H A P1 S L K P V B
      r jR jK jL jP jV jB fR fP fB qK qL qV s b)
    (hPredecessor : C7Phase28PredecessorCut D R jD qD s)
    (hEarlier : C7EarlierBoundaryState X G W D jX jG jW fX fW qG w)
    (hPhase24 : C7Phase24PredecessorCut E X jE qE x)
    (hRne : R≠[]) :
    C7CoupledEarlierSuccessor X G W jX jG jW fX fW qG w
      D jD qD R H A P1 S L K P V B
      r jR jK jL jP jV jB fR fP fB qK qL qV s b ∧
    (∀ X1 x1, X=X1++[x1] →
      ∃ E1 e, E=E1++[e] ∧ e≤18 ∧
        C7Phase24PredecessorCut E1 X1 ((e+jE)/10)
          ((e+exitCarry E1 0)%10) x1 ∧
        qE+(e+jE)%10=x ∧
        E1.length<E.length ∧ X1.length<X.length ∧
        (∀ Z, X1≠7::12::12::4::Z)) := by
  refine ⟨coupled_earlier_has_successor X G W jX jG jW fX fW qG w
    D jD qD R H A P1 S L K P V B
    r jR jK jL jP jV jB fR fP fB qK qL qV s b
    hState hPredecessor hEarlier hRne,?_⟩
  intro X1 x1 hSplit
  exact phase24_predecessor_right_step E X jE qE x hPhase24 X1 x1 hSplit

abbrev C7SecondPhase24OriginTrace
    (Q : Nat → List Nat) (B : List Nat) : Prop :=
  C7SecondEarlierInvariantTrace Q B ∧
    PhaseTwentyThreeTwentySevenTrace Q (Q 23) ∧
    C7Phase24PredecessorCut (Q 24) (Q 25) 0 (2+exitCarry (Q 24) 0) 4 ∧
    (∀ Z, Q 25≠7::12::12::4::Z) ∧
    (∀ X1 x1, Q 25=X1++[x1] →
      ∃ E1 e, Q 24=E1++[e] ∧ e≤18 ∧
        C7Phase24PredecessorCut E1 X1 (e/10)
          ((e+exitCarry E1 0)%10) x1 ∧
        (2+exitCarry (Q 24) 0)+(e+0)%10=4 ∧
        E1.length<(Q 24).length ∧ X1.length<(Q 25).length ∧
        (∀ Z, X1≠7::12::12::4::Z))

/-- The whole previous C7 trace is the first field. The new predecessor is
the actual Q24, and the shorter target is the same supplied Q25 remainder. -/
theorem returning_phase31_c7_phase24_origin
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (B : List Nat)
    (h33 : Q 33=12::9::10::18::17::14::7::11::B) :
    C7SecondPhase24OriginTrace Q B := by
  have hKeep := returning_phase31_c7_earlier_invariant Q h B h33
  have h23 := returning_phase23_twenty_seven_prefix Q h (Q 23) rfl
  have hParts : PhaseTwentyThreeTwentySevenTrace Q (Q 23) := h23
  obtain ⟨h23b,h23word,h23f,h23r,h23ne,h24word,h24b,h24map,
    h25b,h25f,h25r,h26word,h26b,h26r,h26map,hMore⟩ := hParts
  have hPad : 2+exitCarry (Q 24) 0≤9 :=
    Nat.le_trans (Nat.add_le_add_left
      (exit_bound (Q 24) 0 (by decide) h24b) 2) (by decide)
  have hCut : C7Phase24PredecessorCut (Q 24) (Q 25)
      0 (2+exitCarry (Q 24) 0) 4 := by
    refine ⟨h24b,h25b,by decide,hPad,by decide,?_⟩
    simpa only [phase24Prefix,boundaryScan] using h24map
  refine ⟨hKeep,h23,hCut,
    phase24_predecessor_prefix_exclusion (Q 24) (Q 25)
      0 (2+exitCarry (Q 24) 0) 4 hCut,?_⟩
  intro X1 x1 hSplit
  simpa only [Nat.add_zero] using
    phase24_predecessor_right_step (Q 24) (Q 25)
      0 (2+exitCarry (Q 24) 0) 4 hCut X1 x1 hSplit

#print axioms earlier_nil_complete_upstream
#print axioms earlier_nil_complete_phase28
#print axioms earlier_nil_image_terminal_origin
#print axioms earlier_coupled_nil_countermodel
#print axioms phase24_boundary_seven_twelve_twelve_four_impossible
#print axioms earlier_nil_phase24_origin_impossible
#print axioms phase24_predecessor_prefix_exclusion
#print axioms phase24_predecessor_right_step
#print axioms coupled_earlier_phase24_has_successor
#print axioms returning_phase31_c7_phase24_origin
end PhaseThirtyThirtyTwoSevenSecondPhase24Origin
end UniformCapLeftTailDynamics

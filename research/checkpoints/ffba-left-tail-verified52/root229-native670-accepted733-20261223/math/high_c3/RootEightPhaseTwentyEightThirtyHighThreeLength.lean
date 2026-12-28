import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThirtyTwoHighThreeThirteenObstruction

/-! The complete phase30/32/34 terminal cuts exclude a two-cell high-c3
source. The preceding six-row theorem and all true carry inlets are retained.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyThreeTwelvePreimage PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyEightThirtyHighThreeResidualHeads
open PhaseThirtyThirtyTwoHighThreeThirteenObstruction
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseTwentyEightThirtyHighThreeLength

private def twoCellP (s x : Nat) : List Nat :=
  let L := N152CarrySeparation.NeutralRunInverse.aligned [s,x] 1 1
  phase36Scan L 0 (5+exitCarry L.reverse 0)

private def twoCellV (s x : Nat) : List Nat :=
  N152CarrySeparation.NeutralRunInverse.aligned (twoCellP s x) 0 0

private def twoCellBfull (s x : Nat) : List Nat :=
  phase32AfterSecond (twoCellV s x) 9 1

private def twoCellEfull (s x : Nat) : List Nat :=
  let F := N152CarrySeparation.NeutralRunInverse.aligned
    (twoCellBfull s x).dropLast 0 1
  paddedScan F 1 1 ((12+exitCarry F.reverse 1)%10) 4

/-- All38 bounded two-cell inputs are checked with the literal terminal16
and terminal10 tests. The original reflected-zero condition is explicit. -/
private theorem two_cell_terminal_table :
    ∀ x : Fin 19,
      (exitCarry (twoCellP 16 x.val).tail.reverse 0=1 →
        exitCarry (twoCellV 16 x.val).reverse 0=0 →
        (twoCellBfull 16 x.val).getLastD 0=16 →
        (twoCellEfull 16 x.val).getLastD 0≠10) ∧
      (exitCarry (twoCellP 17 x.val).tail.reverse 0=1 →
        exitCarry (twoCellV 17 x.val).reverse 0=0 →
        (twoCellBfull 17 x.val).getLastD 0=16 →
        (twoCellEfull 17 x.val).getLastD 0≠10) := by
  decide

private theorem two_cell_complete_impossible
    (s x : Nat) (L P V B F E : List Nat)
    (hs : s=16 ∨ s=17) (hx : x≤18)
    (hLword : L=N152CarrySeparation.NeutralRunInverse.aligned [s,x] 1 1)
    (hPword : phase36Scan L 0 (5+exitCarry L.reverse 0)=P)
    (hVword : V=N152CarrySeparation.NeutralRunInverse.aligned P 0 0)
    (hVr : exitCarry V.reverse 0=0)
    (hPr : exitCarry P.tail.reverse 0=1)
    (hBword : phase32AfterSecond V 9 1=B++[16])
    (hFword : F=N152CarrySeparation.NeutralRunInverse.aligned B 0 1)
    (hEword : paddedScan F 1 1
      ((12+exitCarry F.reverse 1)%10) 4=E++[10]) : False := by
  have hP : P=twoCellP s x := by
    simpa only [twoCellP,hLword] using hPword.symm
  have hV : V=twoCellV s x := by
    simpa only [twoCellV,hP] using hVword
  have hBcut : twoCellBfull s x=B++[16] := by
    simpa only [twoCellBfull,hV] using hBword
  have hB : B=(twoCellBfull s x).dropLast := by
    simpa only [List.dropLast_concat] using
      (congrArg List.dropLast hBcut).symm
  have hEcut : twoCellEfull s x=E++[10] := by
    simpa only [twoCellEfull,hFword,hB] using hEword
  have hPort : exitCarry (twoCellP s x).tail.reverse 0=1 := by
    simpa only [hP] using hPr
  have hZero : exitCarry (twoCellV s x).reverse 0=0 := by
    simpa only [hV] using hVr
  have hLast32 : (twoCellBfull s x).getLastD 0=16 := by
    simpa only [List.getLastD_concat] using
      congrArg (fun A : List Nat => A.getLastD 0) hBcut
  have hLast34 : (twoCellEfull s x).getLastD 0=10 := by
    simpa only [List.getLastD_concat] using
      congrArg (fun A : List Nat => A.getLastD 0) hEcut
  rcases hs with rfl | rfl
  · exact ((two_cell_terminal_table ⟨x,Nat.lt_succ_of_le hx⟩).1
      hPort hZero hLast32) hLast34
  · exact ((two_cell_terminal_table ⟨x,Nat.lt_succ_of_le hx⟩).2
      hPort hZero hLast32) hLast34

/-- All complete original maps remain hypotheses. In the low two head rows,
a singleton tail would have equal forward and reflected ports; the high rows
are ruled out by the literal terminal16/10 certificate. -/
theorem high_three_complete_source_length
    (S L P V B F E : List Nat)
    (hSf : exitCarry S 1=1) (hVr : exitCarry V.reverse 0=0)
    (hLword : L=N152CarrySeparation.NeutralRunInverse.aligned S 1 1)
    (hPword : phase36Scan L 0 (5+exitCarry L.reverse 0)=P)
    (hVword : V=N152CarrySeparation.NeutralRunInverse.aligned P 0 0)
    (hBword : phase32AfterSecond V 9 1=B++[16])
    (hFword : F=N152CarrySeparation.NeutralRunInverse.aligned B 0 1)
    (hEword : paddedScan F 1 1
      ((12+exitCarry F.reverse 1)%10) 4=E++[10])
    (hActual : HighThreeResidualHeadActual S L P V B F E)
    (hStrict : HighThreeResidualStrictHeads S P B E) :
    3≤S.length := by
  obtain ⟨s,S1,l,L1,p,P1,v,V1,b,B1,g,F1,e,E1,
    hSshape,hLshape,hPshape,hVshape,hBshape,hFshape,hEshape,
    hS1,hL1,hP1,hV1,hB1,hF1,hE1,hS1ne,
    hL1word,hV1word,hF1word,hP1map,hB1map,hE1map,
    hSourceRows,hMiddleRows,hLateRows⟩ := hActual
  cases S1 with
  | nil => exact False.elim (hS1ne rfl)
  | cons x R =>
    cases R with
    | cons y R =>
      simpa only [hSshape,List.length_cons] using
        (Nat.succ_le_succ (Nat.succ_le_succ
          (Nat.succ_le_succ (Nat.zero_le R.length))))
    | nil =>
      have hx : x≤18 := hS1 x List.mem_cons_self
      have hSource :
          (s=12 ∧ exitCarry ([x]:List Nat).reverse 1=0 ∧ P.headD 0=10) ∨
          (s=13 ∧ exitCarry ([x]:List Nat).reverse 1=0 ∧ P.headD 0=12) ∨
          (s=16 ∧ exitCarry ([x]:List Nat).reverse 1=1 ∧ P.headD 0=10) ∨
          (s=17 ∧ exitCarry ([x]:List Nat).reverse 1=1 ∧ P.headD 0=12) := by
        simpa only [hSshape,List.headD_cons,List.tail_cons] using hStrict.1
      have hPr : exitCarry P.tail.reverse 0=1 := by
        rcases hStrict.2.1 with h10 | h12
        · exact h10.2.1
        · exact h12.2.1
      have hLshort : L=N152CarrySeparation.NeutralRunInverse.aligned [s,x] 1 1 := by
        simpa only [hSshape] using hLword
      rcases hSource with h12 | h13 | h16 | h17
      · have hZero : exitCarry [x] 1=0 := by
          simpa only [List.reverse_cons,List.reverse_nil,List.nil_append] using h12.2.1
        have hOne : exitCarry [x] 1=1 := by
          simpa only [hSshape,h12.1,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hSf
        exact False.elim ((by decide : (1:Nat)≠0) (hOne.symm.trans hZero))
      · have hZero : exitCarry [x] 1=0 := by
          simpa only [List.reverse_cons,List.reverse_nil,List.nil_append] using h13.2.1
        have hOne : exitCarry [x] 1=1 := by
          simpa only [hSshape,h13.1,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hSf
        exact False.elim ((by decide : (1:Nat)≠0) (hOne.symm.trans hZero))
      · exact False.elim (two_cell_complete_impossible s x L P V B F E
          (Or.inl h16.1) hx hLshort hPword hVword hVr hPr
          hBword hFword hEword)
      · exact False.elim (two_cell_complete_impossible s x L P V B F E
          (Or.inr h17.1) hx hLshort hPword hVword hVr hPr
          hBword hFword hEword)

#print axioms high_three_complete_source_length
end PhaseTwentyEightThirtyHighThreeLength
end UniformCapLeftTailDynamics

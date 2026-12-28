import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixThirtyEightTenThirteenSevenActual
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourThirtySixThreeZeroUpper
import Lean.PrivateName

/-! The actual next6 branch under the earlier d3/a0 row. The accepted
normal-cell equation and source-reviewed odd-state inverse are reused.
The shared phase36 output3,0 upper10 excludes the new source heads12/17.
SOURCE_ONLY: independent review and native compilation remain required. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyNinePrefixFilters PhaseThirtySixCommonInverseSources
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
open PhaseThirtySixThirtyEightTenThirteenSevenActual
open PhaseThirtyFourThirtySixFourCellSources PhaseThirtyFourThirtySixThreeZeroUpper
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "kfifteen_next_normal_cell" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyNinePrefixFilters
    `UniformCapLeftTailDynamics.PhaseThirtyNinePrefixFilters.normal_cell_state))

macro "kfifteen_next_odd_choices" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixCommonInverseSources
    `UniformCapLeftTailDynamics.PhaseThirtySixCommonInverseSources.odd_source_state_choices))

namespace PhaseThirtySixThirtyEightTenThirteenSevenSixSources

private theorem aligned_five_fourteen_high
    (a r g : Nat) (ha : a≤18) (hr : r≤1) (hport : (a+r)/10=1)
    (hhead : a%10+(a+r)%10=g) (hg : g=5 ∨ g=14) :
    (a=12 ∧ r=1 ∧ g=5) ∨ (a=17 ∧ r=0 ∧ g=14) := by
  by_cases ha10 : a<10
  · have ha9 : a=9 := by omega
    have hr1 : r=1 := by omega
    subst a
    subst r
    rcases hg with rfl | rfl <;>
      simp only [Nat.reduceMod,Nat.reduceAdd] at hhead <;> omega
  · have ham : a%10=a-10 := by omega
    have harm : (a+r)%10=a+r-10 := by omega
    rw [ham,harm] at hhead
    rcases hg with rfl | rfl
    · exact Or.inl ⟨by omega,by omega,rfl⟩
    · exact Or.inr ⟨by omega,by omega,rfl⟩

theorem phase38_six_high_reverse_sources
    (D R W : List Nat) (hD : bounded D) (hR : bounded R) (hRne : R≠[])
    (hDr : exitCarry D.reverse 0=1) (hRword : R=aligned D 0 0)
    (hMap : phase38Scan R 0 (1+exitCarry R.reverse 0)=6::W) :
    (R=aligned D 0 0) ∧
    (phase38Scan R 0 (1+exitCarry R.reverse 0)=6::W) ∧
    ∃ (a g : Nat) (D1 A : List Nat),
      D=a::D1 ∧ R=g::A ∧ bounded D1 ∧ bounded A ∧
      A=aligned D1 1 0 ∧
      ((a=12 ∧ exitCarry D1.reverse 0=1 ∧ g=5) ∨
       (a=17 ∧ exitCarry D1.reverse 0=0 ∧ g=14)) ∧
      W=phase38Scan A (g/10) ((g+exitCarry A.reverse 0)%10) := by
  obtain ⟨g,A,hRshape⟩ := List.exists_cons_of_ne_nil hRne
  have hg : g≤18 := hR g (by rw [hRshape]; exact List.mem_cons_self)
  have hA : bounded A := fun x hx =>
    hR x (by rw [hRshape]; exact List.mem_cons_of_mem g hx)
  have hrA : exitCarry A.reverse 0≤1 := exit_bound A.reverse 0 (by decide)
    (fun x hx => hA x (List.mem_reverse.mp hx))
  have hMapR : phase38Scan (g::A) 0 (1+exitCarry R.reverse 0)=6::W := by
    simpa only [hRshape] using hMap
  have hCells := List.cons.inj
    ((phase38_scan_cons g A 0 (1+exitCarry R.reverse 0)).symm.trans hMapR)
  have hState : (1+exitCarry R.reverse 0)+0=1+(g+exitCarry A.reverse 0)/10 := by
    simp only [hRshape,List.reverse_cons,exit_append,exitCarry,Nat.add_zero]
  have hCell := kfifteen_next_normal_cell g 0 (exitCarry A.reverse 0)
    (1+exitCarry R.reverse 0) 1 6 hg (by decide) hrA hState hCells.1
    (by decide) (by decide)
  have hOdd := kfifteen_next_odd_choices g 0 (exitCarry A.reverse 0) 5
    hg (by decide) hrA (Or.inr (Or.inr (Or.inl rfl)))
    (by simpa only [Nat.reduceSub] using hCell)
  have hHeads : g=5 ∨ g=14 := by simpa only [Nat.reduceAdd] using hOdd.1
  have hAligned : aligned D 0 0=g::A := hRword.symm.trans hRshape
  obtain ⟨a,D1,hDshape,ha,hD1,hrD,hquot,hhead,hRest⟩ :=
    aligned_zero_cons_inverse D A g 1 hD hDr hAligned
  have hSelected := aligned_five_fourteen_high a (exitCarry D1.reverse 0) g
    ha hrD hquot hhead hHeads
  have haDiv : a/10=1 := by
    rcases hSelected with ⟨ha12,_,_⟩ | ⟨ha17,_,_⟩
    · simp only [ha12,Nat.reduceDiv]
    · simp only [ha17,Nat.reduceDiv]
  have hAword : A=aligned D1 1 0 := by
    simpa only [haDiv] using hRest.symm
  have hTail : W=phase38Scan A (g/10) ((g+exitCarry A.reverse 0)%10) := by
    simpa only [Nat.add_zero] using hCells.2.symm
  exact ⟨hRword,hMap,a,g,D1,A,hDshape,hRshape,hD1,hA,hAword,hSelected,hTail⟩

theorem phase39_seven_six_earlier_zero_excluded
    (Q : Nat → List Nat) (W : List Nat)
    (hKeep : SevenEarlierActualTrace Q 6 W) :
    SevenEarlierActualTrace Q 6 W ∧
      ((Q 37).tail.tail.tail.tail.tail.headD 0=5 ∨
       (Q 37).tail.tail.tail.tail.tail.headD 0=10) := by
  refine ⟨hKeep,?_⟩
  obtain ⟨hCoupled,d,c,a,b,D,R,T,S,hQ37,hQ38,hQ39,hU,hT,hS,hD,hR,
    hTf,hTr,hTfull,hSfull,hSword,hKeep36,hKeep38,hFour,hDne,hRne,
    hRword,hUpper,hThree,hcut⟩ := hKeep
  have hActualA : (Q 37).tail.tail.tail.tail.tail.headD 0=a := by
    simp only [hQ37,hTfull,List.tail_cons,List.headD_cons]
  have ha : a=5 ∨ a=10 := by
    rcases hThree with h0 | h5 | h10
    · have hd3 := h0.1
      have ha0 := h0.2.2.1
      have hb1 := h0.2.2.2.1
      have hDr := h0.2.2.2.2
      have hRword0 : R=aligned D 0 0 := by
        simpa only [ha0,Nat.reduceDiv] using hRword
      have hrR : exitCarry R.reverse 0≤1 := exit_bound R.reverse 0 (by decide)
        (fun x hx => hR x (List.mem_reverse.mp hx))
      have hpad : (1+exitCarry R.reverse 0)%10=1+exitCarry R.reverse 0 :=
        Nat.mod_eq_of_lt (by omega)
      have hMap : phase38Scan R 0 (1+exitCarry R.reverse 0)=6::W := by
        simpa only [hb1,Nat.reduceDiv,hpad] using hcut.symm
      obtain ⟨hSavedWord,hSavedMap,x,g,D1,A,hDshape,hRshape,hD1,hA,
        hAword,hSelected,hRest⟩ :=
        phase38_six_high_reverse_sources D R W hD hR hRne hDr hRword0 hMap
      have hLower : 12≤D.headD 0 := by
        rcases hSelected with ⟨hx12,_,_⟩ | ⟨hx17,_,_⟩
        · simpa only [hDshape,List.headD_cons,hx12] using (Nat.le_refl 12)
        · simp only [hDshape,List.headD_cons,hx17] <;> decide
      obtain ⟨K,L4,J,h33,h34,h35,h37four,hOpen⟩ := hFour
      obtain ⟨hK,hKne,hL4,hJ,hU4,hKr,hKf,hJf,hJr,hLword4,
        hMap34,hUword,hMap36,hDeep⟩ := hOpen
      obtain ⟨z,m,B,M,A4,G,hKshape,hLshape,hJshape,hB,hM,hA4,hA4ne,
        hMword,hBf,hOldRows,hA4f,hA4r,hMap34deep,hUshape,hGword,hG,hGne,hTailCut⟩ := hDeep
      have hCutZero : (3::0::D)++[4]=phase36Scan G 0 (3+exitCarry G.reverse 0) := by
        simpa only [hd3,ha0] using hTailCut
      have hBound := phase36_three_zero_following_upper G D hG hCutZero
      have hUpperD : D.headD 0≤10 := by
        simpa only [hDshape,List.cons_append,List.headD_cons] using hBound
      omega
    · exact Or.inl h5.2.2.1
    · exact Or.inr h10.2.2.1
  rcases ha with h5 | h10
  · exact Or.inl (hActualA.trans h5)
  · exact Or.inr (hActualA.trans h10)

#print axioms phase38_six_high_reverse_sources
#print axioms phase39_seven_six_earlier_zero_excluded

end PhaseThirtySixThirtyEightTenThirteenSevenSixSources
end UniformCapLeftTailDynamics

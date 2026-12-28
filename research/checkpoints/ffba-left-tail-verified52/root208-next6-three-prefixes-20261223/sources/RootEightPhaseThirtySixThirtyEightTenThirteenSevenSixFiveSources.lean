import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixThirtyEightTenThirteenSevenSixSources
import Lean.PrivateName

/-! The next6 branch with actual phase37 sixth coefficient5.
The same phase38 source yields candidate next heads2/7. The exact
phase36 terminal-bearing prefix3,5 has following head at least4,
so only7 remains. Every conclusion retains the actual common words.
SOURCE_ONLY: native compilation and independent review remain pending. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyNinePrefixFilters PhaseThirtySixCommonInverseSources
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
open PhaseThirtySixThirtyEightTenThirteenSevenActual
open PhaseThirtyFourThirtySixFourCellSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "kfifteen_six_five_scan_lower" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion.phase36_scan_head_lower))

namespace PhaseThirtySixThirtyEightTenThirteenSevenSixFiveSources

private theorem aligned_five_fourteen_low
    (a r g : Nat) (ha : a≤18) (hr : r≤1) (hport : (a+r)/10=0)
    (hhead : a%10+(a+r)%10=g) (hg : g=5 ∨ g=14) :
    (a=2 ∧ r=1 ∧ g=5) ∨ (a=7 ∧ r=0 ∧ g=14) := by
  have har : a+r<10 := by omega
  have ha10 : a<10 := by omega
  rw [Nat.mod_eq_of_lt ha10,Nat.mod_eq_of_lt har] at hhead
  rcases hg with rfl | rfl
  · exact Or.inl ⟨by omega,by omega,rfl⟩
  · exact Or.inr ⟨by omega,by omega,rfl⟩

theorem phase38_six_low_reverse_sources
    (D R W : List Nat) (hD : bounded D) (hR : bounded R) (hRne : R≠[])
    (hDr : exitCarry D.reverse 0=0) (hRword : R=aligned D 0 0)
    (hMap : phase38Scan R 1 (exitCarry R.reverse 0)=6::W) :
    (R=aligned D 0 0) ∧
    (phase38Scan R 1 (exitCarry R.reverse 0)=6::W) ∧
    ∃ (a g : Nat) (D1 A : List Nat),
      D=a::D1 ∧ R=g::A ∧ bounded D1 ∧ bounded A ∧
      A=aligned D1 0 0 ∧
      ((a=2 ∧ exitCarry D1.reverse 0=1 ∧ g=5) ∨
       (a=7 ∧ exitCarry D1.reverse 0=0 ∧ g=14)) ∧
      W=phase38Scan A ((g+1)/10) ((g+exitCarry A.reverse 0)%10) := by
  obtain ⟨g,A,hRshape⟩ := List.exists_cons_of_ne_nil hRne
  have hg : g≤18 := hR g (by rw [hRshape]; exact List.mem_cons_self)
  have hA : bounded A := fun x hx =>
    hR x (by rw [hRshape]; exact List.mem_cons_of_mem g hx)
  have hrA : exitCarry A.reverse 0≤1 := exit_bound A.reverse 0 (by decide)
    (fun x hx => hA x (List.mem_reverse.mp hx))
  have hMapR : phase38Scan (g::A) 1 (exitCarry R.reverse 0)=6::W := by
    simpa only [hRshape] using hMap
  have hCells := List.cons.inj
    ((phase38_scan_cons g A 1 (exitCarry R.reverse 0)).symm.trans hMapR)
  have hState : exitCarry R.reverse 0+1=1+(g+exitCarry A.reverse 0)/10 := by
    simp only [hRshape,List.reverse_cons,exit_append,exitCarry]
    omega
  have hCell := kfifteen_next_normal_cell g 1 (exitCarry A.reverse 0)
    (exitCarry R.reverse 0) 1 6 hg (by decide) hrA hState hCells.1
    (by decide) (by decide)
  have hOdd := kfifteen_next_odd_choices g 1 (exitCarry A.reverse 0) 5
    hg (by decide) hrA (Or.inr (Or.inr (Or.inl rfl)))
    (by simpa only [Nat.reduceSub] using hCell)
  have hHeads : g=5 ∨ g=14 := by simpa only [Nat.reduceAdd] using hOdd.1
  have hAligned : aligned D 0 0=g::A := hRword.symm.trans hRshape
  obtain ⟨a,D1,hDshape,ha,hD1,hrD,hquot,hhead,hRest⟩ :=
    aligned_zero_cons_inverse D A g 0 hD hDr hAligned
  have hSelected := aligned_five_fourteen_low a (exitCarry D1.reverse 0) g
    ha hrD hquot hhead hHeads
  have haDiv : a/10=0 := by
    rcases hSelected with ⟨ha2,_,_⟩ | ⟨ha7,_,_⟩
    · simp only [ha2,Nat.reduceDiv]
    · simp only [ha7,Nat.reduceDiv]
  have hAword : A=aligned D1 0 0 := by
    simpa only [haDiv] using hRest.symm
  exact ⟨hRword,hMap,a,g,D1,A,hDshape,hRshape,hD1,hA,hAword,
    hSelected,hCells.2.symm⟩

theorem phase36_three_five_following_lower
    (G D : List Nat) (hG : bounded G)
    (hcut : (3::5::D)++[4]=phase36Scan G 0 (3+exitCarry G.reverse 0)) :
    4≤(D++[4]).headD 0 := by
  have hstart : phase36Scan G 0 (3+exitCarry G.reverse 0)=3::5::(D++[4]) := by
    simpa only [List.cons_append] using hcut.symm
  obtain ⟨g,H,hGword,hH,hi,hTail,hState⟩ :=
    prefix36_normal_step G (5::(D++[4])) 0 (3+exitCarry G.reverse 0) 3 3
      hG (by decide) (by intro hn; cases hn)
      (by simp only [Nat.add_zero]) (by decide) (by decide) hstart
  have hDtarget : D++[4]≠[] := by
    intro hn
    have hlen := congrArg List.length hn
    simp only [List.length_append,List.length_cons,List.length_nil] at hlen <;> omega
  obtain ⟨a,A,hHword,hA,hiA,hLast,hLastState⟩ :=
    prefix36_normal_step H (D++[4]) ((g+0)/10)
      ((g+exitCarry H.reverse 0)%10) 0 5 hH hi hDtarget
      hState (by decide) (by decide) hTail.symm
  have hp : 4≤(a+exitCarry A.reverse 0)%10 := by omega
  have hLower := kfifteen_six_five_scan_lower A ((a+(g+0)/10)/10)
    ((a+exitCarry A.reverse 0)%10)
  have hResult := Nat.le_trans hp hLower
  simpa only [←hLast] using hResult

theorem phase39_seven_six_actual_five_next_seven
    (Q : Nat → List Nat) (W : List Nat)
    (hKeep : SevenEarlierActualTrace Q 6 W)
    (hA5 : (Q 37).tail.tail.tail.tail.tail.headD 0=5) :
    SevenEarlierActualTrace Q 6 W ∧
    ∃ (D1 A : List Nat), bounded D1 ∧ bounded A ∧
      Q 37=8::6::6::8::3::5::7::D1 ∧
      Q 38=(12::12::16::6::10::14::A)++[8] ∧
      exitCarry D1.reverse 0=0 ∧ A=aligned D1 0 0 ∧
      W=phase38Scan A 1 ((14+exitCarry A.reverse 0)%10) := by
  refine ⟨hKeep,?_⟩
  obtain ⟨hCoupled,d,c,a,b,D,R,T,S,hQ37,hQ38,hQ39,hU,hT,hS,hD,hR,
    hTf,hTr,hTfull,hSfull,hSword,hKeep36,hKeep38,hFour,hDne,hRne,
    hRword,hUpper,hThree,hcut⟩ := hKeep
  have hActualA : (Q 37).tail.tail.tail.tail.tail.headD 0=a := by
    simp only [hQ37,hTfull,List.tail_cons,List.headD_cons]
  have ha5 : a=5 := hActualA.symm.trans hA5
  have hFiveRow : d=3 ∧ c=6 ∧ a=5 ∧ b=10 ∧ exitCarry D.reverse 0=0 := by
    rcases hThree with h0 | h5 | h10
    · have ha0 := h0.2.2.1
      omega
    · exact h5
    · have ha10 := h10.2.2.1
      omega
  obtain ⟨hd3,hc6,hSavedA5,hb10,hDr⟩ := hFiveRow
  have hRword0 : R=aligned D 0 0 := by
    simpa only [ha5,Nat.reduceDiv] using hRword
  have hrR : exitCarry R.reverse 0≤1 := exit_bound R.reverse 0 (by decide)
    (fun x hx => hR x (List.mem_reverse.mp hx))
  have hpad : (10+exitCarry R.reverse 0)%10=exitCarry R.reverse 0 := by omega
  have hMap : phase38Scan R 1 (exitCarry R.reverse 0)=6::W := by
    simpa only [hb10,Nat.reduceDiv,hpad] using hcut.symm
  obtain ⟨hSavedWord,hSavedMap,x,g,D1,A,hDshape,hRshape,hD1,hA,
    hAword,hSelected,hRest⟩ :=
    phase38_six_low_reverse_sources D R W hD hR hRne hDr hRword0 hMap
  obtain ⟨K,L4,J,h33,h34,h35,h37four,hOpen⟩ := hFour
  obtain ⟨hK,hKne,hL4,hJ,hU4,hKr,hKf,hJf,hJr,hLword4,
    hMap34,hUword,hMap36,hDeep⟩ := hOpen
  obtain ⟨z,m,B,M,A4,G,hKshape,hLshape,hJshape,hB,hM,hA4,hA4ne,
    hMword,hBf,hOldRows,hA4f,hA4r,hMap34deep,hUshape,hGword,hG,hGne,hTailCut⟩ := hDeep
  have hCutFive : (3::5::D)++[4]=phase36Scan G 0 (3+exitCarry G.reverse 0) := by
    simpa only [hd3,ha5] using hTailCut
  have hBound := phase36_three_five_following_lower G D hG hCutFive
  have hxLower : 4≤x := by
    simpa only [hDshape,List.cons_append,List.headD_cons] using hBound
  have hChosen : x=7 ∧ exitCarry D1.reverse 0=0 ∧ g=14 := by
    rcases hSelected with h2 | h7
    · have hx2 := h2.1
      omega
    · exact h7
  obtain ⟨hx7,hD1r,hg14⟩ := hChosen
  have h37final : Q 37=8::6::6::8::3::5::7::D1 := by
    simpa only [hTfull,hd3,ha5,hDshape,hx7] using hQ37
  have h38final : Q 38=(12::12::16::6::10::14::A)++[8] := by
    simpa only [hSfull,hc6,hb10,hRshape,hg14] using hQ38
  have hRestFinal : W=phase38Scan A 1 ((14+exitCarry A.reverse 0)%10) := by
    simpa only [hg14,Nat.reduceAdd,Nat.reduceDiv] using hRest
  exact ⟨D1,A,hD1,hA,h37final,h38final,hD1r,hAword,hRestFinal⟩

#print axioms phase38_six_low_reverse_sources
#print axioms phase36_three_five_following_lower
#print axioms phase39_seven_six_actual_five_next_seven

end PhaseThirtySixThirtyEightTenThirteenSevenSixFiveSources
end UniformCapLeftTailDynamics

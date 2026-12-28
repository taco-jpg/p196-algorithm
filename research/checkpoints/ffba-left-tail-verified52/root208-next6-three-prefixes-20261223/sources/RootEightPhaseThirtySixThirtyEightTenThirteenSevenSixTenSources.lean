import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixThirtyEightTenThirteenSevenSixFiveSources

/-! Complementary actual next6/sixth10 inverse and the resulting
three-prefix necessary cover for the entire actual next6 arm.
All three cases retain SevenEarlierActualTrace on the same Q.
SOURCE_ONLY: compilation and independent review remain pending. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyNinePrefixFilters PhaseThirtySixCommonInverseSources
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
open PhaseThirtySixThirtyEightTenThirteenSevenActual
open PhaseThirtySixThirtyEightTenThirteenSevenSixSources
open PhaseThirtySixThirtyEightTenThirteenSevenSixFiveSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtySixThirtyEightTenThirteenSevenSixTenSources

private theorem aligned_five_fourteen_one_high
    (a r g : Nat) (ha : a≤18) (hr : r≤1) (hport : (a+r)/10=1)
    (hhead : (a+1)%10+(a+r)%10=g) (hg : g=5 ∨ g=14) :
    (a=12 ∧ r=0 ∧ g=5) ∨ (a=16 ∧ r=1 ∧ g=14) := by
  have hlo : 10≤a+1 := by omega
  have hfirst : (a+1)%10=a+1-10 := by omega
  have hsecond : (a+r)%10=a+r-10 := by omega
  rw [hfirst,hsecond] at hhead
  rcases hg with rfl | rfl
  · exact Or.inl ⟨by omega,by omega,rfl⟩
  · exact Or.inr ⟨by omega,by omega,rfl⟩

theorem phase38_six_one_high_reverse_sources
    (D R W : List Nat) (hD : bounded D) (hR : bounded R)
    (hDne : D≠[]) (hRne : R≠[])
    (hDr : exitCarry D.reverse 0=1) (hRword : R=aligned D 1 0)
    (hMap : phase38Scan R 0 (1+exitCarry R.reverse 0)=6::W) :
    (R=aligned D 1 0) ∧
    (phase38Scan R 0 (1+exitCarry R.reverse 0)=6::W) ∧
    ∃ (a g : Nat) (D1 A : List Nat),
      D=a::D1 ∧ R=g::A ∧ bounded D1 ∧ bounded A ∧
      A=aligned D1 1 0 ∧
      ((a=12 ∧ exitCarry D1.reverse 0=0 ∧ g=5) ∨
       (a=16 ∧ exitCarry D1.reverse 0=1 ∧ g=14)) ∧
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
  obtain ⟨a,D1,hDshape⟩ := List.exists_cons_of_ne_nil hDne
  have ha : a≤18 := hD a (by rw [hDshape]; exact List.mem_cons_self)
  have hD1 : bounded D1 := fun x hx =>
    hD x (by rw [hDshape]; exact List.mem_cons_of_mem a hx)
  have hrD : exitCarry D1.reverse 0≤1 := exit_bound D1.reverse 0 (by decide)
    (fun x hx => hD1 x (List.mem_reverse.mp hx))
  have hQuot : (a+exitCarry D1.reverse 0)/10=1 := by
    simpa only [hDshape,List.reverse_cons,exit_append,exitCarry] using hDr
  have hRcalc : R=((a+1)%10+(a+exitCarry D1.reverse 0)%10)::
      aligned D1 ((a+1)/10) 0 := by
    simpa only [hDshape,N152CarrySeparation.NeutralRunInverse.aligned_cons] using hRword
  have hParts := List.cons.inj (hRshape.symm.trans hRcalc)
  have hSelected := aligned_five_fourteen_one_high a (exitCarry D1.reverse 0) g
    ha hrD hQuot hParts.1.symm hHeads
  have haDiv : (a+1)/10=1 := by
    rcases hSelected with ⟨ha12,_,_⟩ | ⟨ha16,_,_⟩
    · simp only [ha12,Nat.reduceAdd,Nat.reduceDiv]
    · simp only [ha16,Nat.reduceAdd,Nat.reduceDiv]
  have hAword : A=aligned D1 1 0 := by
    simpa only [haDiv] using hParts.2
  have hRest : W=phase38Scan A (g/10) ((g+exitCarry A.reverse 0)%10) := by
    simpa only [Nat.add_zero] using hCells.2.symm
  exact ⟨hRword,hMap,a,g,D1,A,hDshape,hRshape,hD1,hA,hAword,hSelected,hRest⟩

theorem phase39_seven_six_actual_ten_next_sources
    (Q : Nat → List Nat) (W : List Nat)
    (hKeep : SevenEarlierActualTrace Q 6 W)
    (hA10 : (Q 37).tail.tail.tail.tail.tail.headD 0=10) :
    SevenEarlierActualTrace Q 6 W ∧
    ∃ (x g : Nat) (D1 A : List Nat), bounded D1 ∧ bounded A ∧
      Q 37=8::6::6::8::7::10::x::D1 ∧
      Q 38=(12::12::16::15::1::g::A)++[8] ∧ A=aligned D1 1 0 ∧
      ((x=12 ∧ exitCarry D1.reverse 0=0 ∧ g=5) ∨
       (x=16 ∧ exitCarry D1.reverse 0=1 ∧ g=14)) ∧
      W=phase38Scan A (g/10) ((g+exitCarry A.reverse 0)%10) := by
  refine ⟨hKeep,?_⟩
  obtain ⟨hCoupled,d,c,a,b,D,R,T,S,hQ37,hQ38,hQ39,hU,hT,hS,hD,hR,
    hTf,hTr,hTfull,hSfull,hSword,hKeep36,hKeep38,hFour,hDne,hRne,
    hRword,hUpper,hThree,hcut⟩ := hKeep
  have hActualA : (Q 37).tail.tail.tail.tail.tail.headD 0=a := by
    simp only [hQ37,hTfull,List.tail_cons,List.headD_cons]
  have ha10 : a=10 := hActualA.symm.trans hA10
  have hTenRow : d=7 ∧ c=15 ∧ a=10 ∧ b=1 ∧ exitCarry D.reverse 0=1 := by
    rcases hThree with h0 | h5 | h10
    · have ha0 := h0.2.2.1
      omega
    · have ha5 := h5.2.2.1
      omega
    · exact h10
  obtain ⟨hd7,hc15,hSavedA10,hb1,hDr⟩ := hTenRow
  have hRword1 : R=aligned D 1 0 := by
    simpa only [ha10,Nat.reduceDiv] using hRword
  have hrR : exitCarry R.reverse 0≤1 := exit_bound R.reverse 0 (by decide)
    (fun x hx => hR x (List.mem_reverse.mp hx))
  have hpad : (1+exitCarry R.reverse 0)%10=1+exitCarry R.reverse 0 :=
    Nat.mod_eq_of_lt (by omega)
  have hMap : phase38Scan R 0 (1+exitCarry R.reverse 0)=6::W := by
    simpa only [hb1,Nat.reduceDiv,hpad] using hcut.symm
  obtain ⟨hSavedWord,hSavedMap,x,g,D1,A,hDshape,hRshape,hD1,hA,
    hAword,hSelected,hRest⟩ :=
    phase38_six_one_high_reverse_sources D R W hD hR hDne hRne hDr hRword1 hMap
  have h37final : Q 37=8::6::6::8::7::10::x::D1 := by
    simpa only [hTfull,hd7,ha10,hDshape] using hQ37
  have h38final : Q 38=(12::12::16::15::1::g::A)++[8] := by
    simpa only [hSfull,hc15,hb1,hRshape] using hQ38
  exact ⟨x,g,D1,A,hD1,hA,h37final,h38final,hAword,hSelected,hRest⟩

theorem phase39_seven_six_actual_three_prefixes
    (Q : Nat → List Nat) (W : List Nat)
    (hKeep : SevenEarlierActualTrace Q 6 W) :
    SevenEarlierActualTrace Q 6 W ∧
      ((Q 37).take 7=[8,6,6,8,3,5,7] ∨
       (Q 37).take 7=[8,6,6,8,7,10,12] ∨
       (Q 37).take 7=[8,6,6,8,7,10,16]) := by
  refine ⟨hKeep,?_⟩
  have hSixth := (phase39_seven_six_earlier_zero_excluded Q W hKeep).2
  rcases hSixth with h5 | h10
  · obtain ⟨hRetained,D1,A,hD1,hA,h37,h38,hD1r,hAword,hRest⟩ :=
      phase39_seven_six_actual_five_next_seven Q W hKeep h5
    exact Or.inl (congrArg (List.take 7) h37)
  · obtain ⟨hRetained,x,g,D1,A,hD1,hA,h37,h38,hAword,hSelected,hRest⟩ :=
      phase39_seven_six_actual_ten_next_sources Q W hKeep h10
    rcases hSelected with ⟨hx12,hD1r,hg5⟩ | ⟨hx16,hD1r,hg14⟩
    · apply Or.inr
      apply Or.inl
      simpa only [hx12] using congrArg (List.take 7) h37
    · apply Or.inr
      apply Or.inr
      simpa only [hx16] using congrArg (List.take 7) h37

#print axioms phase38_six_one_high_reverse_sources
#print axioms phase39_seven_six_actual_ten_next_sources
#print axioms phase39_seven_six_actual_three_prefixes

end PhaseThirtySixThirtyEightTenThirteenSevenSixTenSources
end UniformCapLeftTailDynamics

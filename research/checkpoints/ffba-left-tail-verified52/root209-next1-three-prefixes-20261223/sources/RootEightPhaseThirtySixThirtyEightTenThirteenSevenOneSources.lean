import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixThirtyEightTenThirteenSevenSixFiveSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourThirtyEightTenThirteenSevenOneZeroSources
import Lean.PrivateName

/-! Complementary next1 branches on the identical actual phase37/38 words.
The sixth5 arm forces the next head4; the sixth10 arm forces the next head9.
The existing sixth0 producer then gives three correlated seven-cell prefixes.
All full parent traces, terminal equations and residual scans are retained.
SOURCE_ONLY: independent review and native compilation remain pending. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyNinePrefixFilters
open PhaseThirtySixThirtyEightTenThirteenSevenActual
open PhaseThirtyFourThirtySixFourCellSources
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
open PhaseThirtySixThirtyEightTenThirteenSevenSixFiveSources
open PhaseThirtyFourThirtyEightTenThirteenSevenOneZeroSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtySixThirtyEightTenThirteenSevenOneSources

private theorem first_one_inlet_one
    (g r : Nat) (hg : g≤18) (hr : r≤1)
    (hhead : (g+1)%10+(g+r)/10=1) :
    g=0 ∨ (g=9 ∧ r=1) := by
  omega

theorem phase38_one_low_reverse_sources
    (D R W : List Nat) (hD : bounded D) (hR : bounded R) (hRne : R≠[])
    (hDr : exitCarry D.reverse 0=0) (hRword : R=aligned D 0 0)
    (hMap : phase38Scan R 1 (exitCarry R.reverse 0)=1::W) :
    R=aligned D 0 0 ∧
    phase38Scan R 1 (exitCarry R.reverse 0)=1::W ∧
    ∃ (a g : Nat) (D1 A : List Nat),
      D=a::D1 ∧ R=g::A ∧ bounded D1 ∧ bounded A ∧
      A=aligned D1 0 0 ∧
      ((a=0 ∧ exitCarry D1.reverse 0=0 ∧ g=0) ∨
       (a=4 ∧ exitCarry D1.reverse 0=1 ∧ g=9 ∧
          exitCarry A.reverse 0=1)) ∧
      W=phase38Scan A ((g+1)/10) ((g+exitCarry A.reverse 0)%10) := by
  obtain ⟨g,A,hRshape⟩ := List.exists_cons_of_ne_nil hRne
  have hg : g≤18 := hR g (by rw [hRshape]; exact List.mem_cons_self)
  have hA : bounded A := fun x hx =>
    hR x (by rw [hRshape]; exact List.mem_cons_of_mem g hx)
  have hrA : exitCarry A.reverse 0≤1 := exit_bound A.reverse 0 (by decide)
    (fun x hx => hA x (List.mem_reverse.mp hx))
  have hhead : (g+1)%10+(g+exitCarry A.reverse 0)/10=1 := by
    simpa only [hRshape,phase38_scan_cons,List.headD_cons,
      List.reverse_cons,exit_append,exitCarry]
      using congrArg (fun L : List Nat => L.headD 0) hMap
  have hFirst := first_one_inlet_one g (exitCarry A.reverse 0) hg hrA hhead
  have hAligned : aligned D 0 0=g::A := hRword.symm.trans hRshape
  obtain ⟨a,D1,hDshape,ha,hD1,hrD,hquot,hAlignedHead,hRest⟩ :=
    aligned_zero_cons_inverse D A g 0 hD hDr hAligned
  have har : a+exitCarry D1.reverse 0<10 := by omega
  have ha10 : a<10 := by omega
  have hLinear : a+(a+exitCarry D1.reverse 0)=g := by
    simpa only [Nat.mod_eq_of_lt ha10,Nat.mod_eq_of_lt har] using hAlignedHead
  have hSelected :
      (a=0 ∧ exitCarry D1.reverse 0=0 ∧ g=0) ∨
      (a=4 ∧ exitCarry D1.reverse 0=1 ∧ g=9 ∧ exitCarry A.reverse 0=1) := by
    rcases hFirst with hg0 | ⟨hg9,hAr⟩
    · exact Or.inl ⟨by omega,by omega,hg0⟩
    · exact Or.inr ⟨by omega,by omega,hg9,hAr⟩
  have haDiv : a/10=0 := Nat.div_eq_of_lt ha10
  have hAword : A=aligned D1 0 0 := by
    simpa only [haDiv] using hRest.symm
  have hCells := List.cons.inj
    ((phase38_scan_cons g A 1 (exitCarry R.reverse 0)).symm.trans
      (by simpa only [hRshape] using hMap))
  exact ⟨hRword,hMap,a,g,D1,A,hDshape,hRshape,hD1,hA,hAword,
    hSelected,hCells.2.symm⟩

theorem phase39_seven_one_actual_five_next_four
    (Q : Nat → List Nat) (W : List Nat)
    (hKeep : SevenEarlierActualTrace Q 1 W)
    (hA5 : (Q 37).tail.tail.tail.tail.tail.headD 0=5) :
    SevenEarlierActualTrace Q 1 W ∧
    ∃ (D1 A : List Nat), bounded D1 ∧ bounded A ∧
      Q 37=8::6::6::8::3::5::4::D1 ∧
      Q 38=(12::12::16::6::10::9::A)++[8] ∧
      exitCarry D1.reverse 0=1 ∧ A=aligned D1 0 0 ∧
      exitCarry A.reverse 0=1 ∧ W=phase38Scan A 1 0 := by
  refine ⟨hKeep,?_⟩
  obtain ⟨hCoupled,d,c,a,b,D,R,T,S,hQ37,hQ38,hQ39,hU,hT,hS,hD,hR,
    hTf,hTr,hTfull,hSfull,hSword,hKeep36,hKeep38,hFour,hDne,hRne,
    hRword,hUpper,hThree,hcut⟩ := hKeep
  have ha5 : a=5 := by
    simpa only [hQ37,hTfull,List.tail_cons,List.headD_cons] using hA5
  have hFiveRow : d=3 ∧ c=6 ∧ a=5 ∧ b=10 ∧ exitCarry D.reverse 0=0 := by
    rcases hThree with h0 | h5 | h10
    · have hbad := h0.2.2.1
      omega
    · exact h5
    · have hbad := h10.2.2.1
      omega
  obtain ⟨hd3,hc6,hSavedA5,hb10,hDr⟩ := hFiveRow
  have hRword0 : R=aligned D 0 0 := by
    simpa only [ha5,Nat.reduceDiv] using hRword
  have hrR : exitCarry R.reverse 0≤1 := exit_bound R.reverse 0 (by decide)
    (fun x hx => hR x (List.mem_reverse.mp hx))
  have hpad : (10+exitCarry R.reverse 0)%10=exitCarry R.reverse 0 := by omega
  have hMap : phase38Scan R 1 (exitCarry R.reverse 0)=1::W := by
    simpa only [hb10,Nat.reduceDiv,hpad] using hcut.symm
  obtain ⟨hSavedWord,hSavedMap,x,g,D1,A,hDshape,hRshape,hD1,hA,
    hAword,hSelected,hRest⟩ :=
    phase38_one_low_reverse_sources D R W hD hR hRne hDr hRword0 hMap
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
  have hChosen : x=4 ∧ exitCarry D1.reverse 0=1 ∧ g=9 ∧
      exitCarry A.reverse 0=1 := by
    rcases hSelected with h0 | h4
    · have hx0 := h0.1
      omega
    · exact h4
  obtain ⟨hx4,hD1r,hg9,hAr⟩ := hChosen
  have h37final : Q 37=8::6::6::8::3::5::4::D1 := by
    simpa only [hTfull,hd3,ha5,hDshape,hx4] using hQ37
  have h38final : Q 38=(12::12::16::6::10::9::A)++[8] := by
    simpa only [hSfull,hc6,hb10,hRshape,hg9] using hQ38
  have hRestFinal : W=phase38Scan A 1 0 := by
    simpa only [hg9,hAr,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hRest
  exact ⟨D1,A,hD1,hA,h37final,h38final,hD1r,hAword,hAr,hRestFinal⟩

theorem phase38_one_one_high_reverse_sources
    (D R W : List Nat) (hD : bounded D) (hDne : D≠[])
    (hR : bounded R) (hRne : R≠[]) (hRword : R=aligned D 1 0)
    (hMap : phase38Scan R 0 (1+exitCarry R.reverse 0)=1::W) :
    R=aligned D 1 0 ∧
    phase38Scan R 0 (1+exitCarry R.reverse 0)=1::W ∧
    ∃ D1 V,
      D=9::D1 ∧ R=0::V ∧ bounded D1 ∧ bounded V ∧
      exitCarry D1.reverse 0=1 ∧ V=aligned D1 1 0 ∧
      exitCarry R.reverse 0=0 ∧
      W=phase38Scan V 0 (exitCarry V.reverse 0) := by
  obtain ⟨g,V,hRshape⟩ := List.exists_cons_of_ne_nil hRne
  have hg : g≤18 := hR g (by rw [hRshape]; exact List.mem_cons_self)
  have hV : bounded V := fun x hx =>
    hR x (by rw [hRshape]; exact List.mem_cons_of_mem g hx)
  have hrV : exitCarry V.reverse 0≤1 := exit_bound V.reverse 0 (by decide)
    (fun x hx => hV x (List.mem_reverse.mp hx))
  have hhead : g%10+1+(g+exitCarry V.reverse 0)/10=1 := by
    simpa only [hRshape,phase38_scan_cons,List.headD_cons,Nat.add_zero,
      List.reverse_cons,exit_append,exitCarry,Nat.add_assoc]
      using congrArg (fun L : List Nat => L.headD 0) hMap
  have hq : (g+exitCarry V.reverse 0)/10=0 := by omega
  have hlow : g<10 := by omega
  have hg0 : g=0 := by
    rw [Nat.mod_eq_of_lt hlow] at hhead
    omega
  obtain ⟨a,D1,hDshape⟩ := List.exists_cons_of_ne_nil hDne
  have ha : a≤18 := hD a (by rw [hDshape]; exact List.mem_cons_self)
  have hD1 : bounded D1 := fun x hx =>
    hD x (by rw [hDshape]; exact List.mem_cons_of_mem a hx)
  have hrD : exitCarry D1.reverse 0≤1 := exit_bound D1.reverse 0 (by decide)
    (fun x hx => hD1 x (List.mem_reverse.mp hx))
  have hAligned : aligned (a::D1) 1 0=0::V := by
    simpa only [hDshape,hg0] using hRword.symm.trans hRshape
  have hAlignedHead : (a+1)%10+(a+exitCarry D1.reverse 0)%10=0 := by
    simpa only [aligned_cons,List.headD_cons] using
      congrArg (fun L : List Nat => L.headD 0) hAligned
  obtain ⟨ha9,hD1r⟩ :=
    seven_one_aligned_zero a (exitCarry D1.reverse 0) ha hrD hAlignedHead
  have hDfull : D=9::D1 := by simpa only [ha9] using hDshape
  have hRfull : R=0::V := by simpa only [hg0] using hRshape
  have hVword : V=aligned D1 1 0 := by
    simpa only [aligned_cons,List.tail_cons,ha9,Nat.reduceAdd,Nat.reduceDiv]
      using (congrArg List.tail hAligned).symm
  have hRr : exitCarry R.reverse 0=0 := by
    simpa only [hRshape,List.reverse_cons,exit_append,exitCarry] using hq
  have hCells := List.cons.inj
    ((phase38_scan_cons 0 V 0 (1+exitCarry R.reverse 0)).symm.trans
      (by simpa only [hRfull] using hMap))
  have hrem : (0+exitCarry V.reverse 0)%10=exitCarry V.reverse 0 := by
    simpa only [Nat.zero_add] using
      (Nat.mod_eq_of_lt (by omega : exitCarry V.reverse 0<10))
  have hTail : W=phase38Scan V 0 (exitCarry V.reverse 0) := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv,hrem] using hCells.2.symm
  exact ⟨hRword,hMap,D1,V,hDfull,hRfull,hD1,hV,hD1r,hVword,hRr,hTail⟩

theorem phase39_seven_one_actual_ten_next_nine
    (Q : Nat → List Nat) (W : List Nat)
    (hKeep : SevenEarlierActualTrace Q 1 W)
    (hA10 : (Q 37).tail.tail.tail.tail.tail.headD 0=10) :
    SevenEarlierActualTrace Q 1 W ∧
    ∃ (D1 A : List Nat), bounded D1 ∧ bounded A ∧
      Q 37=8::6::6::8::7::10::9::D1 ∧
      Q 38=(12::12::16::15::1::0::A)++[8] ∧
      exitCarry D1.reverse 0=1 ∧ A=aligned D1 1 0 ∧
      W=phase38Scan A 0 (exitCarry A.reverse 0) := by
  refine ⟨hKeep,?_⟩
  obtain ⟨hCoupled,d,c,a,b,D,R,T,S,hQ37,hQ38,hQ39,hU,hT,hS,hD,hR,
    hTf,hTr,hTfull,hSfull,hSword,hKeep36,hKeep38,hFour,hDne,hRne,
    hRword,hUpper,hThree,hcut⟩ := hKeep
  have ha10 : a=10 := by
    simpa only [hQ37,hTfull,List.tail_cons,List.headD_cons] using hA10
  have hTenRow : d=7 ∧ c=15 ∧ a=10 ∧ b=1 ∧ exitCarry D.reverse 0=1 := by
    rcases hThree with h0 | h5 | h10
    · have hbad := h0.2.2.1
      omega
    · have hbad := h5.2.2.1
      omega
    · exact h10
  obtain ⟨hd7,hc15,hSavedA10,hb1,hDr⟩ := hTenRow
  have hRword1 : R=aligned D 1 0 := by
    simpa only [ha10,Nat.reduceDiv] using hRword
  have hrR : exitCarry R.reverse 0≤1 := exit_bound R.reverse 0 (by decide)
    (fun x hx => hR x (List.mem_reverse.mp hx))
  have hpad : (1+exitCarry R.reverse 0)%10=1+exitCarry R.reverse 0 :=
    Nat.mod_eq_of_lt (by omega)
  have hMap : phase38Scan R 0 (1+exitCarry R.reverse 0)=1::W := by
    simpa only [hb1,Nat.reduceDiv,hpad] using hcut.symm
  obtain ⟨hSavedWord,hSavedMap,D1,A,hDshape,hRshape,hD1,hA,
    hD1r,hAword,hRr,hRest⟩ :=
    phase38_one_one_high_reverse_sources D R W hD hDne hR hRne hRword1 hMap
  have h37final : Q 37=8::6::6::8::7::10::9::D1 := by
    simpa only [hTfull,hd7,ha10,hDshape] using hQ37
  have h38final : Q 38=(12::12::16::15::1::0::A)++[8] := by
    simpa only [hSfull,hc15,hb1,hRshape] using hQ38
  exact ⟨D1,A,hD1,hA,h37final,h38final,hD1r,hAword,hRest⟩

theorem phase39_seven_one_actual_three_prefixes
    (Q : Nat → List Nat) (W : List Nat)
    (hKeep : SevenEarlierActualTrace Q 1 W) :
    SevenEarlierActualTrace Q 1 W ∧
      ((Q 37).take 7=[8,6,6,8,3,0,10] ∨
       (Q 37).take 7=[8,6,6,8,3,5,4] ∨
       (Q 37).take 7=[8,6,6,8,7,10,9]) := by
  refine ⟨hKeep,?_⟩
  have hRows :
      (Q 37).tail.tail.tail.tail.tail.headD 0=0 ∨
      (Q 37).tail.tail.tail.tail.tail.headD 0=5 ∨
      (Q 37).tail.tail.tail.tail.tail.headD 0=10 := by
    obtain ⟨hCoupled,d,c,a,b,D,R,T,S,hQ37,hQ38,hQ39,hU,hT,hS,hD,hR,
      hTf,hTr,hTfull,hSfull,hSword,hKeep36,hKeep38,hFour,hDne,hRne,
      hRword,hUpper,hThree,hcut⟩ := hKeep
    have hActual : (Q 37).tail.tail.tail.tail.tail.headD 0=a := by
      simp only [hQ37,hTfull,List.tail_cons,List.headD_cons]
    rcases hThree with h0 | h5 | h10
    · exact Or.inl (hActual.trans h0.2.2.1)
    · exact Or.inr (Or.inl (hActual.trans h5.2.2.1))
    · exact Or.inr (Or.inr (hActual.trans h10.2.2.1))
  rcases hRows with h0 | h5 | h10
  · have hZero := phase39_seven_one_earlier_zero_sources Q W hKeep
    obtain ⟨z,m,b,B,M,C,H,E,F,D1,V,hFour,hOpen,h33,h34,h35,h36,h37,hRest⟩ :=
      hZero.2 h0
    exact Or.inl (congrArg (List.take 7) h37)
  · obtain ⟨hSaved,D1,A,hD1,hA,h37,hRest⟩ :=
      phase39_seven_one_actual_five_next_four Q W hKeep h5
    exact Or.inr (Or.inl (congrArg (List.take 7) h37))
  · obtain ⟨hSaved,D1,A,hD1,hA,h37,hRest⟩ :=
      phase39_seven_one_actual_ten_next_nine Q W hKeep h10
    exact Or.inr (Or.inr (congrArg (List.take 7) h37))

#print axioms phase38_one_low_reverse_sources
#print axioms phase39_seven_one_actual_five_next_four
#print axioms phase38_one_one_high_reverse_sources
#print axioms phase39_seven_one_actual_ten_next_nine
#print axioms phase39_seven_one_actual_three_prefixes

end PhaseThirtySixThirtyEightTenThirteenSevenOneSources
end UniformCapLeftTailDynamics

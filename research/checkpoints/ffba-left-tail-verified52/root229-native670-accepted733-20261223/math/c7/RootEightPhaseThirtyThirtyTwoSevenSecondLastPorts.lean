import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThirtyTwoSevenSecondNextTerminal
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenFifteenSources
import Lean.PrivateName

/-! A further terminal restriction on the same c7 P/V residual words.
The complete old trace, its K/H/P1 witnesses, and both r cases remain.
Only existing terminal and isolated cell inverses are reused.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting PhaseThirtyThreeTwelvePreimage
open PhaseThirtyThirtyTwoSevenSecondTailSources
open PhaseThirtyThirtyTwoSevenSecondNextTerminal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "c7_last_eight_zero" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion.aligned_eight_reverse_zero_inverse))
macro "c7_last_seventeen_zero" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenFifteenSources
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenFifteenSources.aligned_seventeen_zero))

namespace PhaseThirtyThirtyTwoSevenSecondLastPorts

theorem c7_phase32_terminal_equation (M B : List Nat) (m : Nat)
    (hMap : phase32AfterSecond (M++[m]) 9 0=B++[16]) :
    8+exitCarry (M++[m]) 0+m%10=16 := by
  have hh := congrArg (fun X : List Nat => X.getLastD 0) hMap
  simpa only [phase32AfterSecond,c7_next34_full_zip_last,Nat.add_zero,
    List.getLastD_concat] using hh

abbrev C7SamePTerminalRows (P V : List Nat) : Prop :=
  (∃ A, bounded A ∧ P=A++[4] ∧ exitCarry A 1=0 ∧
    V=aligned A 1 0++[8] ∧ exitCarry V 0=0) ∨
  (∃ A, bounded A ∧ P=A++[8] ∧ exitCarry A 1=1 ∧
    V=aligned A 1 0++[17] ∧ exitCarry V 0=1)

theorem c7_same_P_terminal_sources
    (P V B : List Nat) (hP : bounded P) (hV : bounded V)
    (hPne : P≠[]) (hPf : exitCarry P 1=0)
    (hVword : V=aligned P 1 0)
    (hMap : phase32AfterSecond V 9 0=B++[16]) :
    V=aligned P 1 0 ∧ phase32AfterSecond V 9 0=B++[16] ∧
      C7SamePTerminalRows P V := by
  refine ⟨hVword,hMap,?_⟩
  obtain ⟨A,a,hPa⟩ := c7_next34_split_last P hPne
  have hA : bounded A := by
    intro x hx
    apply hP x
    rw [hPa]
    exact List.mem_append.mpr (Or.inl hx)
  let p := exitCarry A 1
  have hp : p≤1 := exit_bound A 1 (by decide) hA
  have hPort : (a+p)/10=0 := by
    simpa only [hPa,exit_append,exitCarry,p] using hPf
  let m := (a+p)%10+a%10
  let M := aligned A 1 (a/10)
  have hVsplit : V=M++[m] := by
    rw [hVword,hPa,aligned_append]
    rfl
  have hM : bounded M := by
    intro x hx
    apply hV x
    rw [hVsplit]
    exact List.mem_append.mpr (Or.inl hx)
  have hm : m≤18 := by
    apply hV m
    rw [hVsplit]
    exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))
  let q := exitCarry M 0
  have hq : q≤1 := exit_bound M 0 (by decide) hM
  have hLast := c7_phase32_terminal_equation M B m
    (by simpa only [hVsplit] using hMap)
  have hScalar : 8+(m+q)/10+m%10=16 := by
    simpa only [exit_append,exitCarry,q] using hLast
  have hSum : (m+q)/10+m%10=8 := by
    apply Nat.add_left_cancel (n:=8)
    simpa only [Nat.add_assoc] using hScalar
  have hState : (m+0)%10+(m+q)/10=8+0 := by
    simpa only [Nat.add_zero] using
      (Nat.add_comm (m%10) ((m+q)/10)).trans hSum
  obtain ⟨hChoices,hQuot⟩ :=
    c7_tail_state_eight m q 0 8 hm hq (by decide)
      (Or.inr (Or.inr rfl)) hState
  have hVf : exitCarry V 0=m/10 := by
    calc
      exitCarry V 0=(m+q)/10 := by rw [hVsplit,exit_append]; rfl
      _=m/10 := hQuot
  rcases hChoices with hm8 | hm17
  · have hCell : a%10+(a+p)%10=8 :=
      (Nat.add_comm (a%10) ((a+p)%10)).trans hm8
    obtain ⟨ha4,hp0⟩ := c7_last_eight_zero a p hp hPort hCell
    refine Or.inl ⟨A,hA,?_,hp0,?_,?_⟩
    · simpa only [ha4] using hPa
    · simpa only [M,ha4,hm8,Nat.reduceDiv] using hVsplit
    · simpa only [hm8,Nat.reduceDiv] using hVf
  · have hCell : a%10+(a+p)%10=17 :=
      (Nat.add_comm (a%10) ((a+p)%10)).trans hm17
    obtain ⟨ha8,hp1⟩ := c7_last_seventeen_zero a p hp hPort hCell
    refine Or.inr ⟨A,hA,?_,hp1,?_,?_⟩
    · simpa only [ha8] using hPa
    · simpa only [M,ha8,hm17,Nat.reduceAdd,Nat.reduceDiv] using hVsplit
    · simpa only [hm17,Nat.reduceAdd,Nat.reduceDiv] using hVf

abbrev C7SecondLastPortsTrace (Q : Nat → List Nat) (B : List Nat) : Prop :=
  C7SecondNextTerminalTrace Q B ∧
  ∃ P V, bounded P ∧ bounded V ∧ P≠[] ∧
    Q 31=4::5::9::9::4::7::10::14::P ∧
    Q 32=8::10::18::18::8::15::1::9::V ∧
    exitCarry P.reverse 0=0 ∧ exitCarry P 1=0 ∧
    V=aligned P 1 0 ∧ exitCarry V.reverse 0=1 ∧
    phase32AfterSecond V 9 0=B++[16] ∧ C7SamePTerminalRows P V

theorem returning_phase31_c7_same_last_ports
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (B : List Nat)
    (h33 : Q 33=12::9::10::18::17::14::7::11::B) :
    C7SecondLastPortsTrace Q B := by
  have hKeep : C7SecondNextTerminalTrace Q B :=
    returning_phase31_c7_next34_terminal_sources Q h B h33
  obtain ⟨hOld,P,V,T,U,S,L,K,hP,hV,hT,hU,hS,hL,hK,hD,hPne,hSne,hLne,
    h31,h32,h29,h30,hPr,hPf,hVword,hVr,hVcut,hTf,hTr,hUword,h28,hScan,
    hTshape,hUshape,hSf,hSr,hLword,hSmallScan,hKr,hKcut,hShape⟩ := hKeep.1
  have hNew := (c7_same_P_terminal_sources P V B hP hV hPne hPf hVword hVcut).2.2
  exact ⟨hKeep,P,V,hP,hV,hPne,h31,h32,hPr,hPf,hVword,hVr,hVcut,hNew⟩

#print axioms c7_phase32_terminal_equation
#print axioms c7_same_P_terminal_sources
#print axioms returning_phase31_c7_same_last_ports
end PhaseThirtyThirtyTwoSevenSecondLastPorts
end UniformCapLeftTailDynamics

import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThirtyTwoSevenSecondLastPorts
import P196.UniformCapLeftTailDynamics.ShiftedZeroPrefix
import Init.Data.List.Nat.TakeDrop

/-! A reflected port on the same c7 B.
The entire phase32 word is first identified with the accepted shifted-zero
word. The old actual trace, including K/H/P1 and both r cases, is retained.
This is a necessary port restriction, not an exclusion of the r=1 case.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting PhaseThirtyThreeTwelvePreimage
open PhaseThirtyThirtyTwoSevenSecondLastPorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtyThirtyTwoSevenSecondReversePort

theorem c7_phase32_reverse_shifted_word (V : List Nat)
    (hVr : exitCarry V.reverse 0=1) :
    (phase32AfterSecond V 9 0).reverse=
      ShiftedZeroPrefix.word V.reverse (8+exitCarry V 0) := by
  have hlen : (digits V 0++[8+exitCarry V 0]).length=
      (0::(digits V.reverse 0).reverse).length := by
    simp only [List.length_append,List.length_cons,List.length_nil,
      digits_length,List.length_reverse]
  unfold phase32AfterSecond ShiftedZeroPrefix.word
  rw [hVr]
  simp only [Nat.reduceAdd,Nat.reduceMod,List.reverse_reverse]
  rw [List.reverse_zipWith hlen]
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.reverse_reverse,List.singleton_append]
  exact List.zipWith_comm_of_comm Nat.add_comm

theorem c7_phase32_same_B_reverse_port
    (V B : List Nat) (hV : bounded V) (hB : bounded B)
    (hVr : exitCarry V.reverse 0=1)
    (hMap : phase32AfterSecond V 9 0=B++[16]) :
    (B++[16]).reverse=
      ShiftedZeroPrefix.word V.reverse (8+exitCarry V 0) ∧
    exitCarry B.reverse 1=0 := by
  have hWord : (B++[16]).reverse=
      ShiftedZeroPrefix.word V.reverse (8+exitCarry V 0) :=
    (congrArg List.reverse hMap).symm.trans
      (c7_phase32_reverse_shifted_word V hVr)
  have hBound : bounded
      (ShiftedZeroPrefix.word V.reverse (8+exitCarry V 0)) := by
    intro x hx
    rw [← hWord] at hx
    rcases List.mem_append.mp (List.mem_reverse.mp hx) with hxB | hx16
    · exact hB x hxB
    · have hxEq : x=16 := List.mem_singleton.mp hx16
      subst x
      decide
  have hZero := ShiftedZeroPrefix.source_one_target_zero
    V.reverse (8+exitCarry V 0)
    (fun x hx => hV x (List.mem_reverse.mp hx)) hVr hBound
  rw [← hWord] at hZero
  refine ⟨hWord,?_⟩
  simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.singleton_append,exitCarry,
    Nat.reduceAdd,Nat.reduceDiv] using hZero

abbrev C7SecondReversePortTrace (Q : Nat → List Nat) (B : List Nat) : Prop :=
  C7SecondLastPortsTrace Q B ∧ exitCarry B.reverse 1=0

theorem returning_phase31_c7_same_B_reverse_port
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (B : List Nat)
    (h33 : Q 33=12::9::10::18::17::14::7::11::B) :
    C7SecondReversePortTrace Q B := by
  have hKeep : C7SecondLastPortsTrace Q B :=
    returning_phase31_c7_same_last_ports Q h B h33
  obtain ⟨P,V,hP,hV,hPne,h31,h32,hPr,hPf,hVword,hVr,hVcut,hRows⟩ :=
    hKeep.2
  obtain ⟨T,hQt,hT,hTr,hTf,hTerminal⟩ := hKeep.1.2.1
  have hTword : T=9::10::18::17::14::7::11::B :=
    (List.cons.inj (hQt.symm.trans h33)).2
  have hB : bounded B := by
    intro x hx
    apply hT x
    rw [hTword]
    simp only [List.mem_cons]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hx))))))
  exact ⟨hKeep,(c7_phase32_same_B_reverse_port V B hV hB hVr hVcut).2⟩

#print axioms c7_phase32_reverse_shifted_word
#print axioms c7_phase32_same_B_reverse_port
#print axioms returning_phase31_c7_same_B_reverse_port
end PhaseThirtyThirtyTwoSevenSecondReversePort
end UniformCapLeftTailDynamics

import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThirtyTwoSevenSecondReversePort

/-! Correlated ports on the actual C in the c7 terminal12/16 alternatives.
The whole old physical trace, K/H/P1 and both r cases remain.
No new scalar classifier or r-case exclusion is asserted.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseThirtyThirtyTwoSevenSecondNextTerminal
open PhaseThirtyThirtyTwoSevenSecondReversePort
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtyThirtyTwoSevenSecondTerminalPair

theorem c7_terminal_reverse_one_transport
    (B C : List Nat) (a : Nat) (ha : a=12 ∨ a=16)
    (hB : B=C++[a]) (hBr : exitCarry B.reverse 1=0) :
    exitCarry C.reverse 1=0 := by
  rcases ha with rfl | rfl <;>
    simpa only [hB,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,exitCarry,
      Nat.reduceAdd,Nat.reduceDiv] using hBr

abbrev C7SameCTwoPortsRows (Q : Nat → List Nat) (B : List Nat) : Prop :=
  (∃ C u, bounded C ∧ C≠[] ∧ B=C++[12] ∧
    exitCarry C 1=0 ∧ exitCarry C.reverse 1=0 ∧
    Q 34=(5::u::aligned (10::18::17::14::7::11::C) 1 1)++[5] ∧
    exitCarry (Q 34) 1=0) ∨
  (∃ C u, bounded C ∧ C≠[] ∧ B=C++[16] ∧
    exitCarry C 1=1 ∧ exitCarry C.reverse 1=0 ∧
    Q 34=(5::u::aligned (10::18::17::14::7::11::C) 1 1)++[14] ∧
    exitCarry (Q 34) 1=1)

theorem c7_same_C_two_ports
    (Q : Nat → List Nat) (B : List Nat)
    (hRows : C7SameBTerminalRows Q B) (hBr : exitCarry B.reverse 1=0) :
    C7SameCTwoPortsRows Q B := by
  rcases hRows with ⟨C,u,hC,hB,hCf,h34,h34f⟩ | ⟨C,u,hC,hB,hCf,h34,h34f⟩
  · have hCr := c7_terminal_reverse_one_transport B C 12 (Or.inl rfl) hB hBr
    have hCne : C≠[] := by
      intro hNil
      have hbad : (1:Nat)=0 := by
        simpa only [hNil,List.reverse_nil,exitCarry] using hCr
      cases hbad
    exact Or.inl ⟨C,u,hC,hCne,hB,hCf,hCr,h34,h34f⟩
  · have hCr := c7_terminal_reverse_one_transport B C 16 (Or.inr rfl) hB hBr
    have hCne : C≠[] := by
      intro hNil
      have hbad : (1:Nat)=0 := by
        simpa only [hNil,List.reverse_nil,exitCarry] using hCr
      cases hbad
    exact Or.inr ⟨C,u,hC,hCne,hB,hCf,hCr,h34,h34f⟩

abbrev C7SecondTerminalPairTrace (Q : Nat → List Nat) (B : List Nat) : Prop :=
  C7SecondReversePortTrace Q B ∧ C7SameCTwoPortsRows Q B

theorem returning_phase31_c7_same_C_two_ports
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (B : List Nat)
    (h33 : Q 33=12::9::10::18::17::14::7::11::B) :
    C7SecondTerminalPairTrace Q B := by
  have hKeep : C7SecondReversePortTrace Q B :=
    returning_phase31_c7_same_B_reverse_port Q h B h33
  exact ⟨hKeep,c7_same_C_two_ports Q B hKeep.1.1.2.2 hKeep.2⟩

#print axioms c7_terminal_reverse_one_transport
#print axioms c7_same_C_two_ports
#print axioms returning_phase31_c7_same_C_two_ports
end PhaseThirtyThirtyTwoSevenSecondTerminalPair
end UniformCapLeftTailDynamics

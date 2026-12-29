import P196.UniformCapLeftTailDynamics.RootEightFullPaddedPrefixMembership
import Init.Data.List.Nat.TakeDrop

/-! Exact suffix carry identities for the backward physical words.
The phase7 residual keeps terminal4 only at a strict prefix.
The full-prefix empty residual has inlet0 exit0 and inlet1 exit1.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace BackwardResidualCarryCompatibility

theorem terminal_ten_thirteen_reverse_one (W : List Nat) :
    exitCarry (W++[10,13]).reverse 1=exitCarry W.reverse 1 := by
  calc
    exitCarry (W++[10,13]).reverse 1 =
        exitCarry W.reverse (exitCarry ([10,13] : List Nat).reverse 1) := by
      rw [List.reverse_append,exit_append]
    _ = exitCarry W.reverse 1 := rfl

theorem terminal_sixteen_sixteen_reverse_one (W : List Nat) :
    exitCarry (W++[16,16]).reverse 1=exitCarry W.reverse 1 := by
  calc
    exitCarry (W++[16,16]).reverse 1 =
        exitCarry W.reverse (exitCarry ([16,16] : List Nat).reverse 1) := by
      rw [List.reverse_append,exit_append]
    _ = exitCarry W.reverse 1 := rfl

theorem terminal_ten_reverse_one (W : List Nat) :
    exitCarry (W++[10]).reverse 1=exitCarry W.reverse 1 := by
  calc
    exitCarry (W++[10]).reverse 1 =
        exitCarry W.reverse (exitCarry ([10] : List Nat).reverse 1) := by
      rw [List.reverse_append,exit_append]
    _ = exitCarry W.reverse 1 := rfl

theorem terminal_four_reverse_ports (W : List Nat) :
    exitCarry (W++[4]).reverse 0=exitCarry W.reverse 0 ∧
    exitCarry (W++[4]).reverse 1=exitCarry W.reverse 0 := by
  constructor
  · calc
      exitCarry (W++[4]).reverse 0 =
          exitCarry W.reverse (exitCarry ([4] : List Nat).reverse 0) := by
        rw [List.reverse_append,exit_append]
      _ = exitCarry W.reverse 0 := rfl
  · calc
      exitCarry (W++[4]).reverse 1 =
          exitCarry W.reverse (exitCarry ([4] : List Nat).reverse 1) := by
        rw [List.reverse_append,exit_append]
      _ = exitCarry W.reverse 0 := rfl

theorem terminal_four_drop_reverse_equal
    (U V : List Nat) (n : Nat) (hV : V=U++[4])
    (hn : n<V.length) :
    exitCarry (V.drop n).reverse 1=exitCarry (V.drop n).reverse 0 := by
  have hLength : V.length=U.length+1 := by
    simp only [hV,List.length_append,List.length_cons,List.length_nil,Nat.zero_add]
  have hnU : n≤U.length := by omega
  have hDrop : V.drop n=U.drop n++[4] := by
    simpa only [hV] using
      (List.drop_append_of_le_length (l₁:=U) (l₂:=[4]) (i:=n) hnU)
  have hPorts := terminal_four_reverse_ports (U.drop n)
  simpa only [hDrop] using hPorts.2.trans hPorts.1.symm

abbrev TerminalFourDropReverseCases (V : List Nat) (n : Nat) : Prop :=
  (n<V.length ∧
    exitCarry (V.drop n++[10]).reverse 1=exitCarry (V.drop n).reverse 0) ∨
  (n=V.length ∧ V.drop n=[] ∧
    exitCarry (V.drop n).reverse 0=0 ∧
    exitCarry (V.drop n++[10]).reverse 1=1)

theorem terminal_four_drop_reverse_cases
    (U V : List Nat) (n : Nat) (hV : V=U++[4])
    (hn : n≤V.length) : TerminalFourDropReverseCases V n := by
  have hSuffix := terminal_ten_reverse_one (V.drop n)
  by_cases hStrict : n<V.length
  · exact Or.inl ⟨hStrict,
      hSuffix.trans (terminal_four_drop_reverse_equal U V n hV hStrict)⟩
  · have hFull : n=V.length := by omega
    have hEmpty : V.drop n=[] := by
      simpa only [hFull] using (List.drop_length (l:=V))
    have hZero : exitCarry (V.drop n).reverse 0=0 := by
      simp only [hEmpty,List.reverse_nil,exitCarry]
    have hOne : exitCarry (V.drop n).reverse 1=1 := by
      simp only [hEmpty,List.reverse_nil,exitCarry]
    exact Or.inr ⟨hFull,hEmpty,hZero,hSuffix.trans hOne⟩

#print axioms UniformCapLeftTailDynamics.BackwardResidualCarryCompatibility.terminal_ten_thirteen_reverse_one
#print axioms UniformCapLeftTailDynamics.BackwardResidualCarryCompatibility.terminal_sixteen_sixteen_reverse_one
#print axioms UniformCapLeftTailDynamics.BackwardResidualCarryCompatibility.terminal_ten_reverse_one
#print axioms UniformCapLeftTailDynamics.BackwardResidualCarryCompatibility.terminal_four_reverse_ports
#print axioms UniformCapLeftTailDynamics.BackwardResidualCarryCompatibility.terminal_four_drop_reverse_equal
#print axioms UniformCapLeftTailDynamics.BackwardResidualCarryCompatibility.terminal_four_drop_reverse_cases
end BackwardResidualCarryCompatibility
end UniformCapLeftTailDynamics

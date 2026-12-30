import P196.UniformCapLeftTailDynamics.RootEightTerminalSixteenDeficitStep

/-! The literal trailing10 excludes a state10 word whose source reverse0
carry is zero. Every nonempty cell is forced to9, with the same zero port;
finite induction reaches the retained10 boundary.
The deficit-step import remains pending frozen737.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling TerminalSixteenDeficitStep
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace TerminalTenAppendedTenReverseZero

theorem terminal16_ten_appended_ten_reverse_zero_impossible
    (X : List Nat)
    (hState : Terminal16State (X++[10]) 10)
    (hReverse : exitCarry X.reverse 0=0) :
    False := by
  revert hState hReverse
  induction X with
  | nil =>
    intro hState hReverse
    have hEmpty : Terminal16State ([] : List Nat) 0 :=
      terminal16_normal_step [] 10 10
        (by simpa only [List.nil_append] using hState)
        (by decide) (by decide)
    have hUpper := (terminal16_head_bounds ([] : List Nat) 0 hEmpty).2
    have hBad : (16:Nat)≤10 := by
      simpa only [List.nil_append,List.headD_cons,Nat.reduceAdd] using hUpper
    omega
  | cons x X ih =>
    intro hState hReverse
    have hLower : 10≤x+1 := by
      have hh := (terminal16_head_bounds ((x::X)++[10]) 10 hState).1
      simpa only [List.cons_append,List.headD_cons] using hh
    have hSourceCell : (x+exitCarry X.reverse 0)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hReverse
    have hxNine : x=9 := by omega
    have hTailReverse : exitCarry X.reverse 0=0 := by omega
    have hDeficit : Terminal16State ((10-1)::(X++[10])) 10 := by
      simpa only [hxNine,List.cons_append,Nat.reduceSub] using hState
    have hNext : Terminal16State (X++[10]) 10 :=
      terminal16_deficit_step (X++[10]) 10 (by decide) hDeficit
    exact ih hNext hTailReverse

theorem terminal16_deficit_appended_ten_reverse_zero_impossible
    (X : List Nat) (b : Nat) (hb : 0<b)
    (hState : Terminal16State ((b-1)::(X++[10])) b)
    (hReverse : exitCarry X.reverse 0=0) :
    False :=
  terminal16_ten_appended_ten_reverse_zero_impossible X
    (terminal16_deficit_step (X++[10]) b hb hState) hReverse

end TerminalTenAppendedTenReverseZero
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.TerminalTenAppendedTenReverseZero.terminal16_ten_appended_ten_reverse_zero_impossible
#print axioms UniformCapLeftTailDynamics.TerminalTenAppendedTenReverseZero.terminal16_deficit_appended_ten_reverse_zero_impossible

import P196.UniformCapLeftTailDynamics.RootEightTerminalSixteenPrefixBounds
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourHighSevenSixCellRows

/-! Exact six-cell classification for the SAME phase20/22/24 prefix.
The finite obligations use the existing six-cell inverse lists only.
The terminal-prefix filter is justified for an arbitrary remaining word.
The exceptional source row remains correlated with its first A6 image.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourHighSevenSixCellRows
open PhaseTwentyTwentyFourSixTenSourcePeeling TerminalSixteenPrefixBounds
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentyTwentyFourHighSevenSixCellTerminalRows

def a16SixFirst : List Nat := [7,10,10,16,12,11]
def a16SixSecond : List Nat := [7,10,10,16,17,8]
def sSixException : List Nat := [13,1,3,9,11,13]

def phase20SixInverse (a : List Nat) : List (List Nat) :=
  prefixPreimages a [13] 1 0 1 0 0 ++
    prefixPreimages a [13] 1 0 1 1 1

theorem high_seven_six_A16_check (e : Nat) (he : e=2 ∨ e=6) :
    (phase24SixPreimages 5 e).all (fun ps =>
      (phase22SevenSixPreimages ps).all (fun a =>
        decide (a.take 4=[7,10,10,16] →
          a=a16SixFirst ∨ a=a16SixSecond)))=true := by
  rcases he with rfl|rfl <;> decide +kernel

theorem high_seven_six_A16_rows
    (e : Nat) (ps a : List Nat) (he : e=2 ∨ e=6)
    (hp : ps∈phase24SixPreimages 5 e)
    (ha : a∈phase22SevenSixPreimages ps)
    (h4 : a.take 4=[7,10,10,16]) :
    a=a16SixFirst ∨ a=a16SixSecond := by
  have hOuter := (List.all_eq_true.mp (high_seven_six_A16_check e he)) ps hp
  have hInner := (List.all_eq_true.mp hOuter) a ha
  exact (of_decide_eq_true hInner) h4

theorem phase20_six_terminal_check
    (a : List Nat) (ha : a=a16SixFirst ∨ a=a16SixSecond) :
    (phase20SixInverse a).all (fun xs =>
      decide (terminal16PrefixPossible xs 3=true →
        xs.take 4=[13,1,8,9] ∨ (a=a16SixFirst ∧ xs=sSixException)))=true := by
  rcases ha with rfl|rfl <;> decide +kernel

theorem phase20_six_terminal_rows
    (a xs V : List Nat) (ha : a=a16SixFirst ∨ a=a16SixSecond)
    (hm : xs∈phase20SixInverse a)
    (hs : Terminal16State (xs++V) 3) :
    xs.take 4=[13,1,8,9] ∨ (a=a16SixFirst ∧ xs=sSixException) := by
  have hOne := (List.all_eq_true.mp (phase20_six_terminal_check a ha)) xs hm
  exact (of_decide_eq_true hOne)
    (terminal16_prefix_possible_of_state xs V 3 hs)

#print axioms high_seven_six_A16_check
#print axioms high_seven_six_A16_rows
#print axioms phase20_six_terminal_check
#print axioms phase20_six_terminal_rows
end PhaseTwentyTwentyFourHighSevenSixCellTerminalRows
end UniformCapLeftTailDynamics

import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Conservative terminal16 checking of a known finite prefix.
The unknown remaining word is arbitrary. Unresolved deficit/excess borders
and exhausted fuel return true; only existing sound state steps reject.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace TerminalSixteenPrefixBounds

def terminal16PrefixCheck : Nat → List Nat → Nat → Bool
  | 0, _, _ => true
  | _+1, [], _ => true
  | fuel+1, y::ys, b =>
    if b≤y+1 ∧ y≤b+10 then
      if b≤y ∧ y≤b+9 then
        terminal16PrefixCheck fuel ys (y-b)
      else
        match ys with
        | [] => true
        | z::zs =>
          if y=b+10 ∧ 1≤z ∧ z≤8 then
            terminal16PrefixCheck fuel zs (z+1)
          else true
    else false

def terminal16PrefixPossible (xs : List Nat) (b : Nat) : Bool :=
  terminal16PrefixCheck xs.length xs b

private theorem terminal16_prefix_check_sound
    (fuel : Nat) (xs V : List Nat) (b : Nat)
    (h : Terminal16State (xs++V) b) :
    terminal16PrefixCheck fuel xs b=true := by
  induction fuel generalizing xs b with
  | zero => rfl
  | succ fuel ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      have hWhole : Terminal16State (y::(ys++V)) b := by
        simpa only [List.cons_append] using h
      have hBounds : b≤y+1 ∧ y≤b+10 := by
        simpa only [List.cons_append,List.headD_cons] using
          terminal16_head_bounds (y::(ys++V)) b hWhole
      by_cases hNormal : b≤y ∧ y≤b+9
      · have hNext : Terminal16State (ys++V) (y-b) :=
          terminal16_normal_step (ys++V) b y hWhole hNormal.1 hNormal.2
        simpa only [terminal16PrefixCheck,if_pos hBounds,if_pos hNormal] using
          ih ys (y-b) hNext
      · cases ys with
        | nil =>
          simp only [terminal16PrefixCheck,if_pos hBounds,if_neg hNormal]
        | cons z zs =>
          by_cases hExcess : y=b+10 ∧ 1≤z ∧ z≤8
          · have hNext : Terminal16State (zs++V) (z+1) :=
              terminal16_excess_low_step (zs++V) b z hExcess.2.1 hExcess.2.2
                (by simpa only [List.cons_append,hExcess.1] using hWhole)
            simpa only [terminal16PrefixCheck,if_pos hBounds,if_neg hNormal,
              if_pos hExcess] using ih zs (z+1) hNext
          · simp only [terminal16PrefixCheck,if_pos hBounds,if_neg hNormal,
              if_neg hExcess]

theorem terminal16_prefix_possible_of_state
    (xs V : List Nat) (b : Nat) (h : Terminal16State (xs++V) b) :
    terminal16PrefixPossible xs b=true :=
  terminal16_prefix_check_sound xs.length xs V b h

#print axioms terminal16_prefix_check_sound
#print axioms terminal16_prefix_possible_of_state
end TerminalSixteenPrefixBounds
end UniformCapLeftTailDynamics

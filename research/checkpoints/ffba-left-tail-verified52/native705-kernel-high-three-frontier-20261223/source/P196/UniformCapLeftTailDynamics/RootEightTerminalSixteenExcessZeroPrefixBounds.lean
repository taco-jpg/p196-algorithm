import P196.UniformCapLeftTailDynamics.RootEightTerminalSixteenExcessZero
import P196.UniformCapLeftTailDynamics.RootEightTerminalSixteenReversePrefixBounds

/-! A conservative successor to the accepted reverse-prefix checker.
Only the excess-low guard is extended from positive digits to0..8.
Unknown suffixes remain arbitrary; the accepted checker is not modified.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseTwentyTwentyFourSixTenSourcePeeling
open TerminalSixteenReversePrefixBounds TerminalSixteenExcessZero
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace TerminalSixteenExcessZeroPrefixBounds

def terminal16ZeroPrefixCheck : Nat → List Nat → Nat → Bool
  | 0, _, _ => true
  | _+1, [], _ => true
  | fuel+1, y::ys, b =>
    if b≤y+1 ∧ y≤b+10 then
      if b≤y ∧ y≤b+9 then
        terminal16ZeroPrefixCheck fuel ys (y-b)
      else
        match ys with
        | [] => true
        | z::zs =>
          if y=b+10 ∧ 0≤z ∧ z≤8 then
            terminal16ZeroPrefixCheck fuel zs (z+1)
          else terminal16ReverseBorderPossible y ys b
    else false

def terminal16ZeroPrefixPossible (xs : List Nat) (b : Nat) : Bool :=
  terminal16ZeroPrefixCheck xs.length xs b

private theorem terminal16_zero_prefix_check_sound
    (fuel : Nat) (xs V : List Nat) (b : Nat)
    (hBound : bounded (xs++V))
    (hstate : Terminal16State (xs++V) b) :
    terminal16ZeroPrefixCheck fuel xs b=true := by
  induction fuel generalizing xs b with
  | zero => rfl
  | succ fuel ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      have hTail : bounded (ys++V) :=
        fun x hx => hBound x (List.mem_cons_of_mem y hx)
      have hWhole : Terminal16State (y::(ys++V)) b := by
        simpa only [List.cons_append] using hstate
      have hBounds : b≤y+1 ∧ y≤b+10 := by
        simpa only [List.cons_append,List.headD_cons] using
          terminal16_head_bounds (y::(ys++V)) b hWhole
      by_cases hNormal : b≤y ∧ y≤b+9
      · have hNext : Terminal16State (ys++V) (y-b) :=
          terminal16_normal_step (ys++V) b y hWhole hNormal.1 hNormal.2
        simpa only [terminal16ZeroPrefixCheck,if_pos hBounds,if_pos hNormal]
          using ih ys (y-b) hTail hNext
      · cases ys with
        | nil =>
          simp only [terminal16ZeroPrefixCheck,if_pos hBounds,if_neg hNormal]
        | cons z zs =>
          by_cases hExcess : y=b+10 ∧ 0≤z ∧ z≤8
          · have hRest : bounded (zs++V) :=
              fun x hx => hTail x (List.mem_cons_of_mem z hx)
            have hNext : Terminal16State (zs++V) (z+1) :=
              terminal16_excess_low_including_zero_step
                (zs++V) b z hExcess.2.2
                (by simpa only [List.cons_append,hExcess.1] using hWhole)
            simpa only [terminal16ZeroPrefixCheck,if_pos hBounds,if_neg hNormal,
              if_pos hExcess] using ih zs (z+1) hRest hNext
          · have hOldExcess : ¬ (y=b+10 ∧ 1≤z ∧ z≤8) := by
              intro hOld
              exact hExcess ⟨hOld.1,by omega,hOld.2.2⟩
            have hAccepted :=
              terminal16_strong_prefix_possible_of_state
                (y::z::zs) V b hBound hstate
            have hBorder : terminal16ReverseBorderPossible y (z::zs) b=true := by
              simpa only [terminal16StrongPrefixPossible,List.length_cons,
                terminal16StrongPrefixCheck,if_pos hBounds,if_neg hNormal,
                if_neg hOldExcess] using hAccepted
            simpa only [terminal16ZeroPrefixCheck,if_pos hBounds,if_neg hNormal,
              if_neg hExcess] using hBorder

/-- Sound for the same arbitrary bounded suffix, including zero borders. -/
theorem terminal16_zero_prefix_possible_of_state
    (xs V : List Nat) (b : Nat)
    (hBound : bounded (xs++V))
    (hstate : Terminal16State (xs++V) b) :
    terminal16ZeroPrefixPossible xs b=true :=
  terminal16_zero_prefix_check_sound xs.length xs V b hBound hstate

/-- The three known cells use one normal step and one exact two-cell step. -/
theorem terminal16_zero_check_six_fourteen_zero
    (fuel : Nat) (xs : List Nat) :
    terminal16ZeroPrefixCheck (fuel+2) ([6,14,0]++xs) 2=
      terminal16ZeroPrefixCheck fuel xs 1 := rfl

#print axioms terminal16_zero_prefix_check_sound
#print axioms terminal16_zero_prefix_possible_of_state
#print axioms terminal16_zero_check_six_fourteen_zero
end TerminalSixteenExcessZeroPrefixBounds
end UniformCapLeftTailDynamics

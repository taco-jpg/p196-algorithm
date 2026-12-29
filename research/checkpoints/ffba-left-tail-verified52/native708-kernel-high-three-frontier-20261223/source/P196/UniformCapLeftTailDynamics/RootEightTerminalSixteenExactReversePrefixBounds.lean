import P196.UniformCapLeftTailDynamics.RootEightTerminalSixteenReversePrefixBounds
import P196.UniformCapLeftTailDynamics.RootEightTerminalSixteenExcessZero

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open TerminalSixteenExcessZero

namespace TerminalSixteenExactReversePrefixBounds

/-- The endpoint belongs to the same arbitrary suffix throughout the checker. -/
theorem exact_suffix_reverse_carry
    (xs V : List Nat) (r : Nat)
    (hr : r=exitCarry V.reverse 1) :
    exitCarry (xs++V).reverse 1=exitCarry xs.reverse r := by
  rw [List.reverse_append,exit_append,←hr]

def terminal16ExactReverseBorderPossible
    (y : Nat) (ys : List Nat) (b r : Nat) : Bool :=
  if y=b+10 ∧ exitCarry ys.reverse r=1 then false
  else if 0<b ∧ y+1=b ∧ exitCarry ys.reverse r=0 then false
  else true

private theorem terminal16_exact_reverse_border_possible_of_state
    (ys V : List Nat) (y b r : Nat)
    (hBound : bounded ((y::ys)++V))
    (hstate : Terminal16State ((y::ys)++V) b)
    (hr : r=exitCarry V.reverse 1) :
    terminal16ExactReverseBorderPossible y ys b r=true := by
  have hTail : bounded (ys++V) :=
    fun x hx => hBound x (List.mem_cons_of_mem y hx)
  by_cases hExcess : y=b+10 ∧ exitCarry ys.reverse r=1
  · have hReverse : exitCarry (ys++V).reverse 1=1 :=
      (exact_suffix_reverse_carry ys V r hr).trans hExcess.2
    have hWhole : Terminal16State ((b+10)::(ys++V)) b := by
      simpa only [List.cons_append,hExcess.1] using hstate
    exact False.elim
      (terminal16_excess_reverse_impossible (ys++V) b hWhole hTail hReverse)
  · by_cases hDeficit : 0<b ∧ y+1=b ∧ exitCarry ys.reverse r=0
    · have hy : y=b-1 := by omega
      have hReverse : exitCarry (ys++V).reverse 1=0 :=
        (exact_suffix_reverse_carry ys V r hr).trans hDeficit.2.2
      have hWhole : Terminal16State ((b-1)::(ys++V)) b := by
        simpa only [List.cons_append,hy] using hstate
      exact False.elim
        (terminal16_deficit_reverse_zero_impossible
          (ys++V) b hDeficit.1 hWhole hReverse)
    · simp only [terminal16ExactReverseBorderPossible,
        if_neg hExcess,if_neg hDeficit]

/--
The endpoint r is unchanged when known cells are removed.
Normal and excess/low steps have the same precedence as the accepted zero checker.
Only an exact excess/deficit border or an impossible head bound returns false.
-/
def terminal16ExactPrefixCheck : Nat → List Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | _+1, [], _, _ => true
  | fuel+1, y::ys, b, r =>
    if b≤y+1 ∧ y≤b+10 then
      if b≤y ∧ y≤b+9 then
        terminal16ExactPrefixCheck fuel ys (y-b) r
      else
        match ys with
        | [] => terminal16ExactReverseBorderPossible y [] b r
        | z::zs =>
          if y=b+10 ∧ 0≤z ∧ z≤8 then
            terminal16ExactPrefixCheck fuel zs (z+1) r
          else terminal16ExactReverseBorderPossible y (z::zs) b r
    else false

def terminal16ExactPrefixPossible (xs : List Nat) (b r : Nat) : Bool :=
  terminal16ExactPrefixCheck xs.length xs b r

/-- Soundness keeps the complete bounded word, the same suffix, and its inlet1. -/
theorem terminal16_exact_prefix_check_sound
    (fuel : Nat) (xs V : List Nat) (b r : Nat)
    (hBound : bounded (xs++V))
    (hstate : Terminal16State (xs++V) b)
    (hr : r=exitCarry V.reverse 1) :
    terminal16ExactPrefixCheck fuel xs b r=true := by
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
        simpa only [terminal16ExactPrefixCheck,if_pos hBounds,if_pos hNormal]
          using ih ys (y-b) hTail hNext
      · cases ys with
        | nil =>
          have hBorder := terminal16_exact_reverse_border_possible_of_state
            [] V y b r hBound hstate hr
          simpa only [terminal16ExactPrefixCheck,if_pos hBounds,if_neg hNormal]
            using hBorder
        | cons z zs =>
          by_cases hExcess : y=b+10 ∧ 0≤z ∧ z≤8
          · have hRest : bounded (zs++V) :=
              fun x hx => hTail x (List.mem_cons_of_mem z hx)
            have hNext : Terminal16State (zs++V) (z+1) :=
              terminal16_excess_low_including_zero_step
                (zs++V) b z hExcess.2.2
                (by simpa only [List.cons_append,hExcess.1] using hWhole)
            simpa only [terminal16ExactPrefixCheck,if_pos hBounds,if_neg hNormal,
              if_pos hExcess] using ih zs (z+1) hRest hNext
          · have hBorder := terminal16_exact_reverse_border_possible_of_state
              (z::zs) V y b r hBound hstate hr
            simpa only [terminal16ExactPrefixCheck,if_pos hBounds,if_neg hNormal,
              if_neg hExcess] using hBorder

theorem terminal16_exact_prefix_possible_of_state
    (xs V : List Nat) (b r : Nat)
    (hBound : bounded (xs++V))
    (hstate : Terminal16State (xs++V) b)
    (hr : r=exitCarry V.reverse 1) :
    terminal16ExactPrefixPossible xs b r=true :=
  terminal16_exact_prefix_check_sound xs.length xs V b r hBound hstate hr

/-- The zero border advances two known cells while retaining the same endpoint. -/
theorem terminal16_exact_check_six_fourteen_zero
    (fuel : Nat) (xs : List Nat) (r : Nat) :
    terminal16ExactPrefixCheck (fuel+2) ([6,14,0]++xs) 2 r=
      terminal16ExactPrefixCheck fuel xs 1 r := rfl

/-- Exact endpoints distinguish the two possible carries through a known nine. -/
theorem terminal16_exact_excess_nine_boundary :
    terminal16ExactPrefixPossible [13,9] 3 1=false ∧
      terminal16ExactPrefixPossible [13,9] 3 0=true := by
  constructor <;> rfl

theorem terminal16_exact_deficit_nine_boundary :
    terminal16ExactPrefixPossible [2,9] 3 0=false ∧
      terminal16ExactPrefixPossible [2,9] 3 1=true := by
  constructor <;> rfl

#print axioms exact_suffix_reverse_carry
#print axioms terminal16_exact_reverse_border_possible_of_state
#print axioms terminal16_exact_prefix_check_sound
#print axioms terminal16_exact_prefix_possible_of_state
#print axioms terminal16_exact_check_six_fourteen_zero
#print axioms terminal16_exact_excess_nine_boundary
#print axioms terminal16_exact_deficit_nine_boundary

end TerminalSixteenExactReversePrefixBounds
end UniformCapLeftTailDynamics

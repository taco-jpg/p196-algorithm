import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Stronger conservative terminal16 checking of a known finite prefix.
The unknown suffix is arbitrary. A leading run of9 in the known remainder
transports its first non9 reverse-carry decision at the true reflected inlet1.
The two rejection rules use the existing excess/deficit obstructions.
No finite enumeration or native evaluator is introduced.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace TerminalSixteenReversePrefixBounds

/-- None preserves an unknown all9 border. -/
def knownPrefixReverse : List Nat → Option Nat
  | [] => none
  | a::xs =>
    if a<9 then some 0
    else if 9<a then some 1
    else knownPrefixReverse xs

private theorem reverse_cell_bounds
    (a q : Nat) (ha : a≤18) (hq : q≤1) :
    (a<9 → (a+q)/10=0) ∧
      (9<a → (a+q)/10=1) ∧
      (a=9 → (a+q)/10=q) := by
  refine ⟨?_,?_,?_⟩
  · intro h
    omega
  · intro h
    omega
  · intro h
    subst a
    omega

/-- The complete unknown suffix remains in the reverse-carry word. -/
theorem known_prefix_reverse_sound
    (xs V : List Nat) (r : Nat)
    (hBound : bounded (xs++V))
    (hKnown : knownPrefixReverse xs=some r) :
    exitCarry (xs++V).reverse 1=r ∧ r≤1 := by
  induction xs generalizing r with
  | nil => cases hKnown
  | cons a xs ih =>
    have ha : a≤18 := hBound a List.mem_cons_self
    have hTail : bounded (xs++V) :=
      fun x hx => hBound x (List.mem_cons_of_mem a hx)
    have hq : exitCarry (xs++V).reverse 1≤1 :=
      exit_bound (xs++V).reverse 1 (by decide)
        (fun x hx => hTail x (List.mem_reverse.mp hx))
    have hCarry :
        exitCarry ((a::xs)++V).reverse 1=
          (a+exitCarry (xs++V).reverse 1)/10 := by
      simp only [List.cons_append,List.reverse_cons,exit_append,exitCarry]
    have hCell := reverse_cell_bounds a
      (exitCarry (xs++V).reverse 1) ha hq
    by_cases hLow : a<9
    · have he : (some 0 : Option Nat)=some r := by
        simpa only [knownPrefixReverse,if_pos hLow] using hKnown
      have hr : r=0 := (Option.some.inj he).symm
      subst r
      exact ⟨hCarry.trans (hCell.1 hLow),by decide⟩
    · by_cases hHigh : 9<a
      · have he : (some 1 : Option Nat)=some r := by
          simpa only [knownPrefixReverse,if_neg hLow,if_pos hHigh] using hKnown
        have hr : r=1 := (Option.some.inj he).symm
        subst r
        exact ⟨hCarry.trans (hCell.2.1 hHigh),by decide⟩
      · have hNine : a=9 := by omega
        have hNext : knownPrefixReverse xs=some r := by
          simpa only [knownPrefixReverse,if_neg hLow,if_neg hHigh] using hKnown
        have hRest := ih r hTail hNext
        exact ⟨hCarry.trans ((hCell.2.2 hNine).trans hRest.1),hRest.2⟩

def terminal16ReverseBorderPossible (y : Nat) (ys : List Nat) (b : Nat) : Bool :=
  if y=b+10 ∧ knownPrefixReverse ys=some 1 then false
  else if 0<b ∧ y+1=b ∧ knownPrefixReverse ys=some 0 then false
  else true

private theorem reverse_border_possible_of_state
    (ys V : List Nat) (y b : Nat)
    (hBound : bounded ((y::ys)++V))
    (hstate : Terminal16State ((y::ys)++V) b) :
    terminal16ReverseBorderPossible y ys b=true := by
  have hTail : bounded (ys++V) :=
    fun x hx => hBound x (List.mem_cons_of_mem y hx)
  by_cases hExcess : y=b+10 ∧ knownPrefixReverse ys=some 1
  · have hReverse : exitCarry (ys++V).reverse 1=1 :=
      (known_prefix_reverse_sound ys V 1 hTail hExcess.2).1
    have hWhole : Terminal16State ((b+10)::(ys++V)) b := by
      simpa only [List.cons_append,hExcess.1] using hstate
    exact False.elim
      (terminal16_excess_reverse_impossible (ys++V) b hWhole hTail hReverse)
  · by_cases hDeficit : 0<b ∧ y+1=b ∧ knownPrefixReverse ys=some 0
    · have hy : y=b-1 := by omega
      have hReverse : exitCarry (ys++V).reverse 1=0 :=
        (known_prefix_reverse_sound ys V 0 hTail hDeficit.2.2).1
      have hWhole : Terminal16State ((b-1)::(ys++V)) b := by
        simpa only [List.cons_append,hy] using hstate
      exact False.elim
        (terminal16_deficit_reverse_zero_impossible
          (ys++V) b hDeficit.1 hWhole hReverse)
    · simp only [terminal16ReverseBorderPossible,if_neg hExcess,if_neg hDeficit]

def terminal16StrongPrefixCheck : Nat → List Nat → Nat → Bool
  | 0, _, _ => true
  | _+1, [], _ => true
  | fuel+1, y::ys, b =>
    if b≤y+1 ∧ y≤b+10 then
      if b≤y ∧ y≤b+9 then
        terminal16StrongPrefixCheck fuel ys (y-b)
      else
        match ys with
        | [] => true
        | z::zs =>
          if y=b+10 ∧ 1≤z ∧ z≤8 then
            terminal16StrongPrefixCheck fuel zs (z+1)
          else terminal16ReverseBorderPossible y ys b
    else false

def terminal16StrongPrefixPossible (xs : List Nat) (b : Nat) : Bool :=
  terminal16StrongPrefixCheck xs.length xs b

private theorem terminal16_strong_prefix_check_sound
    (fuel : Nat) (xs V : List Nat) (b : Nat)
    (hBound : bounded (xs++V))
    (hstate : Terminal16State (xs++V) b) :
    terminal16StrongPrefixCheck fuel xs b=true := by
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
        simpa only [terminal16StrongPrefixCheck,if_pos hBounds,if_pos hNormal]
          using ih ys (y-b) hTail hNext
      · cases ys with
        | nil =>
          simp only [terminal16StrongPrefixCheck,if_pos hBounds,if_neg hNormal]
        | cons z zs =>
          by_cases hExcess : y=b+10 ∧ 1≤z ∧ z≤8
          · have hRest : bounded (zs++V) :=
              fun x hx => hTail x (List.mem_cons_of_mem z hx)
            have hNext : Terminal16State (zs++V) (z+1) :=
              terminal16_excess_low_step (zs++V) b z hExcess.2.1 hExcess.2.2
                (by simpa only [List.cons_append,hExcess.1] using hWhole)
            simpa only [terminal16StrongPrefixCheck,if_pos hBounds,if_neg hNormal,
              if_pos hExcess] using ih zs (z+1) hRest hNext
          · have hBorder := reverse_border_possible_of_state
              (z::zs) V y b hBound hstate
            simpa only [terminal16StrongPrefixCheck,if_pos hBounds,if_neg hNormal,
              if_neg hExcess] using hBorder

/-- Sound for every bounded complete suffix, without an actual-orbit premise. -/
theorem terminal16_strong_prefix_possible_of_state
    (xs V : List Nat) (b : Nat)
    (hBound : bounded (xs++V))
    (hstate : Terminal16State (xs++V) b) :
    terminal16StrongPrefixPossible xs b=true :=
  terminal16_strong_prefix_check_sound xs.length xs V b hBound hstate

#print axioms reverse_cell_bounds
#print axioms known_prefix_reverse_sound
#print axioms reverse_border_possible_of_state
#print axioms terminal16_strong_prefix_check_sound
#print axioms terminal16_strong_prefix_possible_of_state
end TerminalSixteenReversePrefixBounds
end UniformCapLeftTailDynamics

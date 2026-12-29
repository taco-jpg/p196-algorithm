import P196.UniformCapLeftTailDynamics.RootEightTerminalSixteenExactReversePrefixBounds

/-! Local equations for the accepted exact-endpoint prefix checker.
Fuel beyond the known word length is irrelevant. Every equation retains
the same endpoint inlet. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation TerminalSixteenExactReversePrefixBounds
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace TerminalSixteenExactPrefixSteps

theorem exact_prefix_check_fuel_stable
    (fuel fuel' : Nat) (xs : List Nat) (b r : Nat)
    (h : xs.length≤fuel) (h' : xs.length≤fuel') :
    terminal16ExactPrefixCheck fuel xs b r=
      terminal16ExactPrefixCheck fuel' xs b r := by
  induction fuel generalizing fuel' xs b with
  | zero =>
    cases xs with
    | nil => cases fuel' <;> rfl
    | cons a ys =>
      simp only [List.length_cons] at h
      omega
  | succ fuel ih =>
    cases fuel' with
    | zero =>
      cases xs with
      | nil => rfl
      | cons a ys =>
        simp only [List.length_cons] at h'
        omega
    | succ other =>
      cases xs with
      | nil => rfl
      | cons a ys =>
        simp only [List.length_cons] at h h'
        have hys : ys.length≤fuel := by omega
        have hys' : ys.length≤other := by omega
        by_cases hBounds : b≤a+1 ∧ a≤b+10
        · by_cases hNormal : b≤a ∧ a≤b+9
          · simpa only [terminal16ExactPrefixCheck,
              if_pos hBounds,if_pos hNormal] using
              ih (fuel' := other) (xs := ys) (b := a-b) hys hys'
          · cases ys with
            | nil =>
              simp only [terminal16ExactPrefixCheck,
                if_pos hBounds,if_neg hNormal]
            | cons z zs =>
              by_cases hLow : a=b+10 ∧ 0≤z ∧ z≤8
              · have hzs : zs.length≤fuel := by
                  simp only [List.length_cons] at hys
                  omega
                have hzs' : zs.length≤other := by
                  simp only [List.length_cons] at hys'
                  omega
                simpa only [terminal16ExactPrefixCheck,
                  if_pos hBounds,if_neg hNormal,if_pos hLow] using
                  ih (fuel' := other) (xs := zs) (b := z+1) hzs hzs'
              · simp only [terminal16ExactPrefixCheck,
                  if_pos hBounds,if_neg hNormal,if_neg hLow]
        · simp only [terminal16ExactPrefixCheck,if_neg hBounds]

theorem exact_prefix_check_eq_possible
    (fuel : Nat) (xs : List Nat) (b r : Nat) (h : xs.length≤fuel) :
    terminal16ExactPrefixCheck fuel xs b r=
      terminal16ExactPrefixPossible xs b r := by
  exact exact_prefix_check_fuel_stable fuel xs.length xs b r h (Nat.le_refl _)

theorem exact_possible_normal
    (a b r : Nat) (xs : List Nat) (hNormal : b≤a ∧ a≤b+9) :
    terminal16ExactPrefixPossible (a::xs) b r=
      terminal16ExactPrefixPossible xs (a-b) r := by
  have hBounds : b≤a+1 ∧ a≤b+10 := by omega
  simp only [terminal16ExactPrefixPossible,List.length_cons,
    terminal16ExactPrefixCheck,if_pos hBounds,if_pos hNormal]

theorem exact_possible_outside
    (a b r : Nat) (xs : List Nat) (hBounds : ¬(b≤a+1 ∧ a≤b+10)) :
    terminal16ExactPrefixPossible (a::xs) b r=false := by
  simp only [terminal16ExactPrefixPossible,List.length_cons,
    terminal16ExactPrefixCheck,if_neg hBounds]

theorem exact_possible_deficit_zero
    (a b r : Nat) (xs : List Nat)
    (hDeficit : a+1=b) (hReverse : exitCarry xs.reverse r=0) :
    terminal16ExactPrefixPossible (a::xs) b r=false := by
  have hBounds : b≤a+1 ∧ a≤b+10 := by omega
  have hNormal : ¬(b≤a ∧ a≤b+9) := by omega
  have hExcess : ¬(a=b+10 ∧ exitCarry xs.reverse r=1) := by omega
  have hBorder : 0<b ∧ a+1=b ∧ exitCarry xs.reverse r=0 :=
    ⟨by omega,hDeficit,hReverse⟩
  cases xs with
  | nil =>
    simp only [terminal16ExactPrefixPossible,List.length_cons,
      terminal16ExactPrefixCheck,if_pos hBounds,if_neg hNormal,
      terminal16ExactReverseBorderPossible,if_neg hExcess,if_pos hBorder]
  | cons z zs =>
    have hLow : ¬(a=b+10 ∧ 0≤z ∧ z≤8) := by omega
    simp only [terminal16ExactPrefixPossible,List.length_cons,
      terminal16ExactPrefixCheck,if_pos hBounds,if_neg hNormal,if_neg hLow,
      terminal16ExactReverseBorderPossible,if_neg hExcess,if_pos hBorder]

theorem exact_possible_excess_low
    (a z b r : Nat) (xs : List Nat) (ha : a=b+10) (hz : z≤8) :
    terminal16ExactPrefixPossible (a::z::xs) b r=
      terminal16ExactPrefixPossible xs (z+1) r := by
  have hBounds : b≤a+1 ∧ a≤b+10 := by omega
  have hNormal : ¬(b≤a ∧ a≤b+9) := by omega
  have hLow : a=b+10 ∧ 0≤z ∧ z≤8 := ⟨ha,Nat.zero_le _,hz⟩
  calc
    terminal16ExactPrefixPossible (a::z::xs) b r =
        terminal16ExactPrefixCheck (xs.length+1) xs (z+1) r := by
      simp only [terminal16ExactPrefixPossible,List.length_cons,
        terminal16ExactPrefixCheck,if_pos hBounds,if_neg hNormal,if_pos hLow]
    _ = terminal16ExactPrefixPossible xs (z+1) r :=
      exact_prefix_check_eq_possible (xs.length+1) xs (z+1) r (by omega)

theorem exact_possible_excess_high_one
    (a z b r : Nat) (xs : List Nat)
    (ha : a=b+10) (hz : 8<z)
    (hReverse : exitCarry (z::xs).reverse r=1) :
    terminal16ExactPrefixPossible (a::z::xs) b r=false := by
  have hBounds : b≤a+1 ∧ a≤b+10 := by omega
  have hNormal : ¬(b≤a ∧ a≤b+9) := by omega
  have hLow : ¬(a=b+10 ∧ 0≤z ∧ z≤8) := by omega
  have hBorder : a=b+10 ∧ exitCarry (z::xs).reverse r=1 := ⟨ha,hReverse⟩
  simp only [terminal16ExactPrefixPossible,List.length_cons,
    terminal16ExactPrefixCheck,if_pos hBounds,if_neg hNormal,if_neg hLow,
    terminal16ExactReverseBorderPossible,if_pos hBorder]

end TerminalSixteenExactPrefixSteps
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.TerminalSixteenExactPrefixSteps.exact_prefix_check_fuel_stable
#print axioms UniformCapLeftTailDynamics.TerminalSixteenExactPrefixSteps.exact_prefix_check_eq_possible
#print axioms UniformCapLeftTailDynamics.TerminalSixteenExactPrefixSteps.exact_possible_normal
#print axioms UniformCapLeftTailDynamics.TerminalSixteenExactPrefixSteps.exact_possible_outside
#print axioms UniformCapLeftTailDynamics.TerminalSixteenExactPrefixSteps.exact_possible_deficit_zero
#print axioms UniformCapLeftTailDynamics.TerminalSixteenExactPrefixSteps.exact_possible_excess_low
#print axioms UniformCapLeftTailDynamics.TerminalSixteenExactPrefixSteps.exact_possible_excess_high_one

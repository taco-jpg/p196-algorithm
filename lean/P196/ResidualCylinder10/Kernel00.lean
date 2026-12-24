import P196.ResidualCylinder10.KernelDefs

namespace P196ResidualCylinder10.FiniteKernel
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private def trace_00_0 : Nat → List Nat
  | 0 => [0,0,0,16,10,10,0,1,1,4,1,1,4]
  | 1 => [2,0,0,7,8,2,1,1,2,5,5,2,5]
  | 2 => [4,0,0,14,16,4,2,2,4,10,10,4,10]
  | 3 => [12,4,0,5,12,11,6,4,6,5,2,5,5]
  | 4 => [5,9,0,11,5,3,13,8,12,10,4,10,10]
  | 5 => [10,14,9,2,7,8,7,12,11,4,5,5,2]
  | 6 => [2,9,9,5,14,16,15,5,3,9,10,10,4]
  | 7 => [4,11,18,14,10,12,13,11,8,13,0,2,5]
  | _ => []

private theorem certificate_00_0 : Certificate 0 0 := by
  unfold Certificate
  refine ⟨7, trace_00_0, by decide, ?_, ?_, ?_⟩
  · change [0,0,0,16,10,10,0,1,1,4,1,1,4] = root 0 (16+0)
    rfl
  · intro j
    rcases j with ⟨j,hj⟩
    have hc : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
    rcases hc with h|h|h|h|h|h|h
    · subst j
      change extractNext 13 0 [0,0,0,16,10,10,0,1,1,4,1,1,4] = [2,0,0,7,8,2,1,1,2,5,5,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 1 [2,0,0,7,8,2,1,1,2,5,5,2,5] = [4,0,0,14,16,4,2,2,4,10,10,4,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 2 [4,0,0,14,16,4,2,2,4,10,10,4,10] = [12,4,0,5,12,11,6,4,6,5,2,5,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 3 [12,4,0,5,12,11,6,4,6,5,2,5,5] = [5,9,0,11,5,3,13,8,12,10,4,10,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 4 [5,9,0,11,5,3,13,8,12,10,4,10,10] = [10,14,9,2,7,8,7,12,11,4,5,5,2]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 5 [10,14,9,2,7,8,7,12,11,4,5,5,2] = [2,9,9,5,14,16,15,5,3,9,10,10,4]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 6 [2,9,9,5,14,16,15,5,3,9,10,10,4] = [4,11,18,14,10,12,13,11,8,13,0,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
  · change capStepB 7 [4,11,18,14,10,12,13,11,8,13,0,2,5] (extractNext 13 7 [4,11,18,14,10,12,13,11,8,13,0,2,5]) = false
    simp [capStepB, acceptB, List.all, extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]

private def trace_00_1 : Nat → List Nat
  | 0 => [0,0,0,17,10,10,0,1,1,4,1,1,4]
  | 1 => [2,0,0,8,9,2,1,1,2,5,5,2,5]
  | 2 => [4,0,0,16,18,4,2,2,4,10,10,4,10]
  | 3 => [12,4,0,7,16,13,6,4,6,5,2,5,5]
  | 4 => [5,9,0,15,13,7,13,8,12,10,4,10,10]
  | 5 => [10,14,9,6,10,11,11,12,11,4,5,5,2]
  | 6 => [2,9,9,14,1,4,4,6,3,9,10,10,4]
  | 7 => [4,12,9,4,6,5,8,10,9,13,0,2,5]
  | _ => []

private theorem certificate_00_1 : Certificate 0 1 := by
  unfold Certificate
  refine ⟨7, trace_00_1, by decide, ?_, ?_, ?_⟩
  · change [0,0,0,17,10,10,0,1,1,4,1,1,4] = root 0 (16+1)
    rfl
  · intro j
    rcases j with ⟨j,hj⟩
    have hc : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
    rcases hc with h|h|h|h|h|h|h
    · subst j
      change extractNext 13 0 [0,0,0,17,10,10,0,1,1,4,1,1,4] = [2,0,0,8,9,2,1,1,2,5,5,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 1 [2,0,0,8,9,2,1,1,2,5,5,2,5] = [4,0,0,16,18,4,2,2,4,10,10,4,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 2 [4,0,0,16,18,4,2,2,4,10,10,4,10] = [12,4,0,7,16,13,6,4,6,5,2,5,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 3 [12,4,0,7,16,13,6,4,6,5,2,5,5] = [5,9,0,15,13,7,13,8,12,10,4,10,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 4 [5,9,0,15,13,7,13,8,12,10,4,10,10] = [10,14,9,6,10,11,11,12,11,4,5,5,2]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 5 [10,14,9,6,10,11,11,12,11,4,5,5,2] = [2,9,9,14,1,4,4,6,3,9,10,10,4]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 6 [2,9,9,14,1,4,4,6,3,9,10,10,4] = [4,12,9,4,6,5,8,10,9,13,0,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
  · change capStepB 7 [4,12,9,4,6,5,8,10,9,13,0,2,5] (extractNext 13 7 [4,12,9,4,6,5,8,10,9,13,0,2,5]) = false
    simp [capStepB, acceptB, List.all, extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]

private def trace_00_2 : Nat → List Nat
  | 0 => [0,0,0,18,10,10,0,1,1,4,1,1,4]
  | 1 => [2,0,0,9,10,2,1,1,2,5,5,2,5]
  | 2 => [4,0,1,9,0,5,2,2,4,10,10,4,10]
  | 3 => [12,4,1,10,9,5,7,4,6,5,2,5,5]
  | 4 => [5,9,3,0,9,11,14,8,12,10,4,10,10]
  | 5 => [10,14,12,3,10,1,7,13,11,4,5,5,2]
  | 6 => [2,10,5,8,0,3,15,7,3,9,10,10,4]
  | 7 => [4,3,6,13,8,3,9,13,10,13,0,2,5]
  | 8 => [6,13,6,17,7,9,7,2,7,1,4,10,10]
  | 9 => [14,10,10,14,15,16,16,9,9,8,5,5,2]
  | 10 => [10,2,2,10,12,14,13,9,9,17,10,10,4]
  | 11 => [6,3,4,3,4,8,9,4,0,8,9,2,5]
  | _ => []

private theorem certificate_00_2 : Certificate 0 2 := by
  unfold Certificate
  refine ⟨11, trace_00_2, by decide, ?_, ?_, ?_⟩
  · change [0,0,0,18,10,10,0,1,1,4,1,1,4] = root 0 (16+2)
    rfl
  · intro j
    rcases j with ⟨j,hj⟩
    have hc : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 := by omega
    rcases hc with h|h|h|h|h|h|h|h|h|h|h
    · subst j
      change extractNext 13 0 [0,0,0,18,10,10,0,1,1,4,1,1,4] = [2,0,0,9,10,2,1,1,2,5,5,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 1 [2,0,0,9,10,2,1,1,2,5,5,2,5] = [4,0,1,9,0,5,2,2,4,10,10,4,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 2 [4,0,1,9,0,5,2,2,4,10,10,4,10] = [12,4,1,10,9,5,7,4,6,5,2,5,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 3 [12,4,1,10,9,5,7,4,6,5,2,5,5] = [5,9,3,0,9,11,14,8,12,10,4,10,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 4 [5,9,3,0,9,11,14,8,12,10,4,10,10] = [10,14,12,3,10,1,7,13,11,4,5,5,2]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 5 [10,14,12,3,10,1,7,13,11,4,5,5,2] = [2,10,5,8,0,3,15,7,3,9,10,10,4]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 6 [2,10,5,8,0,3,15,7,3,9,10,10,4] = [4,3,6,13,8,3,9,13,10,13,0,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 7 [4,3,6,13,8,3,9,13,10,13,0,2,5] = [6,13,6,17,7,9,7,2,7,1,4,10,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 8 [6,13,6,17,7,9,7,2,7,1,4,10,10] = [14,10,10,14,15,16,16,9,9,8,5,5,2]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 9 [14,10,10,14,15,16,16,9,9,8,5,5,2] = [10,2,2,10,12,14,13,9,9,17,10,10,4]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 10 [10,2,2,10,12,14,13,9,9,17,10,10,4] = [6,3,4,3,4,8,9,4,0,8,9,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
  · change capStepB 11 [6,3,4,3,4,8,9,4,0,8,9,2,5] (extractNext 13 11 [6,3,4,3,4,8,9,4,0,8,9,2,5]) = false
    simp [capStepB, acceptB, List.all, extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]

theorem certificate_00 : ∀ b : Fin 3, Certificate 0 b.val := by
  intro b
  rcases b with ⟨b,hb⟩
  have hc : b=0 ∨ b=1 ∨ b=2 := by omega
  rcases hc with h|h|h
  · subst b; exact certificate_00_0
  · subst b; exact certificate_00_1
  · subst b; exact certificate_00_2

end P196ResidualCylinder10.FiniteKernel

#print axioms P196ResidualCylinder10.FiniteKernel.certificate_00

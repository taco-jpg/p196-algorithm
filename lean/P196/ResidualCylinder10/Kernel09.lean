import P196.ResidualCylinder10.KernelDefs

namespace P196ResidualCylinder10.FiniteKernel
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private def trace_09_0 : Nat → List Nat
  | 0 => [0,0,9,16,10,10,0,1,1,4,1,1,4]
  | 1 => [2,0,10,6,8,2,1,1,2,5,5,2,5]
  | 2 => [4,1,0,13,16,4,2,2,4,10,10,4,10]
  | 3 => [12,5,1,4,11,11,6,4,6,5,2,5,5]
  | 4 => [5,11,2,9,3,3,13,8,12,10,4,10,10]
  | 5 => [10,7,4,11,12,6,7,12,11,4,5,5,2]
  | 6 => [1,15,9,3,5,13,15,5,3,9,10,10,4]
  | 7 => [3,7,5,13,8,9,10,11,8,13,0,2,5]
  | _ => []

private theorem certificate_09_0 : Certificate 9 0 := by
  unfold Certificate
  refine ⟨7, trace_09_0, by decide, ?_, ?_, ?_⟩
  · change [0,0,9,16,10,10,0,1,1,4,1,1,4] = root 9 (16+0)
    rfl
  · intro j
    rcases j with ⟨j,hj⟩
    have hc : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
    rcases hc with h|h|h|h|h|h|h
    · subst j
      change extractNext 13 0 [0,0,9,16,10,10,0,1,1,4,1,1,4] = [2,0,10,6,8,2,1,1,2,5,5,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 1 [2,0,10,6,8,2,1,1,2,5,5,2,5] = [4,1,0,13,16,4,2,2,4,10,10,4,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 2 [4,1,0,13,16,4,2,2,4,10,10,4,10] = [12,5,1,4,11,11,6,4,6,5,2,5,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 3 [12,5,1,4,11,11,6,4,6,5,2,5,5] = [5,11,2,9,3,3,13,8,12,10,4,10,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 4 [5,11,2,9,3,3,13,8,12,10,4,10,10] = [10,7,4,11,12,6,7,12,11,4,5,5,2]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 5 [10,7,4,11,12,6,7,12,11,4,5,5,2] = [1,15,9,3,5,13,15,5,3,9,10,10,4]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 6 [1,15,9,3,5,13,15,5,3,9,10,10,4] = [3,7,5,13,8,9,10,11,8,13,0,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
  · change capStepB 7 [3,7,5,13,8,9,10,11,8,13,0,2,5] (extractNext 13 7 [3,7,5,13,8,9,10,11,8,13,0,2,5]) = false
    simp [capStepB, acceptB, List.all, extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]

private def trace_09_1 : Nat → List Nat
  | 0 => [0,0,9,17,10,10,0,1,1,4,1,1,4]
  | 1 => [2,0,10,7,9,2,1,1,2,5,5,2,5]
  | 2 => [4,1,0,15,18,4,2,2,4,10,10,4,10]
  | 3 => [12,5,1,6,15,13,6,4,6,5,2,5,5]
  | 4 => [5,11,2,13,11,7,13,8,12,10,4,10,10]
  | 5 => [10,7,4,6,6,9,11,12,11,4,5,5,2]
  | 6 => [1,15,8,12,13,9,3,6,3,9,10,10,4]
  | 7 => [3,7,14,11,7,3,13,9,9,13,0,2,5]
  | _ => []

private theorem certificate_09_1 : Certificate 9 1 := by
  unfold Certificate
  refine ⟨7, trace_09_1, by decide, ?_, ?_, ?_⟩
  · change [0,0,9,17,10,10,0,1,1,4,1,1,4] = root 9 (16+1)
    rfl
  · intro j
    rcases j with ⟨j,hj⟩
    have hc : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
    rcases hc with h|h|h|h|h|h|h
    · subst j
      change extractNext 13 0 [0,0,9,17,10,10,0,1,1,4,1,1,4] = [2,0,10,7,9,2,1,1,2,5,5,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 1 [2,0,10,7,9,2,1,1,2,5,5,2,5] = [4,1,0,15,18,4,2,2,4,10,10,4,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 2 [4,1,0,15,18,4,2,2,4,10,10,4,10] = [12,5,1,6,15,13,6,4,6,5,2,5,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 3 [12,5,1,6,15,13,6,4,6,5,2,5,5] = [5,11,2,13,11,7,13,8,12,10,4,10,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 4 [5,11,2,13,11,7,13,8,12,10,4,10,10] = [10,7,4,6,6,9,11,12,11,4,5,5,2]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 5 [10,7,4,6,6,9,11,12,11,4,5,5,2] = [1,15,8,12,13,9,3,6,3,9,10,10,4]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 6 [1,15,8,12,13,9,3,6,3,9,10,10,4] = [3,7,14,11,7,3,13,9,9,13,0,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
  · change capStepB 7 [3,7,14,11,7,3,13,9,9,13,0,2,5] (extractNext 13 7 [3,7,14,11,7,3,13,9,9,13,0,2,5]) = false
    simp [capStepB, acceptB, List.all, extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]

private def trace_09_2 : Nat → List Nat
  | 0 => [0,0,9,18,10,10,0,1,1,4,1,1,4]
  | 1 => [2,0,10,8,10,2,1,1,2,5,5,2,5]
  | 2 => [4,1,0,18,0,5,2,2,4,10,10,4,10]
  | 3 => [12,5,1,9,9,5,7,4,6,5,2,5,5]
  | 4 => [5,11,2,18,18,10,14,8,12,10,4,10,10]
  | 5 => [10,7,4,11,18,10,6,13,11,4,5,5,2]
  | 6 => [1,15,9,3,18,1,14,7,3,9,10,10,4]
  | 7 => [3,7,5,13,12,10,6,12,10,13,0,2,5]
  | _ => []

private theorem certificate_09_2 : Certificate 9 2 := by
  unfold Certificate
  refine ⟨7, trace_09_2, by decide, ?_, ?_, ?_⟩
  · change [0,0,9,18,10,10,0,1,1,4,1,1,4] = root 9 (16+2)
    rfl
  · intro j
    rcases j with ⟨j,hj⟩
    have hc : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
    rcases hc with h|h|h|h|h|h|h
    · subst j
      change extractNext 13 0 [0,0,9,18,10,10,0,1,1,4,1,1,4] = [2,0,10,8,10,2,1,1,2,5,5,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 1 [2,0,10,8,10,2,1,1,2,5,5,2,5] = [4,1,0,18,0,5,2,2,4,10,10,4,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 2 [4,1,0,18,0,5,2,2,4,10,10,4,10] = [12,5,1,9,9,5,7,4,6,5,2,5,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 3 [12,5,1,9,9,5,7,4,6,5,2,5,5] = [5,11,2,18,18,10,14,8,12,10,4,10,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 4 [5,11,2,18,18,10,14,8,12,10,4,10,10] = [10,7,4,11,18,10,6,13,11,4,5,5,2]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 5 [10,7,4,11,18,10,6,13,11,4,5,5,2] = [1,15,9,3,18,1,14,7,3,9,10,10,4]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 6 [1,15,9,3,18,1,14,7,3,9,10,10,4] = [3,7,5,13,12,10,6,12,10,13,0,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
  · change capStepB 7 [3,7,5,13,12,10,6,12,10,13,0,2,5] (extractNext 13 7 [3,7,5,13,12,10,6,12,10,13,0,2,5]) = false
    simp [capStepB, acceptB, List.all, extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]

theorem certificate_09 : ∀ b : Fin 3, Certificate 9 b.val := by
  intro b
  rcases b with ⟨b,hb⟩
  have hc : b=0 ∨ b=1 ∨ b=2 := by omega
  rcases hc with h|h|h
  · subst b; exact certificate_09_0
  · subst b; exact certificate_09_1
  · subst b; exact certificate_09_2

end P196ResidualCylinder10.FiniteKernel

#print axioms P196ResidualCylinder10.FiniteKernel.certificate_09

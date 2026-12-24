import P196.ResidualCylinder10.KernelDefs

namespace P196ResidualCylinder10.FiniteKernel
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private def trace_13_0 : Nat → List Nat
  | 0 => [0,0,13,16,10,10,0,1,1,4,1,1,4]
  | 1 => [2,0,4,11,8,2,1,1,2,5,5,2,5]
  | 2 => [4,0,9,2,17,4,2,2,4,10,10,4,10]
  | 3 => [12,4,9,11,10,12,6,4,6,5,2,5,5]
  | 4 => [5,10,9,3,2,5,13,8,12,10,4,10,10]
  | 5 => [10,6,0,13,5,7,9,12,11,4,5,5,2]
  | 6 => [1,13,1,6,11,15,9,5,3,9,10,10,4]
  | 7 => [3,5,5,7,8,8,5,15,8,13,0,2,5]
  | _ => []

private theorem certificate_13_0 : Certificate 13 0 := by
  unfold Certificate
  refine ⟨7, trace_13_0, by decide, ?_, ?_, ?_⟩
  · change [0,0,13,16,10,10,0,1,1,4,1,1,4] = root 13 (16+0)
    rfl
  · intro j
    rcases j with ⟨j,hj⟩
    have hc : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
    rcases hc with h|h|h|h|h|h|h
    · subst j
      change extractNext 13 0 [0,0,13,16,10,10,0,1,1,4,1,1,4] = [2,0,4,11,8,2,1,1,2,5,5,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 1 [2,0,4,11,8,2,1,1,2,5,5,2,5] = [4,0,9,2,17,4,2,2,4,10,10,4,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 2 [4,0,9,2,17,4,2,2,4,10,10,4,10] = [12,4,9,11,10,12,6,4,6,5,2,5,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 3 [12,4,9,11,10,12,6,4,6,5,2,5,5] = [5,10,9,3,2,5,13,8,12,10,4,10,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 4 [5,10,9,3,2,5,13,8,12,10,4,10,10] = [10,6,0,13,5,7,9,12,11,4,5,5,2]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 5 [10,6,0,13,5,7,9,12,11,4,5,5,2] = [1,13,1,6,11,15,9,5,3,9,10,10,4]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 6 [1,13,1,6,11,15,9,5,3,9,10,10,4] = [3,5,5,7,8,8,5,15,8,13,0,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
  · change capStepB 7 [3,5,5,7,8,8,5,15,8,13,0,2,5] (extractNext 13 7 [3,5,5,7,8,8,5,15,8,13,0,2,5]) = false
    simp [capStepB, acceptB, List.all, extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]

private def trace_13_1 : Nat → List Nat
  | 0 => [0,0,13,17,10,10,0,1,1,4,1,1,4]
  | 1 => [2,0,4,12,9,2,1,1,2,5,5,2,5]
  | 2 => [4,0,9,4,9,5,2,2,4,10,10,4,10]
  | 3 => [12,4,9,13,13,14,7,4,6,5,2,5,5]
  | 4 => [5,10,9,7,8,9,15,8,12,10,4,10,10]
  | 5 => [10,6,0,17,15,18,5,14,11,4,5,5,2]
  | 6 => [1,13,1,15,12,17,12,9,3,9,10,10,4]
  | 7 => [3,5,5,7,9,11,11,2,13,13,0,2,5]
  | _ => []

private theorem certificate_13_1 : Certificate 13 1 := by
  unfold Certificate
  refine ⟨7, trace_13_1, by decide, ?_, ?_, ?_⟩
  · change [0,0,13,17,10,10,0,1,1,4,1,1,4] = root 13 (16+1)
    rfl
  · intro j
    rcases j with ⟨j,hj⟩
    have hc : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
    rcases hc with h|h|h|h|h|h|h
    · subst j
      change extractNext 13 0 [0,0,13,17,10,10,0,1,1,4,1,1,4] = [2,0,4,12,9,2,1,1,2,5,5,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 1 [2,0,4,12,9,2,1,1,2,5,5,2,5] = [4,0,9,4,9,5,2,2,4,10,10,4,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 2 [4,0,9,4,9,5,2,2,4,10,10,4,10] = [12,4,9,13,13,14,7,4,6,5,2,5,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 3 [12,4,9,13,13,14,7,4,6,5,2,5,5] = [5,10,9,7,8,9,15,8,12,10,4,10,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 4 [5,10,9,7,8,9,15,8,12,10,4,10,10] = [10,6,0,17,15,18,5,14,11,4,5,5,2]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 5 [10,6,0,17,15,18,5,14,11,4,5,5,2] = [1,13,1,15,12,17,12,9,3,9,10,10,4]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 6 [1,13,1,15,12,17,12,9,3,9,10,10,4] = [3,5,5,7,9,11,11,2,13,13,0,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
  · change capStepB 7 [3,5,5,7,9,11,11,2,13,13,0,2,5] (extractNext 13 7 [3,5,5,7,9,11,11,2,13,13,0,2,5]) = false
    simp [capStepB, acceptB, List.all, extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]

private def trace_13_2 : Nat → List Nat
  | 0 => [0,0,13,18,10,10,0,1,1,4,1,1,4]
  | 1 => [2,0,4,13,10,2,1,1,2,5,5,2,5]
  | 2 => [4,0,9,7,1,5,2,2,4,10,10,4,10]
  | 3 => [12,4,9,16,8,6,7,4,6,5,2,5,5]
  | 4 => [5,10,9,12,17,12,14,8,12,10,4,10,10]
  | 5 => [10,6,1,3,11,11,8,13,11,4,5,5,2]
  | 6 => [1,13,2,7,3,3,18,7,3,9,10,10,4]
  | 7 => [3,5,6,9,10,6,12,16,10,13,0,2,5]
  | _ => []

private theorem certificate_13_2 : Certificate 13 2 := by
  unfold Certificate
  refine ⟨7, trace_13_2, by decide, ?_, ?_, ?_⟩
  · change [0,0,13,18,10,10,0,1,1,4,1,1,4] = root 13 (16+2)
    rfl
  · intro j
    rcases j with ⟨j,hj⟩
    have hc : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
    rcases hc with h|h|h|h|h|h|h
    · subst j
      change extractNext 13 0 [0,0,13,18,10,10,0,1,1,4,1,1,4] = [2,0,4,13,10,2,1,1,2,5,5,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 1 [2,0,4,13,10,2,1,1,2,5,5,2,5] = [4,0,9,7,1,5,2,2,4,10,10,4,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 2 [4,0,9,7,1,5,2,2,4,10,10,4,10] = [12,4,9,16,8,6,7,4,6,5,2,5,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 3 [12,4,9,16,8,6,7,4,6,5,2,5,5] = [5,10,9,12,17,12,14,8,12,10,4,10,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 4 [5,10,9,12,17,12,14,8,12,10,4,10,10] = [10,6,1,3,11,11,8,13,11,4,5,5,2]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 5 [10,6,1,3,11,11,8,13,11,4,5,5,2] = [1,13,2,7,3,3,18,7,3,9,10,10,4]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 6 [1,13,2,7,3,3,18,7,3,9,10,10,4] = [3,5,6,9,10,6,12,16,10,13,0,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
  · change capStepB 7 [3,5,6,9,10,6,12,16,10,13,0,2,5] (extractNext 13 7 [3,5,6,9,10,6,12,16,10,13,0,2,5]) = false
    simp [capStepB, acceptB, List.all, extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]

theorem certificate_13 : ∀ b : Fin 3, Certificate 13 b.val := by
  intro b
  rcases b with ⟨b,hb⟩
  have hc : b=0 ∨ b=1 ∨ b=2 := by omega
  rcases hc with h|h|h
  · subst b; exact certificate_13_0
  · subst b; exact certificate_13_1
  · subst b; exact certificate_13_2

end P196ResidualCylinder10.FiniteKernel

#print axioms P196ResidualCylinder10.FiniteKernel.certificate_13

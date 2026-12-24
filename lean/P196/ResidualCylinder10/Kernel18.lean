import P196.ResidualCylinder10.KernelDefs

namespace P196ResidualCylinder10.FiniteKernel
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private def trace_18_0 : Nat → List Nat
  | 0 => [0,0,18,16,10,10,0,1,1,4,1,1,4]
  | 1 => [2,0,9,16,8,2,1,1,2,5,5,2,5]
  | 2 => [4,1,9,12,17,4,2,2,4,10,10,4,10]
  | 3 => [12,5,11,2,11,12,6,4,6,5,2,5,5]
  | 4 => [5,12,2,6,3,5,13,8,12,10,4,10,10]
  | 5 => [10,8,5,8,9,8,9,12,11,4,5,5,2]
  | 6 => [1,17,10,16,18,17,9,5,3,9,10,10,4]
  | 7 => [3,9,9,8,16,17,7,15,8,13,0,2,5]
  | _ => []

private theorem certificate_18_0 : Certificate 18 0 := by
  unfold Certificate
  refine ⟨7, trace_18_0, by decide, ?_, ?_, ?_⟩
  · change [0,0,18,16,10,10,0,1,1,4,1,1,4] = root 18 (16+0)
    rfl
  · intro j
    rcases j with ⟨j,hj⟩
    have hc : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
    rcases hc with h|h|h|h|h|h|h
    · subst j
      change extractNext 13 0 [0,0,18,16,10,10,0,1,1,4,1,1,4] = [2,0,9,16,8,2,1,1,2,5,5,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 1 [2,0,9,16,8,2,1,1,2,5,5,2,5] = [4,1,9,12,17,4,2,2,4,10,10,4,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 2 [4,1,9,12,17,4,2,2,4,10,10,4,10] = [12,5,11,2,11,12,6,4,6,5,2,5,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 3 [12,5,11,2,11,12,6,4,6,5,2,5,5] = [5,12,2,6,3,5,13,8,12,10,4,10,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 4 [5,12,2,6,3,5,13,8,12,10,4,10,10] = [10,8,5,8,9,8,9,12,11,4,5,5,2]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 5 [10,8,5,8,9,8,9,12,11,4,5,5,2] = [1,17,10,16,18,17,9,5,3,9,10,10,4]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 6 [1,17,10,16,18,17,9,5,3,9,10,10,4] = [3,9,9,8,16,17,7,15,8,13,0,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
  · change capStepB 7 [3,9,9,8,16,17,7,15,8,13,0,2,5] (extractNext 13 7 [3,9,9,8,16,17,7,15,8,13,0,2,5]) = false
    simp [capStepB, acceptB, List.all, extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]

private def trace_18_1 : Nat → List Nat
  | 0 => [0,0,18,17,10,10,0,1,1,4,1,1,4]
  | 1 => [2,0,9,17,9,2,1,1,2,5,5,2,5]
  | 2 => [4,1,9,14,9,5,2,2,4,10,10,4,10]
  | 3 => [12,5,11,4,4,15,7,4,6,5,2,5,5]
  | 4 => [5,12,2,9,9,10,15,8,12,10,4,10,10]
  | 5 => [10,8,5,12,9,0,7,14,11,4,5,5,2]
  | 6 => [1,17,11,4,9,1,15,9,3,9,10,10,4]
  | 7 => [3,9,10,6,13,10,7,5,13,13,0,2,5]
  | _ => []

private theorem certificate_18_1 : Certificate 18 1 := by
  unfold Certificate
  refine ⟨7, trace_18_1, by decide, ?_, ?_, ?_⟩
  · change [0,0,18,17,10,10,0,1,1,4,1,1,4] = root 18 (16+1)
    rfl
  · intro j
    rcases j with ⟨j,hj⟩
    have hc : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
    rcases hc with h|h|h|h|h|h|h
    · subst j
      change extractNext 13 0 [0,0,18,17,10,10,0,1,1,4,1,1,4] = [2,0,9,17,9,2,1,1,2,5,5,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 1 [2,0,9,17,9,2,1,1,2,5,5,2,5] = [4,1,9,14,9,5,2,2,4,10,10,4,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 2 [4,1,9,14,9,5,2,2,4,10,10,4,10] = [12,5,11,4,4,15,7,4,6,5,2,5,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 3 [12,5,11,4,4,15,7,4,6,5,2,5,5] = [5,12,2,9,9,10,15,8,12,10,4,10,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 4 [5,12,2,9,9,10,15,8,12,10,4,10,10] = [10,8,5,12,9,0,7,14,11,4,5,5,2]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 5 [10,8,5,12,9,0,7,14,11,4,5,5,2] = [1,17,11,4,9,1,15,9,3,9,10,10,4]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 6 [1,17,11,4,9,1,15,9,3,9,10,10,4] = [3,9,10,6,13,10,7,5,13,13,0,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
  · change capStepB 7 [3,9,10,6,13,10,7,5,13,13,0,2,5] (extractNext 13 7 [3,9,10,6,13,10,7,5,13,13,0,2,5]) = false
    simp [capStepB, acceptB, List.all, extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]

private def trace_18_2 : Nat → List Nat
  | 0 => [0,0,18,18,10,10,0,1,1,4,1,1,4]
  | 1 => [2,0,9,18,10,2,1,1,2,5,5,2,5]
  | 2 => [4,1,9,17,1,5,2,2,4,10,10,4,10]
  | 3 => [12,5,11,7,9,6,7,4,6,5,2,5,5]
  | 4 => [5,12,2,15,18,12,14,8,12,10,4,10,10]
  | 5 => [10,8,5,8,15,12,8,13,11,4,5,5,2]
  | 6 => [1,17,10,17,11,5,18,7,3,9,10,10,4]
  | 7 => [3,9,9,9,10,7,14,16,10,13,0,2,5]
  | _ => []

private theorem certificate_18_2 : Certificate 18 2 := by
  unfold Certificate
  refine ⟨7, trace_18_2, by decide, ?_, ?_, ?_⟩
  · change [0,0,18,18,10,10,0,1,1,4,1,1,4] = root 18 (16+2)
    rfl
  · intro j
    rcases j with ⟨j,hj⟩
    have hc : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
    rcases hc with h|h|h|h|h|h|h
    · subst j
      change extractNext 13 0 [0,0,18,18,10,10,0,1,1,4,1,1,4] = [2,0,9,18,10,2,1,1,2,5,5,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 1 [2,0,9,18,10,2,1,1,2,5,5,2,5] = [4,1,9,17,1,5,2,2,4,10,10,4,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 2 [4,1,9,17,1,5,2,2,4,10,10,4,10] = [12,5,11,7,9,6,7,4,6,5,2,5,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 3 [12,5,11,7,9,6,7,4,6,5,2,5,5] = [5,12,2,15,18,12,14,8,12,10,4,10,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 4 [5,12,2,15,18,12,14,8,12,10,4,10,10] = [10,8,5,8,15,12,8,13,11,4,5,5,2]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 5 [10,8,5,8,15,12,8,13,11,4,5,5,2] = [1,17,10,17,11,5,18,7,3,9,10,10,4]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 6 [1,17,10,17,11,5,18,7,3,9,10,10,4] = [3,9,9,9,10,7,14,16,10,13,0,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
  · change capStepB 7 [3,9,9,9,10,7,14,16,10,13,0,2,5] (extractNext 13 7 [3,9,9,9,10,7,14,16,10,13,0,2,5]) = false
    simp [capStepB, acceptB, List.all, extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]

theorem certificate_18 : ∀ b : Fin 3, Certificate 18 b.val := by
  intro b
  rcases b with ⟨b,hb⟩
  have hc : b=0 ∨ b=1 ∨ b=2 := by omega
  rcases hc with h|h|h
  · subst b; exact certificate_18_0
  · subst b; exact certificate_18_1
  · subst b; exact certificate_18_2

end P196ResidualCylinder10.FiniteKernel

#print axioms P196ResidualCylinder10.FiniteKernel.certificate_18

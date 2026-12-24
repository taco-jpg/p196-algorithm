import P196.ResidualCylinder10.KernelDefs

namespace P196ResidualCylinder10.FiniteKernel
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private def trace_16_0 : Nat → List Nat
  | 0 => [0,0,16,16,10,10,0,1,1,4,1,1,4]
  | 1 => [2,0,7,14,8,2,1,1,2,5,5,2,5]
  | 2 => [4,0,15,8,17,4,2,2,4,10,10,4,10]
  | 3 => [12,4,6,14,16,12,6,4,6,5,2,5,5]
  | 4 => [5,9,13,9,14,5,13,8,12,10,4,10,10]
  | 5 => [10,15,3,4,5,10,9,12,11,4,5,5,2]
  | 6 => [2,11,7,8,11,1,0,6,3,9,10,10,4]
  | 7 => [4,4,9,15,10,3,1,6,9,13,0,2,5]
  | 8 => [9,9,11,1,7,2,13,9,6,1,4,10,10]
  | 9 => [18,9,1,3,8,9,6,3,16,7,5,5,2]
  | 10 => [17,9,3,6,16,18,12,7,12,15,10,10,4]
  | 11 => [13,7,13,9,13,16,12,10,10,9,7,2,5]
  | 12 => [7,16,7,0,8,14,6,2,1,9,15,4,10]
  | 13 => [9,14,14,7,8,13,11,8,3,11,5,10,5]
  | _ => []

private theorem certificate_16_0 : Certificate 16 0 := by
  unfold Certificate
  refine ⟨13, trace_16_0, by decide, ?_, ?_, ?_⟩
  · change [0,0,16,16,10,10,0,1,1,4,1,1,4] = root 16 (16+0)
    rfl
  · intro j
    rcases j with ⟨j,hj⟩
    have hc : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 := by omega
    rcases hc with h|h|h|h|h|h|h|h|h|h|h|h|h
    · subst j
      change extractNext 13 0 [0,0,16,16,10,10,0,1,1,4,1,1,4] = [2,0,7,14,8,2,1,1,2,5,5,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 1 [2,0,7,14,8,2,1,1,2,5,5,2,5] = [4,0,15,8,17,4,2,2,4,10,10,4,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 2 [4,0,15,8,17,4,2,2,4,10,10,4,10] = [12,4,6,14,16,12,6,4,6,5,2,5,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 3 [12,4,6,14,16,12,6,4,6,5,2,5,5] = [5,9,13,9,14,5,13,8,12,10,4,10,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 4 [5,9,13,9,14,5,13,8,12,10,4,10,10] = [10,15,3,4,5,10,9,12,11,4,5,5,2]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 5 [10,15,3,4,5,10,9,12,11,4,5,5,2] = [2,11,7,8,11,1,0,6,3,9,10,10,4]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 6 [2,11,7,8,11,1,0,6,3,9,10,10,4] = [4,4,9,15,10,3,1,6,9,13,0,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 7 [4,4,9,15,10,3,1,6,9,13,0,2,5] = [9,9,11,1,7,2,13,9,6,1,4,10,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 8 [9,9,11,1,7,2,13,9,6,1,4,10,10] = [18,9,1,3,8,9,6,3,16,7,5,5,2]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 9 [18,9,1,3,8,9,6,3,16,7,5,5,2] = [17,9,3,6,16,18,12,7,12,15,10,10,4]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 10 [17,9,3,6,16,18,12,7,12,15,10,10,4] = [13,7,13,9,13,16,12,10,10,9,7,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 11 [13,7,13,9,13,16,12,10,10,9,7,2,5] = [7,16,7,0,8,14,6,2,1,9,15,4,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 12 [7,16,7,0,8,14,6,2,1,9,15,4,10] = [9,14,14,7,8,13,11,8,3,11,5,10,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
  · change capStepB 13 [9,14,14,7,8,13,11,8,3,11,5,10,5] (extractNext 13 13 [9,14,14,7,8,13,11,8,3,11,5,10,5]) = false
    simp [capStepB, acceptB, List.all, extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]

private def trace_16_1 : Nat → List Nat
  | 0 => [0,0,16,17,10,10,0,1,1,4,1,1,4]
  | 1 => [2,0,7,15,9,2,1,1,2,5,5,2,5]
  | 2 => [4,0,15,10,9,5,2,2,4,10,10,4,10]
  | 3 => [12,4,6,7,0,15,7,4,6,5,2,5,5]
  | 4 => [5,9,12,14,1,10,15,8,12,10,4,10,10]
  | 5 => [10,15,2,8,6,2,7,14,11,4,5,5,2]
  | 6 => [2,11,5,16,12,4,15,9,3,9,10,10,4]
  | 7 => [4,4,7,12,10,7,10,5,13,13,0,2,5]
  | 8 => [8,15,5,1,16,0,12,7,7,1,4,10,10]
  | 9 => [16,14,11,6,8,7,3,10,14,8,5,5,2]
  | 10 => [14,10,3,13,16,14,7,1,9,17,10,10,4]
  | 11 => [10,6,4,7,11,12,12,8,11,7,9,2,5]
  | 12 => [1,13,8,15,3,6,5,18,2,15,18,4,10]
  | 13 => [3,5,12,14,9,9,11,14,11,8,15,13,5]
  | 14 => [6,11,5,10,0,0,4,10,3,18,11,7,11]
  | _ => []

private theorem certificate_16_1 : Certificate 16 1 := by
  unfold Certificate
  refine ⟨14, trace_16_1, by decide, ?_, ?_, ?_⟩
  · change [0,0,16,17,10,10,0,1,1,4,1,1,4] = root 16 (16+1)
    rfl
  · intro j
    rcases j with ⟨j,hj⟩
    have hc : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 := by omega
    rcases hc with h|h|h|h|h|h|h|h|h|h|h|h|h|h
    · subst j
      change extractNext 13 0 [0,0,16,17,10,10,0,1,1,4,1,1,4] = [2,0,7,15,9,2,1,1,2,5,5,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 1 [2,0,7,15,9,2,1,1,2,5,5,2,5] = [4,0,15,10,9,5,2,2,4,10,10,4,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 2 [4,0,15,10,9,5,2,2,4,10,10,4,10] = [12,4,6,7,0,15,7,4,6,5,2,5,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 3 [12,4,6,7,0,15,7,4,6,5,2,5,5] = [5,9,12,14,1,10,15,8,12,10,4,10,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 4 [5,9,12,14,1,10,15,8,12,10,4,10,10] = [10,15,2,8,6,2,7,14,11,4,5,5,2]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 5 [10,15,2,8,6,2,7,14,11,4,5,5,2] = [2,11,5,16,12,4,15,9,3,9,10,10,4]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 6 [2,11,5,16,12,4,15,9,3,9,10,10,4] = [4,4,7,12,10,7,10,5,13,13,0,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 7 [4,4,7,12,10,7,10,5,13,13,0,2,5] = [8,15,5,1,16,0,12,7,7,1,4,10,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 8 [8,15,5,1,16,0,12,7,7,1,4,10,10] = [16,14,11,6,8,7,3,10,14,8,5,5,2]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 9 [16,14,11,6,8,7,3,10,14,8,5,5,2] = [14,10,3,13,16,14,7,1,9,17,10,10,4]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 10 [14,10,3,13,16,14,7,1,9,17,10,10,4] = [10,6,4,7,11,12,12,8,11,7,9,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 11 [10,6,4,7,11,12,12,8,11,7,9,2,5] = [1,13,8,15,3,6,5,18,2,15,18,4,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 12 [1,13,8,15,3,6,5,18,2,15,18,4,10] = [3,5,12,14,9,9,11,14,11,8,15,13,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 13 [3,5,12,14,9,9,11,14,11,8,15,13,5] = [6,11,5,10,0,0,4,10,3,18,11,7,11]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
  · change capStepB 14 [6,11,5,10,0,0,4,10,3,18,11,7,11] (extractNext 13 14 [6,11,5,10,0,0,4,10,3,18,11,7,11]) = false
    simp [capStepB, acceptB, List.all, extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]

private def trace_16_2 : Nat → List Nat
  | 0 => [0,0,16,18,10,10,0,1,1,4,1,1,4]
  | 1 => [2,0,7,16,10,2,1,1,2,5,5,2,5]
  | 2 => [4,0,15,13,1,5,2,2,4,10,10,4,10]
  | 3 => [12,4,6,10,5,6,7,4,6,5,2,5,5]
  | 4 => [5,9,13,0,11,12,14,8,12,10,4,10,10]
  | 5 => [10,15,3,4,2,5,8,13,11,4,5,5,2]
  | 6 => [2,11,7,8,4,10,17,7,3,9,10,10,4]
  | 7 => [4,4,9,15,12,5,9,15,10,13,0,2,5]
  | 8 => [9,9,11,5,12,9,11,2,7,1,4,10,10]
  | 9 => [18,9,1,7,8,3,2,4,9,8,5,5,2]
  | 10 => [17,9,3,14,16,6,4,8,18,16,10,10,4]
  | 11 => [13,7,13,8,12,13,10,12,17,16,8,2,5]
  | 12 => [7,16,6,18,5,8,2,6,16,13,17,4,10]
  | 13 => [9,14,13,15,14,13,10,8,13,11,12,12,5]
  | _ => []

private theorem certificate_16_2 : Certificate 16 2 := by
  unfold Certificate
  refine ⟨13, trace_16_2, by decide, ?_, ?_, ?_⟩
  · change [0,0,16,18,10,10,0,1,1,4,1,1,4] = root 16 (16+2)
    rfl
  · intro j
    rcases j with ⟨j,hj⟩
    have hc : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 := by omega
    rcases hc with h|h|h|h|h|h|h|h|h|h|h|h|h
    · subst j
      change extractNext 13 0 [0,0,16,18,10,10,0,1,1,4,1,1,4] = [2,0,7,16,10,2,1,1,2,5,5,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 1 [2,0,7,16,10,2,1,1,2,5,5,2,5] = [4,0,15,13,1,5,2,2,4,10,10,4,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 2 [4,0,15,13,1,5,2,2,4,10,10,4,10] = [12,4,6,10,5,6,7,4,6,5,2,5,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 3 [12,4,6,10,5,6,7,4,6,5,2,5,5] = [5,9,13,0,11,12,14,8,12,10,4,10,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 4 [5,9,13,0,11,12,14,8,12,10,4,10,10] = [10,15,3,4,2,5,8,13,11,4,5,5,2]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 5 [10,15,3,4,2,5,8,13,11,4,5,5,2] = [2,11,7,8,4,10,17,7,3,9,10,10,4]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 6 [2,11,7,8,4,10,17,7,3,9,10,10,4] = [4,4,9,15,12,5,9,15,10,13,0,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 7 [4,4,9,15,12,5,9,15,10,13,0,2,5] = [9,9,11,5,12,9,11,2,7,1,4,10,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 8 [9,9,11,5,12,9,11,2,7,1,4,10,10] = [18,9,1,7,8,3,2,4,9,8,5,5,2]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 9 [18,9,1,7,8,3,2,4,9,8,5,5,2] = [17,9,3,14,16,6,4,8,18,16,10,10,4]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 10 [17,9,3,14,16,6,4,8,18,16,10,10,4] = [13,7,13,8,12,13,10,12,17,16,8,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 11 [13,7,13,8,12,13,10,12,17,16,8,2,5] = [7,16,6,18,5,8,2,6,16,13,17,4,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 12 [7,16,6,18,5,8,2,6,16,13,17,4,10] = [9,14,13,15,14,13,10,8,13,11,12,12,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
  · change capStepB 13 [9,14,13,15,14,13,10,8,13,11,12,12,5] (extractNext 13 13 [9,14,13,15,14,13,10,8,13,11,12,12,5]) = false
    simp [capStepB, acceptB, List.all, extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]

theorem certificate_16 : ∀ b : Fin 3, Certificate 16 b.val := by
  intro b
  rcases b with ⟨b,hb⟩
  have hc : b=0 ∨ b=1 ∨ b=2 := by omega
  rcases hc with h|h|h
  · subst b; exact certificate_16_0
  · subst b; exact certificate_16_1
  · subst b; exact certificate_16_2

end P196ResidualCylinder10.FiniteKernel

#print axioms P196ResidualCylinder10.FiniteKernel.certificate_16

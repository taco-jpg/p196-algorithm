import P196.ResidualCylinder10.KernelDefs

namespace P196ResidualCylinder10.FiniteKernel
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private def trace_12_0 : Nat → List Nat
  | 0 => [0,0,12,16,10,10,0,1,1,4,1,1,4]
  | 1 => [2,0,3,10,8,2,1,1,2,5,5,2,5]
  | 2 => [4,0,7,0,17,4,2,2,4,10,10,4,10]
  | 3 => [12,4,7,7,8,12,6,4,6,5,2,5,5]
  | 4 => [5,9,14,14,17,4,13,8,12,10,4,10,10]
  | 5 => [10,15,4,10,13,12,8,12,11,4,5,5,2]
  | 6 => [2,11,10,1,8,5,18,5,3,9,10,10,4]
  | 7 => [4,4,3,2,9,13,14,14,8,13,0,2,5]
  | 8 => [8,6,5,9,7,10,9,18,6,1,4,10,10]
  | 9 => [16,14,11,14,16,8,1,9,15,7,5,5,2]
  | 10 => [14,10,4,10,13,17,3,9,10,15,10,10,4]
  | 11 => [10,6,5,5,5,12,11,13,0,7,7,2,5]
  | 12 => [1,13,10,10,11,5,4,7,1,14,14,4,10]
  | 13 => [3,5,5,2,3,7,9,11,8,6,10,9,5]
  | 14 => [6,10,10,4,6,15,9,2,17,13,0,9,11]
  | _ => []

private theorem certificate_12_0 : Certificate 12 0 := by
  unfold Certificate
  refine ⟨14, trace_12_0, by decide, ?_, ?_, ?_⟩
  · change [0,0,12,16,10,10,0,1,1,4,1,1,4] = root 12 (16+0)
    rfl
  · intro j
    rcases j with ⟨j,hj⟩
    have hc : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 := by omega
    rcases hc with h|h|h|h|h|h|h|h|h|h|h|h|h|h
    · subst j
      change extractNext 13 0 [0,0,12,16,10,10,0,1,1,4,1,1,4] = [2,0,3,10,8,2,1,1,2,5,5,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 1 [2,0,3,10,8,2,1,1,2,5,5,2,5] = [4,0,7,0,17,4,2,2,4,10,10,4,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 2 [4,0,7,0,17,4,2,2,4,10,10,4,10] = [12,4,7,7,8,12,6,4,6,5,2,5,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 3 [12,4,7,7,8,12,6,4,6,5,2,5,5] = [5,9,14,14,17,4,13,8,12,10,4,10,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 4 [5,9,14,14,17,4,13,8,12,10,4,10,10] = [10,15,4,10,13,12,8,12,11,4,5,5,2]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 5 [10,15,4,10,13,12,8,12,11,4,5,5,2] = [2,11,10,1,8,5,18,5,3,9,10,10,4]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 6 [2,11,10,1,8,5,18,5,3,9,10,10,4] = [4,4,3,2,9,13,14,14,8,13,0,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 7 [4,4,3,2,9,13,14,14,8,13,0,2,5] = [8,6,5,9,7,10,9,18,6,1,4,10,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 8 [8,6,5,9,7,10,9,18,6,1,4,10,10] = [16,14,11,14,16,8,1,9,15,7,5,5,2]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 9 [16,14,11,14,16,8,1,9,15,7,5,5,2] = [14,10,4,10,13,17,3,9,10,15,10,10,4]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 10 [14,10,4,10,13,17,3,9,10,15,10,10,4] = [10,6,5,5,5,12,11,13,0,7,7,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 11 [10,6,5,5,5,12,11,13,0,7,7,2,5] = [1,13,10,10,11,5,4,7,1,14,14,4,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 12 [1,13,10,10,11,5,4,7,1,14,14,4,10] = [3,5,5,2,3,7,9,11,8,6,10,9,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 13 [3,5,5,2,3,7,9,11,8,6,10,9,5] = [6,10,10,4,6,15,9,2,17,13,0,9,11]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
  · change capStepB 14 [6,10,10,4,6,15,9,2,17,13,0,9,11] (extractNext 13 14 [6,10,10,4,6,15,9,2,17,13,0,9,11]) = false
    simp [capStepB, acceptB, List.all, extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]

private def trace_12_1 : Nat → List Nat
  | 0 => [0,0,12,17,10,10,0,1,1,4,1,1,4]
  | 1 => [2,0,3,11,9,2,1,1,2,5,5,2,5]
  | 2 => [4,0,7,2,9,5,2,2,4,10,10,4,10]
  | 3 => [12,4,7,9,11,14,7,4,6,5,2,5,5]
  | 4 => [5,9,15,9,3,9,15,8,12,10,4,10,10]
  | 5 => [10,15,5,5,13,13,5,14,11,4,5,5,2]
  | 6 => [2,11,11,11,7,7,12,9,3,9,10,10,4]
  | 7 => [4,4,4,4,9,14,10,2,13,13,0,2,5]
  | 8 => [8,8,9,9,9,1,6,7,7,1,4,10,10]
  | 9 => [16,16,17,18,18,10,7,13,14,8,5,5,2]
  | 10 => [14,14,16,18,18,1,16,7,9,17,10,10,4]
  | 11 => [10,10,12,16,18,10,8,14,17,7,9,2,5]
  | 12 => [2,2,6,14,18,1,18,9,15,15,18,4,10]
  | 13 => [4,4,8,11,14,10,10,9,6,12,15,13,5]
  | 14 => [8,8,17,3,10,2,1,9,14,5,12,7,11]
  | _ => []

private theorem certificate_12_1 : Certificate 12 1 := by
  unfold Certificate
  refine ⟨14, trace_12_1, by decide, ?_, ?_, ?_⟩
  · change [0,0,12,17,10,10,0,1,1,4,1,1,4] = root 12 (16+1)
    rfl
  · intro j
    rcases j with ⟨j,hj⟩
    have hc : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 := by omega
    rcases hc with h|h|h|h|h|h|h|h|h|h|h|h|h|h
    · subst j
      change extractNext 13 0 [0,0,12,17,10,10,0,1,1,4,1,1,4] = [2,0,3,11,9,2,1,1,2,5,5,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 1 [2,0,3,11,9,2,1,1,2,5,5,2,5] = [4,0,7,2,9,5,2,2,4,10,10,4,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 2 [4,0,7,2,9,5,2,2,4,10,10,4,10] = [12,4,7,9,11,14,7,4,6,5,2,5,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 3 [12,4,7,9,11,14,7,4,6,5,2,5,5] = [5,9,15,9,3,9,15,8,12,10,4,10,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 4 [5,9,15,9,3,9,15,8,12,10,4,10,10] = [10,15,5,5,13,13,5,14,11,4,5,5,2]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 5 [10,15,5,5,13,13,5,14,11,4,5,5,2] = [2,11,11,11,7,7,12,9,3,9,10,10,4]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 6 [2,11,11,11,7,7,12,9,3,9,10,10,4] = [4,4,4,4,9,14,10,2,13,13,0,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 7 [4,4,4,4,9,14,10,2,13,13,0,2,5] = [8,8,9,9,9,1,6,7,7,1,4,10,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 8 [8,8,9,9,9,1,6,7,7,1,4,10,10] = [16,16,17,18,18,10,7,13,14,8,5,5,2]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 9 [16,16,17,18,18,10,7,13,14,8,5,5,2] = [14,14,16,18,18,1,16,7,9,17,10,10,4]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 10 [14,14,16,18,18,1,16,7,9,17,10,10,4] = [10,10,12,16,18,10,8,14,17,7,9,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 11 [10,10,12,16,18,10,8,14,17,7,9,2,5] = [2,2,6,14,18,1,18,9,15,15,18,4,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 12 [2,2,6,14,18,1,18,9,15,15,18,4,10] = [4,4,8,11,14,10,10,9,6,12,15,13,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 13 [4,4,8,11,14,10,10,9,6,12,15,13,5] = [8,8,17,3,10,2,1,9,14,5,12,7,11]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
  · change capStepB 14 [8,8,17,3,10,2,1,9,14,5,12,7,11] (extractNext 13 14 [8,8,17,3,10,2,1,9,14,5,12,7,11]) = false
    simp [capStepB, acceptB, List.all, extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]

private def trace_12_2 : Nat → List Nat
  | 0 => [0,0,12,18,10,10,0,1,1,4,1,1,4]
  | 1 => [2,0,3,12,10,2,1,1,2,5,5,2,5]
  | 2 => [4,0,7,5,1,5,2,2,4,10,10,4,10]
  | 3 => [12,4,7,12,6,6,7,4,6,5,2,5,5]
  | 4 => [5,9,15,4,13,12,14,8,12,10,4,10,10]
  | 5 => [10,15,5,10,8,7,8,13,11,4,5,5,2]
  | 6 => [2,11,12,0,17,14,17,7,3,9,10,10,4]
  | 7 => [4,4,5,3,8,13,13,15,10,13,0,2,5]
  | 8 => [8,10,6,17,7,8,12,2,7,1,4,10,10]
  | 9 => [16,9,7,14,15,15,11,5,9,8,5,5,2]
  | 10 => [13,9,16,9,12,12,3,11,18,16,10,10,4]
  | 11 => [9,4,7,7,3,6,6,5,11,16,8,2,5]
  | _ => []

private theorem certificate_12_2 : Certificate 12 2 := by
  unfold Certificate
  refine ⟨11, trace_12_2, by decide, ?_, ?_, ?_⟩
  · change [0,0,12,18,10,10,0,1,1,4,1,1,4] = root 12 (16+2)
    rfl
  · intro j
    rcases j with ⟨j,hj⟩
    have hc : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 := by omega
    rcases hc with h|h|h|h|h|h|h|h|h|h|h
    · subst j
      change extractNext 13 0 [0,0,12,18,10,10,0,1,1,4,1,1,4] = [2,0,3,12,10,2,1,1,2,5,5,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 1 [2,0,3,12,10,2,1,1,2,5,5,2,5] = [4,0,7,5,1,5,2,2,4,10,10,4,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 2 [4,0,7,5,1,5,2,2,4,10,10,4,10] = [12,4,7,12,6,6,7,4,6,5,2,5,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 3 [12,4,7,12,6,6,7,4,6,5,2,5,5] = [5,9,15,4,13,12,14,8,12,10,4,10,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 4 [5,9,15,4,13,12,14,8,12,10,4,10,10] = [10,15,5,10,8,7,8,13,11,4,5,5,2]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 5 [10,15,5,10,8,7,8,13,11,4,5,5,2] = [2,11,12,0,17,14,17,7,3,9,10,10,4]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 6 [2,11,12,0,17,14,17,7,3,9,10,10,4] = [4,4,5,3,8,13,13,15,10,13,0,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 7 [4,4,5,3,8,13,13,15,10,13,0,2,5] = [8,10,6,17,7,8,12,2,7,1,4,10,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 8 [8,10,6,17,7,8,12,2,7,1,4,10,10] = [16,9,7,14,15,15,11,5,9,8,5,5,2]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 9 [16,9,7,14,15,15,11,5,9,8,5,5,2] = [13,9,16,9,12,12,3,11,18,16,10,10,4]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 10 [13,9,16,9,12,12,3,11,18,16,10,10,4] = [9,4,7,7,3,6,6,5,11,16,8,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
  · change capStepB 11 [9,4,7,7,3,6,6,5,11,16,8,2,5] (extractNext 13 11 [9,4,7,7,3,6,6,5,11,16,8,2,5]) = false
    simp [capStepB, acceptB, List.all, extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]

theorem certificate_12 : ∀ b : Fin 3, Certificate 12 b.val := by
  intro b
  rcases b with ⟨b,hb⟩
  have hc : b=0 ∨ b=1 ∨ b=2 := by omega
  rcases hc with h|h|h
  · subst b; exact certificate_12_0
  · subst b; exact certificate_12_1
  · subst b; exact certificate_12_2

end P196ResidualCylinder10.FiniteKernel

#print axioms P196ResidualCylinder10.FiniteKernel.certificate_12

import P196.ResidualCylinder10.KernelDefs

namespace P196ResidualCylinder10.FiniteKernel
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private def trace_15_0 : Nat → List Nat
  | 0 => [0,0,15,16,10,10,0,1,1,4,1,1,4]
  | 1 => [2,0,6,13,8,2,1,1,2,5,5,2,5]
  | 2 => [4,0,13,6,17,4,2,2,4,10,10,4,10]
  | 3 => [12,4,4,10,14,12,6,4,6,5,2,5,5]
  | 4 => [5,9,9,1,10,5,13,8,12,10,4,10,10]
  | 5 => [10,14,18,10,2,6,9,12,11,4,5,5,2]
  | 6 => [2,10,18,1,5,13,9,5,3,9,10,10,4]
  | 7 => [4,3,10,10,6,9,3,15,8,13,0,2,5]
  | 8 => [7,1,1,13,18,7,10,18,6,1,4,10,10]
  | 9 => [15,8,2,5,13,16,8,10,15,7,5,5,2]
  | 10 => [11,17,4,11,7,13,18,1,11,15,10,10,4]
  | 11 => [7,10,12,6,9,11,13,10,3,8,7,2,5]
  | _ => []

private theorem certificate_15_0 : Certificate 15 0 := by
  unfold Certificate
  refine ⟨11, trace_15_0, by decide, ?_, ?_, ?_⟩
  · change [0,0,15,16,10,10,0,1,1,4,1,1,4] = root 15 (16+0)
    rfl
  · intro j
    rcases j with ⟨j,hj⟩
    have hc : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 := by omega
    rcases hc with h|h|h|h|h|h|h|h|h|h|h
    · subst j
      change extractNext 13 0 [0,0,15,16,10,10,0,1,1,4,1,1,4] = [2,0,6,13,8,2,1,1,2,5,5,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 1 [2,0,6,13,8,2,1,1,2,5,5,2,5] = [4,0,13,6,17,4,2,2,4,10,10,4,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 2 [4,0,13,6,17,4,2,2,4,10,10,4,10] = [12,4,4,10,14,12,6,4,6,5,2,5,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 3 [12,4,4,10,14,12,6,4,6,5,2,5,5] = [5,9,9,1,10,5,13,8,12,10,4,10,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 4 [5,9,9,1,10,5,13,8,12,10,4,10,10] = [10,14,18,10,2,6,9,12,11,4,5,5,2]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 5 [10,14,18,10,2,6,9,12,11,4,5,5,2] = [2,10,18,1,5,13,9,5,3,9,10,10,4]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 6 [2,10,18,1,5,13,9,5,3,9,10,10,4] = [4,3,10,10,6,9,3,15,8,13,0,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 7 [4,3,10,10,6,9,3,15,8,13,0,2,5] = [7,1,1,13,18,7,10,18,6,1,4,10,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 8 [7,1,1,13,18,7,10,18,6,1,4,10,10] = [15,8,2,5,13,16,8,10,15,7,5,5,2]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 9 [15,8,2,5,13,16,8,10,15,7,5,5,2] = [11,17,4,11,7,13,18,1,11,15,10,10,4]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 10 [11,17,4,11,7,13,18,1,11,15,10,10,4] = [7,10,12,6,9,11,13,10,3,8,7,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
  · change capStepB 11 [7,10,12,6,9,11,13,10,3,8,7,2,5] (extractNext 13 11 [7,10,12,6,9,11,13,10,3,8,7,2,5]) = false
    simp [capStepB, acceptB, List.all, extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]

private def trace_15_1 : Nat → List Nat
  | 0 => [0,0,15,17,10,10,0,1,1,4,1,1,4]
  | 1 => [2,0,6,14,9,2,1,1,2,5,5,2,5]
  | 2 => [4,0,13,8,9,5,2,2,4,10,10,4,10]
  | 3 => [12,4,4,12,17,14,7,4,6,5,2,5,5]
  | 4 => [5,9,9,5,16,9,15,8,12,10,4,10,10]
  | 5 => [10,14,18,14,12,7,6,14,11,4,5,5,2]
  | 6 => [2,10,18,10,5,15,13,9,3,9,10,10,4]
  | 7 => [4,3,10,10,6,11,10,3,13,13,0,2,5]
  | 8 => [7,1,1,14,3,1,8,7,7,1,4,10,10]
  | 9 => [15,8,2,6,8,4,9,15,14,8,5,5,2]
  | 10 => [11,17,4,12,16,9,9,11,9,17,10,10,4]
  | 11 => [7,10,12,7,10,7,0,2,2,8,9,2,5]
  | _ => []

private theorem certificate_15_1 : Certificate 15 1 := by
  unfold Certificate
  refine ⟨11, trace_15_1, by decide, ?_, ?_, ?_⟩
  · change [0,0,15,17,10,10,0,1,1,4,1,1,4] = root 15 (16+1)
    rfl
  · intro j
    rcases j with ⟨j,hj⟩
    have hc : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 := by omega
    rcases hc with h|h|h|h|h|h|h|h|h|h|h
    · subst j
      change extractNext 13 0 [0,0,15,17,10,10,0,1,1,4,1,1,4] = [2,0,6,14,9,2,1,1,2,5,5,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 1 [2,0,6,14,9,2,1,1,2,5,5,2,5] = [4,0,13,8,9,5,2,2,4,10,10,4,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 2 [4,0,13,8,9,5,2,2,4,10,10,4,10] = [12,4,4,12,17,14,7,4,6,5,2,5,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 3 [12,4,4,12,17,14,7,4,6,5,2,5,5] = [5,9,9,5,16,9,15,8,12,10,4,10,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 4 [5,9,9,5,16,9,15,8,12,10,4,10,10] = [10,14,18,14,12,7,6,14,11,4,5,5,2]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 5 [10,14,18,14,12,7,6,14,11,4,5,5,2] = [2,10,18,10,5,15,13,9,3,9,10,10,4]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 6 [2,10,18,10,5,15,13,9,3,9,10,10,4] = [4,3,10,10,6,11,10,3,13,13,0,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 7 [4,3,10,10,6,11,10,3,13,13,0,2,5] = [7,1,1,14,3,1,8,7,7,1,4,10,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 8 [7,1,1,14,3,1,8,7,7,1,4,10,10] = [15,8,2,6,8,4,9,15,14,8,5,5,2]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 9 [15,8,2,6,8,4,9,15,14,8,5,5,2] = [11,17,4,12,16,9,9,11,9,17,10,10,4]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 10 [11,17,4,12,16,9,9,11,9,17,10,10,4] = [7,10,12,7,10,7,0,2,2,8,9,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
  · change capStepB 11 [7,10,12,7,10,7,0,2,2,8,9,2,5] (extractNext 13 11 [7,10,12,7,10,7,0,2,2,8,9,2,5]) = false
    simp [capStepB, acceptB, List.all, extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]

private def trace_15_2 : Nat → List Nat
  | 0 => [0,0,15,18,10,10,0,1,1,4,1,1,4]
  | 1 => [2,0,6,15,10,2,1,1,2,5,5,2,5]
  | 2 => [4,0,13,11,1,5,2,2,4,10,10,4,10]
  | 3 => [12,4,4,6,3,6,7,4,6,5,2,5,5]
  | 4 => [5,9,8,12,6,12,14,8,12,10,4,10,10]
  | 5 => [10,14,17,11,9,9,8,13,11,4,5,5,2]
  | 6 => [2,10,16,3,9,9,18,7,3,9,10,10,4]
  | 7 => [4,3,8,10,13,9,8,16,10,13,0,2,5]
  | 8 => [6,17,1,7,9,18,13,2,7,1,4,10,10]
  | 9 => [14,14,9,8,17,8,13,6,9,8,5,5,2]
  | 10 => [10,9,9,18,14,18,6,13,18,16,10,10,4]
  | 11 => [6,1,0,9,14,14,15,10,13,16,8,2,5]
  | _ => []

private theorem certificate_15_2 : Certificate 15 2 := by
  unfold Certificate
  refine ⟨11, trace_15_2, by decide, ?_, ?_, ?_⟩
  · change [0,0,15,18,10,10,0,1,1,4,1,1,4] = root 15 (16+2)
    rfl
  · intro j
    rcases j with ⟨j,hj⟩
    have hc : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 := by omega
    rcases hc with h|h|h|h|h|h|h|h|h|h|h
    · subst j
      change extractNext 13 0 [0,0,15,18,10,10,0,1,1,4,1,1,4] = [2,0,6,15,10,2,1,1,2,5,5,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 1 [2,0,6,15,10,2,1,1,2,5,5,2,5] = [4,0,13,11,1,5,2,2,4,10,10,4,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 2 [4,0,13,11,1,5,2,2,4,10,10,4,10] = [12,4,4,6,3,6,7,4,6,5,2,5,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 3 [12,4,4,6,3,6,7,4,6,5,2,5,5] = [5,9,8,12,6,12,14,8,12,10,4,10,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 4 [5,9,8,12,6,12,14,8,12,10,4,10,10] = [10,14,17,11,9,9,8,13,11,4,5,5,2]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 5 [10,14,17,11,9,9,8,13,11,4,5,5,2] = [2,10,16,3,9,9,18,7,3,9,10,10,4]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 6 [2,10,16,3,9,9,18,7,3,9,10,10,4] = [4,3,8,10,13,9,8,16,10,13,0,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 7 [4,3,8,10,13,9,8,16,10,13,0,2,5] = [6,17,1,7,9,18,13,2,7,1,4,10,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 8 [6,17,1,7,9,18,13,2,7,1,4,10,10] = [14,14,9,8,17,8,13,6,9,8,5,5,2]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 9 [14,14,9,8,17,8,13,6,9,8,5,5,2] = [10,9,9,18,14,18,6,13,18,16,10,10,4]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 10 [10,9,9,18,14,18,6,13,18,16,10,10,4] = [6,1,0,9,14,14,15,10,13,16,8,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
  · change capStepB 11 [6,1,0,9,14,14,15,10,13,16,8,2,5] (extractNext 13 11 [6,1,0,9,14,14,15,10,13,16,8,2,5]) = false
    simp [capStepB, acceptB, List.all, extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]

theorem certificate_15 : ∀ b : Fin 3, Certificate 15 b.val := by
  intro b
  rcases b with ⟨b,hb⟩
  have hc : b=0 ∨ b=1 ∨ b=2 := by omega
  rcases hc with h|h|h
  · subst b; exact certificate_15_0
  · subst b; exact certificate_15_1
  · subst b; exact certificate_15_2

end P196ResidualCylinder10.FiniteKernel

#print axioms P196ResidualCylinder10.FiniteKernel.certificate_15

import P196.ResidualCylinder10.KernelDefs

namespace P196ResidualCylinder10.FiniteKernel
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private def trace_14_0 : Nat → List Nat
  | 0 => [0,0,14,16,10,10,0,1,1,4,1,1,4]
  | 1 => [2,0,5,12,8,2,1,1,2,5,5,2,5]
  | 2 => [4,0,11,4,17,4,2,2,4,10,10,4,10]
  | 3 => [12,4,2,6,12,12,6,4,6,5,2,5,5]
  | 4 => [5,9,4,13,5,5,13,8,12,10,4,10,10]
  | 5 => [10,14,13,8,9,10,9,12,11,4,5,5,2]
  | 6 => [2,10,7,18,9,1,0,6,3,9,10,10,4]
  | 7 => [4,3,8,16,8,11,1,6,9,13,0,2,5]
  | 8 => [6,17,12,18,2,3,13,9,6,1,4,10,10]
  | 9 => [14,14,11,12,11,5,7,3,16,7,5,5,2]
  | 10 => [10,10,4,6,3,11,14,7,12,15,10,10,4]
  | 11 => [6,2,5,10,9,5,7,12,10,9,7,2,5]
  | _ => []

private theorem certificate_14_0 : Certificate 14 0 := by
  unfold Certificate
  refine ⟨11, trace_14_0, by decide, ?_, ?_, ?_⟩
  · change [0,0,14,16,10,10,0,1,1,4,1,1,4] = root 14 (16+0)
    rfl
  · intro j
    rcases j with ⟨j,hj⟩
    have hc : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 := by omega
    rcases hc with h|h|h|h|h|h|h|h|h|h|h
    · subst j
      change extractNext 13 0 [0,0,14,16,10,10,0,1,1,4,1,1,4] = [2,0,5,12,8,2,1,1,2,5,5,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 1 [2,0,5,12,8,2,1,1,2,5,5,2,5] = [4,0,11,4,17,4,2,2,4,10,10,4,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 2 [4,0,11,4,17,4,2,2,4,10,10,4,10] = [12,4,2,6,12,12,6,4,6,5,2,5,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 3 [12,4,2,6,12,12,6,4,6,5,2,5,5] = [5,9,4,13,5,5,13,8,12,10,4,10,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 4 [5,9,4,13,5,5,13,8,12,10,4,10,10] = [10,14,13,8,9,10,9,12,11,4,5,5,2]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 5 [10,14,13,8,9,10,9,12,11,4,5,5,2] = [2,10,7,18,9,1,0,6,3,9,10,10,4]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 6 [2,10,7,18,9,1,0,6,3,9,10,10,4] = [4,3,8,16,8,11,1,6,9,13,0,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 7 [4,3,8,16,8,11,1,6,9,13,0,2,5] = [6,17,12,18,2,3,13,9,6,1,4,10,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 8 [6,17,12,18,2,3,13,9,6,1,4,10,10] = [14,14,11,12,11,5,7,3,16,7,5,5,2]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 9 [14,14,11,12,11,5,7,3,16,7,5,5,2] = [10,10,4,6,3,11,14,7,12,15,10,10,4]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 10 [10,10,4,6,3,11,14,7,12,15,10,10,4] = [6,2,5,10,9,5,7,12,10,9,7,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
  · change capStepB 11 [6,2,5,10,9,5,7,12,10,9,7,2,5] (extractNext 13 11 [6,2,5,10,9,5,7,12,10,9,7,2,5]) = false
    simp [capStepB, acceptB, List.all, extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]

private def trace_14_1 : Nat → List Nat
  | 0 => [0,0,14,17,10,10,0,1,1,4,1,1,4]
  | 1 => [2,0,5,13,9,2,1,1,2,5,5,2,5]
  | 2 => [4,0,11,6,9,5,2,2,4,10,10,4,10]
  | 3 => [12,4,2,8,15,14,7,4,6,5,2,5,5]
  | 4 => [5,9,4,17,11,9,15,8,12,10,4,10,10]
  | 5 => [10,14,13,12,10,2,6,14,11,4,5,5,2]
  | 6 => [2,10,8,6,1,5,13,9,3,9,10,10,4]
  | 7 => [4,3,9,14,7,6,9,3,13,13,0,2,5]
  | 8 => [7,9,8,15,12,18,7,7,7,1,4,10,10]
  | 9 => [15,16,17,14,9,12,16,14,14,8,5,5,2]
  | 10 => [12,14,16,10,0,6,14,10,9,17,10,10,4]
  | 11 => [8,8,12,8,1,6,11,6,1,8,9,2,5]
  | _ => []

private theorem certificate_14_1 : Certificate 14 1 := by
  unfold Certificate
  refine ⟨11, trace_14_1, by decide, ?_, ?_, ?_⟩
  · change [0,0,14,17,10,10,0,1,1,4,1,1,4] = root 14 (16+1)
    rfl
  · intro j
    rcases j with ⟨j,hj⟩
    have hc : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 := by omega
    rcases hc with h|h|h|h|h|h|h|h|h|h|h
    · subst j
      change extractNext 13 0 [0,0,14,17,10,10,0,1,1,4,1,1,4] = [2,0,5,13,9,2,1,1,2,5,5,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 1 [2,0,5,13,9,2,1,1,2,5,5,2,5] = [4,0,11,6,9,5,2,2,4,10,10,4,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 2 [4,0,11,6,9,5,2,2,4,10,10,4,10] = [12,4,2,8,15,14,7,4,6,5,2,5,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 3 [12,4,2,8,15,14,7,4,6,5,2,5,5] = [5,9,4,17,11,9,15,8,12,10,4,10,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 4 [5,9,4,17,11,9,15,8,12,10,4,10,10] = [10,14,13,12,10,2,6,14,11,4,5,5,2]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 5 [10,14,13,12,10,2,6,14,11,4,5,5,2] = [2,10,8,6,1,5,13,9,3,9,10,10,4]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 6 [2,10,8,6,1,5,13,9,3,9,10,10,4] = [4,3,9,14,7,6,9,3,13,13,0,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 7 [4,3,9,14,7,6,9,3,13,13,0,2,5] = [7,9,8,15,12,18,7,7,7,1,4,10,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 8 [7,9,8,15,12,18,7,7,7,1,4,10,10] = [15,16,17,14,9,12,16,14,14,8,5,5,2]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 9 [15,16,17,14,9,12,16,14,14,8,5,5,2] = [12,14,16,10,0,6,14,10,9,17,10,10,4]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 10 [12,14,16,10,0,6,14,10,9,17,10,10,4] = [8,8,12,8,1,6,11,6,1,8,9,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
  · change capStepB 11 [8,8,12,8,1,6,11,6,1,8,9,2,5] (extractNext 13 11 [8,8,12,8,1,6,11,6,1,8,9,2,5]) = false
    simp [capStepB, acceptB, List.all, extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]

private def trace_14_2 : Nat → List Nat
  | 0 => [0,0,14,18,10,10,0,1,1,4,1,1,4]
  | 1 => [2,0,5,14,10,2,1,1,2,5,5,2,5]
  | 2 => [4,0,11,9,1,5,2,2,4,10,10,4,10]
  | 3 => [12,4,2,1,11,6,7,4,6,5,2,5,5]
  | 4 => [5,9,4,3,2,13,14,8,12,10,4,10,10]
  | 5 => [10,14,13,7,5,6,9,13,11,4,5,5,2]
  | 6 => [2,10,7,15,10,13,9,7,3,9,10,10,4]
  | 7 => [4,3,8,13,7,5,3,17,10,13,0,2,5]
  | 8 => [6,17,6,15,10,7,15,2,7,1,4,10,10]
  | 9 => [14,14,14,12,7,8,13,8,9,8,5,5,2]
  | 10 => [10,10,10,5,15,17,6,17,18,16,10,10,4]
  | 11 => [6,2,2,6,11,14,14,14,17,16,8,2,5]
  | _ => []

private theorem certificate_14_2 : Certificate 14 2 := by
  unfold Certificate
  refine ⟨11, trace_14_2, by decide, ?_, ?_, ?_⟩
  · change [0,0,14,18,10,10,0,1,1,4,1,1,4] = root 14 (16+2)
    rfl
  · intro j
    rcases j with ⟨j,hj⟩
    have hc : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 := by omega
    rcases hc with h|h|h|h|h|h|h|h|h|h|h
    · subst j
      change extractNext 13 0 [0,0,14,18,10,10,0,1,1,4,1,1,4] = [2,0,5,14,10,2,1,1,2,5,5,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 1 [2,0,5,14,10,2,1,1,2,5,5,2,5] = [4,0,11,9,1,5,2,2,4,10,10,4,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 2 [4,0,11,9,1,5,2,2,4,10,10,4,10] = [12,4,2,1,11,6,7,4,6,5,2,5,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 3 [12,4,2,1,11,6,7,4,6,5,2,5,5] = [5,9,4,3,2,13,14,8,12,10,4,10,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 4 [5,9,4,3,2,13,14,8,12,10,4,10,10] = [10,14,13,7,5,6,9,13,11,4,5,5,2]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 5 [10,14,13,7,5,6,9,13,11,4,5,5,2] = [2,10,7,15,10,13,9,7,3,9,10,10,4]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 6 [2,10,7,15,10,13,9,7,3,9,10,10,4] = [4,3,8,13,7,5,3,17,10,13,0,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 7 [4,3,8,13,7,5,3,17,10,13,0,2,5] = [6,17,6,15,10,7,15,2,7,1,4,10,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 8 [6,17,6,15,10,7,15,2,7,1,4,10,10] = [14,14,14,12,7,8,13,8,9,8,5,5,2]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 9 [14,14,14,12,7,8,13,8,9,8,5,5,2] = [10,10,10,5,15,17,6,17,18,16,10,10,4]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 10 [10,10,10,5,15,17,6,17,18,16,10,10,4] = [6,2,2,6,11,14,14,14,17,16,8,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
  · change capStepB 11 [6,2,2,6,11,14,14,14,17,16,8,2,5] (extractNext 13 11 [6,2,2,6,11,14,14,14,17,16,8,2,5]) = false
    simp [capStepB, acceptB, List.all, extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]

theorem certificate_14 : ∀ b : Fin 3, Certificate 14 b.val := by
  intro b
  rcases b with ⟨b,hb⟩
  have hc : b=0 ∨ b=1 ∨ b=2 := by omega
  rcases hc with h|h|h
  · subst b; exact certificate_14_0
  · subst b; exact certificate_14_1
  · subst b; exact certificate_14_2

end P196ResidualCylinder10.FiniteKernel

#print axioms P196ResidualCylinder10.FiniteKernel.certificate_14

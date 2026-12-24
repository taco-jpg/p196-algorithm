import P196.ResidualCylinder10.KernelDefs

namespace P196ResidualCylinder10.FiniteKernel
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private def trace_11_0 : Nat → List Nat
  | 0 => [0,0,11,16,10,10,0,1,1,4,1,1,4]
  | 1 => [2,0,2,9,8,2,1,1,2,5,5,2,5]
  | 2 => [4,0,4,18,16,4,2,2,4,10,10,4,10]
  | 3 => [12,4,4,13,16,11,6,4,6,5,2,5,5]
  | 4 => [5,9,9,7,14,3,13,8,12,10,4,10,10]
  | 5 => [10,14,18,16,12,8,7,12,11,4,5,5,2]
  | 6 => [2,10,18,14,5,17,15,5,3,9,10,10,4]
  | 7 => [4,3,10,14,10,13,14,11,8,13,0,2,5]
  | 8 => [7,1,10,2,8,10,3,18,6,1,4,10,10]
  | 9 => [15,8,2,3,10,9,4,12,15,7,5,5,2]
  | 10 => [11,17,4,7,0,9,10,5,11,15,10,10,4]
  | 11 => [7,10,12,11,7,10,0,6,7,8,7,2,5]
  | _ => []

private theorem certificate_11_0 : Certificate 11 0 := by
  unfold Certificate
  refine ⟨11, trace_11_0, by decide, ?_, ?_, ?_⟩
  · change [0,0,11,16,10,10,0,1,1,4,1,1,4] = root 11 (16+0)
    rfl
  · intro j
    rcases j with ⟨j,hj⟩
    have hc : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 := by omega
    rcases hc with h|h|h|h|h|h|h|h|h|h|h
    · subst j
      change extractNext 13 0 [0,0,11,16,10,10,0,1,1,4,1,1,4] = [2,0,2,9,8,2,1,1,2,5,5,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 1 [2,0,2,9,8,2,1,1,2,5,5,2,5] = [4,0,4,18,16,4,2,2,4,10,10,4,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 2 [4,0,4,18,16,4,2,2,4,10,10,4,10] = [12,4,4,13,16,11,6,4,6,5,2,5,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 3 [12,4,4,13,16,11,6,4,6,5,2,5,5] = [5,9,9,7,14,3,13,8,12,10,4,10,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 4 [5,9,9,7,14,3,13,8,12,10,4,10,10] = [10,14,18,16,12,8,7,12,11,4,5,5,2]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 5 [10,14,18,16,12,8,7,12,11,4,5,5,2] = [2,10,18,14,5,17,15,5,3,9,10,10,4]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 6 [2,10,18,14,5,17,15,5,3,9,10,10,4] = [4,3,10,14,10,13,14,11,8,13,0,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 7 [4,3,10,14,10,13,14,11,8,13,0,2,5] = [7,1,10,2,8,10,3,18,6,1,4,10,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 8 [7,1,10,2,8,10,3,18,6,1,4,10,10] = [15,8,2,3,10,9,4,12,15,7,5,5,2]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 9 [15,8,2,3,10,9,4,12,15,7,5,5,2] = [11,17,4,7,0,9,10,5,11,15,10,10,4]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 10 [11,17,4,7,0,9,10,5,11,15,10,10,4] = [7,10,12,11,7,10,0,6,7,8,7,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
  · change capStepB 11 [7,10,12,11,7,10,0,6,7,8,7,2,5] (extractNext 13 11 [7,10,12,11,7,10,0,6,7,8,7,2,5]) = false
    simp [capStepB, acceptB, List.all, extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]

private def trace_11_1 : Nat → List Nat
  | 0 => [0,0,11,17,10,10,0,1,1,4,1,1,4]
  | 1 => [2,0,2,10,9,2,1,1,2,5,5,2,5]
  | 2 => [4,0,5,0,9,5,2,2,4,10,10,4,10]
  | 3 => [12,4,5,5,9,14,7,4,6,5,2,5,5]
  | 4 => [5,9,10,11,9,8,15,8,12,10,4,10,10]
  | 5 => [10,15,0,3,1,18,14,14,11,4,5,5,2]
  | 6 => [2,11,1,6,3,17,10,10,3,9,10,10,4]
  | 7 => [4,4,3,7,9,11,9,2,4,13,0,2,5]
  | 8 => [8,6,15,9,2,9,5,9,6,1,4,10,10]
  | 9 => [16,14,12,5,12,11,14,14,15,7,5,5,2]
  | 10 => [14,10,5,12,5,4,10,10,11,15,10,10,4]
  | 11 => [10,6,6,8,8,9,5,2,3,8,7,2,5]
  | 12 => [1,13,12,16,16,18,10,4,6,16,14,4,10]
  | 13 => [3,5,7,10,14,16,10,5,10,13,12,9,5]
  | 14 => [6,10,15,1,10,14,1,12,1,8,5,9,11]
  | _ => []

private theorem certificate_11_1 : Certificate 11 1 := by
  unfold Certificate
  refine ⟨14, trace_11_1, by decide, ?_, ?_, ?_⟩
  · change [0,0,11,17,10,10,0,1,1,4,1,1,4] = root 11 (16+1)
    rfl
  · intro j
    rcases j with ⟨j,hj⟩
    have hc : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 := by omega
    rcases hc with h|h|h|h|h|h|h|h|h|h|h|h|h|h
    · subst j
      change extractNext 13 0 [0,0,11,17,10,10,0,1,1,4,1,1,4] = [2,0,2,10,9,2,1,1,2,5,5,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 1 [2,0,2,10,9,2,1,1,2,5,5,2,5] = [4,0,5,0,9,5,2,2,4,10,10,4,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 2 [4,0,5,0,9,5,2,2,4,10,10,4,10] = [12,4,5,5,9,14,7,4,6,5,2,5,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 3 [12,4,5,5,9,14,7,4,6,5,2,5,5] = [5,9,10,11,9,8,15,8,12,10,4,10,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 4 [5,9,10,11,9,8,15,8,12,10,4,10,10] = [10,15,0,3,1,18,14,14,11,4,5,5,2]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 5 [10,15,0,3,1,18,14,14,11,4,5,5,2] = [2,11,1,6,3,17,10,10,3,9,10,10,4]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 6 [2,11,1,6,3,17,10,10,3,9,10,10,4] = [4,4,3,7,9,11,9,2,4,13,0,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 7 [4,4,3,7,9,11,9,2,4,13,0,2,5] = [8,6,15,9,2,9,5,9,6,1,4,10,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 8 [8,6,15,9,2,9,5,9,6,1,4,10,10] = [16,14,12,5,12,11,14,14,15,7,5,5,2]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 9 [16,14,12,5,12,11,14,14,15,7,5,5,2] = [14,10,5,12,5,4,10,10,11,15,10,10,4]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 10 [14,10,5,12,5,4,10,10,11,15,10,10,4] = [10,6,6,8,8,9,5,2,3,8,7,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 11 [10,6,6,8,8,9,5,2,3,8,7,2,5] = [1,13,12,16,16,18,10,4,6,16,14,4,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 12 [1,13,12,16,16,18,10,4,6,16,14,4,10] = [3,5,7,10,14,16,10,5,10,13,12,9,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 13 [3,5,7,10,14,16,10,5,10,13,12,9,5] = [6,10,15,1,10,14,1,12,1,8,5,9,11]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
  · change capStepB 14 [6,10,15,1,10,14,1,12,1,8,5,9,11] (extractNext 13 14 [6,10,15,1,10,14,1,12,1,8,5,9,11]) = false
    simp [capStepB, acceptB, List.all, extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]

private def trace_11_2 : Nat → List Nat
  | 0 => [0,0,11,18,10,10,0,1,1,4,1,1,4]
  | 1 => [2,0,2,11,10,2,1,1,2,5,5,2,5]
  | 2 => [4,0,5,3,1,5,2,2,4,10,10,4,10]
  | 3 => [12,4,5,8,4,6,7,4,6,5,2,5,5]
  | 4 => [5,9,10,16,8,12,14,8,12,10,4,10,10]
  | 5 => [10,15,0,8,15,11,8,13,11,4,5,5,2]
  | 6 => [2,11,1,17,11,3,18,7,3,9,10,10,4]
  | 7 => [4,4,3,9,10,5,12,16,10,13,0,2,5]
  | 8 => [8,7,9,0,12,5,14,2,7,1,4,10,10]
  | 9 => [16,15,16,9,3,8,10,7,9,8,5,5,2]
  | 10 => [14,12,13,9,7,17,0,15,18,16,10,10,4]
  | 11 => [10,8,7,3,17,15,8,6,15,16,8,2,5]
  | 12 => [1,17,14,7,15,11,17,13,11,13,17,4,10]
  | 13 => [3,9,13,12,13,8,10,12,6,6,12,12,5]
  | 14 => [7,9,7,6,7,18,1,5,13,13,5,5,11]
  | _ => []

private theorem certificate_11_2 : Certificate 11 2 := by
  unfold Certificate
  refine ⟨14, trace_11_2, by decide, ?_, ?_, ?_⟩
  · change [0,0,11,18,10,10,0,1,1,4,1,1,4] = root 11 (16+2)
    rfl
  · intro j
    rcases j with ⟨j,hj⟩
    have hc : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 := by omega
    rcases hc with h|h|h|h|h|h|h|h|h|h|h|h|h|h
    · subst j
      change extractNext 13 0 [0,0,11,18,10,10,0,1,1,4,1,1,4] = [2,0,2,11,10,2,1,1,2,5,5,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 1 [2,0,2,11,10,2,1,1,2,5,5,2,5] = [4,0,5,3,1,5,2,2,4,10,10,4,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 2 [4,0,5,3,1,5,2,2,4,10,10,4,10] = [12,4,5,8,4,6,7,4,6,5,2,5,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 3 [12,4,5,8,4,6,7,4,6,5,2,5,5] = [5,9,10,16,8,12,14,8,12,10,4,10,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 4 [5,9,10,16,8,12,14,8,12,10,4,10,10] = [10,15,0,8,15,11,8,13,11,4,5,5,2]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 5 [10,15,0,8,15,11,8,13,11,4,5,5,2] = [2,11,1,17,11,3,18,7,3,9,10,10,4]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 6 [2,11,1,17,11,3,18,7,3,9,10,10,4] = [4,4,3,9,10,5,12,16,10,13,0,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 7 [4,4,3,9,10,5,12,16,10,13,0,2,5] = [8,7,9,0,12,5,14,2,7,1,4,10,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 8 [8,7,9,0,12,5,14,2,7,1,4,10,10] = [16,15,16,9,3,8,10,7,9,8,5,5,2]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 9 [16,15,16,9,3,8,10,7,9,8,5,5,2] = [14,12,13,9,7,17,0,15,18,16,10,10,4]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 10 [14,12,13,9,7,17,0,15,18,16,10,10,4] = [10,8,7,3,17,15,8,6,15,16,8,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 11 [10,8,7,3,17,15,8,6,15,16,8,2,5] = [1,17,14,7,15,11,17,13,11,13,17,4,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 12 [1,17,14,7,15,11,17,13,11,13,17,4,10] = [3,9,13,12,13,8,10,12,6,6,12,12,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 13 [3,9,13,12,13,8,10,12,6,6,12,12,5] = [7,9,7,6,7,18,1,5,13,13,5,5,11]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
  · change capStepB 14 [7,9,7,6,7,18,1,5,13,13,5,5,11] (extractNext 13 14 [7,9,7,6,7,18,1,5,13,13,5,5,11]) = false
    simp [capStepB, acceptB, List.all, extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]

theorem certificate_11 : ∀ b : Fin 3, Certificate 11 b.val := by
  intro b
  rcases b with ⟨b,hb⟩
  have hc : b=0 ∨ b=1 ∨ b=2 := by omega
  rcases hc with h|h|h
  · subst b; exact certificate_11_0
  · subst b; exact certificate_11_1
  · subst b; exact certificate_11_2

end P196ResidualCylinder10.FiniteKernel

#print axioms P196ResidualCylinder10.FiniteKernel.certificate_11

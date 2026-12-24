import P196.ResidualCylinder10.KernelDefs

namespace P196ResidualCylinder10.FiniteKernel
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private def trace_17_0 : Nat → List Nat
  | 0 => [0,0,17,16,10,10,0,1,1,4,1,1,4]
  | 1 => [2,0,8,15,8,2,1,1,2,5,5,2,5]
  | 2 => [4,0,17,10,17,4,2,2,4,10,10,4,10]
  | 3 => [12,4,8,9,9,12,6,4,6,5,2,5,5]
  | 4 => [5,9,17,9,9,4,13,8,12,10,4,10,10]
  | 5 => [10,15,7,7,9,14,8,12,11,4,5,5,2]
  | 6 => [2,11,15,15,9,8,18,5,3,9,10,10,4]
  | 7 => [4,4,8,12,5,18,17,14,8,13,0,2,5]
  | 8 => [8,17,4,12,17,16,9,18,6,1,4,10,10]
  | 9 => [16,16,12,7,11,15,7,9,15,7,5,5,2]
  | 10 => [14,14,5,16,3,11,16,9,10,15,10,10,4]
  | 11 => [10,10,10,12,10,5,9,7,1,7,7,2,5]
  | 12 => [2,2,2,6,1,11,18,14,2,14,14,4,10]
  | 13 => [4,4,4,8,7,3,11,14,7,7,10,9,5]
  | 14 => [8,8,8,16,14,7,3,9,15,15,0,9,11]
  | _ => []

private theorem certificate_17_0 : Certificate 17 0 := by
  unfold Certificate
  refine ⟨14, trace_17_0, by decide, ?_, ?_, ?_⟩
  · change [0,0,17,16,10,10,0,1,1,4,1,1,4] = root 17 (16+0)
    rfl
  · intro j
    rcases j with ⟨j,hj⟩
    have hc : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 := by omega
    rcases hc with h|h|h|h|h|h|h|h|h|h|h|h|h|h
    · subst j
      change extractNext 13 0 [0,0,17,16,10,10,0,1,1,4,1,1,4] = [2,0,8,15,8,2,1,1,2,5,5,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 1 [2,0,8,15,8,2,1,1,2,5,5,2,5] = [4,0,17,10,17,4,2,2,4,10,10,4,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 2 [4,0,17,10,17,4,2,2,4,10,10,4,10] = [12,4,8,9,9,12,6,4,6,5,2,5,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 3 [12,4,8,9,9,12,6,4,6,5,2,5,5] = [5,9,17,9,9,4,13,8,12,10,4,10,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 4 [5,9,17,9,9,4,13,8,12,10,4,10,10] = [10,15,7,7,9,14,8,12,11,4,5,5,2]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 5 [10,15,7,7,9,14,8,12,11,4,5,5,2] = [2,11,15,15,9,8,18,5,3,9,10,10,4]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 6 [2,11,15,15,9,8,18,5,3,9,10,10,4] = [4,4,8,12,5,18,17,14,8,13,0,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 7 [4,4,8,12,5,18,17,14,8,13,0,2,5] = [8,17,4,12,17,16,9,18,6,1,4,10,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 8 [8,17,4,12,17,16,9,18,6,1,4,10,10] = [16,16,12,7,11,15,7,9,15,7,5,5,2]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 9 [16,16,12,7,11,15,7,9,15,7,5,5,2] = [14,14,5,16,3,11,16,9,10,15,10,10,4]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 10 [14,14,5,16,3,11,16,9,10,15,10,10,4] = [10,10,10,12,10,5,9,7,1,7,7,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 11 [10,10,10,12,10,5,9,7,1,7,7,2,5] = [2,2,2,6,1,11,18,14,2,14,14,4,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 12 [2,2,2,6,1,11,18,14,2,14,14,4,10] = [4,4,4,8,7,3,11,14,7,7,10,9,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 13 [4,4,4,8,7,3,11,14,7,7,10,9,5] = [8,8,8,16,14,7,3,9,15,15,0,9,11]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
  · change capStepB 14 [8,8,8,16,14,7,3,9,15,15,0,9,11] (extractNext 13 14 [8,8,8,16,14,7,3,9,15,15,0,9,11]) = false
    simp [capStepB, acceptB, List.all, extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]

private def trace_17_1 : Nat → List Nat
  | 0 => [0,0,17,17,10,10,0,1,1,4,1,1,4]
  | 1 => [2,0,8,16,9,2,1,1,2,5,5,2,5]
  | 2 => [4,0,17,12,9,5,2,2,4,10,10,4,10]
  | 3 => [12,4,8,11,2,15,7,4,6,5,2,5,5]
  | 4 => [5,9,17,2,6,10,15,8,12,10,4,10,10]
  | 5 => [10,15,7,10,8,7,7,14,11,4,5,5,2]
  | 6 => [2,11,16,0,17,14,15,9,3,9,10,10,4]
  | 7 => [4,4,9,7,8,13,11,5,13,13,0,2,5]
  | 8 => [8,18,14,17,7,3,12,7,7,1,4,10,10]
  | 9 => [16,17,14,13,15,10,6,10,14,8,5,5,2]
  | 10 => [14,16,10,8,12,1,14,1,9,17,10,10,4]
  | 11 => [10,12,8,9,11,4,6,6,11,7,9,2,5]
  | 12 => [2,5,18,9,2,9,12,13,2,15,18,4,10]
  | 13 => [4,7,14,8,12,12,2,7,6,8,15,13,5]
  | 14 => [8,15,8,18,5,5,5,14,12,17,11,7,11]
  | _ => []

private theorem certificate_17_1 : Certificate 17 1 := by
  unfold Certificate
  refine ⟨14, trace_17_1, by decide, ?_, ?_, ?_⟩
  · change [0,0,17,17,10,10,0,1,1,4,1,1,4] = root 17 (16+1)
    rfl
  · intro j
    rcases j with ⟨j,hj⟩
    have hc : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 := by omega
    rcases hc with h|h|h|h|h|h|h|h|h|h|h|h|h|h
    · subst j
      change extractNext 13 0 [0,0,17,17,10,10,0,1,1,4,1,1,4] = [2,0,8,16,9,2,1,1,2,5,5,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 1 [2,0,8,16,9,2,1,1,2,5,5,2,5] = [4,0,17,12,9,5,2,2,4,10,10,4,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 2 [4,0,17,12,9,5,2,2,4,10,10,4,10] = [12,4,8,11,2,15,7,4,6,5,2,5,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 3 [12,4,8,11,2,15,7,4,6,5,2,5,5] = [5,9,17,2,6,10,15,8,12,10,4,10,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 4 [5,9,17,2,6,10,15,8,12,10,4,10,10] = [10,15,7,10,8,7,7,14,11,4,5,5,2]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 5 [10,15,7,10,8,7,7,14,11,4,5,5,2] = [2,11,16,0,17,14,15,9,3,9,10,10,4]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 6 [2,11,16,0,17,14,15,9,3,9,10,10,4] = [4,4,9,7,8,13,11,5,13,13,0,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 7 [4,4,9,7,8,13,11,5,13,13,0,2,5] = [8,18,14,17,7,3,12,7,7,1,4,10,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 8 [8,18,14,17,7,3,12,7,7,1,4,10,10] = [16,17,14,13,15,10,6,10,14,8,5,5,2]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 9 [16,17,14,13,15,10,6,10,14,8,5,5,2] = [14,16,10,8,12,1,14,1,9,17,10,10,4]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 10 [14,16,10,8,12,1,14,1,9,17,10,10,4] = [10,12,8,9,11,4,6,6,11,7,9,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 11 [10,12,8,9,11,4,6,6,11,7,9,2,5] = [2,5,18,9,2,9,12,13,2,15,18,4,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 12 [2,5,18,9,2,9,12,13,2,15,18,4,10] = [4,7,14,8,12,12,2,7,6,8,15,13,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 13 [4,7,14,8,12,12,2,7,6,8,15,13,5] = [8,15,8,18,5,5,5,14,12,17,11,7,11]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
  · change capStepB 14 [8,15,8,18,5,5,5,14,12,17,11,7,11] (extractNext 13 14 [8,15,8,18,5,5,5,14,12,17,11,7,11]) = false
    simp [capStepB, acceptB, List.all, extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]

private def trace_17_2 : Nat → List Nat
  | 0 => [0,0,17,18,10,10,0,1,1,4,1,1,4]
  | 1 => [2,0,8,17,10,2,1,1,2,5,5,2,5]
  | 2 => [4,0,17,15,1,5,2,2,4,10,10,4,10]
  | 3 => [12,4,8,14,7,6,7,4,6,5,2,5,5]
  | 4 => [5,9,17,8,15,12,14,8,12,10,4,10,10]
  | 5 => [10,15,7,16,14,9,8,13,11,4,5,5,2]
  | 6 => [2,11,16,13,9,9,18,7,3,9,10,10,4]
  | 7 => [4,4,9,11,4,0,9,16,10,13,0,2,5]
  | 8 => [9,9,2,9,1,9,13,2,7,1,4,10,10]
  | 9 => [17,18,11,11,10,11,3,6,9,8,5,5,2]
  | 10 => [16,18,4,4,2,3,7,12,18,16,10,10,4]
  | 11 => [12,16,13,8,6,5,10,10,12,16,8,2,5]
  | 12 => [6,14,7,17,12,11,1,2,6,13,17,4,10]
  | 13 => [8,11,12,15,11,5,3,3,8,10,12,12,5]
  | 14 => [17,3,6,12,3,11,6,6,17,1,6,5,11]
  | _ => []

private theorem certificate_17_2 : Certificate 17 2 := by
  unfold Certificate
  refine ⟨14, trace_17_2, by decide, ?_, ?_, ?_⟩
  · change [0,0,17,18,10,10,0,1,1,4,1,1,4] = root 17 (16+2)
    rfl
  · intro j
    rcases j with ⟨j,hj⟩
    have hc : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 := by omega
    rcases hc with h|h|h|h|h|h|h|h|h|h|h|h|h|h
    · subst j
      change extractNext 13 0 [0,0,17,18,10,10,0,1,1,4,1,1,4] = [2,0,8,17,10,2,1,1,2,5,5,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 1 [2,0,8,17,10,2,1,1,2,5,5,2,5] = [4,0,17,15,1,5,2,2,4,10,10,4,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 2 [4,0,17,15,1,5,2,2,4,10,10,4,10] = [12,4,8,14,7,6,7,4,6,5,2,5,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 3 [12,4,8,14,7,6,7,4,6,5,2,5,5] = [5,9,17,8,15,12,14,8,12,10,4,10,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 4 [5,9,17,8,15,12,14,8,12,10,4,10,10] = [10,15,7,16,14,9,8,13,11,4,5,5,2]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 5 [10,15,7,16,14,9,8,13,11,4,5,5,2] = [2,11,16,13,9,9,18,7,3,9,10,10,4]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 6 [2,11,16,13,9,9,18,7,3,9,10,10,4] = [4,4,9,11,4,0,9,16,10,13,0,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 7 [4,4,9,11,4,0,9,16,10,13,0,2,5] = [9,9,2,9,1,9,13,2,7,1,4,10,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 8 [9,9,2,9,1,9,13,2,7,1,4,10,10] = [17,18,11,11,10,11,3,6,9,8,5,5,2]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 9 [17,18,11,11,10,11,3,6,9,8,5,5,2] = [16,18,4,4,2,3,7,12,18,16,10,10,4]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 10 [16,18,4,4,2,3,7,12,18,16,10,10,4] = [12,16,13,8,6,5,10,10,12,16,8,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 11 [12,16,13,8,6,5,10,10,12,16,8,2,5] = [6,14,7,17,12,11,1,2,6,13,17,4,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 12 [6,14,7,17,12,11,1,2,6,13,17,4,10] = [8,11,12,15,11,5,3,3,8,10,12,12,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 13 [8,11,12,15,11,5,3,3,8,10,12,12,5] = [17,3,6,12,3,11,6,6,17,1,6,5,11]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
  · change capStepB 14 [17,3,6,12,3,11,6,6,17,1,6,5,11] (extractNext 13 14 [17,3,6,12,3,11,6,6,17,1,6,5,11]) = false
    simp [capStepB, acceptB, List.all, extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]

theorem certificate_17 : ∀ b : Fin 3, Certificate 17 b.val := by
  intro b
  rcases b with ⟨b,hb⟩
  have hc : b=0 ∨ b=1 ∨ b=2 := by omega
  rcases hc with h|h|h
  · subst b; exact certificate_17_0
  · subst b; exact certificate_17_1
  · subst b; exact certificate_17_2

end P196ResidualCylinder10.FiniteKernel

#print axioms P196ResidualCylinder10.FiniteKernel.certificate_17

import P196.ResidualCylinder10.KernelDefs

namespace P196ResidualCylinder10.FiniteKernel
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private def trace_10_0 : Nat → List Nat
  | 0 => [0,0,10,16,10,10,0,1,1,4,1,1,4]
  | 1 => [2,0,1,8,8,2,1,1,2,5,5,2,5]
  | 2 => [4,0,2,16,16,4,2,2,4,10,10,4,10]
  | 3 => [12,4,2,9,14,11,6,4,6,5,2,5,5]
  | 4 => [5,9,5,9,9,3,13,8,12,10,4,10,10]
  | 5 => [10,14,14,14,18,12,7,12,11,4,5,5,2]
  | 6 => [2,10,10,10,18,5,16,5,3,9,10,10,4]
  | 7 => [4,3,2,2,10,14,12,12,8,13,0,2,5]
  | 8 => [6,4,5,1,10,6,5,18,6,1,4,10,10]
  | 9 => [14,10,9,6,2,7,11,14,15,7,5,5,2]
  | 10 => [10,1,9,13,4,15,3,10,11,15,10,10,4]
  | 11 => [6,2,11,3,8,10,9,4,3,8,7,2,5]
  | _ => []

private theorem certificate_10_0 : Certificate 10 0 := by
  unfold Certificate
  refine ⟨11, trace_10_0, by decide, ?_, ?_, ?_⟩
  · change [0,0,10,16,10,10,0,1,1,4,1,1,4] = root 10 (16+0)
    rfl
  · intro j
    rcases j with ⟨j,hj⟩
    have hc : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 := by omega
    rcases hc with h|h|h|h|h|h|h|h|h|h|h
    · subst j
      change extractNext 13 0 [0,0,10,16,10,10,0,1,1,4,1,1,4] = [2,0,1,8,8,2,1,1,2,5,5,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 1 [2,0,1,8,8,2,1,1,2,5,5,2,5] = [4,0,2,16,16,4,2,2,4,10,10,4,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 2 [4,0,2,16,16,4,2,2,4,10,10,4,10] = [12,4,2,9,14,11,6,4,6,5,2,5,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 3 [12,4,2,9,14,11,6,4,6,5,2,5,5] = [5,9,5,9,9,3,13,8,12,10,4,10,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 4 [5,9,5,9,9,3,13,8,12,10,4,10,10] = [10,14,14,14,18,12,7,12,11,4,5,5,2]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 5 [10,14,14,14,18,12,7,12,11,4,5,5,2] = [2,10,10,10,18,5,16,5,3,9,10,10,4]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 6 [2,10,10,10,18,5,16,5,3,9,10,10,4] = [4,3,2,2,10,14,12,12,8,13,0,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 7 [4,3,2,2,10,14,12,12,8,13,0,2,5] = [6,4,5,1,10,6,5,18,6,1,4,10,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 8 [6,4,5,1,10,6,5,18,6,1,4,10,10] = [14,10,9,6,2,7,11,14,15,7,5,5,2]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 9 [14,10,9,6,2,7,11,14,15,7,5,5,2] = [10,1,9,13,4,15,3,10,11,15,10,10,4]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 10 [10,1,9,13,4,15,3,10,11,15,10,10,4] = [6,2,11,3,8,10,9,4,3,8,7,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
  · change capStepB 11 [6,2,11,3,8,10,9,4,3,8,7,2,5] (extractNext 13 11 [6,2,11,3,8,10,9,4,3,8,7,2,5]) = false
    simp [capStepB, acceptB, List.all, extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]

private def trace_10_1 : Nat → List Nat
  | 0 => [0,0,10,17,10,10,0,1,1,4,1,1,4]
  | 1 => [2,0,1,9,9,2,1,1,2,5,5,2,5]
  | 2 => [4,0,2,18,18,4,2,2,4,10,10,4,10]
  | 3 => [12,4,2,11,18,13,6,4,6,5,2,5,5]
  | 4 => [5,9,5,3,18,7,13,8,12,10,4,10,10]
  | 5 => [10,14,14,8,12,16,11,12,11,4,5,5,2]
  | 6 => [2,10,9,18,5,14,4,6,3,9,10,10,4]
  | 7 => [4,3,1,9,14,10,9,10,9,13,0,2,5]
  | 8 => [6,3,9,9,2,0,2,0,7,1,4,10,10]
  | 9 => [14,9,12,18,11,2,2,2,7,8,5,5,2]
  | 10 => [10,0,6,18,3,5,4,4,14,16,10,10,4]
  | 11 => [6,1,6,15,12,8,9,8,9,12,8,2,5]
  | _ => []

private theorem certificate_10_1 : Certificate 10 1 := by
  unfold Certificate
  refine ⟨11, trace_10_1, by decide, ?_, ?_, ?_⟩
  · change [0,0,10,17,10,10,0,1,1,4,1,1,4] = root 10 (16+1)
    rfl
  · intro j
    rcases j with ⟨j,hj⟩
    have hc : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 := by omega
    rcases hc with h|h|h|h|h|h|h|h|h|h|h
    · subst j
      change extractNext 13 0 [0,0,10,17,10,10,0,1,1,4,1,1,4] = [2,0,1,9,9,2,1,1,2,5,5,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 1 [2,0,1,9,9,2,1,1,2,5,5,2,5] = [4,0,2,18,18,4,2,2,4,10,10,4,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 2 [4,0,2,18,18,4,2,2,4,10,10,4,10] = [12,4,2,11,18,13,6,4,6,5,2,5,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 3 [12,4,2,11,18,13,6,4,6,5,2,5,5] = [5,9,5,3,18,7,13,8,12,10,4,10,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 4 [5,9,5,3,18,7,13,8,12,10,4,10,10] = [10,14,14,8,12,16,11,12,11,4,5,5,2]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 5 [10,14,14,8,12,16,11,12,11,4,5,5,2] = [2,10,9,18,5,14,4,6,3,9,10,10,4]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 6 [2,10,9,18,5,14,4,6,3,9,10,10,4] = [4,3,1,9,14,10,9,10,9,13,0,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 7 [4,3,1,9,14,10,9,10,9,13,0,2,5] = [6,3,9,9,2,0,2,0,7,1,4,10,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 8 [6,3,9,9,2,0,2,0,7,1,4,10,10] = [14,9,12,18,11,2,2,2,7,8,5,5,2]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 9 [14,9,12,18,11,2,2,2,7,8,5,5,2] = [10,0,6,18,3,5,4,4,14,16,10,10,4]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 10 [10,0,6,18,3,5,4,4,14,16,10,10,4] = [6,1,6,15,12,8,9,8,9,12,8,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
  · change capStepB 11 [6,1,6,15,12,8,9,8,9,12,8,2,5] (extractNext 13 11 [6,1,6,15,12,8,9,8,9,12,8,2,5]) = false
    simp [capStepB, acceptB, List.all, extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]

private def trace_10_2 : Nat → List Nat
  | 0 => [0,0,10,18,10,10,0,1,1,4,1,1,4]
  | 1 => [2,0,1,10,10,2,1,1,2,5,5,2,5]
  | 2 => [4,0,3,1,1,5,2,2,4,10,10,4,10]
  | 3 => [12,4,3,4,2,6,7,4,6,5,2,5,5]
  | 4 => [5,9,6,8,4,12,14,8,12,10,4,10,10]
  | 5 => [10,14,15,14,12,7,8,13,11,4,5,5,2]
  | 6 => [2,10,12,10,5,15,17,7,3,9,10,10,4]
  | 7 => [4,3,4,4,6,11,14,15,10,13,0,2,5]
  | 8 => [6,8,8,13,3,10,12,2,7,1,4,10,10]
  | 9 => [14,14,16,12,7,4,4,5,9,8,5,5,2]
  | 10 => [10,10,14,5,15,8,8,10,18,16,10,10,4]
  | 11 => [6,2,6,10,11,14,16,9,10,16,8,2,5]
  | _ => []

private theorem certificate_10_2 : Certificate 10 2 := by
  unfold Certificate
  refine ⟨11, trace_10_2, by decide, ?_, ?_, ?_⟩
  · change [0,0,10,18,10,10,0,1,1,4,1,1,4] = root 10 (16+2)
    rfl
  · intro j
    rcases j with ⟨j,hj⟩
    have hc : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 := by omega
    rcases hc with h|h|h|h|h|h|h|h|h|h|h
    · subst j
      change extractNext 13 0 [0,0,10,18,10,10,0,1,1,4,1,1,4] = [2,0,1,10,10,2,1,1,2,5,5,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 1 [2,0,1,10,10,2,1,1,2,5,5,2,5] = [4,0,3,1,1,5,2,2,4,10,10,4,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 2 [4,0,3,1,1,5,2,2,4,10,10,4,10] = [12,4,3,4,2,6,7,4,6,5,2,5,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 3 [12,4,3,4,2,6,7,4,6,5,2,5,5] = [5,9,6,8,4,12,14,8,12,10,4,10,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 4 [5,9,6,8,4,12,14,8,12,10,4,10,10] = [10,14,15,14,12,7,8,13,11,4,5,5,2]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 5 [10,14,15,14,12,7,8,13,11,4,5,5,2] = [2,10,12,10,5,15,17,7,3,9,10,10,4]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 6 [2,10,12,10,5,15,17,7,3,9,10,10,4] = [4,3,4,4,6,11,14,15,10,13,0,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 7 [4,3,4,4,6,11,14,15,10,13,0,2,5] = [6,8,8,13,3,10,12,2,7,1,4,10,10]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 8 [6,8,8,13,3,10,12,2,7,1,4,10,10] = [14,14,16,12,7,4,4,5,9,8,5,5,2]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 9 [14,14,16,12,7,4,4,5,9,8,5,5,2] = [10,10,14,5,15,8,8,10,18,16,10,10,4]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
    · subst j
      change extractNext 13 10 [10,10,14,5,15,8,8,10,18,16,10,10,4] = [6,2,6,10,11,14,16,9,10,16,8,2,5]
      simp [extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]
  · change capStepB 11 [6,2,6,10,11,14,16,9,10,16,8,2,5] (extractNext 13 11 [6,2,6,10,11,14,16,9,10,16,8,2,5]) = false
    simp [capStepB, acceptB, List.all, extractNext, frameWindow, window, digits, exitCarry, sixValue, phaseFrame, List.zipWith, List.drop, List.take, List.getD]

theorem certificate_10 : ∀ b : Fin 3, Certificate 10 b.val := by
  intro b
  rcases b with ⟨b,hb⟩
  have hc : b=0 ∨ b=1 ∨ b=2 := by omega
  rcases hc with h|h|h
  · subst b; exact certificate_10_0
  · subst b; exact certificate_10_1
  · subst b; exact certificate_10_2

end P196ResidualCylinder10.FiniteKernel

#print axioms P196ResidualCylinder10.FiniteKernel.certificate_10

import P196.UniformSixRelaxationProbe.ThirteenSixEighteenRules

namespace UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem step_448 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([10] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,1,2] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,1] : List Nat) := by
  decide +kernel

theorem step_449 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([16] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    x2.val ∈ ([0,1] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([7,8,9] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([7,8] : List Nat) := by
  decide +kernel

theorem step_450 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([0,1] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([0,1,2,3,4,5,6,7,8,9,10,11] : List Nat) := by
  decide +kernel

theorem step_451 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([7,8] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([9,14,15,16,17,18] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([14,15,16,17] : List Nat) := by
  decide +kernel

theorem step_452 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([10] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0] : List Nat) →
    x1.val ∈ ([0] : List Nat) := by
  decide +kernel

theorem step_453 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([16] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([7,8] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([7] : List Nat) := by
  decide +kernel

theorem step_454 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([0] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([0,1,2,3,4,5,6,7,8,9,10,11] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([0,1,2,3,4,5,6,7,8,9,10] : List Nat) := by
  decide +kernel

theorem step_455 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([7] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([14,15,16,17] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([14,15] : List Nat) := by
  decide +kernel

theorem step_456 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([7,8,9,10,11,12,13,14,15,16,17] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) →
    x0.val ∈ ([7,8,9] : List Nat) := by
  decide +kernel

theorem step_457 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([17] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([7,8,9] : List Nat) →
    x2.val ∈ ([0,1,9,10,11] : List Nat) := by
  decide +kernel

theorem step_458 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([7,8,9] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,9,15,16,17,18] : List Nat) := by
  decide +kernel

theorem step_459 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,1,9,10,11] : List Nat) →
    x0.val ∈ ([0,4,5,9] : List Nat) := by
  decide +kernel

theorem step_460 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([0] : List Nat) →
    x2.val ∈ ([0,9,15,16,17,18] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([0,1,2,3,4,5,6,7,8,9,10] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([0,1,5,6,7,8,9,10] : List Nat) := by
  decide +kernel

theorem step_461 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([0,1,5,6,7,8,9,10] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,1,2,3,9,10,11,12,13,14,15,16,17,18] : List Nat) := by
  decide +kernel

theorem step_462 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([0,1,5,6,7,8,9,10] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) →
    x0.val ∈ ([9,10] : List Nat) := by
  decide +kernel

theorem step_463 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([0] : List Nat) →
    x2.val ∈ ([0,9,15,16,17,18] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9,10] : List Nat) →
    x2.val ∈ ([9,18] : List Nat) := by
  decide +kernel

theorem step_464 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,1,2,3,9,10,11,12,13,14,15,16,17,18] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,1,9,18] : List Nat) := by
  decide +kernel

theorem step_465 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([7,8,9] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([9,18] : List Nat) →
    x0.val ∈ ([8,9] : List Nat) := by
  decide +kernel

theorem step_466 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([8,9] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([9] : List Nat) →
    x0.val ∈ ([9] : List Nat) := by
  decide +kernel

theorem step_467 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([8,9] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([9] : List Nat) →
    x1.val ∈ ([0] : List Nat) := by
  decide +kernel

theorem step_468 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([17] : List Nat) →
    x2.val ∈ ([0,1,9,10,11] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9] : List Nat) →
    x2.val ∈ ([0,1,10,11] : List Nat) := by
  decide +kernel

theorem step_469 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([0,4,5,9] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,1,10,11] : List Nat) →
    x0.val ∈ ([0,5] : List Nat) := by
  decide +kernel

theorem step_470 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([0] : List Nat) →
    x2.val ∈ ([9] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([10] : List Nat) →
    x1.val ∈ ([1] : List Nat) := by
  decide +kernel

theorem step_471 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([10] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,1,9,18] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,1] : List Nat) := by
  decide +kernel

theorem step_472 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([9] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    x2.val ∈ ([9,10,11,12,13,14,15,16,17,18] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat) := by
  decide +kernel

theorem step_473 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([9,10,11,12,13,14,15,16,17,18] : List Nat) →
    x0.val ∈ ([4,5,6,7,8,9] : List Nat) := by
  decide +kernel

theorem step_474 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) →
    x0.val ∈ ([9] : List Nat) := by
  decide +kernel

theorem step_475 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([9] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    x2.val ∈ ([9,10,11,12,13,14,15,16,17,18] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9] : List Nat) →
    x2.val ∈ ([9] : List Nat) := by
  decide +kernel

theorem step_476 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([4,5,6,7,8,9] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([9] : List Nat) →
    x0.val ∈ ([4,9] : List Nat) := by
  decide +kernel

theorem step_477 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([16] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([7,8] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([8] : List Nat) := by
  decide +kernel

theorem step_478 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([8] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([14,15,16,17] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([16,17] : List Nat) := by
  decide +kernel

theorem step_479 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([11] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    x2.val ∈ ([18] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([10,11] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([11] : List Nat) := by
  decide +kernel

theorem step_480 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([18] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([7,8,9,10,11,12,13,14,15,16,17,18] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([8,9,10,11,12,13,14,15,16,17,18] : List Nat) := by
  decide +kernel

theorem step_481 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([11] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,1,2] : List Nat) →
    x1.val ∈ ([0] : List Nat) := by
  decide +kernel

theorem step_482 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([11] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,1,2] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([2] : List Nat) := by
  decide +kernel

theorem step_483 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([16] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    x2.val ∈ ([2] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([7,8,9] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9] : List Nat) := by
  decide +kernel

theorem step_484 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([2] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([2,3,4,5,6,7,8,9,10,11,12] : List Nat) := by
  decide +kernel

theorem step_485 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([8,9,10,11,12,13,14,15,16,17,18] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) →
    x0.val ∈ ([8,9] : List Nat) := by
  decide +kernel

theorem step_486 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([8,9] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,1,2,3,4,5,6,7,10,11,12,13,14,15,16,17] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,17] : List Nat) := by
  decide +kernel

theorem step_487 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([2] : List Nat) →
    x2.val ∈ ([0,17] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([2,3,4,5,6,7,8,9] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([2,3,9] : List Nat) := by
  decide +kernel

theorem step_488 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([8,9] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0] : List Nat) →
    x0.val ∈ ([9] : List Nat) := by
  decide +kernel

theorem step_489 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([8,9] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0] : List Nat) →
    x1.val ∈ ([1] : List Nat) := by
  decide +kernel

theorem step_490 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([17] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) := by
  decide +kernel

theorem step_491 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([2] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    x2.val ∈ ([17] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([2,3,9] : List Nat) →
    False := by
  intro x0 x1 x2 x3 h0 h1 h2 h3 h4
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h0 h1 h2 h3 h4
  rcases h4 with h4 | h4 | h4 <;> omega

theorem step_492 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([11,13] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([7] : List Nat) →
    x0.val ∈ ([13] : List Nat) := by
  decide +kernel

theorem step_493 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([11,13] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([7] : List Nat) →
    x1.val ∈ ([1] : List Nat) := by
  decide +kernel

theorem step_494 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([7] : List Nat) →
    x2.val ∈ ([2,3,7,8,12,13,17,18] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([10] : List Nat) →
    x2.val ∈ ([2,3,12,13] : List Nat) := by
  decide +kernel

theorem step_495 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([2,3,12] : List Nat) →
    x2.val ∈ ([6,7,8,9,16,17,18] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([13] : List Nat) →
    x0.val ∈ ([3] : List Nat) := by
  decide +kernel

theorem step_496 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([2,3,12] : List Nat) →
    x2.val ∈ ([6,7,8,9,16,17,18] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([13] : List Nat) →
    x1.val ∈ ([1] : List Nat) := by
  decide +kernel

theorem step_497 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([2,3,12] : List Nat) →
    x2.val ∈ ([6,7,8,9,16,17,18] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([13] : List Nat) →
    x2.val ∈ ([8,9,18] : List Nat) := by
  decide +kernel

theorem step_498 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([0,1,3,5,6,8,10,11,13,15,16,18] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) →
    x0.val ∈ ([10,11,13,15,16,18] : List Nat) := by
  decide +kernel

theorem step_499 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([10,11,13,15,16,18] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([2,3,12,13] : List Nat) →
    x0.val ∈ ([10,11,15,16] : List Nat) := by
  decide +kernel

theorem step_500 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([3] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    x2.val ∈ ([8,9,18] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([13] : List Nat) →
    x2.val ∈ ([9] : List Nat) := by
  decide +kernel

theorem step_501 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([9] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([10,11,15,16] : List Nat) →
    False := by
  intro x0 x1 x2 x3 h0 h1 h3 h4
  have bound2 : x2.val < 19 := x2.isLt
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h0 h1 h3 h4
  rcases h4 with h4 | h4 | h4 | h4 <;> omega

#print axioms step_448
#print axioms step_449
#print axioms step_450
#print axioms step_451
#print axioms step_452
#print axioms step_453
#print axioms step_454
#print axioms step_455
#print axioms step_456
#print axioms step_457
#print axioms step_458
#print axioms step_459
#print axioms step_460
#print axioms step_461
#print axioms step_462
#print axioms step_463
#print axioms step_464
#print axioms step_465
#print axioms step_466
#print axioms step_467
#print axioms step_468
#print axioms step_469
#print axioms step_470
#print axioms step_471
#print axioms step_472
#print axioms step_473
#print axioms step_474
#print axioms step_475
#print axioms step_476
#print axioms step_477
#print axioms step_478
#print axioms step_479
#print axioms step_480
#print axioms step_481
#print axioms step_482
#print axioms step_483
#print axioms step_484
#print axioms step_485
#print axioms step_486
#print axioms step_487
#print axioms step_488
#print axioms step_489
#print axioms step_490
#print axioms step_491
#print axioms step_492
#print axioms step_493
#print axioms step_494
#print axioms step_495
#print axioms step_496
#print axioms step_497
#print axioms step_498
#print axioms step_499
#print axioms step_500
#print axioms step_501
end UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate

import P196.UniformSixRelaxationProbe.ThirteenSixEighteenRules

namespace UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem step_384 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([7,8,12,13,17,18] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) →
    x0.val ∈ ([7,8] : List Nat) := by
  decide +kernel

theorem step_385 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([5,6,7,8,15,16,17,18] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([7,8] : List Nat) →
    x2.val ∈ ([0,1,2,3,9,10,11,12,13] : List Nat) := by
  decide +kernel

theorem step_386 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([7,8] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) := by
  decide +kernel

theorem step_387 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([7,8] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([6,7,8,16,17,18] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([16,17,18] : List Nat) := by
  decide +kernel

theorem step_388 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([16,17,18] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) := by
  decide +kernel

theorem step_389 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([16,17,18] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) := by
  decide +kernel

theorem step_390 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([5,6,7,8,15,16,17,18] : List Nat) →
    x2.val ∈ ([0,1,2,3,9,10,11,12,13] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([7] : List Nat) →
    x0.val ∈ ([5,6,7,15,16,17] : List Nat) := by
  decide +kernel

theorem step_391 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([5,6,7,8,15,16,17,18] : List Nat) →
    x2.val ∈ ([0,1,2,3,9,10,11,12,13] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([7] : List Nat) →
    x2.val ∈ ([0,1,2,9,10,11,12] : List Nat) := by
  decide +kernel

theorem step_392 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([7] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([16,17,18] : List Nat) →
    x1.val ∈ ([1] : List Nat) := by
  decide +kernel

theorem step_393 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([7] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([16,17,18] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([16] : List Nat) := by
  decide +kernel

theorem step_394 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([11] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    x2.val ∈ ([16] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9,10,11] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9] : List Nat) := by
  decide +kernel

theorem step_395 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([16] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([6,7,8,9,10,11,12,13,14,15,16,17,18] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([6,7,8,9,10,11,12,13,14,15,16] : List Nat) := by
  decide +kernel

theorem step_396 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([6,7,8,9,10,11,12,13,14,15,16] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) →
    x0.val ∈ ([9,10,11,12,13,14,15,16] : List Nat) := by
  decide +kernel

theorem step_397 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,1,2,9] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([9] : List Nat) := by
  decide +kernel

theorem step_398 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10,11,12,13,14,15,16] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,18] : List Nat) := by
  decide +kernel

theorem step_399 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([16] : List Nat) →
    x2.val ∈ ([9] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([6,7,8,9] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([6,7] : List Nat) := by
  decide +kernel

theorem step_400 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([6,7] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([9,12,13,14,15,16,17,18] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([12,13,14,15] : List Nat) := by
  decide +kernel

theorem step_401 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([16] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9,10,11,12,13,14,15,16] : List Nat) →
    x2.val ∈ ([1,2,3,4,5,6,7,8,11,12,13,14,15,16,17,18] : List Nat) := by
  decide +kernel

theorem step_402 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([16] : List Nat) →
    x2.val ∈ ([9] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([6] : List Nat) →
    x1.val ∈ ([0] : List Nat) := by
  decide +kernel

theorem step_403 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([6] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([12,13,14,15] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([12,13] : List Nat) := by
  decide +kernel

theorem step_404 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,18] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) →
    x0.val ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat) := by
  decide +kernel

theorem step_405 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([9] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9,10,11,12,13,14,15,16,17,18] : List Nat) := by
  decide +kernel

theorem step_406 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10,11,12,13,14,15,16] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat) →
    x0.val ∈ ([9,10,11,12,13,14] : List Nat) := by
  decide +kernel

theorem step_407 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([16] : List Nat) →
    x2.val ∈ ([1,2,3,4,5,6,7,8,11,12,13,14,15,16,17,18] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9,10,11,12,13,14] : List Nat) →
    x2.val ∈ ([1,2,3,4,5,6,7,11,12,13,14,15,16,17] : List Nat) := by
  decide +kernel

theorem step_408 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10,11,12,13,14,15,16,17,18] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([1,2,3,4,5,6,7,11,12,13,14,15,16,17] : List Nat) →
    x0.val ∈ ([10,11,12,13,15,16,17,18] : List Nat) := by
  decide +kernel

theorem step_409 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([6] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([12] : List Nat) →
    x1.val ∈ ([0] : List Nat) := by
  decide +kernel

theorem step_410 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([9,10,11,12,13,14,15,16,17,18] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) →
    x0.val ∈ ([9] : List Nat) := by
  decide +kernel

theorem step_411 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([9] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9] : List Nat) →
    x2.val ∈ ([9] : List Nat) := by
  decide +kernel

theorem step_412 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10,11,12,13,14] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([9] : List Nat) →
    x0.val ∈ ([9,14] : List Nat) := by
  decide +kernel

theorem step_413 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([16] : List Nat) →
    x2.val ∈ ([1,2,3,4,5,6,7,11,12,13,14,15,16,17] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9,14] : List Nat) →
    x2.val ∈ ([1,2,6,7,11,12,16,17] : List Nat) := by
  decide +kernel

theorem step_414 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([10,11,12,13,15,16,17,18] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([1,2,6,7,11,12,16,17] : List Nat) →
    x0.val ∈ ([10,11,13,15,16,18] : List Nat) := by
  decide +kernel

theorem step_415 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([16] : List Nat) →
    x2.val ∈ ([1,2,6,7,11,12,16,17] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([14] : List Nat) →
    x2.val ∈ ([6,7,16,17] : List Nat) := by
  decide +kernel

theorem step_416 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([10,11,13,15,16,18] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([6,7,16,17] : List Nat) →
    x0.val ∈ ([13,18] : List Nat) := by
  decide +kernel

theorem step_417 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([0,1,2,9,10,11,12] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([13,18] : List Nat) →
    x0.val ∈ ([9] : List Nat) := by
  decide +kernel

theorem step_418 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([0,1,2,9,10,11,12] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([13,18] : List Nat) →
    x1.val ∈ ([0] : List Nat) := by
  decide +kernel

theorem step_419 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([9] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) := by
  decide +kernel

theorem step_420 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([5,6,7,15,16,17] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    x2.val ∈ ([9] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([7] : List Nat) →
    x0.val ∈ ([7,17] : List Nat) := by
  decide +kernel

theorem step_421 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([5,6,7,15,16,17] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    x2.val ∈ ([9] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([7] : List Nat) →
    x3.val ∈ ([1] : List Nat) := by
  decide +kernel

theorem step_422 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([7,17] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) →
    x0.val ∈ ([17] : List Nat) := by
  decide +kernel

theorem step_423 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([17] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) := by
  decide +kernel

theorem step_424 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([8,17,18] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    x2.val ∈ ([17] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([15] : List Nat) →
    x0.val ∈ ([17] : List Nat) := by
  decide +kernel

theorem step_425 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([8,17,18] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    x2.val ∈ ([17] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([15] : List Nat) →
    x3.val ∈ ([0] : List Nat) := by
  decide +kernel

theorem step_426 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([17] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) →
    False := by
  intro x0 x1 h0 h1 h2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h0 h1 h2
  omega

theorem step_427 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([16] : List Nat) →
    x2.val ∈ ([9] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([7] : List Nat) →
    x1.val ∈ ([1] : List Nat) := by
  decide +kernel

theorem step_428 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([7] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([12,13,14,15] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([14,15] : List Nat) := by
  decide +kernel

theorem step_429 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,18] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) →
    x0.val ∈ ([9,10,11,12,13,18] : List Nat) := by
  decide +kernel

theorem step_430 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([9] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    x2.val ∈ ([9,10,11,12,13,18] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([0,1,2,3,4,9] : List Nat) := by
  decide +kernel

theorem step_431 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10,11,12,13,14,15,16] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([9,10,11,12,13,18] : List Nat) →
    x0.val ∈ ([9,14,15,16] : List Nat) := by
  decide +kernel

theorem step_432 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([7] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([15] : List Nat) →
    x1.val ∈ ([1] : List Nat) := by
  decide +kernel

theorem step_433 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([0,1,2,3,4,9] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) →
    x0.val ∈ ([9] : List Nat) := by
  decide +kernel

theorem step_434 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([9] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    x2.val ∈ ([9,10,11,12,13,18] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9] : List Nat) →
    x2.val ∈ ([18] : List Nat) := by
  decide +kernel

theorem step_435 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,14,15,16] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([18] : List Nat) →
    x0.val ∈ ([9] : List Nat) := by
  decide +kernel

theorem step_436 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,14,15,16] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([18] : List Nat) →
    x1.val ∈ ([0] : List Nat) := by
  decide +kernel

theorem step_437 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([8] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([16,17,18] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([17,18] : List Nat) := by
  decide +kernel

theorem step_438 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([11] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    x2.val ∈ ([17,18] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9,10,11] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([10,11] : List Nat) := by
  decide +kernel

theorem step_439 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([17,18] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([6,7,8,9,10,11,12,13,14,15,16,17,18] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([7,8,9,10,11,12,13,14,15,16,17,18] : List Nat) := by
  decide +kernel

theorem step_440 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([10,11] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,1,2,9] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,1,2] : List Nat) := by
  decide +kernel

theorem step_441 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([0,1,2] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) := by
  decide +kernel

theorem step_442 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([16] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    x2.val ∈ ([0,1,2] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([6,7,8,9] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([7,8,9] : List Nat) := by
  decide +kernel

theorem step_443 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([0,1,2] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) := by
  decide +kernel

theorem step_444 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([0,1,2] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12] : List Nat) := by
  decide +kernel

theorem step_445 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([7,8,9] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([9,12,13,14,15,16,17,18] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([9,14,15,16,17,18] : List Nat) := by
  decide +kernel

theorem step_446 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([11] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    x2.val ∈ ([17] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([10,11] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([10] : List Nat) := by
  decide +kernel

theorem step_447 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([17] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([7,8,9,10,11,12,13,14,15,16,17,18] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([7,8,9,10,11,12,13,14,15,16,17] : List Nat) := by
  decide +kernel

#print axioms step_384
#print axioms step_385
#print axioms step_386
#print axioms step_387
#print axioms step_388
#print axioms step_389
#print axioms step_390
#print axioms step_391
#print axioms step_392
#print axioms step_393
#print axioms step_394
#print axioms step_395
#print axioms step_396
#print axioms step_397
#print axioms step_398
#print axioms step_399
#print axioms step_400
#print axioms step_401
#print axioms step_402
#print axioms step_403
#print axioms step_404
#print axioms step_405
#print axioms step_406
#print axioms step_407
#print axioms step_408
#print axioms step_409
#print axioms step_410
#print axioms step_411
#print axioms step_412
#print axioms step_413
#print axioms step_414
#print axioms step_415
#print axioms step_416
#print axioms step_417
#print axioms step_418
#print axioms step_419
#print axioms step_420
#print axioms step_421
#print axioms step_422
#print axioms step_423
#print axioms step_424
#print axioms step_425
#print axioms step_426
#print axioms step_427
#print axioms step_428
#print axioms step_429
#print axioms step_430
#print axioms step_431
#print axioms step_432
#print axioms step_433
#print axioms step_434
#print axioms step_435
#print axioms step_436
#print axioms step_437
#print axioms step_438
#print axioms step_439
#print axioms step_440
#print axioms step_441
#print axioms step_442
#print axioms step_443
#print axioms step_444
#print axioms step_445
#print axioms step_446
#print axioms step_447
end UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate

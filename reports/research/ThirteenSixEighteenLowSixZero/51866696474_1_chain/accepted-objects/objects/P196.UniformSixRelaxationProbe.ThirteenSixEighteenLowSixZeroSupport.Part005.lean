import P196.UniformSixRelaxationProbe.ThirteenSixEighteenRules

namespace UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem step_320 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([13,14] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([1,2,3,6,7,8,11,12,13] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([3,6,7,8,11,12,13] : List Nat) := by
  decide +kernel

theorem step_321 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([13] : List Nat) →
    x2.val ∈ ([3,4,5,6,13,14,15,16] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9] : List Nat) →
    x2.val ∈ ([4,5,14,15] : List Nat) := by
  decide +kernel

theorem step_322 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([4,5,14,15] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,9,10,11,12,13,14] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([7] : List Nat) →
    x2.val ∈ ([0,1,2,3,10,11,12,13] : List Nat) := by
  decide +kernel

theorem step_323 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([0,1,2,3,10,11,12,13] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9,10,11,14,15,16] : List Nat) →
    x2.val ∈ ([4,5,6,7,8,9,14,15,16,17,18] : List Nat) := by
  decide +kernel

theorem step_324 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([0,1,2,3,10,11,12,13] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9,10,11,14,15,16] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9,10,11] : List Nat) := by
  decide +kernel

theorem step_325 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([3,6,7,8,11,12,13] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([4,5,14,15] : List Nat) →
    x0.val ∈ ([7,12] : List Nat) := by
  decide +kernel

theorem step_326 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([0,1,2,4,5,6,7,9,10,11,12,14,15,16,17] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,1,2,3,10,11,12,13] : List Nat) →
    x0.val ∈ ([0,1,4,5,6,9,10,11,14,15,16] : List Nat) := by
  decide +kernel

theorem step_327 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([4,5,6,7,8,9,14,15,16,17,18] : List Nat) →
    x0.val ∈ ([1,2,3,4,6,7,8,9,11,12,13,14,16,17,18] : List Nat) := by
  decide +kernel

theorem step_328 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([7,12] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) →
    x0.val ∈ ([12] : List Nat) := by
  decide +kernel

theorem step_329 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([13] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([12] : List Nat) →
    x2.val ∈ ([7,8,17,18] : List Nat) := by
  decide +kernel

theorem step_330 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([12] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([4,5,14,15] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([4,5] : List Nat) := by
  decide +kernel

theorem step_331 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([7,8,17,18] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([0,1,4,5,6,9,10,11,14,15,16] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9,10,11,14,15,16] : List Nat) := by
  decide +kernel

theorem step_332 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([9,10,11,14,15,16] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) := by
  decide +kernel

theorem step_333 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([4,5,6,7,8,9,10,11,12,13,14,15] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([7,8,17,18] : List Nat) →
    x0.val ∈ ([4,8,9,13,14] : List Nat) := by
  decide +kernel

theorem step_334 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([5] : List Nat) →
    x2.val ∈ ([0,1,2,3,10,11,12,13] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([7] : List Nat) →
    x2.val ∈ ([1,2,11,12] : List Nat) := by
  decide +kernel

theorem step_335 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10,11,14,15,16] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([1,2,11,12] : List Nat) →
    x0.val ∈ ([10,15] : List Nat) := by
  decide +kernel

theorem step_336 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([1,2,11,12] : List Nat) →
    x2.val ∈ ([4,5,6,7,8,9,14,15,16,17,18] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9,10,11] : List Nat) →
    x2.val ∈ ([5,6,7,8,9,15,16,17,18] : List Nat) := by
  decide +kernel

theorem step_337 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([8,17,18] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([10,15] : List Nat) →
    x2.val ∈ ([0,1,2,3,5,6,7,8,10,11,12,13,15,16,17,18] : List Nat) := by
  decide +kernel

theorem step_338 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([4,13,14] : List Nat) →
    x2.val ∈ ([3,4,5,6,9,13,14,15,16] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([14] : List Nat) →
    x0.val ∈ ([4,14] : List Nat) := by
  decide +kernel

theorem step_339 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([4,13,14] : List Nat) →
    x2.val ∈ ([3,4,5,6,9,13,14,15,16] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([14] : List Nat) →
    x2.val ∈ ([9] : List Nat) := by
  decide +kernel

theorem step_340 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([4,13,14] : List Nat) →
    x2.val ∈ ([3,4,5,6,9,13,14,15,16] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([14] : List Nat) →
    x3.val ∈ ([0] : List Nat) := by
  decide +kernel

theorem step_341 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([9] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,6,7,9,10,11,12,13,14,16,17] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([7] : List Nat) →
    x1.val ∈ ([1] : List Nat) := by
  decide +kernel

theorem step_342 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([9] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,6,7,9,10,11,12,13,14,16,17] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([7] : List Nat) →
    x2.val ∈ ([7,17] : List Nat) := by
  decide +kernel

theorem step_343 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([2,6,7] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([4,14] : List Nat) →
    x0.val ∈ ([2,7] : List Nat) := by
  decide +kernel

theorem step_344 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([2,6,7] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([4,14] : List Nat) →
    x1.val ∈ ([0] : List Nat) := by
  decide +kernel

theorem step_345 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([4,14] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) →
    x0.val ∈ ([4] : List Nat) := by
  decide +kernel

theorem step_346 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([1,2,3,4,6,7,8,9,11,12,13,14] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([9] : List Nat) →
    x0.val ∈ ([4,9,14] : List Nat) := by
  decide +kernel

theorem step_347 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([1,2,3,4,6,7,8,9,11,12,13,14] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([9] : List Nat) →
    x1.val ∈ ([1] : List Nat) := by
  decide +kernel

theorem step_348 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([7,17] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) →
    x0.val ∈ ([17] : List Nat) := by
  decide +kernel

theorem step_349 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([17] : List Nat) →
    x0.val ∈ ([8,18] : List Nat) := by
  decide +kernel

theorem step_350 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([2] : List Nat) →
    x2.val ∈ ([0,3,4,5,10,13,14,15] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([2,7] : List Nat) →
    x2.val ∈ ([0,4,5,10,14,15] : List Nat) := by
  decide +kernel

theorem step_351 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([4,9,14] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) →
    x0.val ∈ ([4] : List Nat) := by
  decide +kernel

theorem step_352 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([0,4,5,10,14,15] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([4] : List Nat) →
    x0.val ∈ ([0,4,10,14] : List Nat) := by
  decide +kernel

theorem step_353 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([0,4,5,10,14,15] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([4] : List Nat) →
    x2.val ∈ ([0,2,3,4,9,10,12,13,14] : List Nat) := by
  decide +kernel

theorem step_354 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([8,18] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) →
    x0.val ∈ ([18] : List Nat) := by
  decide +kernel

theorem step_355 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([0,2,3,4,9,10,12,13,14] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([18] : List Nat) →
    x0.val ∈ ([9] : List Nat) := by
  decide +kernel

theorem step_356 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([2] : List Nat) →
    x2.val ∈ ([0,4,10,14] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([2] : List Nat) →
    x2.val ∈ ([0,10] : List Nat) := by
  decide +kernel

theorem step_357 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([0,10] : List Nat) →
    x2.val ∈ ([9] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([4] : List Nat) →
    False := by
  intro x0 x1 x2 x3 h0 h2 h4
  have bound1 : x1.val < 2 := x1.isLt
  have bound3 : x3.val < 2 := x3.isLt
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h0 h2 h4
  rcases h0 with h0 | h0 <;> omega

theorem step_358 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([8] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([16] : List Nat) →
    x1.val ∈ ([0] : List Nat) := by
  decide +kernel

theorem step_359 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([8] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([16] : List Nat) →
    x2.val ∈ ([0] : List Nat) := by
  decide +kernel

theorem step_360 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([0,1,4,5,6,9,10,11,14,15,16] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) →
    x0.val ∈ ([0,1,4,5,6,9] : List Nat) := by
  decide +kernel

theorem step_361 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([4,9,14] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) →
    x0.val ∈ ([4] : List Nat) := by
  decide +kernel

theorem step_362 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([4,13,14] : List Nat) →
    x2.val ∈ ([0,1,3,4,5,6,8,9,10,11,13,14,15,16,18] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([4] : List Nat) →
    x2.val ∈ ([0,1,9,10,11] : List Nat) := by
  decide +kernel

theorem step_363 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,1,9,10,11] : List Nat) →
    x0.val ∈ ([0,4,5,9,10,14,15] : List Nat) := by
  decide +kernel

theorem step_364 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([0,1,9,10,11] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([8] : List Nat) →
    x2.val ∈ ([5,6,7,8,15,16,17,18] : List Nat) := by
  decide +kernel

theorem step_365 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([5,6,7,8,15,16,17,18] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([0,1,4,5,6,9] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,9,10,11,12,13,14] : List Nat) := by
  decide +kernel

theorem step_366 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([5,6,7,8,15,16,17,18] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([0,1,4,5,6,9] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([5,6,9] : List Nat) := by
  decide +kernel

theorem step_367 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([5,6,9] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,1,2,9,10,11,12] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([9,10,11,12] : List Nat) := by
  decide +kernel

theorem step_368 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([0,4,5] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([0,4,5,9,10,14,15] : List Nat) →
    x2.val ∈ ([0,1,3,4,5,6,8,9,10,11,13,14,15,16,18] : List Nat) := by
  decide +kernel

theorem step_369 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([4,14] : List Nat) →
    x2.val ∈ ([0,1,9,10,11] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([4] : List Nat) →
    x1.val ∈ ([0] : List Nat) := by
  decide +kernel

theorem step_370 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([4,14] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) →
    x0.val ∈ ([4] : List Nat) := by
  decide +kernel

theorem step_371 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([0,4,5,9,10,14,15] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) →
    x0.val ∈ ([9,10,14,15] : List Nat) := by
  decide +kernel

theorem step_372 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([0,4,5] : List Nat) →
    x2.val ∈ ([0,1,3,4,5,6,8,9,10,11,13,14,15,16,18] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9,10,14,15] : List Nat) →
    x2.val ∈ ([3,4,5,6,8,9,13,14,15,16,18] : List Nat) := by
  decide +kernel

theorem step_373 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([3,4,5,6,8,9,13,14,15,16,18] : List Nat) →
    x0.val ∈ ([1,2,3,4,6,7,8,9,11,12,13,14,16,17,18] : List Nat) := by
  decide +kernel

theorem step_374 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([13,14] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([0,4,5,9,10,14,15] : List Nat) →
    x2.val ∈ ([0,1,3,4,5,6,8,9,10,11,13,14,15,16,18] : List Nat) := by
  decide +kernel

theorem step_375 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([13,14] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([0,4,5,9,10,14,15] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([4,5,9,10,14] : List Nat) := by
  decide +kernel

theorem step_376 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([13] : List Nat) →
    x2.val ∈ ([0,1,9,10,11] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([4] : List Nat) →
    x2.val ∈ ([0,9,10] : List Nat) := by
  decide +kernel

theorem step_377 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([0,9,10] : List Nat) →
    x2.val ∈ ([5,6,7,8,15,16,17,18] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([8] : List Nat) →
    x2.val ∈ ([6,7,8,16,17,18] : List Nat) := by
  decide +kernel

theorem step_378 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([6,7,8,16,17,18] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,9,10,11,12,13,14] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([5,6,9] : List Nat) →
    x2.val ∈ ([0,1,2,3,9,10,11,12,13] : List Nat) := by
  decide +kernel

theorem step_379 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([6,7,8,16,17,18] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,9,10,11,12,13,14] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([5,6,9] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([6,9] : List Nat) := by
  decide +kernel

theorem step_380 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([6,9] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([9,10,11,12] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([9,12] : List Nat) := by
  decide +kernel

theorem step_381 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([4,5,9,10,14] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) →
    x0.val ∈ ([9,10,14] : List Nat) := by
  decide +kernel

theorem step_382 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([13] : List Nat) →
    x2.val ∈ ([0,1,3,4,5,6,8,9,10,11,13,14,15,16,18] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9,10,14] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9,10] : List Nat) := by
  decide +kernel

theorem step_383 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,9,10] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,9] : List Nat) := by
  decide +kernel

#print axioms step_320
#print axioms step_321
#print axioms step_322
#print axioms step_323
#print axioms step_324
#print axioms step_325
#print axioms step_326
#print axioms step_327
#print axioms step_328
#print axioms step_329
#print axioms step_330
#print axioms step_331
#print axioms step_332
#print axioms step_333
#print axioms step_334
#print axioms step_335
#print axioms step_336
#print axioms step_337
#print axioms step_338
#print axioms step_339
#print axioms step_340
#print axioms step_341
#print axioms step_342
#print axioms step_343
#print axioms step_344
#print axioms step_345
#print axioms step_346
#print axioms step_347
#print axioms step_348
#print axioms step_349
#print axioms step_350
#print axioms step_351
#print axioms step_352
#print axioms step_353
#print axioms step_354
#print axioms step_355
#print axioms step_356
#print axioms step_357
#print axioms step_358
#print axioms step_359
#print axioms step_360
#print axioms step_361
#print axioms step_362
#print axioms step_363
#print axioms step_364
#print axioms step_365
#print axioms step_366
#print axioms step_367
#print axioms step_368
#print axioms step_369
#print axioms step_370
#print axioms step_371
#print axioms step_372
#print axioms step_373
#print axioms step_374
#print axioms step_375
#print axioms step_376
#print axioms step_377
#print axioms step_378
#print axioms step_379
#print axioms step_380
#print axioms step_381
#print axioms step_382
#print axioms step_383
end UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate

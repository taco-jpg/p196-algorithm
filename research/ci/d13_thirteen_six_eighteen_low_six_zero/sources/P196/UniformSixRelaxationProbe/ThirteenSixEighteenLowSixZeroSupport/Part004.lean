import P196.UniformSixRelaxationProbe.ThirteenSixEighteenRules

namespace UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem step_256 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10,14,15] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,10] : List Nat) →
    x1.val ∈ ([1] : List Nat) := by
  decide +kernel

theorem step_257 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([0] : List Nat) →
    x2.val ∈ ([1,2,3,4,6,7,8,9,11,12,13,14,16,17,18] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([3,4,8,9] : List Nat) →
    x2.val ∈ ([2,3,4,7,8,9,12,13,14,17,18] : List Nat) := by
  decide +kernel

theorem step_258 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([8,17,18] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9,14] : List Nat) →
    x2.val ∈ ([0,1,2,4,5,6,7,9,10,11,12,14,15,16,17] : List Nat) := by
  decide +kernel

theorem step_259 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,14] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0] : List Nat) →
    x0.val ∈ ([9] : List Nat) := by
  decide +kernel

theorem step_260 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10,11,12,13,14,15,16,17,18] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([2,3,4,7,8,9,12,13,14,17,18] : List Nat) →
    x0.val ∈ ([9,10,11,13,14,15,16,18] : List Nat) := by
  decide +kernel

theorem step_261 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([8,17,18] : List Nat) →
    x2.val ∈ ([0,1,2,4,5,6,7,9,10,11,12,14,15,16,17] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9] : List Nat) →
    x2.val ∈ ([0,1,2,9,10,11,12] : List Nat) := by
  decide +kernel

theorem step_262 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([0,1,2,3,9,18] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) →
    x0.val ∈ ([9,18] : List Nat) := by
  decide +kernel

theorem step_263 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10,11] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([9,18] : List Nat) →
    x0.val ∈ ([9] : List Nat) := by
  decide +kernel

theorem step_264 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([11] : List Nat) →
    x2.val ∈ ([6,7,8,16,17,18] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9] : List Nat) →
    x2.val ∈ ([6,7,16,17] : List Nat) := by
  decide +kernel

theorem step_265 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([3,4,8,9] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([6,7,16,17] : List Nat) →
    x0.val ∈ ([3,8] : List Nat) := by
  decide +kernel

theorem step_266 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([0] : List Nat) →
    x2.val ∈ ([2,3,4,7,8,9,12,13,14,17,18] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([3,8] : List Nat) →
    x2.val ∈ ([2,3,7,8,12,13,17,18] : List Nat) := by
  decide +kernel

theorem step_267 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10,11,13,14,15,16,18] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([2,3,7,8,12,13,17,18] : List Nat) →
    x0.val ∈ ([10,11,13,15,16,18] : List Nat) := by
  decide +kernel

theorem step_268 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([0] : List Nat) →
    x2.val ∈ ([2,3,7,8,12,13,17,18] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([8] : List Nat) →
    x2.val ∈ ([7,8,17,18] : List Nat) := by
  decide +kernel

theorem step_269 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([10,11,13,15,16,18] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([7,8,17,18] : List Nat) →
    x0.val ∈ ([13,18] : List Nat) := by
  decide +kernel

theorem step_270 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([8,17,18] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    x2.val ∈ ([9] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9] : List Nat) →
    False := by
  intro x0 x1 x2 x3 h0 h1 h2 h4
  have bound3 : x3.val < 2 := x3.isLt
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h0 h1 h2 h4
  rcases h0 with h0 | h0 | h0 <;> omega

theorem step_271 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([2] : List Nat) →
    x2.val ∈ ([7,8,9,17,18] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([12] : List Nat) →
    x1.val ∈ ([1] : List Nat) := by
  decide +kernel

theorem step_272 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([2] : List Nat) →
    x2.val ∈ ([7,8,9,17,18] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([12] : List Nat) →
    x2.val ∈ ([9] : List Nat) := by
  decide +kernel

theorem step_273 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([12] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,1,5] : List Nat) →
    x1.val ∈ ([1] : List Nat) := by
  decide +kernel

theorem step_274 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([12] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,1,5] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([5] : List Nat) := by
  decide +kernel

theorem step_275 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([9] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    x2.val ∈ ([5] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([10,11,15] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([15] : List Nat) := by
  decide +kernel

theorem step_276 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([5] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([0,1,2,4,5,6,7,9,10,11,12,14,15] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([5,6,7,9,10,11,12,14,15] : List Nat) := by
  decide +kernel

theorem step_277 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([15] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([1,2,11] : List Nat) →
    x1.val ∈ ([1] : List Nat) := by
  decide +kernel

theorem step_278 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([15] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([1,2,11] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([11] : List Nat) := by
  decide +kernel

theorem step_279 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([11] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) := by
  decide +kernel

theorem step_280 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([11] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,5,6,9,10,11,12,13,14,15,16] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([1,2,6,7] : List Nat) →
    x2.val ∈ ([0,3,4,5,9,10,13,14,15] : List Nat) := by
  decide +kernel

theorem step_281 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([5,6,7,9,10,11,12,14,15] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) →
    x0.val ∈ ([9,10,11,12,14,15] : List Nat) := by
  decide +kernel

theorem step_282 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10,11,12,14,15] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,3,4,5,9,10,13,14,15] : List Nat) →
    x0.val ∈ ([9,11,12,14] : List Nat) := by
  decide +kernel

theorem step_283 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([9] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    x2.val ∈ ([9,10,11,12,13,14,15,16,17,18] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9,10,11,12,13,14,15,16,17,18] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9] : List Nat) := by
  decide +kernel

theorem step_284 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0] : List Nat) := by
  decide +kernel

theorem step_285 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([5] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9,11,12,14] : List Nat) →
    False := by
  intro x0 x1 x2 x3 h0 h2 h3 h4
  have bound1 : x1.val < 2 := x1.isLt
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h0 h2 h3 h4
  rcases h4 with h4 | h4 | h4 | h4 <;> omega

theorem step_286 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([5,7,8] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([16] : List Nat) →
    x0.val ∈ ([7,8] : List Nat) := by
  decide +kernel

theorem step_287 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([9] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    x2.val ∈ ([16] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([1,6] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([6] : List Nat) := by
  decide +kernel

theorem step_288 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([16] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([6,7,8,9,10,11,12,13,14,15,16] : List Nat) := by
  decide +kernel

theorem step_289 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([11] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    x2.val ∈ ([13,14] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([6] : List Nat) →
    x2.val ∈ ([13] : List Nat) := by
  decide +kernel

theorem step_290 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([6,7,8,9,10,11,12,13,14,15,16] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) →
    x0.val ∈ ([6,7,8,9] : List Nat) := by
  decide +kernel

theorem step_291 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([16] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([6,7,8,9] : List Nat) →
    x2.val ∈ ([0,1,2,9,10,11,12] : List Nat) := by
  decide +kernel

theorem step_292 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([0,3,4,5,10,13,14,15] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] : List Nat) := by
  decide +kernel

theorem step_293 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([0,1,3,4,5,6,8,9,10,11,13,14,15,16,18] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([7] : List Nat) →
    x0.val ∈ ([0,1,3,4,5,6,9,10,11,13,14,15,16] : List Nat) := by
  decide +kernel

theorem step_294 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([0,1,3,4,5,6,8,9,10,11,13,14,15,16,18] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([7] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,5,6,7,9,10,11,12,13,14,15,16,17] : List Nat) := by
  decide +kernel

theorem step_295 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([7] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([16] : List Nat) →
    x1.val ∈ ([1] : List Nat) := by
  decide +kernel

theorem step_296 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([7] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([16] : List Nat) →
    x2.val ∈ ([1] : List Nat) := by
  decide +kernel

theorem step_297 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([0,1,4,5,6,9,10,11,14,15,16] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) →
    x0.val ∈ ([9,10,11,14,15,16] : List Nat) := by
  decide +kernel

theorem step_298 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([4,9,14] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) →
    x0.val ∈ ([9,14] : List Nat) := by
  decide +kernel

theorem step_299 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([4,13,14] : List Nat) →
    x2.val ∈ ([0,1,3,4,5,6,9,10,11,13,14,15,16] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9,14] : List Nat) →
    x2.val ∈ ([3,4,5,6,9,13,14,15,16] : List Nat) := by
  decide +kernel

theorem step_300 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([3,4,5,6,9,13,14,15,16] : List Nat) →
    x0.val ∈ ([1,2,3,4,6,7,8,9,11,12,13,14] : List Nat) := by
  decide +kernel

theorem step_301 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([3,4,5,6,9,13,14,15,16] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,5,6,7,9,10,11,12,13,14,15,16,17] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([7] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,6,7,9,10,11,12,13,14,16,17] : List Nat) := by
  decide +kernel

theorem step_302 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([4,13,14] : List Nat) →
    x2.val ∈ ([3,4,5,6,9,13,14,15,16] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9] : List Nat) →
    x2.val ∈ ([3,4,5,6,13,14,15,16] : List Nat) := by
  decide +kernel

theorem step_303 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([3,4,5,6,13,14,15,16] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,6,7,9,10,11,12,13,14,16,17] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([7] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,9,10,11,12,13,14] : List Nat) := by
  decide +kernel

theorem step_304 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([1,2,3,4,6,7,8,9,11,12,13,14] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([3,4,5,6,13,14,15,16] : List Nat) →
    x0.val ∈ ([1,2,3,6,7,8,11,12,13] : List Nat) := by
  decide +kernel

theorem step_305 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,1,2,3,4,9,10,11,12,13,14] : List Nat) →
    x0.val ∈ ([0,1,2,4,5,6,7,9,10,11,12,14,15,16,17] : List Nat) := by
  decide +kernel

theorem step_306 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([1,2,3,6,7,8,11,12,13] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) →
    x0.val ∈ ([11,12,13] : List Nat) := by
  decide +kernel

theorem step_307 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([2,6,7] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([4,13,14] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([13] : List Nat) := by
  decide +kernel

theorem step_308 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([11,12,13] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([3,4,5,6,13,14,15,16] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([3,4,5,6] : List Nat) := by
  decide +kernel

theorem step_309 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([3,4,5,6] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) := by
  decide +kernel

theorem step_310 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([13] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    x2.val ∈ ([3,4,5,6] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9] : List Nat) →
    x2.val ∈ ([5] : List Nat) := by
  decide +kernel

theorem step_311 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([0,4,5] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([11,12,13] : List Nat) →
    x0.val ∈ ([4,5] : List Nat) := by
  decide +kernel

theorem step_312 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([0,4,5] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([11,12,13] : List Nat) →
    x2.val ∈ ([5,6,7,8,9,15,16,17,18] : List Nat) := by
  decide +kernel

theorem step_313 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([2] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    x2.val ∈ ([4,5] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([6] : List Nat) →
    x2.val ∈ ([4] : List Nat) := by
  decide +kernel

theorem step_314 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([11,12,13] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([5] : List Nat) →
    x0.val ∈ ([12] : List Nat) := by
  decide +kernel

theorem step_315 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([4] : List Nat) →
    x2.val ∈ ([5,6,7,8,9,15,16,17,18] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([12] : List Nat) →
    x2.val ∈ ([7,8,17,18] : List Nat) := by
  decide +kernel

theorem step_316 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([7,8,17,18] : List Nat) →
    x0.val ∈ ([3,4,8,9,13,14,18] : List Nat) := by
  decide +kernel

theorem step_317 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([3,4,8,9,13,14,18] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) →
    x0.val ∈ ([9,13,14,18] : List Nat) := by
  decide +kernel

theorem step_318 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([0,10] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9,13,14,18] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9] : List Nat) := by
  decide +kernel

theorem step_319 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([7,8,17,18] : List Nat) →
    x1.val ∈ ([0] : List Nat) := by
  decide +kernel

#print axioms step_256
#print axioms step_257
#print axioms step_258
#print axioms step_259
#print axioms step_260
#print axioms step_261
#print axioms step_262
#print axioms step_263
#print axioms step_264
#print axioms step_265
#print axioms step_266
#print axioms step_267
#print axioms step_268
#print axioms step_269
#print axioms step_270
#print axioms step_271
#print axioms step_272
#print axioms step_273
#print axioms step_274
#print axioms step_275
#print axioms step_276
#print axioms step_277
#print axioms step_278
#print axioms step_279
#print axioms step_280
#print axioms step_281
#print axioms step_282
#print axioms step_283
#print axioms step_284
#print axioms step_285
#print axioms step_286
#print axioms step_287
#print axioms step_288
#print axioms step_289
#print axioms step_290
#print axioms step_291
#print axioms step_292
#print axioms step_293
#print axioms step_294
#print axioms step_295
#print axioms step_296
#print axioms step_297
#print axioms step_298
#print axioms step_299
#print axioms step_300
#print axioms step_301
#print axioms step_302
#print axioms step_303
#print axioms step_304
#print axioms step_305
#print axioms step_306
#print axioms step_307
#print axioms step_308
#print axioms step_309
#print axioms step_310
#print axioms step_311
#print axioms step_312
#print axioms step_313
#print axioms step_314
#print axioms step_315
#print axioms step_316
#print axioms step_317
#print axioms step_318
#print axioms step_319
end UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate

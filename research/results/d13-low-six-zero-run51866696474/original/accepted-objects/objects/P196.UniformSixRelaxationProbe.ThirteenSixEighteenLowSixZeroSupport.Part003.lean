import P196.UniformSixRelaxationProbe.ThirteenSixEighteenRules

namespace UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem step_192 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([4,7,8,9,12,13,14] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) →
    x0.val ∈ ([4,7,8,9] : List Nat) := by
  decide +kernel

theorem step_193 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([4,7,8,9] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) := by
  decide +kernel

theorem step_194 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([4,7,8,9] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([4,5,6,7,8,14,15,16,17,18] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([8,14,15,16,17,18] : List Nat) := by
  decide +kernel

theorem step_195 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([2,3,4,7,8,12,13,14,17,18] : List Nat) →
    x0.val ∈ ([1,2,3,4,6,7,8,9] : List Nat) := by
  decide +kernel

theorem step_196 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([4,5,14,15] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([4,7,8,9] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,5,9,10,11,12,13,14,15] : List Nat) := by
  decide +kernel

theorem step_197 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([0,9] : List Nat) →
    x2.val ∈ ([0,1,3,4,5,9,10,11,13,14,15] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([5] : List Nat) →
    x2.val ∈ ([3,4,5,13,14,15] : List Nat) := by
  decide +kernel

theorem step_198 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([3,4,5,13,14,15] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([3,4,8,9,13,14,18] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([3,4,8,9,13,14] : List Nat) := by
  decide +kernel

theorem step_199 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([5] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([11] : List Nat) →
    x1.val ∈ ([1] : List Nat) := by
  decide +kernel

theorem step_200 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10,12] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,9] : List Nat) →
    x0.val ∈ ([9,10] : List Nat) := by
  decide +kernel

theorem step_201 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([4,5,6,7,9,10,11,12,14,15,16,17] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([3,4,5,13,14,15] : List Nat) →
    x0.val ∈ ([6,7,11,12,16,17] : List Nat) := by
  decide +kernel

theorem step_202 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([13] : List Nat) →
    x2.val ∈ ([8,14,15,16,17,18] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9,10] : List Nat) →
    x2.val ∈ ([14,15,16] : List Nat) := by
  decide +kernel

theorem step_203 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([14,15,16] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([6,7,11,12,16,17] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([6,7,11,12,16] : List Nat) := by
  decide +kernel

theorem step_204 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([3,4,5,13,14,15] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9,13,14] : List Nat) →
    x2.val ∈ ([2,3,4,5,6,7,8,9,12,13,14,15,16,17,18] : List Nat) := by
  decide +kernel

theorem step_205 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([4,7,8,9] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([14,15,16] : List Nat) →
    x0.val ∈ ([7,8] : List Nat) := by
  decide +kernel

theorem step_206 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([14,15,16] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) := by
  decide +kernel

theorem step_207 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([13] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    x2.val ∈ ([14,15,16] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9,10] : List Nat) →
    x2.val ∈ ([14,15] : List Nat) := by
  decide +kernel

theorem step_208 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([14,15] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) := by
  decide +kernel

theorem step_209 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([14,15] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([6,7,11,12,16] : List Nat) →
    x2.val ∈ ([0,1,2,4,5,6,7,9,10,11,12,14,15,16,17] : List Nat) := by
  decide +kernel

theorem step_210 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([14,15] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([6,7,11,12,16] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([6,7,11,12] : List Nat) := by
  decide +kernel

theorem step_211 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([4,5,14,15] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,5,9,10,11,12,13,14,15] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([7,8] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,10,11,12,13,14] : List Nat) := by
  decide +kernel

theorem step_212 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([7,8] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([14,15] : List Nat) →
    x0.val ∈ ([7] : List Nat) := by
  decide +kernel

theorem step_213 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([4,5,14,15] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,10,11,12,13,14] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([7] : List Nat) →
    x2.val ∈ ([0,1,2,3,10,11,12,13] : List Nat) := by
  decide +kernel

theorem step_214 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([0,1,2,3,10,11,12,13] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13] : List Nat) := by
  decide +kernel

theorem step_215 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0] : List Nat) →
    x0.val ∈ ([10] : List Nat) := by
  decide +kernel

theorem step_216 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0] : List Nat) →
    x1.val ∈ ([0] : List Nat) := by
  decide +kernel

theorem step_217 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([0] : List Nat) →
    x2.val ∈ ([3,4,5,13,14,15] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([5] : List Nat) →
    x2.val ∈ ([4,5,14,15] : List Nat) := by
  decide +kernel

theorem step_218 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([13] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    x2.val ∈ ([14,15] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([10] : List Nat) →
    x2.val ∈ ([15] : List Nat) := by
  decide +kernel

theorem step_219 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([10] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) := by
  decide +kernel

theorem step_220 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([6,7,11,12] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) →
    x0.val ∈ ([6,7] : List Nat) := by
  decide +kernel

theorem step_221 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([6,7] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([4,5,14,15] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([14,15] : List Nat) := by
  decide +kernel

theorem step_222 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([14,15] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) := by
  decide +kernel

theorem step_223 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([0] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    x2.val ∈ ([14,15] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([5] : List Nat) →
    x2.val ∈ ([14] : List Nat) := by
  decide +kernel

theorem step_224 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([15] : List Nat) →
    x2.val ∈ ([0,1,2,4,5,6,7,9,10,11,12,14,15,16,17] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([6,7] : List Nat) →
    x2.val ∈ ([0,1,9,10,11] : List Nat) := by
  decide +kernel

theorem step_225 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([6,7] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) := by
  decide +kernel

theorem step_226 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([6,7] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([14] : List Nat) →
    x0.val ∈ ([6] : List Nat) := by
  decide +kernel

theorem step_227 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([6,7] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([14] : List Nat) →
    x1.val ∈ ([1] : List Nat) := by
  decide +kernel

theorem step_228 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([14] : List Nat) →
    x2.val ∈ ([2,3,4,5,6,7,8,9,12,13,14,15,16,17,18] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9,13,14] : List Nat) →
    x2.val ∈ ([3,4,7,8,13,14,17,18] : List Nat) := by
  decide +kernel

theorem step_229 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) →
    x0.val ∈ ([9,10,11,12,13] : List Nat) := by
  decide +kernel

theorem step_230 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10,11,12,13] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,1,9,10,11] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,1,9] : List Nat) := by
  decide +kernel

theorem step_231 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([15] : List Nat) →
    x2.val ∈ ([0,1,9] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([6] : List Nat) →
    x2.val ∈ ([0,9] : List Nat) := by
  decide +kernel

theorem step_232 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([3,4,7,8,13,14,17,18] : List Nat) →
    x0.val ∈ ([1,2,3,4,6,7,8,9,11,12,13,14,16,17,18] : List Nat) := by
  decide +kernel

theorem step_233 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([0] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9,11,12,13,14,16,17,18] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9] : List Nat) := by
  decide +kernel

theorem step_234 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([3,4,7,8,13,14,17,18] : List Nat) →
    False := by
  intro x0 x1 x2 h0 h1 h2 h3
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h0 h1 h2 h3
  rcases h3 with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 <;> omega

theorem step_235 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([15] : List Nat) →
    x2.val ∈ ([9] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([6] : List Nat) →
    x1.val ∈ ([1] : List Nat) := by
  decide +kernel

theorem step_236 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([9] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9,11,12,13,14,16,17,18] : List Nat) →
    x2.val ∈ ([1,2,3,4,6,7,8,9,11,12,13,14,16,17,18] : List Nat) := by
  decide +kernel

theorem step_237 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([9] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    x2.val ∈ ([9,11,12,13,14,16,17,18] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9,11,12,13,14,16,17,18] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9] : List Nat) := by
  decide +kernel

theorem step_238 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([9] : List Nat) →
    x0.val ∈ ([9] : List Nat) := by
  decide +kernel

theorem step_239 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([9] : List Nat) →
    x1.val ∈ ([1] : List Nat) := by
  decide +kernel

theorem step_240 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([9] : List Nat) →
    x2.val ∈ ([3,4,5,13,14,15] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([5] : List Nat) →
    x1.val ∈ ([1] : List Nat) := by
  decide +kernel

theorem step_241 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([9] : List Nat) →
    x2.val ∈ ([3,4,5,13,14,15] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([5] : List Nat) →
    x2.val ∈ ([4,14] : List Nat) := by
  decide +kernel

theorem step_242 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([6,7,11,12] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) →
    x0.val ∈ ([11,12] : List Nat) := by
  decide +kernel

theorem step_243 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([4,14] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) →
    x0.val ∈ ([14] : List Nat) := by
  decide +kernel

theorem step_244 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([11,12] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([14] : List Nat) →
    False := by
  intro x0 x1 x2 h0 h2 h3
  have bound1 : x1.val < 2 := x1.isLt
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h0 h2 h3
  rcases h0 with h0 | h0 <;> omega

theorem step_245 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([4,5] : List Nat) →
    x2.val ∈ ([0,1,3,4,5,9,10,11,13,14,15] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([5] : List Nat) →
    x2.val ∈ ([0,1,10,11] : List Nat) := by
  decide +kernel

theorem step_246 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([0,1,10,11] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([3,4,8,9,13,14,18] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([3,4,8,9] : List Nat) := by
  decide +kernel

theorem step_247 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10,12] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([4,5] : List Nat) →
    x0.val ∈ ([12] : List Nat) := by
  decide +kernel

theorem step_248 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([4,5,6,7,9,10,11,12,14,15,16,17] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,1,10,11] : List Nat) →
    x0.val ∈ ([4,5,9,10,14,15] : List Nat) := by
  decide +kernel

theorem step_249 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([5] : List Nat) →
    x2.val ∈ ([0,1,10,11] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([5] : List Nat) →
    x1.val ∈ ([0] : List Nat) := by
  decide +kernel

theorem step_250 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([5] : List Nat) →
    x2.val ∈ ([0,1,10,11] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([5] : List Nat) →
    x2.val ∈ ([0,10] : List Nat) := by
  decide +kernel

theorem step_251 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([0,10] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([3,4,8,9] : List Nat) →
    x2.val ∈ ([1,2,3,4,6,7,8,9,11,12,13,14,16,17,18] : List Nat) := by
  decide +kernel

theorem step_252 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([13] : List Nat) →
    x2.val ∈ ([8,14,15,16,17,18] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([12] : List Nat) →
    x2.val ∈ ([8,17,18] : List Nat) := by
  decide +kernel

theorem step_253 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([8,17,18] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([4,5,9,10,14,15] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9,10,14,15] : List Nat) := by
  decide +kernel

theorem step_254 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([9,10,14,15] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) := by
  decide +kernel

theorem step_255 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10,14,15] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,10] : List Nat) →
    x0.val ∈ ([9,14] : List Nat) := by
  decide +kernel

#print axioms step_192
#print axioms step_193
#print axioms step_194
#print axioms step_195
#print axioms step_196
#print axioms step_197
#print axioms step_198
#print axioms step_199
#print axioms step_200
#print axioms step_201
#print axioms step_202
#print axioms step_203
#print axioms step_204
#print axioms step_205
#print axioms step_206
#print axioms step_207
#print axioms step_208
#print axioms step_209
#print axioms step_210
#print axioms step_211
#print axioms step_212
#print axioms step_213
#print axioms step_214
#print axioms step_215
#print axioms step_216
#print axioms step_217
#print axioms step_218
#print axioms step_219
#print axioms step_220
#print axioms step_221
#print axioms step_222
#print axioms step_223
#print axioms step_224
#print axioms step_225
#print axioms step_226
#print axioms step_227
#print axioms step_228
#print axioms step_229
#print axioms step_230
#print axioms step_231
#print axioms step_232
#print axioms step_233
#print axioms step_234
#print axioms step_235
#print axioms step_236
#print axioms step_237
#print axioms step_238
#print axioms step_239
#print axioms step_240
#print axioms step_241
#print axioms step_242
#print axioms step_243
#print axioms step_244
#print axioms step_245
#print axioms step_246
#print axioms step_247
#print axioms step_248
#print axioms step_249
#print axioms step_250
#print axioms step_251
#print axioms step_252
#print axioms step_253
#print axioms step_254
#print axioms step_255
end UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate

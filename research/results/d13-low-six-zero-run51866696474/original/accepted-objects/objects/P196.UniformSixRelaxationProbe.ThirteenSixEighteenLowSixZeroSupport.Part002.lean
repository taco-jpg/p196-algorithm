import P196.UniformSixRelaxationProbe.ThirteenSixEighteenRules

namespace UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem step_128 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([9,10,11,12,13,14,15,16,17,18] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) := by
  decide +kernel

theorem step_129 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([17] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9,10,11,12,13,14,15,16,17,18] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18] : List Nat) := by
  decide +kernel

theorem step_130 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([17] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9,10,11,12,13,14,15,16,17,18] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9,10,11,12,13,14,15,16,17] : List Nat) := by
  decide +kernel

theorem step_131 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10,11,12,13,14,15,16,17] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16] : List Nat) := by
  decide +kernel

theorem step_132 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([0,3,4,5,10,13,14,15] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) →
    x0.val ∈ ([0,3,4,5] : List Nat) := by
  decide +kernel

theorem step_133 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([2] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    x2.val ∈ ([0,3,4,5] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([2,6,7] : List Nat) →
    x2.val ∈ ([0,4,5] : List Nat) := by
  decide +kernel

theorem step_134 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([0,4,5] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) := by
  decide +kernel

theorem step_135 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([1,2,4,6,7,9] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,4,5] : List Nat) →
    x0.val ∈ ([1,2,9] : List Nat) := by
  decide +kernel

theorem step_136 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([1] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([1,2,9] : List Nat) →
    x2.val ∈ ([0,1,7,8,10,11] : List Nat) := by
  decide +kernel

theorem step_137 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10,11,12,13,14,15,16,17] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,1,7,8,10,11] : List Nat) →
    x0.val ∈ ([9,10,13,14,15] : List Nat) := by
  decide +kernel

theorem step_138 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([17] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9,10,13,14,15] : List Nat) →
    x2.val ∈ ([0,1,2,4,5,6,7,10,11,12,14,15,16,17] : List Nat) := by
  decide +kernel

theorem step_139 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([0,1,2,4,5,6,7,10,11,12,14,15,16,17] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17] : List Nat) := by
  decide +kernel

theorem step_140 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([2,6,7] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([4,13,14] : List Nat) →
    x0.val ∈ ([2,7] : List Nat) := by
  decide +kernel

theorem step_141 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([2,6,7] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([4,13,14] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([4,14] : List Nat) := by
  decide +kernel

theorem step_142 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([8] : List Nat) →
    x2.val ∈ ([4,14] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([12] : List Nat) →
    x1.val ∈ ([0] : List Nat) := by
  decide +kernel

theorem step_143 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([2] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    x2.val ∈ ([0,4,5] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([2,7] : List Nat) →
    x2.val ∈ ([0,5] : List Nat) := by
  decide +kernel

theorem step_144 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([4,14] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) →
    x0.val ∈ ([4] : List Nat) := by
  decide +kernel

theorem step_145 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([1,2,9] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,5] : List Nat) →
    x0.val ∈ ([2,9] : List Nat) := by
  decide +kernel

theorem step_146 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([2,7] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([4] : List Nat) →
    x0.val ∈ ([2] : List Nat) := by
  decide +kernel

theorem step_147 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([2] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    x2.val ∈ ([0,5] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([2] : List Nat) →
    x2.val ∈ ([0] : List Nat) := by
  decide +kernel

theorem step_148 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([2,9] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0] : List Nat) →
    x0.val ∈ ([9] : List Nat) := by
  decide +kernel

theorem step_149 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([2,9] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0] : List Nat) →
    x1.val ∈ ([1] : List Nat) := by
  decide +kernel

theorem step_150 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([0,1,2,4,5,6,7,9,10,11,12,14,15] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) →
    x0.val ∈ ([9,10,11,12,14,15] : List Nat) := by
  decide +kernel

theorem step_151 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([2,6,7] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([4,13,14] : List Nat) →
    x0.val ∈ ([6] : List Nat) := by
  decide +kernel

theorem step_152 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([0,4,5] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9,10,11,12,14,15] : List Nat) →
    x2.val ∈ ([3,4,5,6,7,8,9,13,14,15,16,17,18] : List Nat) := by
  decide +kernel

theorem step_153 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([2] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    x2.val ∈ ([0,4,5] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([6] : List Nat) →
    x2.val ∈ ([4] : List Nat) := by
  decide +kernel

theorem step_154 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([3,4,5,6,7,8,9,13,14,15,16,17,18] : List Nat) →
    x0.val ∈ ([1,2,3,4,6,7,8,9,11,12,13,14,16,17,18] : List Nat) := by
  decide +kernel

theorem step_155 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([1,2,9] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([4] : List Nat) →
    x0.val ∈ ([1] : List Nat) := by
  decide +kernel

theorem step_156 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([1,2,9] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([4] : List Nat) →
    x1.val ∈ ([1] : List Nat) := by
  decide +kernel

theorem step_157 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([1] : List Nat) →
    x2.val ∈ ([0,1,7,8,10,11] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([1] : List Nat) →
    x1.val ∈ ([0] : List Nat) := by
  decide +kernel

theorem step_158 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([1] : List Nat) →
    x2.val ∈ ([0,1,7,8,10,11] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([1] : List Nat) →
    x2.val ∈ ([0,10] : List Nat) := by
  decide +kernel

theorem step_159 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([0,10] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9,11,12,13,14,16,17,18] : List Nat) →
    x2.val ∈ ([7,8,9,17,18] : List Nat) := by
  decide +kernel

theorem step_160 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([0,10] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9,11,12,13,14,16,17,18] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9] : List Nat) := by
  decide +kernel

theorem step_161 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10,13,14,15] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0] : List Nat) →
    x0.val ∈ ([9] : List Nat) := by
  decide +kernel

theorem step_162 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10,13,14,15] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0] : List Nat) →
    x1.val ∈ ([1] : List Nat) := by
  decide +kernel

theorem step_163 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([7,8,9,17,18] : List Nat) →
    x0.val ∈ ([3,4,8,9,13,14] : List Nat) := by
  decide +kernel

theorem step_164 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([0] : List Nat) →
    x2.val ∈ ([7,8,9,17,18] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9] : List Nat) →
    x2.val ∈ ([8,9,18] : List Nat) := by
  decide +kernel

theorem step_165 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([17] : List Nat) →
    x2.val ∈ ([0,1,2,4,5,6,7,10,11,12,14,15,16,17] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9] : List Nat) →
    x2.val ∈ ([0,1,10,11] : List Nat) := by
  decide +kernel

theorem step_166 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([3,4,8,9,13,14] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) →
    x0.val ∈ ([9,13,14] : List Nat) := by
  decide +kernel

theorem step_167 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([0,1,10,11] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9,13,14] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9] : List Nat) := by
  decide +kernel

theorem step_168 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([8,9,18] : List Nat) →
    x1.val ∈ ([0] : List Nat) := by
  decide +kernel

theorem step_169 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([0,3,4,5,10,13,14,15] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) →
    x0.val ∈ ([10,13,14,15] : List Nat) := by
  decide +kernel

theorem step_170 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([2] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    x2.val ∈ ([10,13,14,15] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([2,6,7] : List Nat) →
    x2.val ∈ ([13,14] : List Nat) := by
  decide +kernel

theorem step_171 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([2] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    x2.val ∈ ([10,13,14,15] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([2,6,7] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([6,7] : List Nat) := by
  decide +kernel

theorem step_172 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([13,14] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) := by
  decide +kernel

theorem step_173 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([13,14] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([0,1,2,4,5,6,7,9,10,11,12,14,15] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([4,5,6,7,9,10,11,12,14] : List Nat) := by
  decide +kernel

theorem step_174 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([6,7] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([4,13,14] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([13,14] : List Nat) := by
  decide +kernel

theorem step_175 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([8] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    x2.val ∈ ([13,14] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([12] : List Nat) →
    x2.val ∈ ([13] : List Nat) := by
  decide +kernel

theorem step_176 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([13] : List Nat) →
    x2.val ∈ ([0,1,3,4,5,9,10,11,13,14,15] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([4,9,14] : List Nat) →
    x2.val ∈ ([0,4,5,9,10,14,15] : List Nat) := by
  decide +kernel

theorem step_177 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([13] : List Nat) →
    x2.val ∈ ([0,1,3,4,5,9,10,11,13,14,15] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([4,9,14] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([4,9] : List Nat) := by
  decide +kernel

theorem step_178 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([0,4,5,9,10,14,15] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,5,9,10,11,12,13,14,15] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([5] : List Nat) →
    x2.val ∈ ([0,1,3,4,5,9,10,11,13,14,15] : List Nat) := by
  decide +kernel

theorem step_179 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([1,2,4,6,7,9] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([13,14] : List Nat) →
    x0.val ∈ ([6] : List Nat) := by
  decide +kernel

theorem step_180 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([6,7] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([13] : List Nat) →
    x0.val ∈ ([6] : List Nat) := by
  decide +kernel

theorem step_181 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([6,7] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([13] : List Nat) →
    x1.val ∈ ([1] : List Nat) := by
  decide +kernel

theorem step_182 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([4,5,6,7,9,10,11,12,14] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,4,5,9,10,14,15] : List Nat) →
    x0.val ∈ ([4,5,7,9,10,12,14] : List Nat) := by
  decide +kernel

theorem step_183 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([1] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([6] : List Nat) →
    x2.val ∈ ([4,5,14,15] : List Nat) := by
  decide +kernel

theorem step_184 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([4,5,7,9,10,12,14] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) →
    x0.val ∈ ([9,10,12,14] : List Nat) := by
  decide +kernel

theorem step_185 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([13] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9,10,12,14] : List Nat) →
    x2.val ∈ ([4,5,6,7,8,14,15,16,17,18] : List Nat) := by
  decide +kernel

theorem step_186 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([13] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9,10,12,14] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9,10,12] : List Nat) := by
  decide +kernel

theorem step_187 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10,12] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,4,5,9,10,14,15] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,4,5,9] : List Nat) := by
  decide +kernel

theorem step_188 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10,11,12,13,14,15,16,17] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([4,5,14,15] : List Nat) →
    x0.val ∈ ([11,12,16,17] : List Nat) := by
  decide +kernel

theorem step_189 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([4,5,6,7,8,9,10,11,12,13,14,15] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([4,5,6,7,8,14,15,16,17,18] : List Nat) →
    x0.val ∈ ([4,7,8,9,12,13,14] : List Nat) := by
  decide +kernel

theorem step_190 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([4,5,6,7,8,14,15,16,17,18] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([0,1,2,4,5,6,7,9,10,11,12,14,15,16,17] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([4,5,6,7,9,10,11,12,14,15,16,17] : List Nat) := by
  decide +kernel

theorem step_191 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([17] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([11,12,16,17] : List Nat) →
    x2.val ∈ ([2,3,4,7,8,12,13,14,17,18] : List Nat) := by
  decide +kernel

#print axioms step_128
#print axioms step_129
#print axioms step_130
#print axioms step_131
#print axioms step_132
#print axioms step_133
#print axioms step_134
#print axioms step_135
#print axioms step_136
#print axioms step_137
#print axioms step_138
#print axioms step_139
#print axioms step_140
#print axioms step_141
#print axioms step_142
#print axioms step_143
#print axioms step_144
#print axioms step_145
#print axioms step_146
#print axioms step_147
#print axioms step_148
#print axioms step_149
#print axioms step_150
#print axioms step_151
#print axioms step_152
#print axioms step_153
#print axioms step_154
#print axioms step_155
#print axioms step_156
#print axioms step_157
#print axioms step_158
#print axioms step_159
#print axioms step_160
#print axioms step_161
#print axioms step_162
#print axioms step_163
#print axioms step_164
#print axioms step_165
#print axioms step_166
#print axioms step_167
#print axioms step_168
#print axioms step_169
#print axioms step_170
#print axioms step_171
#print axioms step_172
#print axioms step_173
#print axioms step_174
#print axioms step_175
#print axioms step_176
#print axioms step_177
#print axioms step_178
#print axioms step_179
#print axioms step_180
#print axioms step_181
#print axioms step_182
#print axioms step_183
#print axioms step_184
#print axioms step_185
#print axioms step_186
#print axioms step_187
#print axioms step_188
#print axioms step_189
#print axioms step_190
#print axioms step_191
end UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate

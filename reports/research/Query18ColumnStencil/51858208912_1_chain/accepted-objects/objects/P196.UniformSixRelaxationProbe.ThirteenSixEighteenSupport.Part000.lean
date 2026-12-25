import P196.UniformSixRelaxationProbe.ThirteenSixEighteenRules

namespace UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem step_000 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) →
    x0.val ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat) := by
  decide +kernel

theorem step_001 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([13] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([6] : List Nat) →
    x2.val ∈ ([2] : List Nat) := by
  decide +kernel

theorem step_002 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([2] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) := by
  decide +kernel

theorem step_003 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([2] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([2,3,4,5,6,7,8,9,10,11,12] : List Nat) := by
  decide +kernel

theorem step_004 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([2,3,4,5,6,7,8,9,10,11,12] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) →
    x0.val ∈ ([9,10,11,12] : List Nat) := by
  decide +kernel

theorem step_005 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10,11,12] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,1,2,3,4,5,9,18] : List Nat) := by
  decide +kernel

theorem step_006 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([0,1,2,3,4,5,9,18] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) →
    x0.val ∈ ([0,1,2,3,4,5,9] : List Nat) := by
  decide +kernel

theorem step_007 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([14] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,5,9] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9] : List Nat) →
    x2.val ∈ ([4] : List Nat) := by
  decide +kernel

theorem step_008 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([4] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) := by
  decide +kernel

theorem step_009 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([4] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([4,5,6,7,8,9,10,11,12,13,14] : List Nat) := by
  decide +kernel

theorem step_010 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([4,5,6,7,8,9,10,11,12,13,14] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) →
    x0.val ∈ ([9,10,11,12,13,14] : List Nat) := by
  decide +kernel

theorem step_011 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([9,10,11,12,13,14] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) := by
  decide +kernel

theorem step_012 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10,11,12,13,14] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,1,2,3,4,5,6,7,8,9,10] : List Nat) := by
  decide +kernel

theorem step_013 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([0,1,2,3,4,5,6,7,8,9,10] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) →
    x0.val ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat) := by
  decide +kernel

theorem step_014 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([0] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([0] : List Nat) →
    x2.val ∈ ([0] : List Nat) := by
  decide +kernel

theorem step_015 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([0] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) := by
  decide +kernel

theorem step_016 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([0] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([0,1,2,3,4,5,6,7,8,9,10] : List Nat) := by
  decide +kernel

theorem step_017 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) := by
  decide +kernel

theorem step_018 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([0] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([7] : List Nat) →
    x2.val ∈ ([7] : List Nat) := by
  decide +kernel

theorem step_019 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([7] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) := by
  decide +kernel

theorem step_020 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([7] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([7,8,9,10,11,12,13,14,15,16,17] : List Nat) := by
  decide +kernel

theorem step_021 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([7,8,9,10,11,12,13,14,15,16,17] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) →
    x0.val ∈ ([9,10,11,12,13,14,15,16,17] : List Nat) := by
  decide +kernel

theorem step_022 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10,11,12,13,14,15,16,17] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,18] : List Nat) := by
  decide +kernel

theorem step_023 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,18] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) →
    x0.val ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat) := by
  decide +kernel

theorem step_024 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([15] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([5] : List Nat) →
    x2.val ∈ ([9] : List Nat) := by
  decide +kernel

theorem step_025 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([9] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) := by
  decide +kernel

theorem step_026 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) →
    x0.val ∈ ([9,10,11,12,13,14,15,16,17,18] : List Nat) := by
  decide +kernel

theorem step_027 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([11] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([4] : List Nat) →
    x2.val ∈ ([2] : List Nat) := by
  decide +kernel

theorem step_028 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([2,3,4,5,6,7,8,9,10,11,12] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) →
    x0.val ∈ ([2,3,4,5,6,7,8,9] : List Nat) := by
  decide +kernel

theorem step_029 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([2,3,4,5,6,7,8,9] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) := by
  decide +kernel

theorem step_030 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([2,3,4,5,6,7,8,9] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] : List Nat) := by
  decide +kernel

theorem step_031 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) →
    x0.val ∈ ([9,10,11,12,13,14,15,16,17,18] : List Nat) := by
  decide +kernel

theorem step_032 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([8] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    x2.val ∈ ([9,10,11,12,13,14,15,16,17,18] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([12] : List Nat) →
    x2.val ∈ ([13] : List Nat) := by
  decide +kernel

theorem step_033 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([13] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) := by
  decide +kernel

theorem step_034 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([13] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([3,4,5,6,7,8,9,10,11,12,13] : List Nat) := by
  decide +kernel

theorem step_035 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([3,4,5,6,7,8,9,10,11,12,13] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) →
    x0.val ∈ ([3,4,5,6,7,8,9] : List Nat) := by
  decide +kernel

theorem step_036 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([3,4,5,6,7,8,9] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,7,8,9,10,11,12,13,14,15,16,17,18] : List Nat) := by
  decide +kernel

theorem step_037 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([0,7,8,9,10,11,12,13,14,15,16,17,18] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) →
    x0.val ∈ ([9,10,11,12,13,14,15,16,17,18] : List Nat) := by
  decide +kernel

theorem step_038 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([5] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    x2.val ∈ ([9,10,11,12,13,14,15,16,17,18] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([15] : List Nat) →
    x2.val ∈ ([9] : List Nat) := by
  decide +kernel

theorem step_039 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([9] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) := by
  decide +kernel

theorem step_040 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([11] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    x2.val ∈ ([9,10,11,12,13,14,15,16,17,18] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([6] : List Nat) →
    x2.val ∈ ([13] : List Nat) := by
  decide +kernel

theorem step_041 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([2] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9,10,11,12] : List Nat) →
    x2.val ∈ ([6,7,8,9,16,17,18] : List Nat) := by
  decide +kernel

theorem step_042 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10,11,12] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([4] : List Nat) →
    x0.val ∈ ([12] : List Nat) := by
  decide +kernel

theorem step_043 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10,11,12] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([4] : List Nat) →
    x1.val ∈ ([0] : List Nat) := by
  decide +kernel

theorem step_044 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([4] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9,10,11,12,13,14] : List Nat) →
    x2.val ∈ ([4,5,6,7,8,9,14,15,16,17,18] : List Nat) := by
  decide +kernel

theorem step_045 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10,11,12,13,14] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0] : List Nat) →
    x0.val ∈ ([9] : List Nat) := by
  decide +kernel

theorem step_046 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10,11,12,13,14] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0] : List Nat) →
    x1.val ∈ ([1] : List Nat) := by
  decide +kernel

theorem step_047 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([7] : List Nat) →
    x0.val ∈ ([3] : List Nat) := by
  decide +kernel

theorem step_048 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([7] : List Nat) →
    x1.val ∈ ([1] : List Nat) := by
  decide +kernel

theorem step_049 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([7] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9,10,11,12,13,14,15,16,17] : List Nat) →
    x2.val ∈ ([1,2,3,4,5,6,7,8,9,11,12,13,14,15,16,17,18] : List Nat) := by
  decide +kernel

theorem step_050 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10,11,12,13,14,15,16,17] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([9] : List Nat) →
    x0.val ∈ ([9,14] : List Nat) := by
  decide +kernel

theorem step_051 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10,11,12,13,14,15,16,17] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([9] : List Nat) →
    x1.val ∈ ([1] : List Nat) := by
  decide +kernel

theorem step_052 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([9] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) →
    x1.val ∈ ([0] : List Nat) := by
  decide +kernel

theorem step_053 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10,11,12,13,14,15,16,17,18] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([2] : List Nat) →
    x0.val ∈ ([11] : List Nat) := by
  decide +kernel

theorem step_054 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10,11,12,13,14,15,16,17,18] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([2] : List Nat) →
    x1.val ∈ ([0] : List Nat) := by
  decide +kernel

theorem step_055 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([2] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([2,3,4,5,6,7,8,9] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,5,6,7,10,11,12,13,14,15,16,17] : List Nat) := by
  decide +kernel

theorem step_056 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([2,3,4,5,6,7,8,9] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([13] : List Nat) →
    x0.val ∈ ([6] : List Nat) := by
  decide +kernel

theorem step_057 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([2,3,4,5,6,7,8,9] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([13] : List Nat) →
    x1.val ∈ ([1] : List Nat) := by
  decide +kernel

theorem step_058 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([13] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([3,4,5,6,7,8,9] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,5,9,10,11,12,13,14,15] : List Nat) := by
  decide +kernel

theorem step_059 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([3,4,5,6,7,8,9] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([9] : List Nat) →
    x0.val ∈ ([4,9] : List Nat) := by
  decide +kernel

theorem step_060 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([3,4,5,6,7,8,9] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([9] : List Nat) →
    x1.val ∈ ([0] : List Nat) := by
  decide +kernel

theorem step_061 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([9] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) →
    x1.val ∈ ([1] : List Nat) := by
  decide +kernel

theorem step_062 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([13] : List Nat) →
    x0.val ∈ ([6] : List Nat) := by
  decide +kernel

theorem step_063 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([13] : List Nat) →
    x1.val ∈ ([0] : List Nat) := by
  decide +kernel

#print axioms step_000
#print axioms step_001
#print axioms step_002
#print axioms step_003
#print axioms step_004
#print axioms step_005
#print axioms step_006
#print axioms step_007
#print axioms step_008
#print axioms step_009
#print axioms step_010
#print axioms step_011
#print axioms step_012
#print axioms step_013
#print axioms step_014
#print axioms step_015
#print axioms step_016
#print axioms step_017
#print axioms step_018
#print axioms step_019
#print axioms step_020
#print axioms step_021
#print axioms step_022
#print axioms step_023
#print axioms step_024
#print axioms step_025
#print axioms step_026
#print axioms step_027
#print axioms step_028
#print axioms step_029
#print axioms step_030
#print axioms step_031
#print axioms step_032
#print axioms step_033
#print axioms step_034
#print axioms step_035
#print axioms step_036
#print axioms step_037
#print axioms step_038
#print axioms step_039
#print axioms step_040
#print axioms step_041
#print axioms step_042
#print axioms step_043
#print axioms step_044
#print axioms step_045
#print axioms step_046
#print axioms step_047
#print axioms step_048
#print axioms step_049
#print axioms step_050
#print axioms step_051
#print axioms step_052
#print axioms step_053
#print axioms step_054
#print axioms step_055
#print axioms step_056
#print axioms step_057
#print axioms step_058
#print axioms step_059
#print axioms step_060
#print axioms step_061
#print axioms step_062
#print axioms step_063
end UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate

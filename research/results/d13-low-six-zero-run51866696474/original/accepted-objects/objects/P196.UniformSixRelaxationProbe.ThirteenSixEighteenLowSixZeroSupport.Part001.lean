import P196.UniformSixRelaxationProbe.ThirteenSixEighteenRules

namespace UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem step_064 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10,11,12,13,14,15,16,17,18] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,1,5,6] : List Nat) →
    x0.val ∈ ([9,10,12,13] : List Nat) := by
  decide +kernel

theorem step_065 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([0,1,5,6] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) := by
  decide +kernel

theorem step_066 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([0,1,5,6] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16] : List Nat) := by
  decide +kernel

theorem step_067 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([2,7] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9,10,12,13] : List Nat) →
    x2.val ∈ ([1,2,3,4,5,6,7,8,9,11,12,13,14,15,16,17,18] : List Nat) := by
  decide +kernel

theorem step_068 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,1,2,3,4,5,6,9,10,11,12,13,14,15,16] : List Nat) →
    x0.val ∈ ([0,1,2,4,5,6,7,9,10,11,12,14,15,16] : List Nat) := by
  decide +kernel

theorem step_069 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([11,16] : List Nat) →
    x0.val ∈ ([5,7,8] : List Nat) := by
  decide +kernel

theorem step_070 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([11,16] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) := by
  decide +kernel

theorem step_071 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([11,16] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16] : List Nat) := by
  decide +kernel

theorem step_072 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([5,7,8] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) := by
  decide +kernel

theorem step_073 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([13] : List Nat) →
    x2.val ∈ ([2,12] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([6] : List Nat) →
    x1.val ∈ ([0] : List Nat) := by
  decide +kernel

theorem step_074 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([8,9,18] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) →
    x0.val ∈ ([9,18] : List Nat) := by
  decide +kernel

theorem step_075 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([9,18] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([1,2,6,7] : List Nat) →
    x0.val ∈ ([9] : List Nat) := by
  decide +kernel

theorem step_076 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([9,18] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([1,2,6,7] : List Nat) →
    x1.val ∈ ([1] : List Nat) := by
  decide +kernel

theorem step_077 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([9,18] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([1,2,6,7] : List Nat) →
    x2.val ∈ ([0,1,2,5,6,7,10,11,12,15,16,17] : List Nat) := by
  decide +kernel

theorem step_078 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([2,3,4,5,6,7,8,9,12,13,14,15,16,17,18] : List Nat) →
    x0.val ∈ ([1,2,3,4,6,7,8,9,11,12,13,14,16,17,18] : List Nat) := by
  decide +kernel

theorem step_079 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([2,12] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) →
    x0.val ∈ ([2] : List Nat) := by
  decide +kernel

theorem step_080 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([2] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    x2.val ∈ ([9] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([12] : List Nat) →
    x3.val ∈ ([0] : List Nat) := by
  decide +kernel

theorem step_081 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([9] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    x2.val ∈ ([0,1,2,5,6,7,10,11,12,15,16,17] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([1,2,6,7] : List Nat) →
    x2.val ∈ ([1,2,6,7,11,12,16,17] : List Nat) := by
  decide +kernel

theorem step_082 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([1,2,6,7,11,12,16,17] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) →
    x0.val ∈ ([11,12,16,17] : List Nat) := by
  decide +kernel

theorem step_083 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([11,12,16,17] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([1,2,3,4,6,7,8,9,11,12,13,14,16,17,18] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([1,2,3,4,6,7,8,9,11,12,13,14,16,17] : List Nat) := by
  decide +kernel

theorem step_084 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([2] : List Nat) →
    x2.val ∈ ([1,2,3,4,5,6,7,8,9,11,12,13,14,15,16,17,18] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9,10,12,13] : List Nat) →
    x2.val ∈ ([6,7,8,9,16,17,18] : List Nat) := by
  decide +kernel

theorem step_085 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([2] : List Nat) →
    x2.val ∈ ([1,2,3,4,5,6,7,8,9,11,12,13,14,15,16,17,18] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9,10,12,13] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9,10,12] : List Nat) := by
  decide +kernel

theorem step_086 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10,12] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,1,5,6] : List Nat) →
    x0.val ∈ ([10,12] : List Nat) := by
  decide +kernel

theorem step_087 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10,12] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,1,5,6] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,1,5] : List Nat) := by
  decide +kernel

theorem step_088 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([9] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    x2.val ∈ ([0,1,5] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([10,11,15,16] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([10,11,15] : List Nat) := by
  decide +kernel

theorem step_089 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([0,1,5] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([0,1,2,4,5,6,7,9,10,11,12,14,15,16] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([0,1,2,4,5,6,7,9,10,11,12,14,15] : List Nat) := by
  decide +kernel

theorem step_090 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([10,11,15] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([1,2,11,12] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([1,2,11] : List Nat) := by
  decide +kernel

theorem step_091 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([6,7,8,9,16,17,18] : List Nat) →
    x0.val ∈ ([2,3,4,7,8,9] : List Nat) := by
  decide +kernel

theorem step_092 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([2] : List Nat) →
    x2.val ∈ ([6,7,8,9,16,17,18] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([10,12] : List Nat) →
    x2.val ∈ ([7,8,9,17,18] : List Nat) := by
  decide +kernel

theorem step_093 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([10,12] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) := by
  decide +kernel

theorem step_094 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([6,7,8,9,16,17,18] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([2,3,4,7,8,9] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,6,7,8,9,10,11,12,13,14,16,17,18] : List Nat) := by
  decide +kernel

theorem step_095 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([2,3,4,7,8,9] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([7,8,9,17,18] : List Nat) →
    x0.val ∈ ([3,4,8,9] : List Nat) := by
  decide +kernel

theorem step_096 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([6,7,8,9,16,17,18] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,6,7,8,9,10,11,12,13,14,16,17,18] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([3,4,8,9] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,7,8,9,10,11,12,13,14,17,18] : List Nat) := by
  decide +kernel

theorem step_097 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([5,7,8] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([11] : List Nat) →
    x0.val ∈ ([5] : List Nat) := by
  decide +kernel

theorem step_098 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([9] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    x2.val ∈ ([11] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([1,6] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([1] : List Nat) := by
  decide +kernel

theorem step_099 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([11] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([1,2,3,4,5,6,7,8,9,10,11] : List Nat) := by
  decide +kernel

theorem step_100 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([11] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    x2.val ∈ ([3,4] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([6] : List Nat) →
    x2.val ∈ ([4] : List Nat) := by
  decide +kernel

theorem step_101 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([0,1,3,4,5,6,8,9,10,11,13,14,15,16,18] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([5] : List Nat) →
    x0.val ∈ ([0,1,3,4,5,9,10,11,13,14,15] : List Nat) := by
  decide +kernel

theorem step_102 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([0,1,3,4,5,6,8,9,10,11,13,14,15,16,18] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([5] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,5,9,10,11,12,13,14,15] : List Nat) := by
  decide +kernel

theorem step_103 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,1,3,4,5,9,10,11,13,14,15] : List Nat) →
    x0.val ∈ ([0,1,2,4,5,6,7,9,10,11,12,14,15,16,17] : List Nat) := by
  decide +kernel

theorem step_104 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,1,2,3,4,5,9,10,11,12,13,14,15] : List Nat) →
    x0.val ∈ ([0,1,2,4,5,6,7,9,10,11,12,14,15,16,17] : List Nat) := by
  decide +kernel

theorem step_105 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([1,2,3,4,5,6,7,8,9,10,11] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) →
    x0.val ∈ ([9,10,11] : List Nat) := by
  decide +kernel

theorem step_106 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([11] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9,10,11] : List Nat) →
    x2.val ∈ ([6,7,8,16,17,18] : List Nat) := by
  decide +kernel

theorem step_107 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10,11] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,1,2,3,9,18] : List Nat) := by
  decide +kernel

theorem step_108 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([6,7,8,16,17,18] : List Nat) →
    x0.val ∈ ([3,4,8,9,13,14,18] : List Nat) := by
  decide +kernel

theorem step_109 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([2] : List Nat) →
    x2.val ∈ ([7,8,9,17,18] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([10] : List Nat) →
    x2.val ∈ ([7,8,17,18] : List Nat) := by
  decide +kernel

theorem step_110 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([7,8,17,18] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([7,8,9,10,11,12,13,14,15,16,17,18] : List Nat) := by
  decide +kernel

theorem step_111 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([10] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,1,5] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,1] : List Nat) := by
  decide +kernel

theorem step_112 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([9] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    x2.val ∈ ([0,1] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([10,11,15] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([10,11] : List Nat) := by
  decide +kernel

theorem step_113 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([0,1] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([0,1,2,4,5,6,7,9,10,11,12,14,15] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([0,1,2,4,5,6,7,9,10,11] : List Nat) := by
  decide +kernel

theorem step_114 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([10,11] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([1,2,11] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([1,2] : List Nat) := by
  decide +kernel

theorem step_115 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([11] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    x2.val ∈ ([1,2] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([4] : List Nat) →
    x2.val ∈ ([2] : List Nat) := by
  decide +kernel

theorem step_116 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([2] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,5,6,9,10,11,12,13,14,15,16] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([1,2,6,7] : List Nat) →
    x2.val ∈ ([0,3,4,5,10,13,14,15] : List Nat) := by
  decide +kernel

theorem step_117 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([2] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,5,6,9,10,11,12,13,14,15,16] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([1,2,6,7] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([2,6,7] : List Nat) := by
  decide +kernel

theorem step_118 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([0,3,4,5,10,13,14,15] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([0,1,2,4,5,6,7,9,10,11,12,14,15,16,17] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([0,1,2,4,5,6,7,9,10,11,12,14,15] : List Nat) := by
  decide +kernel

theorem step_119 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([2,6,7] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([3,4,13,14] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([4,13,14] : List Nat) := by
  decide +kernel

theorem step_120 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([3,4,8,9] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([7,8,17,18] : List Nat) →
    x0.val ∈ ([3,8] : List Nat) := by
  decide +kernel

theorem step_121 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([10,11] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([2] : List Nat) →
    x0.val ∈ ([11] : List Nat) := by
  decide +kernel

theorem step_122 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([0,1,2,4,5,6,7,9,10,11] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,3,4,5,10,13,14,15] : List Nat) →
    x0.val ∈ ([1,2,4,6,7,9,11] : List Nat) := by
  decide +kernel

theorem step_123 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([6,7,8,9,16,17,18] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,7,8,9,10,11,12,13,14,17,18] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([3,8] : List Nat) →
    x2.val ∈ ([0,1,2,3,7,8,9,10,11,12,13,17,18] : List Nat) := by
  decide +kernel

theorem step_124 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([9] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    x2.val ∈ ([0,1] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([11] : List Nat) →
    x2.val ∈ ([1] : List Nat) := by
  decide +kernel

theorem step_125 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([1,2,4,6,7,9,11] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) →
    x0.val ∈ ([1,2,4,6,7,9] : List Nat) := by
  decide +kernel

theorem step_126 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([1] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([1,2,4,6,7,9] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18] : List Nat) := by
  decide +kernel

theorem step_127 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([7,8,9,10,11,12,13,14,15,16,17,18] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) →
    x0.val ∈ ([9,10,11,12,13,14,15,16,17,18] : List Nat) := by
  decide +kernel

#print axioms step_064
#print axioms step_065
#print axioms step_066
#print axioms step_067
#print axioms step_068
#print axioms step_069
#print axioms step_070
#print axioms step_071
#print axioms step_072
#print axioms step_073
#print axioms step_074
#print axioms step_075
#print axioms step_076
#print axioms step_077
#print axioms step_078
#print axioms step_079
#print axioms step_080
#print axioms step_081
#print axioms step_082
#print axioms step_083
#print axioms step_084
#print axioms step_085
#print axioms step_086
#print axioms step_087
#print axioms step_088
#print axioms step_089
#print axioms step_090
#print axioms step_091
#print axioms step_092
#print axioms step_093
#print axioms step_094
#print axioms step_095
#print axioms step_096
#print axioms step_097
#print axioms step_098
#print axioms step_099
#print axioms step_100
#print axioms step_101
#print axioms step_102
#print axioms step_103
#print axioms step_104
#print axioms step_105
#print axioms step_106
#print axioms step_107
#print axioms step_108
#print axioms step_109
#print axioms step_110
#print axioms step_111
#print axioms step_112
#print axioms step_113
#print axioms step_114
#print axioms step_115
#print axioms step_116
#print axioms step_117
#print axioms step_118
#print axioms step_119
#print axioms step_120
#print axioms step_121
#print axioms step_122
#print axioms step_123
#print axioms step_124
#print axioms step_125
#print axioms step_126
#print axioms step_127
end UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate

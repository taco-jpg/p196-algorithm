import P196.UniformSixRelaxationProbe.EvenFourSixEighteenRules

/-! Kernel-checkable scalar certificates transcribed from the original27-node
finite proof. The354 unchanged finite lemmas use decide +kernel; four closed
contradictions use direct arithmetic proofs. No solver result, native oracle,
hidden period, or physical realization is assumed. -/
namespace UniformSixRelaxationProbe.EvenFourSixEighteenTurn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem step_000 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) →
    x0.val ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat) := by
  decide +kernel

private theorem step_001 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([4] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([6] : List Nat) →
    x2.val ∈ ([2] : List Nat) := by
  decide +kernel

private theorem step_002 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([2] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) := by
  decide +kernel

private theorem step_003 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([2] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([2,3,4,5,6,7,8,9,10,11,12] : List Nat) := by
  decide +kernel

private theorem step_004 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([2,3,4,5,6,7,8,9,10,11,12] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) →
    x0.val ∈ ([9,10,11,12] : List Nat) := by
  decide +kernel

private theorem step_005 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10,11,12] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,1,2,3,4,5,9,18] : List Nat) := by
  decide +kernel

private theorem step_006 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([0,1,2,3,4,5,9,18] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) →
    x0.val ∈ ([0,1,2,3,4,5,9] : List Nat) := by
  decide +kernel

private theorem step_007 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([14] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,5,9] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9] : List Nat) →
    x2.val ∈ ([4] : List Nat) := by
  decide +kernel

private theorem step_008 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([4] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) := by
  decide +kernel

private theorem step_009 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([4] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([4,5,6,7,8,9,10,11,12,13,14] : List Nat) := by
  decide +kernel

private theorem step_010 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([4,5,6,7,8,9,10,11,12,13,14] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) →
    x0.val ∈ ([9,10,11,12,13,14] : List Nat) := by
  decide +kernel

private theorem step_011 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([9,10,11,12,13,14] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) := by
  decide +kernel

private theorem step_012 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10,11,12,13,14] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,1,2,3,4,5,6,7,8,9,10] : List Nat) := by
  decide +kernel

private theorem step_013 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([0,1,2,3,4,5,6,7,8,9,10] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) →
    x0.val ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat) := by
  decide +kernel

private theorem step_014 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([0] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([0] : List Nat) →
    x2.val ∈ ([0] : List Nat) := by
  decide +kernel

private theorem step_015 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([0] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) := by
  decide +kernel

private theorem step_016 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([0] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([0,1,2,3,4,5,6,7,8,9,10] : List Nat) := by
  decide +kernel

private theorem step_017 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) := by
  decide +kernel

private theorem step_018 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([0] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([7] : List Nat) →
    x2.val ∈ ([7] : List Nat) := by
  decide +kernel

private theorem step_019 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([7] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) := by
  decide +kernel

private theorem step_020 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([7] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([7,8,9,10,11,12,13,14,15,16,17] : List Nat) := by
  decide +kernel

private theorem step_021 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([7,8,9,10,11,12,13,14,15,16,17] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) →
    x0.val ∈ ([9,10,11,12,13,14,15,16,17] : List Nat) := by
  decide +kernel

private theorem step_022 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10,11,12,13,14,15,16,17] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,18] : List Nat) := by
  decide +kernel

private theorem step_023 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,18] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) →
    x0.val ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat) := by
  decide +kernel

private theorem step_024 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([15] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([5] : List Nat) →
    x2.val ∈ ([9] : List Nat) := by
  decide +kernel

private theorem step_025 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([9] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) := by
  decide +kernel

private theorem step_026 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) →
    x0.val ∈ ([9,10,11,12,13,14,15,16,17,18] : List Nat) := by
  decide +kernel

private theorem step_027 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([11] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([4] : List Nat) →
    x2.val ∈ ([2] : List Nat) := by
  decide +kernel

private theorem step_028 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([2] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) := by
  decide +kernel

private theorem step_029 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([2,3,4,5,6,7,8,9,10,11,12] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) →
    x0.val ∈ ([2,3,4,5,6,7,8,9] : List Nat) := by
  decide +kernel

private theorem step_030 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([2,3,4,5,6,7,8,9] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) := by
  decide +kernel

private theorem step_031 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([2,3,4,5,6,7,8,9] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] : List Nat) := by
  decide +kernel

private theorem step_032 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) →
    x0.val ∈ ([4,5,6,7,8,9] : List Nat) := by
  decide +kernel

private theorem step_033 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([8] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    x2.val ∈ ([4,5,6,7,8,9] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([16] : List Nat) →
    x2.val ∈ ([8] : List Nat) := by
  decide +kernel

private theorem step_034 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([8] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) := by
  decide +kernel

private theorem step_035 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([8] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([8,9,10,11,12,13,14,15,16,17,18] : List Nat) := by
  decide +kernel

private theorem step_036 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([8,9,10,11,12,13,14,15,16,17,18] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) →
    x0.val ∈ ([9,10,11,12,13,14,15,16,17,18] : List Nat) := by
  decide +kernel

private theorem step_037 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([9,10,11,12,13,14,15,16,17,18] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) := by
  decide +kernel

private theorem step_038 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([14] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([10] : List Nat) →
    x2.val ∈ ([5] : List Nat) := by
  decide +kernel

private theorem step_039 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([5] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) := by
  decide +kernel

private theorem step_040 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([5] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([5,6,7,8,9,10,11,12,13,14,15] : List Nat) := by
  decide +kernel

private theorem step_041 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([5,6,7,8,9,10,11,12,13,14,15] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) →
    x0.val ∈ ([9,10,11,12,13,14,15] : List Nat) := by
  decide +kernel

private theorem step_042 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10,11,12,13,14,15] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12] : List Nat) := by
  decide +kernel

private theorem step_043 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) →
    x0.val ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat) := by
  decide +kernel

private theorem step_044 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([2] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([2] : List Nat) →
    x2.val ∈ ([0] : List Nat) := by
  decide +kernel

private theorem step_045 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([2] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9,10,11,12] : List Nat) →
    x2.val ∈ ([6,7,8,9,16,17,18] : List Nat) := by
  decide +kernel

private theorem step_046 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10,11,12] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([4] : List Nat) →
    x0.val ∈ ([12] : List Nat) := by
  decide +kernel

private theorem step_047 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10,11,12] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([4] : List Nat) →
    x1.val ∈ ([0] : List Nat) := by
  decide +kernel

private theorem step_048 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([4] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9,10,11,12,13,14] : List Nat) →
    x2.val ∈ ([4,5,6,7,8,9,14,15,16,17,18] : List Nat) := by
  decide +kernel

private theorem step_049 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10,11,12,13,14] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0] : List Nat) →
    x0.val ∈ ([9] : List Nat) := by
  decide +kernel

private theorem step_050 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10,11,12,13,14] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0] : List Nat) →
    x1.val ∈ ([1] : List Nat) := by
  decide +kernel

private theorem step_051 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([7] : List Nat) →
    x0.val ∈ ([3] : List Nat) := by
  decide +kernel

private theorem step_052 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([7] : List Nat) →
    x1.val ∈ ([1] : List Nat) := by
  decide +kernel

private theorem step_053 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([7] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9,10,11,12,13,14,15,16,17] : List Nat) →
    x2.val ∈ ([1,2,3,4,5,6,7,8,9,11,12,13,14,15,16,17,18] : List Nat) := by
  decide +kernel

private theorem step_054 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10,11,12,13,14,15,16,17] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([9] : List Nat) →
    x0.val ∈ ([9,14] : List Nat) := by
  decide +kernel

private theorem step_055 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10,11,12,13,14,15,16,17] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([9] : List Nat) →
    x1.val ∈ ([1] : List Nat) := by
  decide +kernel

private theorem step_056 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([9] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) →
    x1.val ∈ ([0] : List Nat) := by
  decide +kernel

private theorem step_057 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10,11,12,13,14,15,16,17,18] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([2] : List Nat) →
    x0.val ∈ ([11] : List Nat) := by
  decide +kernel

private theorem step_058 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10,11,12,13,14,15,16,17,18] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([2] : List Nat) →
    x1.val ∈ ([0] : List Nat) := by
  decide +kernel

private theorem step_059 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([2] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([2,3,4,5,6,7,8,9] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,5,6,7,10,11,12,13,14,15,16,17] : List Nat) := by
  decide +kernel

private theorem step_060 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([2,3,4,5,6,7,8,9] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([8] : List Nat) →
    x0.val ∈ ([4] : List Nat) := by
  decide +kernel

private theorem step_061 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([2,3,4,5,6,7,8,9] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([8] : List Nat) →
    x1.val ∈ ([0] : List Nat) := by
  decide +kernel

private theorem step_062 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10,11,12,13,14,15,16,17,18] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([5] : List Nat) →
    x0.val ∈ ([12] : List Nat) := by
  decide +kernel

private theorem step_063 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10,11,12,13,14,15,16,17,18] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([5] : List Nat) →
    x1.val ∈ ([0] : List Nat) := by
  decide +kernel

private theorem step_064 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([5] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9,10,11,12,13,14,15] : List Nat) →
    x2.val ∈ ([3,4,5,6,7,8,9,13,14,15,16,17,18] : List Nat) := by
  decide +kernel

private theorem step_065 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10,11,12,13,14,15] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0] : List Nat) →
    x0.val ∈ ([9] : List Nat) := by
  decide +kernel

private theorem step_066 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([2] : List Nat) →
    x2.val ∈ ([6,7,8,9,16,17,18] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([12] : List Nat) →
    x1.val ∈ ([1] : List Nat) := by
  decide +kernel

private theorem step_067 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([2] : List Nat) →
    x2.val ∈ ([6,7,8,9,16,17,18] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([12] : List Nat) →
    x2.val ∈ ([9] : List Nat) := by
  decide +kernel

private theorem step_068 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([9] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) := by
  decide +kernel

private theorem step_069 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([12] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) := by
  decide +kernel

private theorem step_070 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([4,5,6,7,8,9,14,15,16,17,18] : List Nat) →
    x0.val ∈ ([1,2,3,4,6,7,8,9] : List Nat) := by
  decide +kernel

private theorem step_071 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([4] : List Nat) →
    x2.val ∈ ([4,5,6,7,8,9,14,15,16,17,18] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9] : List Nat) →
    x2.val ∈ ([4,5,14,15] : List Nat) := by
  decide +kernel

private theorem step_072 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([4,5,14,15] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([4,5,6,7,8,9,10,11,12,13,14,15] : List Nat) := by
  decide +kernel

private theorem step_073 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([4,5,6,7,8,9,10,11,12,13,14,15] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) →
    x0.val ∈ ([9,10,11,12,13,14,15] : List Nat) := by
  decide +kernel

private theorem step_074 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([0] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([3] : List Nat) →
    x2.val ∈ ([2,3,12,13] : List Nat) := by
  decide +kernel

private theorem step_075 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([7] : List Nat) →
    x2.val ∈ ([1,2,3,4,5,6,7,8,9,11,12,13,14,15,16,17,18] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9,14] : List Nat) →
    x2.val ∈ ([1,2,6,7,11,12,16,17] : List Nat) := by
  decide +kernel

private theorem step_076 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([1,2,6,7,11,12,16,17] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17] : List Nat) := by
  decide +kernel

private theorem step_077 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) →
    x0.val ∈ ([9,10,11,12,13,14,15,16,17] : List Nat) := by
  decide +kernel

private theorem step_078 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([9] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([11] : List Nat) →
    x2.val ∈ ([1] : List Nat) := by
  decide +kernel

private theorem step_079 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([11] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) := by
  decide +kernel

private theorem step_080 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([2] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,5,6,7,10,11,12,13,14,15,16,17] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([4] : List Nat) →
    x2.val ∈ ([1,2,11,12] : List Nat) := by
  decide +kernel

private theorem step_081 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([1,2,11,12] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([1,2,3,4,5,6,7,8,9,10,11,12] : List Nat) := by
  decide +kernel

private theorem step_082 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([1,2,3,4,5,6,7,8,9,10,11,12] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) →
    x0.val ∈ ([1,2,3,4,5,6,7,8,9] : List Nat) := by
  decide +kernel

private theorem step_083 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([8] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([12] : List Nat) →
    x2.val ∈ ([3,4,13,14] : List Nat) := by
  decide +kernel

private theorem step_084 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([3,4,5,6,7,8,9,13,14,15,16,17,18] : List Nat) →
    x0.val ∈ ([1,2,3,4,6,7,8,9] : List Nat) := by
  decide +kernel

private theorem step_085 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([5] : List Nat) →
    x2.val ∈ ([3,4,5,6,7,8,9,13,14,15,16,17,18] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9] : List Nat) →
    x2.val ∈ ([3,4,13,14] : List Nat) := by
  decide +kernel

private theorem step_086 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([9] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) →
    x1.val ∈ ([1] : List Nat) := by
  decide +kernel

private theorem step_087 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([9] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([1,2,3,4,6,7,8,9] : List Nat) →
    x2.val ∈ ([1,2,3,4,6,7,8,9,11,12,13,14,16,17,18] : List Nat) := by
  decide +kernel

private theorem step_088 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([1,2,3,4,6,7,8,9] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([4,5,14,15] : List Nat) →
    x0.val ∈ ([1,2,6,7] : List Nat) := by
  decide +kernel

private theorem step_089 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([4,5,14,15] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9,10,11,12,13,14,15] : List Nat) →
    x2.val ∈ ([2,3,4,5,6,7,8,9,12,13,14,15,16,17,18] : List Nat) := by
  decide +kernel

private theorem step_090 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([9,10,11,12,13,14,15] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) := by
  decide +kernel

private theorem step_091 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10,11,12,13,14,15] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([2,3,12,13] : List Nat) →
    x0.val ∈ ([10,11,15] : List Nat) := by
  decide +kernel

private theorem step_092 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10,11,12,13,14,15] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([2,3,12,13] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([2,3,12] : List Nat) := by
  decide +kernel

private theorem step_093 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([2,3,12] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9,10,11,12,13,14,15,16,17,18] : List Nat) →
    x2.val ∈ ([4,5,6,7,8,9,14,15,16,17,18] : List Nat) := by
  decide +kernel

private theorem step_094 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([2,3,12] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9,10,11,12,13,14,15,16,17,18] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9,10,11,12,13] : List Nat) := by
  decide +kernel

private theorem step_095 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10,11,12,13] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([1,2,6,7,11,12,16,17] : List Nat) →
    x0.val ∈ ([10,11,13] : List Nat) := by
  decide +kernel

private theorem step_096 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10,11,12,13] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([1,2,6,7,11,12,16,17] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([1,2,6,7] : List Nat) := by
  decide +kernel

private theorem step_097 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([1,2,6,7] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) := by
  decide +kernel

private theorem step_098 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([7] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    x2.val ∈ ([1,2,6,7] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9,14] : List Nat) →
    x2.val ∈ ([2,7] : List Nat) := by
  decide +kernel

private theorem step_099 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10,11,12,13,14,15,16,17] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([1] : List Nat) →
    x0.val ∈ ([10] : List Nat) := by
  decide +kernel

private theorem step_100 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([1] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) := by
  decide +kernel

private theorem step_101 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([1] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18] : List Nat) := by
  decide +kernel

private theorem step_102 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([1] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([1,2,3,4,5,6,7,8,9] : List Nat) := by
  decide +kernel

private theorem step_103 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([1,2,3,4,5,6,7,8,9] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([1,2,11,12] : List Nat) →
    x0.val ∈ ([5] : List Nat) := by
  decide +kernel

private theorem step_104 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([1,2,3,4,5,6,7,8,9] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([1,2,11,12] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([11,12] : List Nat) := by
  decide +kernel

private theorem step_105 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([11,12] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) := by
  decide +kernel

private theorem step_106 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([2] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    x2.val ∈ ([11,12] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([4] : List Nat) →
    x2.val ∈ ([11] : List Nat) := by
  decide +kernel

private theorem step_107 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([1,2,3,4,5,6,7,8,9] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) := by
  decide +kernel

private theorem step_108 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([1,2,3,4,5,6,7,8,9] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([3,4,13,14] : List Nat) →
    x0.val ∈ ([1,2,6,7] : List Nat) := by
  decide +kernel

private theorem step_109 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([3,4,13,14] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([1,2,3,4,6,7,8,9] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,5,6,9,10,11,12,13,14,15,16] : List Nat) := by
  decide +kernel

private theorem step_110 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([3,4,13,14] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([1,2,3,4,6,7,8,9] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([3,4,6,7,8,9] : List Nat) := by
  decide +kernel

private theorem step_111 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([3,4,6,7,8,9] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([3,4,13,14] : List Nat) →
    x0.val ∈ ([6] : List Nat) := by
  decide +kernel

private theorem step_112 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([1,2,3,4,6,7,8,9,11,12,13,14,16,17,18] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) →
    x0.val ∈ ([9,11,12,13,14,16,17,18] : List Nat) := by
  decide +kernel

private theorem step_113 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([9] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    x2.val ∈ ([9,11,12,13,14,16,17,18] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([1,2,6,7] : List Nat) →
    x2.val ∈ ([11,12,16,17] : List Nat) := by
  decide +kernel

private theorem step_114 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([11,12,16,17] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) := by
  decide +kernel

private theorem step_115 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([11,12,16,17] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17] : List Nat) := by
  decide +kernel

private theorem step_116 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([1,2,6,7] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) := by
  decide +kernel

private theorem step_117 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([2,3,4,5,6,7,8,9,12,13,14,15,16,17,18] : List Nat) →
    x0.val ∈ ([1,2,3,4,6,7,8,9,11,12,13,14,16,17] : List Nat) := by
  decide +kernel

private theorem step_118 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([4,5,14,15] : List Nat) →
    x2.val ∈ ([2,3,4,5,6,7,8,9,12,13,14,15,16,17,18] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([10,11,15] : List Nat) →
    x2.val ∈ ([3,4,5,6,7,8,9,13,14,15,16,17,18] : List Nat) := by
  decide +kernel

private theorem step_119 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([4,5,6,7,8,9,14,15,16,17,18] : List Nat) →
    x0.val ∈ ([1,2,3,4,6,7,8,9,11,12,13,14,16,17,18] : List Nat) := by
  decide +kernel

private theorem step_120 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([2,3,12] : List Nat) →
    x2.val ∈ ([4,5,6,7,8,9,14,15,16,17,18] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([10,11,13] : List Nat) →
    x2.val ∈ ([5,6,7,8,9,15,16,17,18] : List Nat) := by
  decide +kernel

private theorem step_121 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([10,11,13] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) := by
  decide +kernel

private theorem step_122 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([10,11,13] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([2,7] : List Nat) →
    x0.val ∈ ([11,13] : List Nat) := by
  decide +kernel

private theorem step_123 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([2,7] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) := by
  decide +kernel

private theorem step_124 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([2,7] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([10] : List Nat) →
    x2.val ∈ ([2,3,7,8,12,13,17,18] : List Nat) := by
  decide +kernel

private theorem step_125 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([10] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) := by
  decide +kernel

private theorem step_126 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([1] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([5] : List Nat) →
    x2.val ∈ ([3,4,13,14] : List Nat) := by
  decide +kernel

private theorem step_127 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([3,4,13,14] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([3,4,5,6,7,8,9,10,11,12,13,14] : List Nat) := by
  decide +kernel

private theorem step_128 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([5] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([11] : List Nat) →
    x1.val ∈ ([0] : List Nat) := by
  decide +kernel

private theorem step_129 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([11] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([1,2,6,7] : List Nat) →
    x2.val ∈ ([0,3,4,5,9,10,13,14,15] : List Nat) := by
  decide +kernel

private theorem step_130 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([3,4,13,14] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,5,6,9,10,11,12,13,14,15,16] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([6] : List Nat) →
    x2.val ∈ ([0,1,2,3,10,11,12,13] : List Nat) := by
  decide +kernel

private theorem step_131 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([1,2,3,4,6,7,8,9,11,12,13,14,16,17,18] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([5,6,7,8,9,15,16,17,18] : List Nat) →
    x0.val ∈ ([2,3,4,7,8,9,12,13,14,17,18] : List Nat) := by
  decide +kernel

private theorem step_132 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([2,3,12] : List Nat) →
    x2.val ∈ ([5,6,7,8,9,15,16,17,18] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([11,13] : List Nat) →
    x2.val ∈ ([6,7,8,9,16,17,18] : List Nat) := by
  decide +kernel

private theorem step_133 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([2,3,7,8,12,13,17,18] : List Nat) →
    x0.val ∈ ([0,1,3,5,6,8,10,11,13,15,16,18] : List Nat) := by
  decide +kernel

private theorem step_134 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([2,3,7,8,12,13,17,18] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] : List Nat) := by
  decide +kernel

private theorem step_135 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([3,4,13,14] : List Nat) →
    x0.val ∈ ([6,11,16] : List Nat) := by
  decide +kernel

private theorem step_136 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([3,4,5,6,7,8,9,10,11,12,13,14] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) →
    x0.val ∈ ([3,4,5,6,7,8,9] : List Nat) := by
  decide +kernel

private theorem step_137 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([3,4,5,6,7,8,9] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) := by
  decide +kernel

private theorem step_138 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([3,4,5,6,7,8,9] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,3,4,5,9,10,13,14,15] : List Nat) →
    x0.val ∈ ([4,5,6,7,9] : List Nat) := by
  decide +kernel

private theorem step_139 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([3,4,5,6,7,8,9] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,3,4,5,9,10,13,14,15] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([9,10,13,14,15] : List Nat) := by
  decide +kernel

private theorem step_140 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([9,10,13,14,15] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) := by
  decide +kernel

private theorem step_141 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,1,2,3,10,11,12,13] : List Nat) →
    x0.val ∈ ([0,1,5,6,10,11,15,16] : List Nat) := by
  decide +kernel

private theorem step_142 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([2,3,7,8,12,13,17,18] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([6,11,16] : List Nat) →
    x2.val ∈ ([1,2,3,4,6,7,8,9,11,12,13,14,16,17,18] : List Nat) := by
  decide +kernel

private theorem step_143 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([3,4,13,14] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([4,5,6,7,9] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,5,6,9,10,11,12,13,14,15,16] : List Nat) := by
  decide +kernel

private theorem step_144 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([11,13] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([2] : List Nat) →
    x0.val ∈ ([11] : List Nat) := by
  decide +kernel

private theorem step_145 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([11,13] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([2] : List Nat) →
    x1.val ∈ ([0] : List Nat) := by
  decide +kernel

private theorem step_146 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([2] : List Nat) →
    x2.val ∈ ([2,3,7,8,12,13,17,18] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([10] : List Nat) →
    x2.val ∈ ([7,8,17,18] : List Nat) := by
  decide +kernel

private theorem step_147 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([7,8,17,18] : List Nat) →
    x2.val ∈ ([1,2,3,4,6,7,8,9,11,12,13,14,16,17,18] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([6,11,16] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([11,16] : List Nat) := by
  decide +kernel

private theorem step_148 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([11,16] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) := by
  decide +kernel

private theorem step_149 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,1,2,3,4,5,6,9,10,11,12,13,14,15,16] : List Nat) →
    x0.val ∈ ([0,1,2,4,5,6,7,9,10,11,12,14,15,16,17] : List Nat) := by
  decide +kernel

private theorem step_150 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([0,1,3,5,6,8,10,11,13,15,16,18] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) →
    x0.val ∈ ([0,1,3,5,6,8] : List Nat) := by
  decide +kernel

private theorem step_151 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([0,1,3,5,6,8] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([7,8,17,18] : List Nat) →
    x0.val ∈ ([3,8] : List Nat) := by
  decide +kernel

private theorem step_152 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([6,7,8,9,16,17,18] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([3,8] : List Nat) →
    x2.val ∈ ([0,1,2,3,7,8,9,10,11,12,13,17,18] : List Nat) := by
  decide +kernel

private theorem step_153 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([3,8] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) := by
  decide +kernel

private theorem step_154 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,1,2,3,7,8,9,10,11,12,13,17,18] : List Nat) →
    x0.val ∈ ([0,1,3,4,5,6,8,9,10,11,13,14,15,16,18] : List Nat) := by
  decide +kernel

private theorem step_155 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([6,7,8,9,16,17,18] : List Nat) →
    x2.val ∈ ([0,1,2,3,7,8,9,10,11,12,13,17,18] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([3] : List Nat) →
    x0.val ∈ ([9] : List Nat) := by
  decide +kernel

private theorem step_156 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([6,7,8,9,16,17,18] : List Nat) →
    x2.val ∈ ([0,1,2,3,7,8,9,10,11,12,13,17,18] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([3] : List Nat) →
    x1.val ∈ ([1] : List Nat) := by
  decide +kernel

private theorem step_157 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([9] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) := by
  decide +kernel

private theorem step_158 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([2,3,12] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    x2.val ∈ ([9] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([11] : List Nat) →
    False := by
  intro x0 x1 x2 x3 h0 h1 h2 he
  have h3 : x3.val < 2 := x3.isLt
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h0 h1 h2 he
  rcases h0 with h0 | h0 | h0 <;> omega

private theorem step_159 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([6,7,8,9,16,17,18] : List Nat) →
    x2.val ∈ ([0,1,2,3,7,8,9,10,11,12,13,17,18] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([8] : List Nat) →
    x2.val ∈ ([0,1,2,7,8,9,10,11,12,17,18] : List Nat) := by
  decide +kernel

private theorem step_160 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([8] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([7,8,17,18] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([17,18] : List Nat) := by
  decide +kernel

private theorem step_161 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([17,18] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) := by
  decide +kernel

private theorem step_162 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([2] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    x2.val ∈ ([17,18] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([10] : List Nat) →
    x2.val ∈ ([17] : List Nat) := by
  decide +kernel

private theorem step_163 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([17] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) := by
  decide +kernel

private theorem step_164 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([17] : List Nat) →
    x2.val ∈ ([1,2,3,4,6,7,8,9,11,12,13,14,16,17,18] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([11,16] : List Nat) →
    x2.val ∈ ([2,3,7,8,12,13,17,18] : List Nat) := by
  decide +kernel

private theorem step_165 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([2,3,7,8,12,13,17,18] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([0,1,2,4,5,6,7,9,10,11,12,14,15,16,17] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([2,4,5,6,7,9,10,11,12,14,15,16,17] : List Nat) := by
  decide +kernel

private theorem step_166 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([8] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([17] : List Nat) →
    x1.val ∈ ([0] : List Nat) := by
  decide +kernel

private theorem step_167 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([2,3,7,8,12,13,17,18] : List Nat) →
    x0.val ∈ ([1,3,4,6,8,9,11,13,14,16,18] : List Nat) := by
  decide +kernel

private theorem step_168 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([1,3,4,6,8,9,11,13,14,16,18] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) →
    x0.val ∈ ([1,3,4,6,8,9] : List Nat) := by
  decide +kernel

private theorem step_169 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([17] : List Nat) →
    x2.val ∈ ([2,3,7,8,12,13,17,18] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([11] : List Nat) →
    x2.val ∈ ([2,3,12,13] : List Nat) := by
  decide +kernel

private theorem step_170 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([2,3,12,13] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([2,4,5,6,7,9,10,11,12,14,15,16,17] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([2,4,5,6,7,9,10,11,12] : List Nat) := by
  decide +kernel

private theorem step_171 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([11] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([3,4,13,14] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([3,4] : List Nat) := by
  decide +kernel

private theorem step_172 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([3,4] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) := by
  decide +kernel

private theorem step_173 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([1] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    x2.val ∈ ([3,4] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([5] : List Nat) →
    x2.val ∈ ([4] : List Nat) := by
  decide +kernel

private theorem step_174 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([4] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) := by
  decide +kernel

private theorem step_175 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([4] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,5,6,9,10,11,12,13,14,15,16] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([4,5,6,7,9] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,5,10,11,12,13,14,15] : List Nat) := by
  decide +kernel

private theorem step_176 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([0,1,2,3,4,5,10,11,12,13,14,15] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] : List Nat) := by
  decide +kernel

private theorem step_177 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([1,3,4,6,8,9] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([2,3,12,13] : List Nat) →
    x0.val ∈ ([1,6] : List Nat) := by
  decide +kernel

private theorem step_178 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([11] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([4] : List Nat) →
    x1.val ∈ ([1] : List Nat) := by
  decide +kernel

private theorem step_179 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([0,1,2,7,8,9,10,11,12,17,18] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([1,6] : List Nat) →
    x0.val ∈ ([0,1,2,9,10,11,12] : List Nat) := by
  decide +kernel

private theorem step_180 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([0,1,2,7,8,9,10,11,12,17,18] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([1,6] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,5,6,9,10,11,12,13,14,15,16] : List Nat) := by
  decide +kernel

private theorem step_181 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([2,4,5,6,7,9,10,11,12] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) →
    x0.val ∈ ([9,10,11,12] : List Nat) := by
  decide +kernel

private theorem step_182 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([0,1,3,4,5,6,8,9,10,11,13,14,15,16,18] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,1,2,9,10,11,12] : List Nat) →
    x0.val ∈ ([0,1,4,5,6,9,10,11,14,15,16] : List Nat) := by
  decide +kernel

private theorem step_183 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([6,7,8,9,16,17,18] : List Nat) →
    x2.val ∈ ([0,1,2,9,10,11,12] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([8] : List Nat) →
    x0.val ∈ ([6,7,8,16,17,18] : List Nat) := by
  decide +kernel

private theorem step_184 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10,11,12] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,1,2,3,4,5,10,11,12,13,14,15] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,1,2,3,4,5] : List Nat) := by
  decide +kernel

private theorem step_185 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([2,3,4,7,8,9,12,13,14,17,18] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([6,7,8,16,17,18] : List Nat) →
    x0.val ∈ ([2,3,7,8,12,13,17,18] : List Nat) := by
  decide +kernel

private theorem step_186 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([0,1,2,3,4,5] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) := by
  decide +kernel

private theorem step_187 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([4] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,5] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([4,5,6,7,9] : List Nat) →
    x2.val ∈ ([0,1,2,3,5] : List Nat) := by
  decide +kernel

private theorem step_188 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([0,1,2,3,5] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) := by
  decide +kernel

private theorem step_189 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([0,1,2,9,10,11,12] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,5,6,9,10,11,12,13,14,15,16] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([1] : List Nat) →
    x0.val ∈ ([0,1,9,10,11] : List Nat) := by
  decide +kernel

private theorem step_190 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([0,1,4,5,6,9,10,11,14,15,16] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,1,9,10,11] : List Nat) →
    x0.val ∈ ([0,4,5,9,10,14,15] : List Nat) := by
  decide +kernel

private theorem step_191 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([4,5,14,15] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) →
    x0.val ∈ ([4,5] : List Nat) := by
  decide +kernel

private theorem step_192 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([4] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    x2.val ∈ ([4,5] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9] : List Nat) →
    x2.val ∈ ([5] : List Nat) := by
  decide +kernel

private theorem step_193 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([5] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) := by
  decide +kernel

private theorem step_194 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([5] : List Nat) →
    x2.val ∈ ([3,4,5,6,7,8,9,13,14,15,16,17,18] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([10,11,15] : List Nat) →
    x2.val ∈ ([4,5,6,9,14,15,16] : List Nat) := by
  decide +kernel

private theorem step_195 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([3,4,13,14] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) →
    x0.val ∈ ([3,4] : List Nat) := by
  decide +kernel

private theorem step_196 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([8] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    x2.val ∈ ([3,4] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([12] : List Nat) →
    x2.val ∈ ([4] : List Nat) := by
  decide +kernel

private theorem step_197 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([4] : List Nat) →
    x2.val ∈ ([0,1,2,3,10,11,12,13] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([6] : List Nat) →
    x2.val ∈ ([1,2,11,12] : List Nat) := by
  decide +kernel

private theorem step_198 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([1,2,6,7] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([4] : List Nat) →
    x0.val ∈ ([2] : List Nat) := by
  decide +kernel

private theorem step_199 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([1,2,6,7] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([4] : List Nat) →
    x1.val ∈ ([0] : List Nat) := by
  decide +kernel

private theorem step_200 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([11] : List Nat) →
    x2.val ∈ ([9,10,13,14,15] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([2] : List Nat) →
    x2.val ∈ ([9,10] : List Nat) := by
  decide +kernel

private theorem step_201 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([0,1,5,6,10,11,15,16] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) →
    x0.val ∈ ([0,1,5,6] : List Nat) := by
  decide +kernel

private theorem step_202 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([4,5,6,7,9] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([9,10] : List Nat) →
    x0.val ∈ ([4,5,9] : List Nat) := by
  decide +kernel

private theorem step_203 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([9,10] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([0,1,5,6] : List Nat) →
    x2.val ∈ ([0,3,4,5,9,10,13,14,15] : List Nat) := by
  decide +kernel

private theorem step_204 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([4] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    x2.val ∈ ([0,1,2,3,5] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([4,5,9] : List Nat) →
    x2.val ∈ ([0,1,5] : List Nat) := by
  decide +kernel

private theorem step_205 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,3,4,5,9,10,13,14,15] : List Nat) →
    x0.val ∈ ([0,1,2,4,5,6,7,9,10,11,12,14,15] : List Nat) := by
  decide +kernel

private theorem step_206 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([4,5,9] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([9] : List Nat) →
    x0.val ∈ ([4,9] : List Nat) := by
  decide +kernel

private theorem step_207 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([4,5,9] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([9] : List Nat) →
    x1.val ∈ ([1] : List Nat) := by
  decide +kernel

private theorem step_208 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([9] : List Nat) →
    x2.val ∈ ([0,3,4,5,9,10,13,14,15] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([0,1,5,6] : List Nat) →
    x1.val ∈ ([1] : List Nat) := by
  decide +kernel

private theorem step_209 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([9] : List Nat) →
    x2.val ∈ ([0,3,4,5,9,10,13,14,15] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([0,1,5,6] : List Nat) →
    x2.val ∈ ([0,4,5,9,10,14,15] : List Nat) := by
  decide +kernel

private theorem step_210 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([4] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    x2.val ∈ ([0,1,5] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([4,9] : List Nat) →
    x2.val ∈ ([0,5] : List Nat) := by
  decide +kernel

private theorem step_211 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([4,9] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) →
    x0.val ∈ ([4] : List Nat) := by
  decide +kernel

private theorem step_212 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([0,1,2,4,5,6,7,9,10,11,12,14,15] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) →
    x0.val ∈ ([9,10,11,12,14,15] : List Nat) := by
  decide +kernel

private theorem step_213 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([0,4,5,9,10,14,15] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) →
    x0.val ∈ ([9,10,14,15] : List Nat) := by
  decide +kernel

private theorem step_214 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10,11,12,14,15] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([9,10,14,15] : List Nat) →
    x0.val ∈ ([9,14,15] : List Nat) := by
  decide +kernel

private theorem step_215 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10,11,12,14,15] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([9,10,14,15] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([9,10] : List Nat) := by
  decide +kernel

private theorem step_216 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([4] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    x2.val ∈ ([0,5] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([4] : List Nat) →
    x2.val ∈ ([0] : List Nat) := by
  decide +kernel

private theorem step_217 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([0] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9,14,15] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9] : List Nat) := by
  decide +kernel

private theorem step_218 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([9,10] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([9] : List Nat) := by
  decide +kernel

private theorem step_219 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([9] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    x2.val ∈ ([9] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([0,1,5,6] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([0] : List Nat) := by
  decide +kernel

private theorem step_220 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([0] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([1,2,11,12] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([1] : List Nat) := by
  decide +kernel

private theorem step_221 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) := by
  decide +kernel

private theorem step_222 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([4] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([6] : List Nat) →
    False := by
  decide +kernel

private theorem step_223 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([10] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) := by
  decide +kernel

private theorem step_224 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([11] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    x2.val ∈ ([10] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([2] : List Nat) →
    False := by
  decide +kernel

private theorem step_225 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([3,4,13,14] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) →
    x0.val ∈ ([13,14] : List Nat) := by
  decide +kernel

private theorem step_226 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([8] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    x2.val ∈ ([13,14] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([12] : List Nat) →
    x2.val ∈ ([13] : List Nat) := by
  decide +kernel

private theorem step_227 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([13] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) := by
  decide +kernel

private theorem step_228 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([13] : List Nat) →
    x2.val ∈ ([0,1,2,3,10,11,12,13] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([6] : List Nat) →
    x2.val ∈ ([1,2,11,12] : List Nat) := by
  decide +kernel

private theorem step_229 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([1,2,6,7] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([13] : List Nat) →
    x0.val ∈ ([6] : List Nat) := by
  decide +kernel

private theorem step_230 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([1,2,6,7] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([13] : List Nat) →
    x1.val ∈ ([1] : List Nat) := by
  decide +kernel

private theorem step_231 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([11] : List Nat) →
    x2.val ∈ ([9,10,13,14,15] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([6] : List Nat) →
    x2.val ∈ ([13,14] : List Nat) := by
  decide +kernel

private theorem step_232 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([0,1,5,6,10,11,15,16] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) →
    x0.val ∈ ([10,11,15,16] : List Nat) := by
  decide +kernel

private theorem step_233 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([4,5,6,7,9] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([13,14] : List Nat) →
    x0.val ∈ ([6,7] : List Nat) := by
  decide +kernel

private theorem step_234 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([13,14] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) := by
  decide +kernel

private theorem step_235 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([11] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    x2.val ∈ ([13,14] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([6] : List Nat) →
    x2.val ∈ ([13] : List Nat) := by
  decide +kernel

private theorem step_236 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([13] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([10,11,15,16] : List Nat) →
    x2.val ∈ ([5,6,7,15,16,17] : List Nat) := by
  decide +kernel

private theorem step_237 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([13] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([10,11,15,16] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([10,11] : List Nat) := by
  decide +kernel

private theorem step_238 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([10,11] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([1,2,11,12] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([1,2] : List Nat) := by
  decide +kernel

private theorem step_239 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([4] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    x2.val ∈ ([0,1,2,3,5] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([6,7] : List Nat) →
    x2.val ∈ ([2,3] : List Nat) := by
  decide +kernel

private theorem step_240 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([6,7] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([13] : List Nat) →
    x0.val ∈ ([6] : List Nat) := by
  decide +kernel

private theorem step_241 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([6,7] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([13] : List Nat) →
    x1.val ∈ ([1] : List Nat) := by
  decide +kernel

private theorem step_242 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([5,6,7,15,16,17] : List Nat) →
    x0.val ∈ ([2,3,7,8,12,13] : List Nat) := by
  decide +kernel

private theorem step_243 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([1,2] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) := by
  decide +kernel

private theorem step_244 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([13] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    x2.val ∈ ([1,2] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([6] : List Nat) →
    x2.val ∈ ([2] : List Nat) := by
  decide +kernel

private theorem step_245 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([4] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    x2.val ∈ ([2,3] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([6] : List Nat) →
    x2.val ∈ ([2] : List Nat) := by
  decide +kernel

private theorem step_246 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([2] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([2,3,7,8,12,13] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([2,3,7,8,12] : List Nat) := by
  decide +kernel

private theorem step_247 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([2,3,7,8,12] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) →
    x0.val ∈ ([12] : List Nat) := by
  decide +kernel

private theorem step_248 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([12] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([5,6,7,15,16,17] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([5] : List Nat) := by
  decide +kernel

private theorem step_249 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([10,11] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([2] : List Nat) →
    x0.val ∈ ([11] : List Nat) := by
  decide +kernel

private theorem step_250 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([5] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) := by
  decide +kernel

private theorem step_251 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([13] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    x2.val ∈ ([5] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([11] : List Nat) →
    False := by
  intro x0 x1 x2 x3 h0 h1 h2 h3 he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h0 h1 h2 h3 he
  omega

private theorem step_252 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([2,3,12] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) →
    x0.val ∈ ([12] : List Nat) := by
  decide +kernel

private theorem step_253 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([12] : List Nat) →
    x2.val ∈ ([6,7,8,16,17,18] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([11] : List Nat) →
    x2.val ∈ ([7,8,17,18] : List Nat) := by
  decide +kernel

private theorem step_254 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([10,11,15] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([12] : List Nat) →
    x0.val ∈ ([15] : List Nat) := by
  decide +kernel

private theorem step_255 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([10,11,15] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([12] : List Nat) →
    x1.val ∈ ([1] : List Nat) := by
  decide +kernel

private theorem step_256 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([2,3,7,8,12,13,17,18] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([7,8,17,18] : List Nat) →
    x0.val ∈ ([3,8,13,18] : List Nat) := by
  decide +kernel

private theorem step_257 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([5] : List Nat) →
    x2.val ∈ ([4,5,6,9,14,15,16] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([15] : List Nat) →
    x1.val ∈ ([1] : List Nat) := by
  decide +kernel

private theorem step_258 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([5] : List Nat) →
    x2.val ∈ ([4,5,6,9,14,15,16] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([15] : List Nat) →
    x2.val ∈ ([9] : List Nat) := by
  decide +kernel

private theorem step_259 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([3,8,13,18] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) →
    x0.val ∈ ([13,18] : List Nat) := by
  decide +kernel

private theorem step_260 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([9] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([13,18] : List Nat) →
    x1.val ∈ ([0] : List Nat) := by
  decide +kernel

private theorem step_261 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([9] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) →
    False := by
  decide +kernel

private theorem step_262 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([4,5,14,15] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) →
    x0.val ∈ ([14,15] : List Nat) := by
  decide +kernel

private theorem step_263 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([4] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    x2.val ∈ ([14,15] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9] : List Nat) →
    x2.val ∈ ([14] : List Nat) := by
  decide +kernel

private theorem step_264 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([14] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) := by
  decide +kernel

private theorem step_265 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([14] : List Nat) →
    x2.val ∈ ([3,4,5,6,7,8,9,13,14,15,16,17,18] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([10,11,15] : List Nat) →
    x2.val ∈ ([4,5,6,14,15,16] : List Nat) := by
  decide +kernel

private theorem step_266 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([14] : List Nat) →
    x2.val ∈ ([3,4,5,6,7,8,9,13,14,15,16,17,18] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([10,11,15] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([10,11] : List Nat) := by
  decide +kernel

private theorem step_267 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([4,5,6,14,15,16] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([2,3,7,8,12,13,17,18] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([7,8,12,13] : List Nat) := by
  decide +kernel

private theorem step_268 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([10,11] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([2,3,12] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([2,3] : List Nat) := by
  decide +kernel

private theorem step_269 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([2,3] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) := by
  decide +kernel

private theorem step_270 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([0] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    x2.val ∈ ([2,3] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([3] : List Nat) →
    x2.val ∈ ([3] : List Nat) := by
  decide +kernel

private theorem step_271 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([3] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) := by
  decide +kernel

private theorem step_272 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([3] : List Nat) →
    x2.val ∈ ([6,7,8,16,17,18] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([11] : List Nat) →
    x2.val ∈ ([7,8,17,18] : List Nat) := by
  decide +kernel

private theorem step_273 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([1,2,6,7] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([14] : List Nat) →
    x0.val ∈ ([6] : List Nat) := by
  decide +kernel

private theorem step_274 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([1,2,6,7] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([14] : List Nat) →
    x1.val ∈ ([1] : List Nat) := by
  decide +kernel

private theorem step_275 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([1,2,3,4,6,7,8,9,11,12,13,14,16,17] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([4,5,6,14,15,16] : List Nat) →
    x0.val ∈ ([2,3,7,8,12,13,17] : List Nat) := by
  decide +kernel

private theorem step_276 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([10,11] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([3] : List Nat) →
    x0.val ∈ ([11] : List Nat) := by
  decide +kernel

private theorem step_277 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([10,11] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([3] : List Nat) →
    x1.val ∈ ([0] : List Nat) := by
  decide +kernel

private theorem step_278 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([7,8,12,13] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([7,8,17,18] : List Nat) →
    x0.val ∈ ([8,13] : List Nat) := by
  decide +kernel

private theorem step_279 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([9] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    x2.val ∈ ([11,12,16,17] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([6] : List Nat) →
    x2.val ∈ ([16] : List Nat) := by
  decide +kernel

private theorem step_280 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([2,3,7,8,12,13,17] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) →
    x0.val ∈ ([12,13,17] : List Nat) := by
  decide +kernel

private theorem step_281 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([16] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([12,13,17] : List Nat) →
    x2.val ∈ ([4,5,6,14,15,16] : List Nat) := by
  decide +kernel

private theorem step_282 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([16] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([12,13,17] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([12,13] : List Nat) := by
  decide +kernel

private theorem step_283 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([12,13] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) := by
  decide +kernel

private theorem step_284 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([12,13] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([4,5,6,14,15,16] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([4,5,6] : List Nat) := by
  decide +kernel

private theorem step_285 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([14] : List Nat) →
    x2.val ∈ ([4,5,6] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([11] : List Nat) →
    x2.val ∈ ([5,6] : List Nat) := by
  decide +kernel

private theorem step_286 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([8,13] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) →
    x0.val ∈ ([8] : List Nat) := by
  decide +kernel

private theorem step_287 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([5,6] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([8] : List Nat) →
    x2.val ∈ ([0,1,2,3,10,11,12,13] : List Nat) := by
  decide +kernel

private theorem step_288 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([4,5,6,14,15,16] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([4,5,6,7,8,9,10,11,12,13,14,15,16] : List Nat) := by
  decide +kernel

private theorem step_289 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([4,5,6,7,8,9,10,11,12,13,14,15,16] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,1,2,3,10,11,12,13] : List Nat) →
    x0.val ∈ ([4,5,6,9,10,11,14,15,16] : List Nat) := by
  decide +kernel

private theorem step_290 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([5,6] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) := by
  decide +kernel

private theorem step_291 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([5,6] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) := by
  decide +kernel

private theorem step_292 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([14] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    x2.val ∈ ([5,6] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([11] : List Nat) →
    x2.val ∈ ([6] : List Nat) := by
  decide +kernel

private theorem step_293 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([6] : List Nat) →
    x2.val ∈ ([0,1,2,3,10,11,12,13] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([8] : List Nat) →
    x2.val ∈ ([1,2,11,12] : List Nat) := by
  decide +kernel

private theorem step_294 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([1,2,11,12] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([0,4,5,9,10,14,15] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([4,5,9,10] : List Nat) := by
  decide +kernel

private theorem step_295 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([3] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    x2.val ∈ ([17,18] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([11] : List Nat) →
    x2.val ∈ ([17] : List Nat) := by
  decide +kernel

private theorem step_296 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([4,5,6,9,10,11,14,15,16] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([1,2,11,12] : List Nat) →
    x0.val ∈ ([5,10,15] : List Nat) := by
  decide +kernel

private theorem step_297 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([12,13] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([6] : List Nat) →
    x0.val ∈ ([13] : List Nat) := by
  decide +kernel

private theorem step_298 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([12,13] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([6] : List Nat) →
    x1.val ∈ ([0] : List Nat) := by
  decide +kernel

private theorem step_299 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([5,10,15] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) →
    x0.val ∈ ([5] : List Nat) := by
  decide +kernel

private theorem step_300 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([5] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([1,2,11,12] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([11,12] : List Nat) := by
  decide +kernel

private theorem step_301 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([16] : List Nat) →
    x2.val ∈ ([4,5,6,14,15,16] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([13] : List Nat) →
    x2.val ∈ ([5,6,15,16] : List Nat) := by
  decide +kernel

private theorem step_302 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([4,5,9,10] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) →
    x0.val ∈ ([4,5,9] : List Nat) := by
  decide +kernel

private theorem step_303 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([5,6,15,16] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([5] : List Nat) →
    x0.val ∈ ([5,15] : List Nat) := by
  decide +kernel

private theorem step_304 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([5,6,15,16] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([5] : List Nat) →
    x1.val ∈ ([0] : List Nat) := by
  decide +kernel

private theorem step_305 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([5,6,15,16] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([5] : List Nat) →
    x2.val ∈ ([0,9,10] : List Nat) := by
  decide +kernel

private theorem step_306 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([6] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    x2.val ∈ ([11,12] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([8] : List Nat) →
    x2.val ∈ ([11] : List Nat) := by
  decide +kernel

private theorem step_307 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([11] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([4,5,9] : List Nat) →
    x2.val ∈ ([1,2,3,6,7,11,12,13,16,17] : List Nat) := by
  decide +kernel

private theorem step_308 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([16] : List Nat) →
    x2.val ∈ ([5,15] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([13] : List Nat) →
    x1.val ∈ ([1] : List Nat) := by
  decide +kernel

private theorem step_309 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([0,9,10] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) →
    x0.val ∈ ([0,9] : List Nat) := by
  decide +kernel

private theorem step_310 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([1,2,3,6,7,11,12,13,16,17] : List Nat) →
    x0.val ∈ ([0,1,3,5,6,8,10,11,13,15,16,18] : List Nat) := by
  decide +kernel

private theorem step_311 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([5,15] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) →
    x0.val ∈ ([15] : List Nat) := by
  decide +kernel

private theorem step_312 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([15] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) := by
  decide +kernel

private theorem step_313 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([15] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    x2.val ∈ ([0,9] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([5] : List Nat) →
    x2.val ∈ ([9] : List Nat) := by
  decide +kernel

private theorem step_314 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([9] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([0,1,3,5,6,8] : List Nat) →
    False := by
  intro x0 x1 x2 x3 h0 h1 h3 he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h0 h1 h3 he
  rcases he with he | he | he | he | he | he <;> omega

private theorem step_315 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([7,8,17,18] : List Nat) →
    x2.val ∈ ([0,1,2,9,10,11,12] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([8] : List Nat) →
    x2.val ∈ ([0,1,9,10,11] : List Nat) := by
  decide +kernel

private theorem step_316 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([0,1,2,3,10,11,12,13] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([0,4,5,9,10,14,15] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([0,4,5,9,10] : List Nat) := by
  decide +kernel

private theorem step_317 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([1,2,11,12] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([0,4,5,9,10] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([4,5,9,10] : List Nat) := by
  decide +kernel

private theorem step_318 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([11,12] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([4,5,9] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18] : List Nat) := by
  decide +kernel

private theorem step_319 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([11] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([4,5,9] : List Nat) →
    x2.val ∈ ([1,2,3,6,7,11,12,13,16,17] : List Nat) := by
  decide +kernel

private theorem step_320 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([17] : List Nat) →
    x2.val ∈ ([2,3,7,8,12,13,17,18] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([16] : List Nat) →
    x2.val ∈ ([7,8,17,18] : List Nat) := by
  decide +kernel

private theorem step_321 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([7,8,17,18] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([2,4,5,6,7,9,10,11,12,14,15,16,17] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([7,9,10,11,12,14,15,16,17] : List Nat) := by
  decide +kernel

private theorem step_322 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([16] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([3,4,13,14] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([13,14] : List Nat) := by
  decide +kernel

private theorem step_323 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([1] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    x2.val ∈ ([13,14] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([5] : List Nat) →
    x2.val ∈ ([13] : List Nat) := by
  decide +kernel

private theorem step_324 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([13] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,5,6,9,10,11,12,13,14,15,16] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([4,5,6,7,9] : List Nat) →
    x2.val ∈ ([0,1,2,3,4,5,9,10,11,12,13,14,15] : List Nat) := by
  decide +kernel

private theorem step_325 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([16] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([13] : List Nat) →
    x1.val ∈ ([0] : List Nat) := by
  decide +kernel

private theorem step_326 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([7,9,10,11,12,14,15,16,17] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([0] : List Nat) →
    x0.val ∈ ([7,9] : List Nat) := by
  decide +kernel

private theorem step_327 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([7,9] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,1,2,3,4,5,9,10,11,12,13,14,15] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,9,15] : List Nat) := by
  decide +kernel

private theorem step_328 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([13] : List Nat) →
    x2.val ∈ ([0,9,15] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([4,5,6,7,9] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([4,5,9] : List Nat) := by
  decide +kernel

private theorem step_329 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([4,5,9] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([9,10,13,14,15] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([9,10] : List Nat) := by
  decide +kernel

private theorem step_330 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([11] : List Nat) →
    x2.val ∈ ([9,10] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([1,2,6,7] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([1,2] : List Nat) := by
  decide +kernel

private theorem step_331 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([9,10] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([0,1,5,6,10,11,15,16] : List Nat) →
    x2.val ∈ ([0,1,3,4,5,6,8,9,10,11,13,14,15,16,18] : List Nat) := by
  decide +kernel

private theorem step_332 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([1,2] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([3,4,13,14] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([3,4] : List Nat) := by
  decide +kernel

private theorem step_333 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([1,2] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([4] : List Nat) →
    x0.val ∈ ([2] : List Nat) := by
  decide +kernel

private theorem step_334 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([1,2] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([4] : List Nat) →
    x1.val ∈ ([0] : List Nat) := by
  decide +kernel

private theorem step_335 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([9,10] : List Nat) →
    x2.val ∈ ([0,1,3,4,5,6,8,9,10,11,13,14,15,16,18] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([0,1,5,6] : List Nat) →
    x2.val ∈ ([0,3,4,5,9,10,13,14,15] : List Nat) := by
  decide +kernel

private theorem step_336 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,3,4,5,9,10,13,14,15] : List Nat) →
    x0.val ∈ ([0,1,2,4,5,6,7,9,10,11,12,14,15,16,17] : List Nat) := by
  decide +kernel

private theorem step_337 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([0,1,2,4,5,6,7,9,10,11,12,14,15,16,17] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) →
    x0.val ∈ ([9,10,11,12,14,15,16,17] : List Nat) := by
  decide +kernel

private theorem step_338 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10,11,12,14,15,16,17] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([9,10,14,15] : List Nat) →
    x0.val ∈ ([9,14,15,17] : List Nat) := by
  decide +kernel

private theorem step_339 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([13] : List Nat) →
    x2.val ∈ ([0,9,15] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([4] : List Nat) →
    x2.val ∈ ([0,9] : List Nat) := by
  decide +kernel

private theorem step_340 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([0,9] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9,14,15,17] : List Nat) →
    x2.val ∈ ([0,4,5,6,7,8,9,10,14,15,16,17,18] : List Nat) := by
  decide +kernel

private theorem step_341 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([7,9] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,9] : List Nat) →
    x0.val ∈ ([9] : List Nat) := by
  decide +kernel

private theorem step_342 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9] : List Nat) →
    x1.val ∈ ([0] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([0,9] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([9] : List Nat) := by
  decide +kernel

private theorem step_343 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([13] : List Nat) →
    x2.val ∈ ([9] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([4] : List Nat) →
    x1.val ∈ ([1] : List Nat) := by
  decide +kernel

private theorem step_344 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([9] : List Nat) →
    x2.val ∈ ([0,4,5,6,7,8,9,10,14,15,16,17,18] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9,14,15,17] : List Nat) →
    x2.val ∈ ([4,5,7,8,9,14,15,17,18] : List Nat) := by
  decide +kernel

private theorem step_345 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([4,5,7,8,9,14,15,17,18] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) →
    x0.val ∈ ([9,14,15,17,18] : List Nat) := by
  decide +kernel

private theorem step_346 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([9] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    x2.val ∈ ([9,14,15,17,18] : List Nat) →
    x3.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9,14,15,17] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9] : List Nat) := by
  decide +kernel

private theorem step_347 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([9,10,14,15] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([9] : List Nat) := by
  decide +kernel

private theorem step_348 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([11,13] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([7] : List Nat) →
    x0.val ∈ ([13] : List Nat) := by
  decide +kernel

private theorem step_349 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([11,13] : List Nat) →
    x2.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([7] : List Nat) →
    x1.val ∈ ([1] : List Nat) := by
  decide +kernel

private theorem step_350 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([7] : List Nat) →
    x2.val ∈ ([2,3,7,8,12,13,17,18] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([10] : List Nat) →
    x2.val ∈ ([2,3,12,13] : List Nat) := by
  decide +kernel

private theorem step_351 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([2,3,12] : List Nat) →
    x2.val ∈ ([6,7,8,9,16,17,18] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([13] : List Nat) →
    x0.val ∈ ([3] : List Nat) := by
  decide +kernel

private theorem step_352 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([2,3,12] : List Nat) →
    x2.val ∈ ([6,7,8,9,16,17,18] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([13] : List Nat) →
    x1.val ∈ ([1] : List Nat) := by
  decide +kernel

private theorem step_353 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([2,3,12] : List Nat) →
    x2.val ∈ ([6,7,8,9,16,17,18] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([13] : List Nat) →
    x2.val ∈ ([8,9,18] : List Nat) := by
  decide +kernel

private theorem step_354 : ∀ (x0 : Fin 19) (x1 : Fin 2),
    x0.val ∈ ([0,1,3,5,6,8,10,11,13,15,16,18] : List Nat) →
    ((x0.val+x1.val)/10) ∈ ([1] : List Nat) →
    x0.val ∈ ([10,11,13,15,16,18] : List Nat) := by
  decide +kernel

private theorem step_355 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([10,11,13,15,16,18] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([2,3,12,13] : List Nat) →
    x0.val ∈ ([10,11,15,16] : List Nat) := by
  decide +kernel

private theorem step_356 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([3] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    x2.val ∈ ([8,9,18] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([13] : List Nat) →
    x2.val ∈ ([9] : List Nat) := by
  decide +kernel

private theorem step_357 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([9] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([10,11,15,16] : List Nat) →
    False := by
  intro x0 x1 x2 x3 h0 h1 h3 he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h0 h1 h3 he
  rcases he with he | he | he | he <;> omega

theorem stencil_excluded_with_highs (A L H : Nat → Nat → Nat)
    (r : Rules A L H) (values : Values A) (inlets : Inlets L)
    (highs : Highs H) : False := by
  have h2 : A 0 1 ∈ ([4] : List Nat) := by
    simpa [word] using (values ⟨0,by decide⟩)
  have h12 : L 0 1 ∈ ([0] : List Nat) := by
    simpa [inletWord] using (inlets ⟨0,by decide⟩)
  have h22 : H 0 1 ∈ ([0] : List Nat) := by
    simpa [highWord] using (highs ⟨0,by decide⟩)
  have h31 : A 1 1 ∈ ([6] : List Nat) := by
    simpa [word] using (values ⟨1,by decide⟩)
  have h41 : L 1 1 ∈ ([1] : List Nat) := by
    simpa [inletWord] using (inlets ⟨1,by decide⟩)
  have h51 : H 1 1 ∈ ([0] : List Nat) := by
    simpa [highWord] using (highs ⟨1,by decide⟩)
  have h60 : A 2 1 ∈ ([14] : List Nat) := by
    simpa [word] using (values ⟨2,by decide⟩)
  have h70 : L 2 1 ∈ ([0] : List Nat) := by
    simpa [inletWord] using (inlets ⟨2,by decide⟩)
  have h71 : L 2 2 ∈ ([0,1] : List Nat) := by
    change L 2 2 ∈ List.range 2
    exact List.mem_range.mpr (Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).2.1))
  have h80 : H 2 1 ∈ ([1] : List Nat) := by
    simpa [highWord] using (highs ⟨2,by decide⟩)
  have h89 : A 3 1 ∈ ([9] : List Nat) := by
    simpa [word] using (values ⟨3,by decide⟩)
  have h99 : L 3 1 ∈ ([1] : List Nat) := by
    simpa [inletWord] using (inlets ⟨3,by decide⟩)
  have h109 : H 3 1 ∈ ([1] : List Nat) := by
    simpa [highWord] using (highs ⟨3,by decide⟩)
  have h118 : A 4 1 ∈ ([0] : List Nat) := by
    simpa [word] using (values ⟨4,by decide⟩)
  have h128 : L 4 1 ∈ ([0] : List Nat) := by
    simpa [inletWord] using (inlets ⟨4,by decide⟩)
  have h129 : L 4 2 ∈ ([0,1] : List Nat) := by
    change L 4 2 ∈ List.range 2
    exact List.mem_range.mpr (Nat.lt_succ_of_le ((r.bounds 4 (by decide) 2).2.1))
  have h138 : H 4 1 ∈ ([0] : List Nat) := by
    simpa [highWord] using (highs ⟨4,by decide⟩)
  have h147 : A 5 1 ∈ ([0] : List Nat) := by
    simpa [word] using (values ⟨5,by decide⟩)
  have h157 : L 5 1 ∈ ([0] : List Nat) := by
    simpa [inletWord] using (inlets ⟨5,by decide⟩)
  have h167 : H 5 1 ∈ ([0] : List Nat) := by
    simpa [highWord] using (highs ⟨5,by decide⟩)
  have h176 : A 6 1 ∈ ([0] : List Nat) := by
    simpa [word] using (values ⟨6,by decide⟩)
  have h186 : L 6 1 ∈ ([0] : List Nat) := by
    simpa [inletWord] using (inlets ⟨6,by decide⟩)
  have h196 : H 6 1 ∈ ([0] : List Nat) := by
    simpa [highWord] using (highs ⟨6,by decide⟩)
  have h205 : A 7 1 ∈ ([7] : List Nat) := by
    simpa [word] using (values ⟨7,by decide⟩)
  have h215 : L 7 1 ∈ ([1] : List Nat) := by
    simpa [inletWord] using (inlets ⟨7,by decide⟩)
  have h225 : H 7 1 ∈ ([0] : List Nat) := by
    simpa [highWord] using (highs ⟨7,by decide⟩)
  have h234 : A 8 1 ∈ ([15] : List Nat) := by
    simpa [word] using (values ⟨8,by decide⟩)
  have h244 : L 8 1 ∈ ([0] : List Nat) := by
    simpa [inletWord] using (inlets ⟨8,by decide⟩)
  have h254 : H 8 1 ∈ ([1] : List Nat) := by
    simpa [highWord] using (highs ⟨8,by decide⟩)
  have h263 : A 9 1 ∈ ([5] : List Nat) := by
    simpa [word] using (values ⟨9,by decide⟩)
  have h273 : L 9 1 ∈ ([1] : List Nat) := by
    simpa [inletWord] using (inlets ⟨9,by decide⟩)
  have h283 : H 9 1 ∈ ([0] : List Nat) := by
    simpa [highWord] using (highs ⟨9,by decide⟩)
  have h292 : A 10 1 ∈ ([11] : List Nat) := by
    simpa [word] using (values ⟨10,by decide⟩)
  have h302 : L 10 1 ∈ ([0] : List Nat) := by
    simpa [inletWord] using (inlets ⟨10,by decide⟩)
  have h312 : H 10 1 ∈ ([1] : List Nat) := by
    simpa [highWord] using (highs ⟨10,by decide⟩)
  have h321 : A 11 1 ∈ ([4] : List Nat) := by
    simpa [word] using (values ⟨11,by decide⟩)
  have h331 : L 11 1 ∈ ([0] : List Nat) := by
    simpa [inletWord] using (inlets ⟨11,by decide⟩)
  have h341 : H 11 1 ∈ ([0] : List Nat) := by
    simpa [highWord] using (highs ⟨11,by decide⟩)
  have h350 : A 12 1 ∈ ([8] : List Nat) := by
    simpa [word] using (values ⟨12,by decide⟩)
  have h360 : L 12 1 ∈ ([0] : List Nat) := by
    simpa [inletWord] using (inlets ⟨12,by decide⟩)
  have h361 : L 12 2 ∈ ([0,1] : List Nat) := by
    change L 12 2 ∈ List.range 2
    exact List.mem_range.mpr (Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.1))
  have h370 : H 12 1 ∈ ([0] : List Nat) := by
    simpa [highWord] using (highs ⟨12,by decide⟩)
  have h379 : A 13 1 ∈ ([16] : List Nat) := by
    simpa [word] using (values ⟨13,by decide⟩)
  have h389 : L 13 1 ∈ ([1] : List Nat) := by
    simpa [inletWord] using (inlets ⟨13,by decide⟩)
  have h399 : H 13 1 ∈ ([1] : List Nat) := by
    simpa [highWord] using (highs ⟨13,by decide⟩)
  have h408 : A 14 1 ∈ ([14] : List Nat) := by
    simpa [word] using (values ⟨14,by decide⟩)
  have h418 : L 14 1 ∈ ([0] : List Nat) := by
    simpa [inletWord] using (inlets ⟨14,by decide⟩)
  have h428 : H 14 1 ∈ ([1] : List Nat) := by
    simpa [highWord] using (highs ⟨14,by decide⟩)
  have h437 : A 15 1 ∈ ([10] : List Nat) := by
    simpa [word] using (values ⟨15,by decide⟩)
  have h447 : L 15 1 ∈ ([1] : List Nat) := by
    simpa [inletWord] using (inlets ⟨15,by decide⟩)
  have h457 : H 15 1 ∈ ([1] : List Nat) := by
    simpa [highWord] using (highs ⟨15,by decide⟩)
  have h466 : A 16 1 ∈ ([2] : List Nat) := by
    simpa [word] using (values ⟨16,by decide⟩)
  have h476 : L 16 1 ∈ ([0] : List Nat) := by
    simpa [inletWord] using (inlets ⟨16,by decide⟩)
  have h486 : H 16 1 ∈ ([0] : List Nat) := by
    simpa [highWord] using (highs ⟨16,by decide⟩)
  have h495 : A 17 1 ∈ ([2] : List Nat) := by
    simpa [word] using (values ⟨17,by decide⟩)
  have h502 : A 0 2 ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat) := by
    have he := r.low 0 (by decide) 1 (by decide) (by decide)
    have hs := step_000 ⟨A 0 2,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 2).1)⟩ ⟨L 0 2,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 2).2.1)⟩ (by simpa only [he] using h12)
    exact hs
  have h503 : A 0 2 ∈ ([2] : List Nat) := by
    have he := r.even 0 (by decide) (by decide) 1 (by decide) (by decide)
    have hs := step_001 ⟨A 0 1,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 1).1)⟩ ⟨L 0 1,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 1).2.1)⟩ ⟨A 0 2,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 2).1)⟩ ⟨H 0 1,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 1).2.2)⟩ h2 h12 h502 h22 (by simpa only [he] using h31)
    exact hs
  have h504 : H 0 2 ∈ ([0] : List Nat) := by
    have he := r.high 0 (by decide) 2 (by decide) (by decide)
    have hs := step_002 ⟨A 0 2,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 2).1)⟩ ⟨H 0 1,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 1).2.2)⟩ h503 h22
    simpa only [he] using hs
  have h505 : A 1 2 ∈ ([2,3,4,5,6,7,8,9,10,11,12] : List Nat) := by
    have he := r.even 0 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := step_003 ⟨A 0 2,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 2).1)⟩ ⟨L 0 2,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 2).2.1)⟩ ⟨A 0 3,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 3).1)⟩ ⟨H 0 2,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 2).2.2)⟩ h503 h504
    simpa only [he] using hs
  have h506 : A 1 2 ∈ ([9,10,11,12] : List Nat) := by
    have he := r.low 1 (by decide) 1 (by decide) (by decide)
    have hs := step_004 ⟨A 1 2,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 2).1)⟩ ⟨L 1 2,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 2).2.1)⟩ h505 (by simpa only [he] using h41)
    exact hs
  have h508 : A 2 2 ∈ ([0,1,2,3,4,5,9,18] : List Nat) := by
    have he := r.odd 1 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := step_005 ⟨A 1 2,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 2).1)⟩ ⟨L 1 2,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 2).2.1)⟩ ⟨H 1 1,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 1).2.2)⟩ h506 h51
    simpa only [he] using hs
  have h509 : A 2 2 ∈ ([0,1,2,3,4,5,9] : List Nat) := by
    have he := r.low 2 (by decide) 1 (by decide) (by decide)
    have hs := step_006 ⟨A 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).1)⟩ ⟨L 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).2.1)⟩ h508 (by simpa only [he] using h70)
    exact hs
  have h510 : A 2 2 ∈ ([4] : List Nat) := by
    have he := r.even 2 (by decide) (by decide) 1 (by decide) (by decide)
    have hs := step_007 ⟨A 2 1,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 1).1)⟩ ⟨L 2 1,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 1).2.1)⟩ ⟨A 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).1)⟩ ⟨H 2 1,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 1).2.2)⟩ h60 h70 h509 h80 (by simpa only [he] using h89)
    exact hs
  have h511 : H 2 2 ∈ ([0] : List Nat) := by
    have he := r.high 2 (by decide) 2 (by decide) (by decide)
    have hs := step_008 ⟨A 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).1)⟩ ⟨H 2 1,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 1).2.2)⟩ h510 h80
    simpa only [he] using hs
  have h512 : A 3 2 ∈ ([4,5,6,7,8,9,10,11,12,13,14] : List Nat) := by
    have he := r.even 2 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := step_009 ⟨A 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).1)⟩ ⟨L 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).2.1)⟩ ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨H 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).2.2)⟩ h510 h511
    simpa only [he] using hs
  have h513 : A 3 2 ∈ ([9,10,11,12,13,14] : List Nat) := by
    have he := r.low 3 (by decide) 1 (by decide) (by decide)
    have hs := step_010 ⟨A 3 2,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 2).1)⟩ ⟨L 3 2,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 2).2.1)⟩ h512 (by simpa only [he] using h99)
    exact hs
  have h515 : H 3 2 ∈ ([1] : List Nat) := by
    have he := r.high 3 (by decide) 2 (by decide) (by decide)
    have hs := step_011 ⟨A 3 2,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 2).1)⟩ ⟨H 3 1,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 1).2.2)⟩ h513 h109
    simpa only [he] using hs
  have h516 : A 4 2 ∈ ([0,1,2,3,4,5,6,7,8,9,10] : List Nat) := by
    have he := r.odd 3 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := step_012 ⟨A 3 2,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 2).1)⟩ ⟨L 3 2,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 2).2.1)⟩ ⟨H 3 1,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 1).2.2)⟩ h513 h109
    simpa only [he] using hs
  have h517 : A 4 2 ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat) := by
    have he := r.low 4 (by decide) 1 (by decide) (by decide)
    have hs := step_013 ⟨A 4 2,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 2).1)⟩ ⟨L 4 2,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 2).2.1)⟩ h516 (by simpa only [he] using h128)
    exact hs
  have h518 : A 4 2 ∈ ([0] : List Nat) := by
    have he := r.even 4 (by decide) (by decide) 1 (by decide) (by decide)
    have hs := step_014 ⟨A 4 1,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 1).1)⟩ ⟨L 4 1,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 1).2.1)⟩ ⟨A 4 2,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 2).1)⟩ ⟨H 4 1,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 1).2.2)⟩ h118 h128 h517 h138 (by simpa only [he] using h147)
    exact hs
  have h519 : H 4 2 ∈ ([0] : List Nat) := by
    have he := r.high 4 (by decide) 2 (by decide) (by decide)
    have hs := step_015 ⟨A 4 2,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 2).1)⟩ ⟨H 4 1,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 1).2.2)⟩ h518 h138
    simpa only [he] using hs
  have h520 : A 5 2 ∈ ([0,1,2,3,4,5,6,7,8,9,10] : List Nat) := by
    have he := r.even 4 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := step_016 ⟨A 4 2,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 2).1)⟩ ⟨L 4 2,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 2).2.1)⟩ ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨H 4 2,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 2).2.2)⟩ h518 h519
    simpa only [he] using hs
  have h521 : A 5 2 ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat) := by
    have he := r.low 5 (by decide) 1 (by decide) (by decide)
    have hs := step_013 ⟨A 5 2,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 2).1)⟩ ⟨L 5 2,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 2).2.1)⟩ h520 (by simpa only [he] using h157)
    exact hs
  have h523 : H 5 2 ∈ ([0] : List Nat) := by
    have he := r.high 5 (by decide) 2 (by decide) (by decide)
    have hs := step_017 ⟨A 5 2,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 2).1)⟩ ⟨H 5 1,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 1).2.2)⟩ h521 h167
    simpa only [he] using hs
  have h524 : A 6 2 ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat) := by
    have he := r.low 6 (by decide) 1 (by decide) (by decide)
    have hs := step_000 ⟨A 6 2,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 2).1)⟩ ⟨L 6 2,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 2).2.1)⟩ (by simpa only [he] using h186)
    exact hs
  have h525 : A 6 2 ∈ ([7] : List Nat) := by
    have he := r.even 6 (by decide) (by decide) 1 (by decide) (by decide)
    have hs := step_018 ⟨A 6 1,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 1).1)⟩ ⟨L 6 1,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 1).2.1)⟩ ⟨A 6 2,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 2).1)⟩ ⟨H 6 1,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 1).2.2)⟩ h176 h186 h524 h196 (by simpa only [he] using h205)
    exact hs
  have h526 : H 6 2 ∈ ([0] : List Nat) := by
    have he := r.high 6 (by decide) 2 (by decide) (by decide)
    have hs := step_019 ⟨A 6 2,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 2).1)⟩ ⟨H 6 1,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 1).2.2)⟩ h525 h196
    simpa only [he] using hs
  have h527 : A 7 2 ∈ ([7,8,9,10,11,12,13,14,15,16,17] : List Nat) := by
    have he := r.even 6 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := step_020 ⟨A 6 2,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 2).1)⟩ ⟨L 6 2,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 2).2.1)⟩ ⟨A 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).1)⟩ ⟨H 6 2,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 2).2.2)⟩ h525 h526
    simpa only [he] using hs
  have h528 : A 7 2 ∈ ([9,10,11,12,13,14,15,16,17] : List Nat) := by
    have he := r.low 7 (by decide) 1 (by decide) (by decide)
    have hs := step_021 ⟨A 7 2,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 2).1)⟩ ⟨L 7 2,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 2).2.1)⟩ h527 (by simpa only [he] using h215)
    exact hs
  have h530 : A 8 2 ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,18] : List Nat) := by
    have he := r.odd 7 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := step_022 ⟨A 7 2,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 2).1)⟩ ⟨L 7 2,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 2).2.1)⟩ ⟨H 7 1,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 1).2.2)⟩ h528 h225
    simpa only [he] using hs
  have h531 : A 8 2 ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat) := by
    have he := r.low 8 (by decide) 1 (by decide) (by decide)
    have hs := step_023 ⟨A 8 2,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 2).1)⟩ ⟨L 8 2,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 2).2.1)⟩ h530 (by simpa only [he] using h244)
    exact hs
  have h532 : A 8 2 ∈ ([9] : List Nat) := by
    have he := r.even 8 (by decide) (by decide) 1 (by decide) (by decide)
    have hs := step_024 ⟨A 8 1,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 1).1)⟩ ⟨L 8 1,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 1).2.1)⟩ ⟨A 8 2,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 2).1)⟩ ⟨H 8 1,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 1).2.2)⟩ h234 h244 h531 h254 (by simpa only [he] using h263)
    exact hs
  have h533 : H 8 2 ∈ ([1] : List Nat) := by
    have he := r.high 8 (by decide) 2 (by decide) (by decide)
    have hs := step_025 ⟨A 8 2,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 2).1)⟩ ⟨H 8 1,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 1).2.2)⟩ h532 h254
    simpa only [he] using hs
  have h534 : A 9 2 ∈ ([9,10,11,12,13,14,15,16,17,18] : List Nat) := by
    have he := r.low 9 (by decide) 1 (by decide) (by decide)
    have hs := step_026 ⟨A 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).1)⟩ ⟨L 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).2.1)⟩ (by simpa only [he] using h273)
    exact hs
  have h536 : A 10 2 ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat) := by
    have he := r.low 10 (by decide) 1 (by decide) (by decide)
    have hs := step_000 ⟨A 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).1)⟩ ⟨L 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.1)⟩ (by simpa only [he] using h302)
    exact hs
  have h537 : A 10 2 ∈ ([2] : List Nat) := by
    have he := r.even 10 (by decide) (by decide) 1 (by decide) (by decide)
    have hs := step_027 ⟨A 10 1,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 1).1)⟩ ⟨L 10 1,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 1).2.1)⟩ ⟨A 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).1)⟩ ⟨H 10 1,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 1).2.2)⟩ h292 h302 h536 h312 (by simpa only [he] using h321)
    exact hs
  have h538 : H 10 2 ∈ ([0] : List Nat) := by
    have he := r.high 10 (by decide) 2 (by decide) (by decide)
    have hs := step_028 ⟨A 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).1)⟩ ⟨H 10 1,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 1).2.2)⟩ h537 h312
    simpa only [he] using hs
  have h539 : A 11 2 ∈ ([2,3,4,5,6,7,8,9,10,11,12] : List Nat) := by
    have he := r.even 10 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := step_003 ⟨A 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).1)⟩ ⟨L 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.1)⟩ ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨H 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.2)⟩ h537 h538
    simpa only [he] using hs
  have h540 : A 11 2 ∈ ([2,3,4,5,6,7,8,9] : List Nat) := by
    have he := r.low 11 (by decide) 1 (by decide) (by decide)
    have hs := step_029 ⟨A 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).1)⟩ ⟨L 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.1)⟩ h539 (by simpa only [he] using h331)
    exact hs
  have h542 : H 11 2 ∈ ([0] : List Nat) := by
    have he := r.high 11 (by decide) 2 (by decide) (by decide)
    have hs := step_030 ⟨A 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).1)⟩ ⟨H 11 1,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 1).2.2)⟩ h540 h341
    simpa only [he] using hs
  have h543 : A 12 2 ∈ ([4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] : List Nat) := by
    have he := r.odd 11 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := step_031 ⟨A 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).1)⟩ ⟨L 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.1)⟩ ⟨H 11 1,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 1).2.2)⟩ h540 h341
    simpa only [he] using hs
  have h544 : A 12 2 ∈ ([4,5,6,7,8,9] : List Nat) := by
    have he := r.low 12 (by decide) 1 (by decide) (by decide)
    have hs := step_032 ⟨A 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).1)⟩ ⟨L 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.1)⟩ h543 (by simpa only [he] using h360)
    exact hs
  have h545 : A 12 2 ∈ ([8] : List Nat) := by
    have he := r.even 12 (by decide) (by decide) 1 (by decide) (by decide)
    have hs := step_033 ⟨A 12 1,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 1).1)⟩ ⟨L 12 1,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 1).2.1)⟩ ⟨A 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).1)⟩ ⟨H 12 1,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 1).2.2)⟩ h350 h360 h544 h370 (by simpa only [he] using h379)
    exact hs
  have h546 : H 12 2 ∈ ([0] : List Nat) := by
    have he := r.high 12 (by decide) 2 (by decide) (by decide)
    have hs := step_034 ⟨A 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).1)⟩ ⟨H 12 1,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 1).2.2)⟩ h545 h370
    simpa only [he] using hs
  have h547 : A 13 2 ∈ ([8,9,10,11,12,13,14,15,16,17,18] : List Nat) := by
    have he := r.even 12 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := step_035 ⟨A 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).1)⟩ ⟨L 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.1)⟩ ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨H 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.2)⟩ h545 h546
    simpa only [he] using hs
  have h548 : A 13 2 ∈ ([9,10,11,12,13,14,15,16,17,18] : List Nat) := by
    have he := r.low 13 (by decide) 1 (by decide) (by decide)
    have hs := step_036 ⟨A 13 2,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 2).1)⟩ ⟨L 13 2,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 2).2.1)⟩ h547 (by simpa only [he] using h389)
    exact hs
  have h550 : H 13 2 ∈ ([1] : List Nat) := by
    have he := r.high 13 (by decide) 2 (by decide) (by decide)
    have hs := step_037 ⟨A 13 2,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 2).1)⟩ ⟨H 13 1,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 1).2.2)⟩ h548 h399
    simpa only [he] using hs
  have h551 : A 14 2 ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat) := by
    have he := r.low 14 (by decide) 1 (by decide) (by decide)
    have hs := step_000 ⟨A 14 2,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 2).1)⟩ ⟨L 14 2,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 2).2.1)⟩ (by simpa only [he] using h418)
    exact hs
  have h552 : A 14 2 ∈ ([5] : List Nat) := by
    have he := r.even 14 (by decide) (by decide) 1 (by decide) (by decide)
    have hs := step_038 ⟨A 14 1,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 1).1)⟩ ⟨L 14 1,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 1).2.1)⟩ ⟨A 14 2,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 2).1)⟩ ⟨H 14 1,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 1).2.2)⟩ h408 h418 h551 h428 (by simpa only [he] using h437)
    exact hs
  have h553 : H 14 2 ∈ ([0] : List Nat) := by
    have he := r.high 14 (by decide) 2 (by decide) (by decide)
    have hs := step_039 ⟨A 14 2,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 2).1)⟩ ⟨H 14 1,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 1).2.2)⟩ h552 h428
    simpa only [he] using hs
  have h554 : A 15 2 ∈ ([5,6,7,8,9,10,11,12,13,14,15] : List Nat) := by
    have he := r.even 14 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := step_040 ⟨A 14 2,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 2).1)⟩ ⟨L 14 2,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 2).2.1)⟩ ⟨A 14 3,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 3).1)⟩ ⟨H 14 2,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 2).2.2)⟩ h552 h553
    simpa only [he] using hs
  have h555 : A 15 2 ∈ ([9,10,11,12,13,14,15] : List Nat) := by
    have he := r.low 15 (by decide) 1 (by decide) (by decide)
    have hs := step_041 ⟨A 15 2,Nat.lt_succ_of_le ((r.bounds 15 (by decide) 2).1)⟩ ⟨L 15 2,Nat.lt_succ_of_le ((r.bounds 15 (by decide) 2).2.1)⟩ h554 (by simpa only [he] using h447)
    exact hs
  have h558 : A 16 2 ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12] : List Nat) := by
    have he := r.odd 15 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := step_042 ⟨A 15 2,Nat.lt_succ_of_le ((r.bounds 15 (by decide) 2).1)⟩ ⟨L 15 2,Nat.lt_succ_of_le ((r.bounds 15 (by decide) 2).2.1)⟩ ⟨H 15 1,Nat.lt_succ_of_le ((r.bounds 15 (by decide) 1).2.2)⟩ h555 h457
    simpa only [he] using hs
  have h559 : A 16 2 ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat) := by
    have he := r.low 16 (by decide) 1 (by decide) (by decide)
    have hs := step_043 ⟨A 16 2,Nat.lt_succ_of_le ((r.bounds 16 (by decide) 2).1)⟩ ⟨L 16 2,Nat.lt_succ_of_le ((r.bounds 16 (by decide) 2).2.1)⟩ h558 (by simpa only [he] using h476)
    exact hs
  have h560 : A 16 2 ∈ ([0] : List Nat) := by
    have he := r.even 16 (by decide) (by decide) 1 (by decide) (by decide)
    have hs := step_044 ⟨A 16 1,Nat.lt_succ_of_le ((r.bounds 16 (by decide) 1).1)⟩ ⟨L 16 1,Nat.lt_succ_of_le ((r.bounds 16 (by decide) 1).2.1)⟩ ⟨A 16 2,Nat.lt_succ_of_le ((r.bounds 16 (by decide) 2).1)⟩ ⟨H 16 1,Nat.lt_succ_of_le ((r.bounds 16 (by decide) 1).2.2)⟩ h466 h476 h559 h486 (by simpa only [he] using h495)
    exact hs
  have h563 : A 0 3 ∈ ([6,7,8,9,16,17,18] : List Nat) := by
    have he := r.even 0 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := step_045 ⟨A 0 2,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 2).1)⟩ ⟨L 0 2,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 2).2.1)⟩ ⟨A 0 3,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 3).1)⟩ ⟨H 0 2,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 2).2.2)⟩ h503 h504 (by simpa only [he] using h506)
    exact hs
  have h564 : A 1 2 ∈ ([12] : List Nat) := by
    have he := r.odd 1 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := step_046 ⟨A 1 2,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 2).1)⟩ ⟨L 1 2,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 2).2.1)⟩ ⟨H 1 1,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 1).2.2)⟩ h506 h51 (by simpa only [he] using h510)
    exact hs
  have h565 : L 1 2 ∈ ([0] : List Nat) := by
    have he := r.odd 1 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := step_047 ⟨A 1 2,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 2).1)⟩ ⟨L 1 2,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 2).2.1)⟩ ⟨H 1 1,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 1).2.2)⟩ h506 h51 (by simpa only [he] using h510)
    exact hs
  have h566 : A 2 3 ∈ ([4,5,6,7,8,9,14,15,16,17,18] : List Nat) := by
    have he := r.even 2 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := step_048 ⟨A 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).1)⟩ ⟨L 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).2.1)⟩ ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨H 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).2.2)⟩ h510 h511 (by simpa only [he] using h513)
    exact hs
  have h567 : A 3 2 ∈ ([9] : List Nat) := by
    have he := r.odd 3 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := step_049 ⟨A 3 2,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 2).1)⟩ ⟨L 3 2,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 2).2.1)⟩ ⟨H 3 1,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 1).2.2)⟩ h513 h109 (by simpa only [he] using h518)
    exact hs
  have h568 : L 3 2 ∈ ([1] : List Nat) := by
    have he := r.odd 3 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := step_050 ⟨A 3 2,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 2).1)⟩ ⟨L 3 2,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 2).2.1)⟩ ⟨H 3 1,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 1).2.2)⟩ h513 h109 (by simpa only [he] using h518)
    exact hs
  have h569 : A 5 2 ∈ ([3] : List Nat) := by
    have he := r.odd 5 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := step_051 ⟨A 5 2,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 2).1)⟩ ⟨L 5 2,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 2).2.1)⟩ ⟨H 5 1,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 1).2.2)⟩ h521 h167 (by simpa only [he] using h525)
    exact hs
  have h570 : L 5 2 ∈ ([1] : List Nat) := by
    have he := r.odd 5 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := step_052 ⟨A 5 2,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 2).1)⟩ ⟨L 5 2,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 2).2.1)⟩ ⟨H 5 1,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 1).2.2)⟩ h521 h167 (by simpa only [he] using h525)
    exact hs
  have h571 : A 6 3 ∈ ([1,2,3,4,5,6,7,8,9,11,12,13,14,15,16,17,18] : List Nat) := by
    have he := r.even 6 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := step_053 ⟨A 6 2,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 2).1)⟩ ⟨L 6 2,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 2).2.1)⟩ ⟨A 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).1)⟩ ⟨H 6 2,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 2).2.2)⟩ h525 h526 (by simpa only [he] using h528)
    exact hs
  have h572 : A 7 2 ∈ ([9,14] : List Nat) := by
    have he := r.odd 7 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := step_054 ⟨A 7 2,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 2).1)⟩ ⟨L 7 2,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 2).2.1)⟩ ⟨H 7 1,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 1).2.2)⟩ h528 h225 (by simpa only [he] using h532)
    exact hs
  have h573 : L 7 2 ∈ ([1] : List Nat) := by
    have he := r.odd 7 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := step_055 ⟨A 7 2,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 2).1)⟩ ⟨L 7 2,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 2).2.1)⟩ ⟨H 7 1,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 1).2.2)⟩ h528 h225 (by simpa only [he] using h532)
    exact hs
  have h574 : L 8 2 ∈ ([0] : List Nat) := by
    have he := r.low 8 (by decide) 1 (by decide) (by decide)
    have hs := step_056 ⟨A 8 2,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 2).1)⟩ ⟨L 8 2,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 2).2.1)⟩ h532 (by simpa only [he] using h244)
    exact hs
  have h575 : A 9 2 ∈ ([11] : List Nat) := by
    have he := r.odd 9 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := step_057 ⟨A 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).1)⟩ ⟨L 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).2.1)⟩ ⟨H 9 1,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 1).2.2)⟩ h534 h283 (by simpa only [he] using h537)
    exact hs
  have h576 : L 9 2 ∈ ([0] : List Nat) := by
    have he := r.odd 9 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := step_058 ⟨A 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).1)⟩ ⟨L 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).2.1)⟩ ⟨H 9 1,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 1).2.2)⟩ h534 h283 (by simpa only [he] using h537)
    exact hs
  have h577 : A 10 3 ∈ ([0,1,2,3,4,5,6,7,10,11,12,13,14,15,16,17] : List Nat) := by
    have he := r.even 10 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := step_059 ⟨A 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).1)⟩ ⟨L 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.1)⟩ ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨H 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.2)⟩ h537 h538 (by simpa only [he] using h540)
    exact hs
  have h578 : A 11 2 ∈ ([4] : List Nat) := by
    have he := r.odd 11 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := step_060 ⟨A 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).1)⟩ ⟨L 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.1)⟩ ⟨H 11 1,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 1).2.2)⟩ h540 h341 (by simpa only [he] using h545)
    exact hs
  have h579 : L 11 2 ∈ ([0] : List Nat) := by
    have he := r.odd 11 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := step_061 ⟨A 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).1)⟩ ⟨L 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.1)⟩ ⟨H 11 1,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 1).2.2)⟩ h540 h341 (by simpa only [he] using h545)
    exact hs
  have h580 : A 13 2 ∈ ([12] : List Nat) := by
    have he := r.odd 13 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := step_062 ⟨A 13 2,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 2).1)⟩ ⟨L 13 2,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 2).2.1)⟩ ⟨H 13 1,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 1).2.2)⟩ h548 h399 (by simpa only [he] using h552)
    exact hs
  have h581 : L 13 2 ∈ ([0] : List Nat) := by
    have he := r.odd 13 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := step_063 ⟨A 13 2,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 2).1)⟩ ⟨L 13 2,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 2).2.1)⟩ ⟨H 13 1,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 1).2.2)⟩ h548 h399 (by simpa only [he] using h552)
    exact hs
  have h582 : A 14 3 ∈ ([3,4,5,6,7,8,9,13,14,15,16,17,18] : List Nat) := by
    have he := r.even 14 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := step_064 ⟨A 14 2,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 2).1)⟩ ⟨L 14 2,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 2).2.1)⟩ ⟨A 14 3,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 3).1)⟩ ⟨H 14 2,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 2).2.2)⟩ h552 h553 (by simpa only [he] using h555)
    exact hs
  have h583 : A 15 2 ∈ ([9] : List Nat) := by
    have he := r.odd 15 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := step_065 ⟨A 15 2,Nat.lt_succ_of_le ((r.bounds 15 (by decide) 2).1)⟩ ⟨L 15 2,Nat.lt_succ_of_le ((r.bounds 15 (by decide) 2).2.1)⟩ ⟨H 15 1,Nat.lt_succ_of_le ((r.bounds 15 (by decide) 1).2.2)⟩ h555 h457 (by simpa only [he] using h560)
    exact hs
  have h585 : L 0 2 ∈ ([1] : List Nat) := by
    have he := r.even 0 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := step_066 ⟨A 0 2,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 2).1)⟩ ⟨L 0 2,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 2).2.1)⟩ ⟨A 0 3,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 3).1)⟩ ⟨H 0 2,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 2).2.2)⟩ h503 h563 h504 (by simpa only [he] using h564)
    exact hs
  have h586 : A 0 3 ∈ ([9] : List Nat) := by
    have he := r.even 0 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := step_067 ⟨A 0 2,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 2).1)⟩ ⟨L 0 2,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 2).2.1)⟩ ⟨A 0 3,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 3).1)⟩ ⟨H 0 2,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 2).2.2)⟩ h503 h563 h504 (by simpa only [he] using h564)
    exact hs
  have h587 : H 0 3 ∈ ([0] : List Nat) := by
    have he := r.high 0 (by decide) 3 (by decide) (by decide)
    have hs := step_068 ⟨A 0 3,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 3).1)⟩ ⟨H 0 2,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 2).2.2)⟩ h586 h504
    simpa only [he] using hs
  have h588 : H 1 2 ∈ ([1] : List Nat) := by
    have he := r.high 1 (by decide) 2 (by decide) (by decide)
    have hs := step_069 ⟨A 1 2,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 2).1)⟩ ⟨H 1 1,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 1).2.2)⟩ h564 h51
    simpa only [he] using hs
  have h589 : A 1 3 ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat) := by
    have he := r.low 1 (by decide) 2 (by decide) (by decide)
    have hs := step_000 ⟨A 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).1)⟩ ⟨L 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.1)⟩ (by simpa only [he] using h565)
    exact hs
  have h590 : A 1 3 ∈ ([1,2,3,4,6,7,8,9] : List Nat) := by
    have he := r.odd 1 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := step_070 ⟨A 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).1)⟩ ⟨L 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.1)⟩ ⟨H 1 2,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 2).2.2)⟩ h589 h588 (by simpa only [he] using h566)
    exact hs
  have h591 : A 2 3 ∈ ([4,5,14,15] : List Nat) := by
    have he := r.even 2 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := step_071 ⟨A 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).1)⟩ ⟨L 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).2.1)⟩ ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨H 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).2.2)⟩ h510 h566 h511 (by simpa only [he] using h567)
    exact hs
  have h592 : A 3 3 ∈ ([4,5,6,7,8,9,10,11,12,13,14,15] : List Nat) := by
    have he := r.even 2 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := step_072 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h591
    simpa only [he] using hs
  have h593 : A 3 3 ∈ ([9,10,11,12,13,14,15] : List Nat) := by
    have he := r.low 3 (by decide) 2 (by decide) (by decide)
    have hs := step_073 ⟨A 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).1)⟩ ⟨L 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.1)⟩ h592 (by simpa only [he] using h568)
    exact hs
  have h594 : A 4 3 ∈ ([2,3,12,13] : List Nat) := by
    have he := r.even 4 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := step_074 ⟨A 4 2,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 2).1)⟩ ⟨L 4 2,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 2).2.1)⟩ ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨H 4 2,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 2).2.2)⟩ h518 h519 (by simpa only [he] using h569)
    exact hs
  have h595 : A 5 3 ∈ ([9,10,11,12,13,14,15,16,17,18] : List Nat) := by
    have he := r.low 5 (by decide) 2 (by decide) (by decide)
    have hs := step_026 ⟨A 5 3,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 3).1)⟩ ⟨L 5 3,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 3).2.1)⟩ (by simpa only [he] using h570)
    exact hs
  have h596 : A 6 3 ∈ ([1,2,6,7,11,12,16,17] : List Nat) := by
    have he := r.even 6 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := step_075 ⟨A 6 2,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 2).1)⟩ ⟨L 6 2,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 2).2.1)⟩ ⟨A 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).1)⟩ ⟨H 6 2,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 2).2.2)⟩ h525 h571 h526 (by simpa only [he] using h572)
    exact hs
  have h597 : A 7 3 ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17] : List Nat) := by
    have he := r.even 6 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := step_076 ⟨A 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).1)⟩ ⟨L 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).2.1)⟩ ⟨A 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).1)⟩ ⟨H 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).2.2)⟩ h596
    simpa only [he] using hs
  have h598 : A 7 3 ∈ ([9,10,11,12,13,14,15,16,17] : List Nat) := by
    have he := r.low 7 (by decide) 2 (by decide) (by decide)
    have hs := step_077 ⟨A 7 3,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 3).1)⟩ ⟨L 7 3,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 3).2.1)⟩ h597 (by simpa only [he] using h573)
    exact hs
  have h599 : A 8 3 ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat) := by
    have he := r.low 8 (by decide) 2 (by decide) (by decide)
    have hs := step_000 ⟨A 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).1)⟩ ⟨L 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).2.1)⟩ (by simpa only [he] using h574)
    exact hs
  have h600 : A 8 3 ∈ ([1] : List Nat) := by
    have he := r.even 8 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := step_078 ⟨A 8 2,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 2).1)⟩ ⟨L 8 2,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 2).2.1)⟩ ⟨A 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).1)⟩ ⟨H 8 2,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 2).2.2)⟩ h532 h574 h599 h533 (by simpa only [he] using h575)
    exact hs
  have h601 : H 9 2 ∈ ([1] : List Nat) := by
    have he := r.high 9 (by decide) 2 (by decide) (by decide)
    have hs := step_079 ⟨A 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).1)⟩ ⟨H 9 1,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 1).2.2)⟩ h575 h283
    simpa only [he] using hs
  have h602 : A 9 3 ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat) := by
    have he := r.low 9 (by decide) 2 (by decide) (by decide)
    have hs := step_000 ⟨A 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).1)⟩ ⟨L 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.1)⟩ (by simpa only [he] using h576)
    exact hs
  have h603 : A 10 3 ∈ ([1,2,11,12] : List Nat) := by
    have he := r.even 10 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := step_080 ⟨A 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).1)⟩ ⟨L 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.1)⟩ ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨H 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.2)⟩ h537 h577 h538 (by simpa only [he] using h578)
    exact hs
  have h604 : A 11 3 ∈ ([1,2,3,4,5,6,7,8,9,10,11,12] : List Nat) := by
    have he := r.even 10 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := step_081 ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨L 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.1)⟩ ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨H 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.2)⟩ h603
    simpa only [he] using hs
  have h605 : A 11 3 ∈ ([1,2,3,4,5,6,7,8,9] : List Nat) := by
    have he := r.low 11 (by decide) 2 (by decide) (by decide)
    have hs := step_082 ⟨A 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).1)⟩ ⟨L 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.1)⟩ h604 (by simpa only [he] using h579)
    exact hs
  have h606 : A 12 3 ∈ ([3,4,13,14] : List Nat) := by
    have he := r.even 12 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := step_083 ⟨A 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).1)⟩ ⟨L 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.1)⟩ ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨H 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.2)⟩ h545 h546 (by simpa only [he] using h580)
    exact hs
  have h607 : A 13 3 ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat) := by
    have he := r.low 13 (by decide) 2 (by decide) (by decide)
    have hs := step_000 ⟨A 13 3,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 3).1)⟩ ⟨L 13 3,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 3).2.1)⟩ (by simpa only [he] using h581)
    exact hs
  have h608 : A 13 3 ∈ ([1,2,3,4,6,7,8,9] : List Nat) := by
    have he := r.odd 13 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := step_084 ⟨A 13 3,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 3).1)⟩ ⟨L 13 3,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 3).2.1)⟩ ⟨H 13 2,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 2).2.2)⟩ h607 h550 (by simpa only [he] using h582)
    exact hs
  have h609 : A 14 3 ∈ ([3,4,13,14] : List Nat) := by
    have he := r.even 14 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := step_085 ⟨A 14 2,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 2).1)⟩ ⟨L 14 2,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 2).2.1)⟩ ⟨A 14 3,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 3).1)⟩ ⟨H 14 2,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 2).2.2)⟩ h552 h582 h553 (by simpa only [he] using h583)
    exact hs
  have h612 : L 0 3 ∈ ([1] : List Nat) := by
    have he := r.low 0 (by decide) 2 (by decide) (by decide)
    have hs := step_086 ⟨A 0 3,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 3).1)⟩ ⟨L 0 3,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 3).2.1)⟩ h586 (by simpa only [he] using h585)
    exact hs
  have h613 : A 0 4 ∈ ([1,2,3,4,6,7,8,9,11,12,13,14,16,17,18] : List Nat) := by
    have he := r.even 0 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := step_087 ⟨A 0 3,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 3).1)⟩ ⟨L 0 3,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 3).2.1)⟩ ⟨A 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).1)⟩ ⟨H 0 3,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 3).2.2)⟩ h586 h612 h587 (by simpa only [he] using h590)
    exact hs
  have h614 : A 1 3 ∈ ([1,2,6,7] : List Nat) := by
    have he := r.odd 1 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := step_088 ⟨A 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).1)⟩ ⟨L 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.1)⟩ ⟨H 1 2,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 2).2.2)⟩ h590 h588 (by simpa only [he] using h591)
    exact hs
  have h615 : A 2 4 ∈ ([2,3,4,5,6,7,8,9,12,13,14,15,16,17,18] : List Nat) := by
    have he := r.even 2 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := step_089 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h591 (by simpa only [he] using h593)
    exact hs
  have h616 : H 3 3 ∈ ([1] : List Nat) := by
    have he := r.high 3 (by decide) 3 (by decide) (by decide)
    have hs := step_090 ⟨A 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).1)⟩ ⟨H 3 2,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 2).2.2)⟩ h593 h515
    simpa only [he] using hs
  have h617 : A 3 3 ∈ ([10,11,15] : List Nat) := by
    have he := r.odd 3 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := step_091 ⟨A 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).1)⟩ ⟨L 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.1)⟩ ⟨H 3 2,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 2).2.2)⟩ h593 h515 (by simpa only [he] using h594)
    exact hs
  have h618 : A 4 3 ∈ ([2,3,12] : List Nat) := by
    have he := r.odd 3 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := step_092 ⟨A 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).1)⟩ ⟨L 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.1)⟩ ⟨H 3 2,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 2).2.2)⟩ h593 h515 (by simpa only [he] using h594)
    simpa only [he] using hs
  have h619 : A 4 4 ∈ ([4,5,6,7,8,9,14,15,16,17,18] : List Nat) := by
    have he := r.even 4 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := step_093 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨L 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.1)⟩ ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨H 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.2)⟩ h618 (by simpa only [he] using h595)
    exact hs
  have h620 : A 5 3 ∈ ([9,10,11,12,13] : List Nat) := by
    have he := r.even 4 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := step_094 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨L 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.1)⟩ ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨H 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.2)⟩ h618 (by simpa only [he] using h595)
    simpa only [he] using hs
  have h621 : A 5 3 ∈ ([10,11,13] : List Nat) := by
    have he := r.odd 5 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := step_095 ⟨A 5 3,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 3).1)⟩ ⟨L 5 3,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 3).2.1)⟩ ⟨H 5 2,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 2).2.2)⟩ h620 h523 (by simpa only [he] using h596)
    exact hs
  have h622 : A 6 3 ∈ ([1,2,6,7] : List Nat) := by
    have he := r.odd 5 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := step_096 ⟨A 5 3,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 3).1)⟩ ⟨L 5 3,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 3).2.1)⟩ ⟨H 5 2,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 2).2.2)⟩ h620 h523 (by simpa only [he] using h596)
    simpa only [he] using hs
  have h623 : L 6 2 ∈ ([0] : List Nat) := by
    have he := r.low 6 (by decide) 2 (by decide) (by decide)
    have hs := step_097 ⟨A 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).1)⟩ ⟨L 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).2.1)⟩ h622
    simpa only [he] using hs
  have h624 : A 6 3 ∈ ([2,7] : List Nat) := by
    have he := r.even 6 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := step_098 ⟨A 6 2,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 2).1)⟩ ⟨L 6 2,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 2).2.1)⟩ ⟨A 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).1)⟩ ⟨H 6 2,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 2).2.2)⟩ h525 h623 h622 h526 (by simpa only [he] using h572)
    exact hs
  have h625 : A 7 3 ∈ ([10] : List Nat) := by
    have he := r.odd 7 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := step_099 ⟨A 7 3,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 3).1)⟩ ⟨L 7 3,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 3).2.1)⟩ ⟨H 7 2,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 2).2.2)⟩ h598 (by simpa only [he] using h600)
    exact hs
  have h626 : H 8 3 ∈ ([0] : List Nat) := by
    have he := r.high 8 (by decide) 3 (by decide) (by decide)
    have hs := step_100 ⟨A 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).1)⟩ ⟨H 8 2,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 2).2.2)⟩ h600 h533
    simpa only [he] using hs
  have h627 : A 8 4 ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18] : List Nat) := by
    have he := r.even 8 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := step_101 ⟨A 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).1)⟩ ⟨L 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).2.1)⟩ ⟨A 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).1)⟩ ⟨H 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).2.2)⟩ h600 h626 (by simpa only [he] using h602)
    exact hs
  have h628 : A 9 3 ∈ ([1,2,3,4,5,6,7,8,9] : List Nat) := by
    have he := r.even 8 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := step_102 ⟨A 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).1)⟩ ⟨L 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).2.1)⟩ ⟨A 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).1)⟩ ⟨H 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).2.2)⟩ h600 h626 (by simpa only [he] using h602)
    simpa only [he] using hs
  have h629 : A 9 3 ∈ ([5] : List Nat) := by
    have he := r.odd 9 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := step_103 ⟨A 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).1)⟩ ⟨L 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.1)⟩ ⟨H 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).2.2)⟩ h628 h601 (by simpa only [he] using h603)
    exact hs
  have h630 : A 10 3 ∈ ([11,12] : List Nat) := by
    have he := r.odd 9 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := step_104 ⟨A 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).1)⟩ ⟨L 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.1)⟩ ⟨H 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).2.2)⟩ h628 h601 (by simpa only [he] using h603)
    simpa only [he] using hs
  have h631 : L 10 2 ∈ ([1] : List Nat) := by
    have he := r.low 10 (by decide) 2 (by decide) (by decide)
    have hs := step_105 ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨L 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.1)⟩ h630
    simpa only [he] using hs
  have h632 : A 10 3 ∈ ([11] : List Nat) := by
    have he := r.even 10 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := step_106 ⟨A 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).1)⟩ ⟨L 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.1)⟩ ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨H 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.2)⟩ h537 h631 h630 h538 (by simpa only [he] using h578)
    exact hs
  have h633 : H 11 3 ∈ ([0] : List Nat) := by
    have he := r.high 11 (by decide) 3 (by decide) (by decide)
    have hs := step_107 ⟨A 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).1)⟩ ⟨H 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.2)⟩ h605 h542
    simpa only [he] using hs
  have h634 : A 11 3 ∈ ([1,2,6,7] : List Nat) := by
    have he := r.odd 11 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := step_108 ⟨A 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).1)⟩ ⟨L 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.1)⟩ ⟨H 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.2)⟩ h605 h542 (by simpa only [he] using h606)
    exact hs
  have h635 : A 12 4 ∈ ([0,1,2,3,4,5,6,9,10,11,12,13,14,15,16] : List Nat) := by
    have he := r.even 12 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := step_109 ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨L 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.1)⟩ ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨H 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.2)⟩ h606 (by simpa only [he] using h608)
    exact hs
  have h636 : A 13 3 ∈ ([3,4,6,7,8,9] : List Nat) := by
    have he := r.even 12 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := step_110 ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨L 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.1)⟩ ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨H 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.2)⟩ h606 (by simpa only [he] using h608)
    simpa only [he] using hs
  have h637 : A 13 3 ∈ ([6] : List Nat) := by
    have he := r.odd 13 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := step_111 ⟨A 13 3,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 3).1)⟩ ⟨L 13 3,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 3).2.1)⟩ ⟨H 13 2,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 2).2.2)⟩ h636 h550 (by simpa only [he] using h609)
    exact hs
  have h645 : A 0 4 ∈ ([9,11,12,13,14,16,17,18] : List Nat) := by
    have he := r.low 0 (by decide) 3 (by decide) (by decide)
    have hs := step_112 ⟨A 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).1)⟩ ⟨L 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.1)⟩ h613 (by simpa only [he] using h612)
    exact hs
  have h646 : A 0 4 ∈ ([11,12,16,17] : List Nat) := by
    have he := r.even 0 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := step_113 ⟨A 0 3,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 3).1)⟩ ⟨L 0 3,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 3).2.1)⟩ ⟨A 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).1)⟩ ⟨H 0 3,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 3).2.2)⟩ h586 h612 h645 h587 (by simpa only [he] using h614)
    exact hs
  have h647 : H 0 4 ∈ ([1] : List Nat) := by
    have he := r.high 0 (by decide) 4 (by decide) (by decide)
    have hs := step_114 ⟨A 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).1)⟩ ⟨H 0 3,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 3).2.2)⟩ h646 h587
    simpa only [he] using hs
  have h648 : A 1 4 ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17] : List Nat) := by
    have he := r.even 0 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := step_115 ⟨A 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).1)⟩ ⟨L 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.1)⟩ ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨H 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.2)⟩ h646 h647
    simpa only [he] using hs
  have h649 : H 1 3 ∈ ([0] : List Nat) := by
    have he := r.high 1 (by decide) 3 (by decide) (by decide)
    have hs := step_116 ⟨A 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).1)⟩ ⟨H 1 2,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 2).2.2)⟩ h614 h588
    simpa only [he] using hs
  have h650 : A 1 4 ∈ ([1,2,3,4,6,7,8,9,11,12,13,14,16,17] : List Nat) := by
    have he := r.odd 1 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := step_117 ⟨A 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).1)⟩ ⟨L 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.1)⟩ ⟨H 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.2)⟩ h648 h649 (by simpa only [he] using h615)
    exact hs
  have h651 : A 2 4 ∈ ([3,4,5,6,7,8,9,13,14,15,16,17,18] : List Nat) := by
    have he := r.even 2 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := step_118 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h591 h615 (by simpa only [he] using h617)
    exact hs
  have h652 : A 3 4 ∈ ([1,2,3,4,6,7,8,9,11,12,13,14,16,17,18] : List Nat) := by
    have he := r.odd 3 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := step_119 ⟨A 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).1)⟩ ⟨L 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.1)⟩ ⟨H 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.2)⟩ h616 (by simpa only [he] using h619)
    exact hs
  have h653 : A 4 4 ∈ ([5,6,7,8,9,15,16,17,18] : List Nat) := by
    have he := r.even 4 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := step_120 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨L 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.1)⟩ ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨H 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.2)⟩ h618 h619 (by simpa only [he] using h621)
    exact hs
  have h654 : H 5 3 ∈ ([1] : List Nat) := by
    have he := r.high 5 (by decide) 3 (by decide) (by decide)
    have hs := step_121 ⟨A 5 3,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 3).1)⟩ ⟨H 5 2,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 2).2.2)⟩ h621 h523
    simpa only [he] using hs
  have h655 : A 5 3 ∈ ([11,13] : List Nat) := by
    have he := r.odd 5 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := step_122 ⟨A 5 3,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 3).1)⟩ ⟨L 5 3,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 3).2.1)⟩ ⟨H 5 2,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 2).2.2)⟩ h621 h523 (by simpa only [he] using h624)
    exact hs
  have h656 : H 6 3 ∈ ([0] : List Nat) := by
    have he := r.high 6 (by decide) 3 (by decide) (by decide)
    have hs := step_123 ⟨A 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).1)⟩ ⟨H 6 2,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 2).2.2)⟩ h624 h526
    simpa only [he] using hs
  have h657 : A 6 4 ∈ ([2,3,7,8,12,13,17,18] : List Nat) := by
    have he := r.even 6 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := step_124 ⟨A 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).1)⟩ ⟨L 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).2.1)⟩ ⟨A 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).1)⟩ ⟨H 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).2.2)⟩ h624 h656 (by simpa only [he] using h625)
    exact hs
  have h658 : H 7 3 ∈ ([1] : List Nat) := by
    have he := r.high 7 (by decide) 3 (by decide) (by decide)
    have hs := step_125 ⟨A 7 3,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 3).1)⟩ ⟨H 7 2,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 2).2.2)⟩ h625
    simpa only [he] using hs
  have h659 : A 8 4 ∈ ([3,4,13,14] : List Nat) := by
    have he := r.even 8 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := step_126 ⟨A 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).1)⟩ ⟨L 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).2.1)⟩ ⟨A 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).1)⟩ ⟨H 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).2.2)⟩ h600 h627 h626 (by simpa only [he] using h629)
    exact hs
  have h660 : A 9 4 ∈ ([3,4,5,6,7,8,9,10,11,12,13,14] : List Nat) := by
    have he := r.even 8 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := step_127 ⟨A 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).1)⟩ ⟨L 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.1)⟩ ⟨A 8 5,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 5).1)⟩ ⟨H 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.2)⟩ h659
    simpa only [he] using hs
  have h661 : H 9 3 ∈ ([0] : List Nat) := by
    have he := r.high 9 (by decide) 3 (by decide) (by decide)
    have hs := step_039 ⟨A 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).1)⟩ ⟨H 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).2.2)⟩ h629 h601
    simpa only [he] using hs
  have h662 : L 9 3 ∈ ([0] : List Nat) := by
    have he := r.odd 9 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := step_128 ⟨A 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).1)⟩ ⟨L 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.1)⟩ ⟨H 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).2.2)⟩ h629 h601 (by simpa only [he] using h632)
    exact hs
  have h663 : H 10 3 ∈ ([1] : List Nat) := by
    have he := r.high 10 (by decide) 3 (by decide) (by decide)
    have hs := step_079 ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨H 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.2)⟩ h632 h538
    simpa only [he] using hs
  have h664 : A 10 4 ∈ ([0,3,4,5,9,10,13,14,15] : List Nat) := by
    have he := r.even 10 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := step_129 ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨L 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.1)⟩ ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨H 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.2)⟩ h632 h663 (by simpa only [he] using h634)
    exact hs
  have h665 : A 12 4 ∈ ([0,1,2,3,10,11,12,13] : List Nat) := by
    have he := r.even 12 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := step_130 ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨L 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.1)⟩ ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨H 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.2)⟩ h606 h635 (by simpa only [he] using h637)
    exact hs
  have h674 : A 3 4 ∈ ([2,3,4,7,8,9,12,13,14,17,18] : List Nat) := by
    have he := r.odd 3 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := step_131 ⟨A 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).1)⟩ ⟨L 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.1)⟩ ⟨H 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.2)⟩ h652 h616 (by simpa only [he] using h653)
    exact hs
  have h675 : A 4 4 ∈ ([6,7,8,9,16,17,18] : List Nat) := by
    have he := r.even 4 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := step_132 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨L 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.1)⟩ ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨H 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.2)⟩ h618 h653 (by simpa only [he] using h655)
    exact hs
  have h676 : A 5 4 ∈ ([0,1,3,5,6,8,10,11,13,15,16,18] : List Nat) := by
    have he := r.odd 5 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := step_133 ⟨A 5 4,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 4).1)⟩ ⟨L 5 4,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 4).2.1)⟩ ⟨H 5 3,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 3).2.2)⟩ h654 (by simpa only [he] using h657)
    exact hs
  have h677 : A 7 4 ∈ ([2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] : List Nat) := by
    have he := r.even 6 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := step_134 ⟨A 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).1)⟩ ⟨L 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).2.1)⟩ ⟨A 6 5,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 5).1)⟩ ⟨H 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).2.2)⟩ h657
    simpa only [he] using hs
  have h678 : A 7 4 ∈ ([6,11,16] : List Nat) := by
    have he := r.odd 7 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := step_135 ⟨A 7 4,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 4).1)⟩ ⟨L 7 4,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 4).2.1)⟩ ⟨H 7 3,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 3).2.2)⟩ h677 h658 (by simpa only [he] using h659)
    exact hs
  have h679 : A 9 4 ∈ ([3,4,5,6,7,8,9] : List Nat) := by
    have he := r.low 9 (by decide) 3 (by decide) (by decide)
    have hs := step_136 ⟨A 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).1)⟩ ⟨L 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).2.1)⟩ h660 (by simpa only [he] using h662)
    exact hs
  have h680 : H 9 4 ∈ ([0] : List Nat) := by
    have he := r.high 9 (by decide) 4 (by decide) (by decide)
    have hs := step_137 ⟨A 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).1)⟩ ⟨H 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.2)⟩ h679 h661
    simpa only [he] using hs
  have h681 : A 9 4 ∈ ([4,5,6,7,9] : List Nat) := by
    have he := r.odd 9 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := step_138 ⟨A 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).1)⟩ ⟨L 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).2.1)⟩ ⟨H 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.2)⟩ h679 h661 (by simpa only [he] using h664)
    exact hs
  have h682 : A 10 4 ∈ ([9,10,13,14,15] : List Nat) := by
    have he := r.odd 9 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := step_139 ⟨A 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).1)⟩ ⟨L 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).2.1)⟩ ⟨H 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.2)⟩ h679 h661 (by simpa only [he] using h664)
    simpa only [he] using hs
  have h683 : H 10 4 ∈ ([1] : List Nat) := by
    have he := r.high 10 (by decide) 4 (by decide) (by decide)
    have hs := step_140 ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨H 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.2)⟩ h682 h663
    simpa only [he] using hs
  have h684 : A 11 4 ∈ ([0,1,5,6,10,11,15,16] : List Nat) := by
    have he := r.odd 11 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := step_141 ⟨A 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).1)⟩ ⟨L 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).2.1)⟩ ⟨H 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.2)⟩ h633 (by simpa only [he] using h665)
    exact hs
  have h687 : A 6 5 ∈ ([1,2,3,4,6,7,8,9,11,12,13,14,16,17,18] : List Nat) := by
    have he := r.even 6 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := step_142 ⟨A 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).1)⟩ ⟨L 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).2.1)⟩ ⟨A 6 5,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 5).1)⟩ ⟨H 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).2.2)⟩ h657 (by simpa only [he] using h678)
    exact hs
  have h688 : A 8 5 ∈ ([0,1,2,3,4,5,6,9,10,11,12,13,14,15,16] : List Nat) := by
    have he := r.even 8 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := step_143 ⟨A 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).1)⟩ ⟨L 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.1)⟩ ⟨A 8 5,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 5).1)⟩ ⟨H 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.2)⟩ h659 (by simpa only [he] using h681)
    exact hs
  have cases0 : A 6 3=2 ∨ A 6 3=7 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h624
  rcases cases0 with hc0 | hc0
  ·
    have h689 : A 6 3 ∈ ([2] : List Nat) := by simpa using hc0
    have h690 : A 5 3 ∈ ([11] : List Nat) := by
      have he := r.odd 5 (by decide) (by decide) 3 (by decide) (by decide)
      have hs := step_144 ⟨A 5 3,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 3).1)⟩ ⟨L 5 3,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 3).2.1)⟩ ⟨H 5 2,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 2).2.2)⟩ h655 h523 (by simpa only [he] using h689)
      exact hs
    have h691 : L 5 3 ∈ ([0] : List Nat) := by
      have he := r.odd 5 (by decide) (by decide) 3 (by decide) (by decide)
      have hs := step_145 ⟨A 5 3,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 3).1)⟩ ⟨L 5 3,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 3).2.1)⟩ ⟨H 5 2,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 2).2.2)⟩ h655 h523 (by simpa only [he] using h689)
      exact hs
    have h693 : A 6 4 ∈ ([7,8,17,18] : List Nat) := by
      have he := r.even 6 (by decide) (by decide) 3 (by decide) (by decide)
      have hs := step_146 ⟨A 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).1)⟩ ⟨L 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).2.1)⟩ ⟨A 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).1)⟩ ⟨H 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).2.2)⟩ h689 h657 h656 (by simpa only [he] using h625)
      exact hs
    have h694 : A 7 4 ∈ ([11,16] : List Nat) := by
      have he := r.even 6 (by decide) (by decide) 4 (by decide) (by decide)
      have hs := step_147 ⟨A 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).1)⟩ ⟨L 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).2.1)⟩ ⟨A 6 5,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 5).1)⟩ ⟨H 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).2.2)⟩ h693 h687 (by simpa only [he] using h678)
      simpa only [he] using hs
    have h697 : H 7 4 ∈ ([1] : List Nat) := by
      have he := r.high 7 (by decide) 4 (by decide) (by decide)
      have hs := step_148 ⟨A 7 4,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 4).1)⟩ ⟨H 7 3,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 3).2.2)⟩ h694 h658
      simpa only [he] using hs
    have h698 : A 7 5 ∈ ([0,1,2,4,5,6,7,9,10,11,12,14,15,16,17] : List Nat) := by
      have he := r.odd 7 (by decide) (by decide) 5 (by decide) (by decide)
      have hs := step_149 ⟨A 7 5,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 5).1)⟩ ⟨L 7 5,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 5).2.1)⟩ ⟨H 7 4,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 4).2.2)⟩ h697 (by simpa only [he] using h688)
      exact hs
    have h699 : A 5 4 ∈ ([0,1,3,5,6,8] : List Nat) := by
      have he := r.low 5 (by decide) 3 (by decide) (by decide)
      have hs := step_150 ⟨A 5 4,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 4).1)⟩ ⟨L 5 4,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 4).2.1)⟩ h676 (by simpa only [he] using h691)
      exact hs
    have h700 : A 5 4 ∈ ([3,8] : List Nat) := by
      have he := r.odd 5 (by decide) (by decide) 4 (by decide) (by decide)
      have hs := step_151 ⟨A 5 4,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 4).1)⟩ ⟨L 5 4,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 4).2.1)⟩ ⟨H 5 3,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 3).2.2)⟩ h699 h654 (by simpa only [he] using h693)
      exact hs
    have h701 : A 4 5 ∈ ([0,1,2,3,7,8,9,10,11,12,13,17,18] : List Nat) := by
      have he := r.even 4 (by decide) (by decide) 4 (by decide) (by decide)
      have hs := step_152 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h675 (by simpa only [he] using h700)
      exact hs
    have h702 : H 5 4 ∈ ([0] : List Nat) := by
      have he := r.high 5 (by decide) 4 (by decide) (by decide)
      have hs := step_153 ⟨A 5 4,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 4).1)⟩ ⟨H 5 3,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 3).2.2)⟩ h700 h654
      simpa only [he] using hs
    have h703 : A 3 5 ∈ ([0,1,3,4,5,6,8,9,10,11,13,14,15,16,18] : List Nat) := by
      have he := r.odd 3 (by decide) (by decide) 5 (by decide) (by decide)
      have hs := step_154 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ ⟨H 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.2)⟩ (by simpa only [he] using h701)
      exact hs
    have cases1 : A 5 4=3 ∨ A 5 4=8 := by
      simpa only [List.mem_cons,List.not_mem_nil,or_false] using h700
    rcases cases1 with hc1 | hc1
    ·
      have h704 : A 5 4 ∈ ([3] : List Nat) := by simpa using hc1
      have h705 : A 4 4 ∈ ([9] : List Nat) := by
        have he := r.even 4 (by decide) (by decide) 4 (by decide) (by decide)
        have hs := step_155 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h675 h701 (by simpa only [he] using h704)
        exact hs
      have h706 : L 4 4 ∈ ([1] : List Nat) := by
        have he := r.even 4 (by decide) (by decide) 4 (by decide) (by decide)
        have hs := step_156 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h675 h701 (by simpa only [he] using h704)
        exact hs
      have h717 : L 4 3 ∈ ([1] : List Nat) := by
        have he := r.low 4 (by decide) 3 (by decide) (by decide)
        have hs := step_157 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ h705 h706
        simpa only [he] using hs
      have h718 : False := by
        have he := r.even 4 (by decide) (by decide) 3 (by decide) (by decide)
        have hs := step_158 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨L 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.1)⟩ ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨H 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.2)⟩ h618 h717 h705 (by simpa only [he] using h690)
        exact hs
      exact h718
    ·
      have h719 : A 5 4 ∈ ([8] : List Nat) := by simpa using hc1
      have h720 : A 4 5 ∈ ([0,1,2,7,8,9,10,11,12,17,18] : List Nat) := by
        have he := r.even 4 (by decide) (by decide) 4 (by decide) (by decide)
        have hs := step_159 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h675 h701 (by simpa only [he] using h719)
        exact hs
      have h721 : A 6 4 ∈ ([17,18] : List Nat) := by
        have he := r.odd 5 (by decide) (by decide) 4 (by decide) (by decide)
        have hs := step_160 ⟨A 5 4,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 4).1)⟩ ⟨L 5 4,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 4).2.1)⟩ ⟨H 5 3,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 3).2.2)⟩ h719 h654 (by simpa only [he] using h693)
        simpa only [he] using hs
      have h722 : L 6 3 ∈ ([1] : List Nat) := by
        have he := r.low 6 (by decide) 3 (by decide) (by decide)
        have hs := step_161 ⟨A 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).1)⟩ ⟨L 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).2.1)⟩ h721
        simpa only [he] using hs
      have h723 : A 6 4 ∈ ([17] : List Nat) := by
        have he := r.even 6 (by decide) (by decide) 3 (by decide) (by decide)
        have hs := step_162 ⟨A 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).1)⟩ ⟨L 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).2.1)⟩ ⟨A 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).1)⟩ ⟨H 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).2.2)⟩ h689 h722 h721 h656 (by simpa only [he] using h625)
        exact hs
      have h724 : H 6 4 ∈ ([1] : List Nat) := by
        have he := r.high 6 (by decide) 4 (by decide) (by decide)
        have hs := step_163 ⟨A 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).1)⟩ ⟨H 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).2.2)⟩ h723 h656
        simpa only [he] using hs
      have h725 : A 6 5 ∈ ([2,3,7,8,12,13,17,18] : List Nat) := by
        have he := r.even 6 (by decide) (by decide) 4 (by decide) (by decide)
        have hs := step_164 ⟨A 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).1)⟩ ⟨L 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).2.1)⟩ ⟨A 6 5,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 5).1)⟩ ⟨H 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).2.2)⟩ h723 h687 h724 (by simpa only [he] using h694)
        exact hs
      have h726 : A 7 5 ∈ ([2,4,5,6,7,9,10,11,12,14,15,16,17] : List Nat) := by
        have he := r.even 6 (by decide) (by decide) 5 (by decide) (by decide)
        have hs := step_165 ⟨A 6 5,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 5).1)⟩ ⟨L 6 5,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 5).2.1)⟩ ⟨A 6 6,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 6).1)⟩ ⟨H 6 5,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 5).2.2)⟩ h725 (by simpa only [he] using h698)
        simpa only [he] using hs
      have h727 : L 5 4 ∈ ([0] : List Nat) := by
        have he := r.odd 5 (by decide) (by decide) 4 (by decide) (by decide)
        have hs := step_166 ⟨A 5 4,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 4).1)⟩ ⟨L 5 4,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 4).2.1)⟩ ⟨H 5 3,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 3).2.2)⟩ h719 h654 (by simpa only [he] using h723)
        exact hs
      have h728 : A 5 5 ∈ ([1,3,4,6,8,9,11,13,14,16,18] : List Nat) := by
        have he := r.odd 5 (by decide) (by decide) 5 (by decide) (by decide)
        have hs := step_167 ⟨A 5 5,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 5).1)⟩ ⟨L 5 5,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 5).2.1)⟩ ⟨H 5 4,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 4).2.2)⟩ h702 (by simpa only [he] using h725)
        exact hs
      have h729 : A 5 5 ∈ ([1,3,4,6,8,9] : List Nat) := by
        have he := r.low 5 (by decide) 4 (by decide) (by decide)
        have hs := step_168 ⟨A 5 5,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 5).1)⟩ ⟨L 5 5,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 5).2.1)⟩ h728 (by simpa only [he] using h727)
        exact hs
      have cases3 : A 7 4=11 ∨ A 7 4=16 := by
        simpa only [List.mem_cons,List.not_mem_nil,or_false] using h694
      rcases cases3 with hc3 | hc3
      ·
        have h731 : A 7 4 ∈ ([11] : List Nat) := by simpa using hc3
        have h732 : A 6 5 ∈ ([2,3,12,13] : List Nat) := by
          have he := r.even 6 (by decide) (by decide) 4 (by decide) (by decide)
          have hs := step_169 ⟨A 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).1)⟩ ⟨L 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).2.1)⟩ ⟨A 6 5,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 5).1)⟩ ⟨H 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).2.2)⟩ h723 h725 h724 (by simpa only [he] using h731)
          exact hs
        have h733 : A 7 5 ∈ ([2,4,5,6,7,9,10,11,12] : List Nat) := by
          have he := r.even 6 (by decide) (by decide) 5 (by decide) (by decide)
          have hs := step_170 ⟨A 6 5,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 5).1)⟩ ⟨L 6 5,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 5).2.1)⟩ ⟨A 6 6,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 6).1)⟩ ⟨H 6 5,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 5).2.2)⟩ h732 (by simpa only [he] using h726)
          simpa only [he] using hs
        have h734 : A 8 4 ∈ ([3,4] : List Nat) := by
          have he := r.odd 7 (by decide) (by decide) 4 (by decide) (by decide)
          have hs := step_171 ⟨A 7 4,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 4).1)⟩ ⟨L 7 4,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 4).2.1)⟩ ⟨H 7 3,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 3).2.2)⟩ h731 h658 (by simpa only [he] using h659)
          simpa only [he] using hs
        have h735 : L 8 3 ∈ ([0] : List Nat) := by
          have he := r.low 8 (by decide) 3 (by decide) (by decide)
          have hs := step_172 ⟨A 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).1)⟩ ⟨L 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.1)⟩ h734
          simpa only [he] using hs
        have h736 : A 8 4 ∈ ([4] : List Nat) := by
          have he := r.even 8 (by decide) (by decide) 3 (by decide) (by decide)
          have hs := step_173 ⟨A 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).1)⟩ ⟨L 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).2.1)⟩ ⟨A 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).1)⟩ ⟨H 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).2.2)⟩ h600 h735 h734 h626 (by simpa only [he] using h629)
          exact hs
        have h737 : H 8 4 ∈ ([0] : List Nat) := by
          have he := r.high 8 (by decide) 4 (by decide) (by decide)
          have hs := step_174 ⟨A 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).1)⟩ ⟨H 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).2.2)⟩ h736 h626
          simpa only [he] using hs
        have h738 : A 8 5 ∈ ([0,1,2,3,4,5,10,11,12,13,14,15] : List Nat) := by
          have he := r.even 8 (by decide) (by decide) 4 (by decide) (by decide)
          have hs := step_175 ⟨A 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).1)⟩ ⟨L 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.1)⟩ ⟨A 8 5,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 5).1)⟩ ⟨H 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.2)⟩ h736 h688 h737 (by simpa only [he] using h681)
          exact hs
        have h739 : A 9 5 ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] : List Nat) := by
          have he := r.even 8 (by decide) (by decide) 5 (by decide) (by decide)
          have hs := step_176 ⟨A 8 5,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 5).1)⟩ ⟨L 8 5,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 5).2.1)⟩ ⟨A 8 6,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 6).1)⟩ ⟨H 8 5,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 5).2.2)⟩ h738
          simpa only [he] using hs
        have h740 : A 5 5 ∈ ([1,6] : List Nat) := by
          have he := r.odd 5 (by decide) (by decide) 5 (by decide) (by decide)
          have hs := step_177 ⟨A 5 5,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 5).1)⟩ ⟨L 5 5,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 5).2.1)⟩ ⟨H 5 4,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 4).2.2)⟩ h729 h702 (by simpa only [he] using h732)
          exact hs
        have h741 : L 7 4 ∈ ([1] : List Nat) := by
          have he := r.odd 7 (by decide) (by decide) 4 (by decide) (by decide)
          have hs := step_178 ⟨A 7 4,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 4).1)⟩ ⟨L 7 4,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 4).2.1)⟩ ⟨H 7 3,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 3).2.2)⟩ h731 h658 (by simpa only [he] using h736)
          exact hs
        have h742 : A 4 5 ∈ ([0,1,2,9,10,11,12] : List Nat) := by
          have he := r.even 4 (by decide) (by decide) 5 (by decide) (by decide)
          have hs := step_179 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨L 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.1)⟩ ⟨A 4 6,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 6).1)⟩ ⟨H 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.2)⟩ h720 (by simpa only [he] using h740)
          exact hs
        have h743 : A 4 6 ∈ ([0,1,2,3,4,5,6,9,10,11,12,13,14,15,16] : List Nat) := by
          have he := r.even 4 (by decide) (by decide) 5 (by decide) (by decide)
          have hs := step_180 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨L 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.1)⟩ ⟨A 4 6,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 6).1)⟩ ⟨H 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.2)⟩ h720 (by simpa only [he] using h740)
          exact hs
        have h744 : A 7 5 ∈ ([9,10,11,12] : List Nat) := by
          have he := r.low 7 (by decide) 4 (by decide) (by decide)
          have hs := step_181 ⟨A 7 5,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 5).1)⟩ ⟨L 7 5,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 5).2.1)⟩ h733 (by simpa only [he] using h741)
          exact hs
        have h745 : A 3 5 ∈ ([0,1,4,5,6,9,10,11,14,15,16] : List Nat) := by
          have he := r.odd 3 (by decide) (by decide) 5 (by decide) (by decide)
          have hs := step_182 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ ⟨H 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.2)⟩ h703 (by simpa only [he] using h742)
          exact hs
        have h746 : A 4 4 ∈ ([6,7,8,16,17,18] : List Nat) := by
          have he := r.even 4 (by decide) (by decide) 4 (by decide) (by decide)
          have hs := step_183 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h675 h742 (by simpa only [he] using h719)
          exact hs
        have h749 : A 8 5 ∈ ([0,1,2,3,4,5] : List Nat) := by
          have he := r.odd 7 (by decide) (by decide) 5 (by decide) (by decide)
          have hs := step_184 ⟨A 7 5,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 5).1)⟩ ⟨L 7 5,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 5).2.1)⟩ ⟨H 7 4,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 4).2.2)⟩ h744 h697 (by simpa only [he] using h738)
          simpa only [he] using hs
        have h750 : A 3 4 ∈ ([2,3,7,8,12,13,17,18] : List Nat) := by
          have he := r.odd 3 (by decide) (by decide) 4 (by decide) (by decide)
          have hs := step_185 ⟨A 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).1)⟩ ⟨L 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.1)⟩ ⟨H 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.2)⟩ h674 h616 (by simpa only [he] using h746)
          exact hs
        have h752 : L 8 4 ∈ ([0] : List Nat) := by
          have he := r.low 8 (by decide) 4 (by decide) (by decide)
          have hs := step_186 ⟨A 8 5,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 5).1)⟩ ⟨L 8 5,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 5).2.1)⟩ h749
          simpa only [he] using hs
        have h753 : A 8 5 ∈ ([0,1,2,3,5] : List Nat) := by
          have he := r.even 8 (by decide) (by decide) 4 (by decide) (by decide)
          have hs := step_187 ⟨A 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).1)⟩ ⟨L 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.1)⟩ ⟨A 8 5,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 5).1)⟩ ⟨H 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.2)⟩ h736 h752 h749 h737 (by simpa only [he] using h681)
          exact hs
        have h754 : H 8 5 ∈ ([0] : List Nat) := by
          have he := r.high 8 (by decide) 5 (by decide) (by decide)
          have hs := step_188 ⟨A 8 5,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 5).1)⟩ ⟨H 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.2)⟩ h753 h737
          simpa only [he] using hs
        have cases4 : A 5 5=1 ∨ A 5 5=6 := by
          simpa only [List.mem_cons,List.not_mem_nil,or_false] using h740
        rcases cases4 with hc4 | hc4
        ·
          have h755 : A 5 5 ∈ ([1] : List Nat) := by simpa using hc4
          have h756 : A 4 5 ∈ ([0,1,9,10,11] : List Nat) := by
            have he := r.even 4 (by decide) (by decide) 5 (by decide) (by decide)
            have hs := step_189 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨L 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.1)⟩ ⟨A 4 6,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 6).1)⟩ ⟨H 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.2)⟩ h742 h743 (by simpa only [he] using h755)
            exact hs
          have h763 : A 3 5 ∈ ([0,4,5,9,10,14,15] : List Nat) := by
            have he := r.odd 3 (by decide) (by decide) 5 (by decide) (by decide)
            have hs := step_190 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ ⟨H 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.2)⟩ h745 (by simpa only [he] using h756)
            exact hs
          have cases5 : L 2 2=0 ∨ L 2 2=1 := by
            simpa only [List.mem_cons,List.not_mem_nil,or_false] using h71
          rcases cases5 with hc5 | hc5
          ·
            have h768 : L 2 2 ∈ ([0] : List Nat) := by simpa using hc5
            have h769 : A 2 3 ∈ ([4,5] : List Nat) := by
              have he := r.low 2 (by decide) 2 (by decide) (by decide)
              have hs := step_191 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ h591 (by simpa only [he] using h768)
              exact hs
            have h770 : A 2 3 ∈ ([5] : List Nat) := by
              have he := r.even 2 (by decide) (by decide) 2 (by decide) (by decide)
              have hs := step_192 ⟨A 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).1)⟩ ⟨L 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).2.1)⟩ ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨H 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).2.2)⟩ h510 h768 h769 h511 (by simpa only [he] using h567)
              exact hs
            have h771 : H 2 3 ∈ ([0] : List Nat) := by
              have he := r.high 2 (by decide) 3 (by decide) (by decide)
              have hs := step_193 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨H 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).2.2)⟩ h770 h511
              simpa only [he] using hs
            have h772 : A 2 4 ∈ ([4,5,6,9,14,15,16] : List Nat) := by
              have he := r.even 2 (by decide) (by decide) 3 (by decide) (by decide)
              have hs := step_194 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h770 h651 h771 (by simpa only [he] using h617)
              exact hs
            have cases6 : L 4 2=0 ∨ L 4 2=1 := by
              simpa only [List.mem_cons,List.not_mem_nil,or_false] using h129
            rcases cases6 with hc6 | hc6
            ·
              have h780 : L 4 2 ∈ ([0] : List Nat) := by simpa using hc6
              have cases7 : L 12 2=0 ∨ L 12 2=1 := by
                simpa only [List.mem_cons,List.not_mem_nil,or_false] using h361
              rcases cases7 with hc7 | hc7
              ·
                have h805 : L 12 2 ∈ ([0] : List Nat) := by simpa using hc7
                have h806 : A 12 3 ∈ ([3,4] : List Nat) := by
                  have he := r.low 12 (by decide) 2 (by decide) (by decide)
                  have hs := step_195 ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨L 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.1)⟩ h606 (by simpa only [he] using h805)
                  exact hs
                have h807 : A 12 3 ∈ ([4] : List Nat) := by
                  have he := r.even 12 (by decide) (by decide) 2 (by decide) (by decide)
                  have hs := step_196 ⟨A 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).1)⟩ ⟨L 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.1)⟩ ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨H 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.2)⟩ h545 h805 h806 h546 (by simpa only [he] using h580)
                  exact hs
                have h808 : H 12 3 ∈ ([0] : List Nat) := by
                  have he := r.high 12 (by decide) 3 (by decide) (by decide)
                  have hs := step_174 ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨H 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.2)⟩ h807 h546
                  simpa only [he] using hs
                have h809 : A 12 4 ∈ ([1,2,11,12] : List Nat) := by
                  have he := r.even 12 (by decide) (by decide) 3 (by decide) (by decide)
                  have hs := step_197 ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨L 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.1)⟩ ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨H 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.2)⟩ h807 h665 h808 (by simpa only [he] using h637)
                  exact hs
                have h810 : A 11 3 ∈ ([2] : List Nat) := by
                  have he := r.odd 11 (by decide) (by decide) 3 (by decide) (by decide)
                  have hs := step_198 ⟨A 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).1)⟩ ⟨L 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.1)⟩ ⟨H 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.2)⟩ h634 h542 (by simpa only [he] using h807)
                  exact hs
                have h811 : L 11 3 ∈ ([0] : List Nat) := by
                  have he := r.odd 11 (by decide) (by decide) 3 (by decide) (by decide)
                  have hs := step_199 ⟨A 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).1)⟩ ⟨L 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.1)⟩ ⟨H 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.2)⟩ h634 h542 (by simpa only [he] using h807)
                  exact hs
                have h812 : A 10 4 ∈ ([9,10] : List Nat) := by
                  have he := r.even 10 (by decide) (by decide) 3 (by decide) (by decide)
                  have hs := step_200 ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨L 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.1)⟩ ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨H 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.2)⟩ h632 h682 h663 (by simpa only [he] using h810)
                  exact hs
                have h813 : A 11 4 ∈ ([0,1,5,6] : List Nat) := by
                  have he := r.low 11 (by decide) 3 (by decide) (by decide)
                  have hs := step_201 ⟨A 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).1)⟩ ⟨L 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).2.1)⟩ h684 (by simpa only [he] using h811)
                  exact hs
                have h814 : A 9 4 ∈ ([4,5,9] : List Nat) := by
                  have he := r.odd 9 (by decide) (by decide) 4 (by decide) (by decide)
                  have hs := step_202 ⟨A 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).1)⟩ ⟨L 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).2.1)⟩ ⟨H 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.2)⟩ h681 h661 (by simpa only [he] using h812)
                  exact hs
                have h815 : A 10 5 ∈ ([0,3,4,5,9,10,13,14,15] : List Nat) := by
                  have he := r.even 10 (by decide) (by decide) 4 (by decide) (by decide)
                  have hs := step_203 ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨L 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.1)⟩ ⟨A 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).1)⟩ ⟨H 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.2)⟩ h812 h683 (by simpa only [he] using h813)
                  exact hs
                have h817 : A 8 5 ∈ ([0,1,5] : List Nat) := by
                  have he := r.even 8 (by decide) (by decide) 4 (by decide) (by decide)
                  have hs := step_204 ⟨A 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).1)⟩ ⟨L 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.1)⟩ ⟨A 8 5,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 5).1)⟩ ⟨H 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.2)⟩ h736 h752 h753 h737 (by simpa only [he] using h814)
                  exact hs
                have h818 : A 9 5 ∈ ([0,1,2,4,5,6,7,9,10,11,12,14,15] : List Nat) := by
                  have he := r.odd 9 (by decide) (by decide) 5 (by decide) (by decide)
                  have hs := step_205 ⟨A 9 5,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 5).1)⟩ ⟨L 9 5,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 5).2.1)⟩ ⟨H 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).2.2)⟩ h739 h680 (by simpa only [he] using h815)
                  exact hs
                have cases8 : A 10 4=9 ∨ A 10 4=10 := by
                  simpa only [List.mem_cons,List.not_mem_nil,or_false] using h812
                rcases cases8 with hc8 | hc8
                ·
                  have h820 : A 10 4 ∈ ([9] : List Nat) := by simpa using hc8
                  have h821 : A 9 4 ∈ ([4,9] : List Nat) := by
                    have he := r.odd 9 (by decide) (by decide) 4 (by decide) (by decide)
                    have hs := step_206 ⟨A 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).1)⟩ ⟨L 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).2.1)⟩ ⟨H 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.2)⟩ h814 h661 (by simpa only [he] using h820)
                    exact hs
                  have h822 : L 9 4 ∈ ([1] : List Nat) := by
                    have he := r.odd 9 (by decide) (by decide) 4 (by decide) (by decide)
                    have hs := step_207 ⟨A 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).1)⟩ ⟨L 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).2.1)⟩ ⟨H 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.2)⟩ h814 h661 (by simpa only [he] using h820)
                    exact hs
                  have h824 : L 10 4 ∈ ([1] : List Nat) := by
                    have he := r.even 10 (by decide) (by decide) 4 (by decide) (by decide)
                    have hs := step_208 ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨L 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.1)⟩ ⟨A 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).1)⟩ ⟨H 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.2)⟩ h820 h815 h683 (by simpa only [he] using h813)
                    exact hs
                  have h825 : A 10 5 ∈ ([0,4,5,9,10,14,15] : List Nat) := by
                    have he := r.even 10 (by decide) (by decide) 4 (by decide) (by decide)
                    have hs := step_209 ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨L 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.1)⟩ ⟨A 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).1)⟩ ⟨H 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.2)⟩ h820 h815 h683 (by simpa only [he] using h813)
                    exact hs
                  have h826 : A 8 5 ∈ ([0,5] : List Nat) := by
                    have he := r.even 8 (by decide) (by decide) 4 (by decide) (by decide)
                    have hs := step_210 ⟨A 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).1)⟩ ⟨L 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.1)⟩ ⟨A 8 5,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 5).1)⟩ ⟨H 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.2)⟩ h736 h752 h817 h737 (by simpa only [he] using h821)
                    exact hs
                  have h827 : A 9 4 ∈ ([4] : List Nat) := by
                    have he := r.low 9 (by decide) 3 (by decide) (by decide)
                    have hs := step_211 ⟨A 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).1)⟩ ⟨L 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).2.1)⟩ h821 h822 (by simpa only [he] using h662)
                    exact hs
                  have h828 : A 9 5 ∈ ([9,10,11,12,14,15] : List Nat) := by
                    have he := r.low 9 (by decide) 4 (by decide) (by decide)
                    have hs := step_212 ⟨A 9 5,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 5).1)⟩ ⟨L 9 5,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 5).2.1)⟩ h818 (by simpa only [he] using h822)
                    exact hs
                  have h829 : A 10 5 ∈ ([9,10,14,15] : List Nat) := by
                    have he := r.low 10 (by decide) 4 (by decide) (by decide)
                    have hs := step_213 ⟨A 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).1)⟩ ⟨L 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).2.1)⟩ h825 (by simpa only [he] using h824)
                    exact hs
                  have h830 : A 9 5 ∈ ([9,14,15] : List Nat) := by
                    have he := r.odd 9 (by decide) (by decide) 5 (by decide) (by decide)
                    have hs := step_214 ⟨A 9 5,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 5).1)⟩ ⟨L 9 5,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 5).2.1)⟩ ⟨H 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).2.2)⟩ h828 h680 (by simpa only [he] using h829)
                    exact hs
                  have h831 : A 10 5 ∈ ([9,10] : List Nat) := by
                    have he := r.odd 9 (by decide) (by decide) 5 (by decide) (by decide)
                    have hs := step_215 ⟨A 9 5,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 5).1)⟩ ⟨L 9 5,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 5).2.1)⟩ ⟨H 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).2.2)⟩ h828 h680 (by simpa only [he] using h829)
                    simpa only [he] using hs
                  have h833 : A 8 5 ∈ ([0] : List Nat) := by
                    have he := r.even 8 (by decide) (by decide) 4 (by decide) (by decide)
                    have hs := step_216 ⟨A 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).1)⟩ ⟨L 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.1)⟩ ⟨A 8 5,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 5).1)⟩ ⟨H 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.2)⟩ h736 h752 h826 h737 (by simpa only [he] using h827)
                    exact hs
                  have h835 : A 9 5 ∈ ([9] : List Nat) := by
                    have he := r.even 8 (by decide) (by decide) 5 (by decide) (by decide)
                    have hs := step_217 ⟨A 8 5,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 5).1)⟩ ⟨L 8 5,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 5).2.1)⟩ ⟨A 8 6,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 6).1)⟩ ⟨H 8 5,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 5).2.2)⟩ h833 h754 (by simpa only [he] using h830)
                    simpa only [he] using hs
                  have h836 : L 9 5 ∈ ([1] : List Nat) := by
                    have he := r.low 9 (by decide) 4 (by decide) (by decide)
                    have hs := step_086 ⟨A 9 5,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 5).1)⟩ ⟨L 9 5,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 5).2.1)⟩ h835 (by simpa only [he] using h822)
                    exact hs
                  have h839 : A 10 5 ∈ ([9] : List Nat) := by
                    have he := r.odd 9 (by decide) (by decide) 5 (by decide) (by decide)
                    have hs := step_218 ⟨A 9 5,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 5).1)⟩ ⟨L 9 5,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 5).2.1)⟩ ⟨H 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).2.2)⟩ h835 h836 h680 (by simpa only [he] using h831)
                    simpa only [he] using hs
                  have h840 : A 11 4 ∈ ([0] : List Nat) := by
                    have he := r.even 10 (by decide) (by decide) 4 (by decide) (by decide)
                    have hs := step_219 ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨L 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.1)⟩ ⟨A 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).1)⟩ ⟨H 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.2)⟩ h820 h824 h839 h683 (by simpa only [he] using h813)
                    simpa only [he] using hs
                  have h849 : A 12 4 ∈ ([1] : List Nat) := by
                    have he := r.odd 11 (by decide) (by decide) 4 (by decide) (by decide)
                    have hs := step_220 ⟨A 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).1)⟩ ⟨L 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).2.1)⟩ ⟨H 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.2)⟩ h840 h633 (by simpa only [he] using h809)
                    simpa only [he] using hs
                  have h860 : L 12 3 ∈ ([0] : List Nat) := by
                    have he := r.low 12 (by decide) 3 (by decide) (by decide)
                    have hs := step_221 ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨L 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).2.1)⟩ h849
                    simpa only [he] using hs
                  have h861 : False := by
                    have he := r.even 12 (by decide) (by decide) 3 (by decide) (by decide)
                    have hs := step_222 ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨L 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.1)⟩ ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨H 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.2)⟩ h807 h860 h849 h808 (by simpa only [he] using h637)
                    exact hs
                  exact h861
                ·
                  have h862 : A 10 4 ∈ ([10] : List Nat) := by simpa using hc8
                  have h865 : L 10 3 ∈ ([1] : List Nat) := by
                    have he := r.low 10 (by decide) 3 (by decide) (by decide)
                    have hs := step_223 ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨L 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.1)⟩ h862
                    simpa only [he] using hs
                  have h866 : False := by
                    have he := r.even 10 (by decide) (by decide) 3 (by decide) (by decide)
                    have hs := step_224 ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨L 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.1)⟩ ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨H 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.2)⟩ h632 h865 h862 h663 (by simpa only [he] using h810)
                    exact hs
                  exact h866
              ·
                have h867 : L 12 2 ∈ ([1] : List Nat) := by simpa using hc7
                have h868 : A 12 3 ∈ ([13,14] : List Nat) := by
                  have he := r.low 12 (by decide) 2 (by decide) (by decide)
                  have hs := step_225 ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨L 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.1)⟩ h606 (by simpa only [he] using h867)
                  exact hs
                have h869 : A 12 3 ∈ ([13] : List Nat) := by
                  have he := r.even 12 (by decide) (by decide) 2 (by decide) (by decide)
                  have hs := step_226 ⟨A 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).1)⟩ ⟨L 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.1)⟩ ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨H 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.2)⟩ h545 h867 h868 h546 (by simpa only [he] using h580)
                  exact hs
                have h870 : H 12 3 ∈ ([1] : List Nat) := by
                  have he := r.high 12 (by decide) 3 (by decide) (by decide)
                  have hs := step_227 ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨H 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.2)⟩ h869 h546
                  simpa only [he] using hs
                have h871 : A 12 4 ∈ ([1,2,11,12] : List Nat) := by
                  have he := r.even 12 (by decide) (by decide) 3 (by decide) (by decide)
                  have hs := step_228 ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨L 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.1)⟩ ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨H 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.2)⟩ h869 h665 h870 (by simpa only [he] using h637)
                  exact hs
                have h872 : A 11 3 ∈ ([6] : List Nat) := by
                  have he := r.odd 11 (by decide) (by decide) 3 (by decide) (by decide)
                  have hs := step_229 ⟨A 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).1)⟩ ⟨L 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.1)⟩ ⟨H 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.2)⟩ h634 h542 (by simpa only [he] using h869)
                  exact hs
                have h873 : L 11 3 ∈ ([1] : List Nat) := by
                  have he := r.odd 11 (by decide) (by decide) 3 (by decide) (by decide)
                  have hs := step_230 ⟨A 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).1)⟩ ⟨L 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.1)⟩ ⟨H 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.2)⟩ h634 h542 (by simpa only [he] using h869)
                  exact hs
                have h874 : A 10 4 ∈ ([13,14] : List Nat) := by
                  have he := r.even 10 (by decide) (by decide) 3 (by decide) (by decide)
                  have hs := step_231 ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨L 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.1)⟩ ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨H 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.2)⟩ h632 h682 h663 (by simpa only [he] using h872)
                  exact hs
                have h875 : A 11 4 ∈ ([10,11,15,16] : List Nat) := by
                  have he := r.low 11 (by decide) 3 (by decide) (by decide)
                  have hs := step_232 ⟨A 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).1)⟩ ⟨L 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).2.1)⟩ h684 (by simpa only [he] using h873)
                  exact hs
                have h876 : A 9 4 ∈ ([6,7] : List Nat) := by
                  have he := r.odd 9 (by decide) (by decide) 4 (by decide) (by decide)
                  have hs := step_233 ⟨A 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).1)⟩ ⟨L 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).2.1)⟩ ⟨H 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.2)⟩ h681 h661 (by simpa only [he] using h874)
                  exact hs
                have h877 : L 10 3 ∈ ([1] : List Nat) := by
                  have he := r.low 10 (by decide) 3 (by decide) (by decide)
                  have hs := step_234 ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨L 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.1)⟩ h874
                  simpa only [he] using hs
                have h878 : A 10 4 ∈ ([13] : List Nat) := by
                  have he := r.even 10 (by decide) (by decide) 3 (by decide) (by decide)
                  have hs := step_235 ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨L 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.1)⟩ ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨H 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.2)⟩ h632 h877 h874 h663 (by simpa only [he] using h872)
                  exact hs
                have h879 : A 10 5 ∈ ([5,6,7,15,16,17] : List Nat) := by
                  have he := r.even 10 (by decide) (by decide) 4 (by decide) (by decide)
                  have hs := step_236 ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨L 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.1)⟩ ⟨A 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).1)⟩ ⟨H 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.2)⟩ h878 h683 (by simpa only [he] using h875)
                  exact hs
                have h880 : A 11 4 ∈ ([10,11] : List Nat) := by
                  have he := r.even 10 (by decide) (by decide) 4 (by decide) (by decide)
                  have hs := step_237 ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨L 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.1)⟩ ⟨A 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).1)⟩ ⟨H 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.2)⟩ h878 h683 (by simpa only [he] using h875)
                  simpa only [he] using hs
                have h882 : A 12 4 ∈ ([1,2] : List Nat) := by
                  have he := r.odd 11 (by decide) (by decide) 4 (by decide) (by decide)
                  have hs := step_238 ⟨A 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).1)⟩ ⟨L 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).2.1)⟩ ⟨H 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.2)⟩ h880 h633 (by simpa only [he] using h871)
                  simpa only [he] using hs
                have h883 : A 8 5 ∈ ([2,3] : List Nat) := by
                  have he := r.even 8 (by decide) (by decide) 4 (by decide) (by decide)
                  have hs := step_239 ⟨A 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).1)⟩ ⟨L 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.1)⟩ ⟨A 8 5,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 5).1)⟩ ⟨H 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.2)⟩ h736 h752 h753 h737 (by simpa only [he] using h876)
                  exact hs
                have h884 : A 9 4 ∈ ([6] : List Nat) := by
                  have he := r.odd 9 (by decide) (by decide) 4 (by decide) (by decide)
                  have hs := step_240 ⟨A 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).1)⟩ ⟨L 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).2.1)⟩ ⟨H 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.2)⟩ h876 h661 (by simpa only [he] using h878)
                  exact hs
                have h885 : L 9 4 ∈ ([1] : List Nat) := by
                  have he := r.odd 9 (by decide) (by decide) 4 (by decide) (by decide)
                  have hs := step_241 ⟨A 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).1)⟩ ⟨L 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).2.1)⟩ ⟨H 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.2)⟩ h876 h661 (by simpa only [he] using h878)
                  exact hs
                have h886 : A 9 5 ∈ ([2,3,7,8,12,13] : List Nat) := by
                  have he := r.odd 9 (by decide) (by decide) 5 (by decide) (by decide)
                  have hs := step_242 ⟨A 9 5,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 5).1)⟩ ⟨L 9 5,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 5).2.1)⟩ ⟨H 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).2.2)⟩ h739 h680 (by simpa only [he] using h879)
                  exact hs
                have h888 : L 12 3 ∈ ([0] : List Nat) := by
                  have he := r.low 12 (by decide) 3 (by decide) (by decide)
                  have hs := step_243 ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨L 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).2.1)⟩ h882
                  simpa only [he] using hs
                have h889 : A 12 4 ∈ ([2] : List Nat) := by
                  have he := r.even 12 (by decide) (by decide) 3 (by decide) (by decide)
                  have hs := step_244 ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨L 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.1)⟩ ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨H 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.2)⟩ h869 h888 h882 h870 (by simpa only [he] using h637)
                  exact hs
                have h893 : A 8 5 ∈ ([2] : List Nat) := by
                  have he := r.even 8 (by decide) (by decide) 4 (by decide) (by decide)
                  have hs := step_245 ⟨A 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).1)⟩ ⟨L 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.1)⟩ ⟨A 8 5,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 5).1)⟩ ⟨H 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.2)⟩ h736 h752 h883 h737 (by simpa only [he] using h884)
                  exact hs
                have h895 : A 9 5 ∈ ([2,3,7,8,12] : List Nat) := by
                  have he := r.even 8 (by decide) (by decide) 5 (by decide) (by decide)
                  have hs := step_246 ⟨A 8 5,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 5).1)⟩ ⟨L 8 5,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 5).2.1)⟩ ⟨A 8 6,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 6).1)⟩ ⟨H 8 5,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 5).2.2)⟩ h893 h754 (by simpa only [he] using h886)
                  simpa only [he] using hs
                have h896 : A 9 5 ∈ ([12] : List Nat) := by
                  have he := r.low 9 (by decide) 4 (by decide) (by decide)
                  have hs := step_247 ⟨A 9 5,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 5).1)⟩ ⟨L 9 5,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 5).2.1)⟩ h895 (by simpa only [he] using h885)
                  exact hs
                have h899 : A 10 5 ∈ ([5] : List Nat) := by
                  have he := r.odd 9 (by decide) (by decide) 5 (by decide) (by decide)
                  have hs := step_248 ⟨A 9 5,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 5).1)⟩ ⟨L 9 5,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 5).2.1)⟩ ⟨H 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).2.2)⟩ h896 h680 (by simpa only [he] using h879)
                  simpa only [he] using hs
                have h901 : A 11 4 ∈ ([11] : List Nat) := by
                  have he := r.odd 11 (by decide) (by decide) 4 (by decide) (by decide)
                  have hs := step_249 ⟨A 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).1)⟩ ⟨L 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).2.1)⟩ ⟨H 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.2)⟩ h880 h633 (by simpa only [he] using h889)
                  exact hs
                have h912 : L 10 4 ∈ ([0] : List Nat) := by
                  have he := r.low 10 (by decide) 4 (by decide) (by decide)
                  have hs := step_250 ⟨A 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).1)⟩ ⟨L 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).2.1)⟩ h899
                  simpa only [he] using hs
                have h913 : False := by
                  have he := r.even 10 (by decide) (by decide) 4 (by decide) (by decide)
                  have hs := step_251 ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨L 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.1)⟩ ⟨A 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).1)⟩ ⟨H 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.2)⟩ h878 h912 h899 h683 (by simpa only [he] using h901)
                  exact hs
                exact h913
            ·
              have h914 : L 4 2 ∈ ([1] : List Nat) := by simpa using hc6
              have h915 : A 4 3 ∈ ([12] : List Nat) := by
                have he := r.low 4 (by decide) 2 (by decide) (by decide)
                have hs := step_252 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨L 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.1)⟩ h618 (by simpa only [he] using h914)
                exact hs
              have h916 : H 4 3 ∈ ([1] : List Nat) := by
                have he := r.high 4 (by decide) 3 (by decide) (by decide)
                have hs := step_069 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨H 4 2,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 2).2.2)⟩ h915 h519
                simpa only [he] using hs
              have h917 : A 4 4 ∈ ([7,8,17,18] : List Nat) := by
                have he := r.even 4 (by decide) (by decide) 3 (by decide) (by decide)
                have hs := step_253 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨L 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.1)⟩ ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨H 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.2)⟩ h915 h746 h916 (by simpa only [he] using h690)
                exact hs
              have h918 : A 3 3 ∈ ([15] : List Nat) := by
                have he := r.odd 3 (by decide) (by decide) 3 (by decide) (by decide)
                have hs := step_254 ⟨A 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).1)⟩ ⟨L 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.1)⟩ ⟨H 3 2,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 2).2.2)⟩ h617 h515 (by simpa only [he] using h915)
                exact hs
              have h919 : L 3 3 ∈ ([1] : List Nat) := by
                have he := r.odd 3 (by decide) (by decide) 3 (by decide) (by decide)
                have hs := step_255 ⟨A 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).1)⟩ ⟨L 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.1)⟩ ⟨H 3 2,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 2).2.2)⟩ h617 h515 (by simpa only [he] using h915)
                exact hs
              have h920 : A 3 4 ∈ ([3,8,13,18] : List Nat) := by
                have he := r.odd 3 (by decide) (by decide) 4 (by decide) (by decide)
                have hs := step_256 ⟨A 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).1)⟩ ⟨L 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.1)⟩ ⟨H 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.2)⟩ h750 h616 (by simpa only [he] using h917)
                exact hs
              have h921 : L 2 3 ∈ ([1] : List Nat) := by
                have he := r.even 2 (by decide) (by decide) 3 (by decide) (by decide)
                have hs := step_257 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h770 h772 h771 (by simpa only [he] using h918)
                exact hs
              have h922 : A 2 4 ∈ ([9] : List Nat) := by
                have he := r.even 2 (by decide) (by decide) 3 (by decide) (by decide)
                have hs := step_258 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h770 h772 h771 (by simpa only [he] using h918)
                exact hs
              have h923 : A 3 4 ∈ ([13,18] : List Nat) := by
                have he := r.low 3 (by decide) 3 (by decide) (by decide)
                have hs := step_259 ⟨A 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).1)⟩ ⟨L 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.1)⟩ h920 (by simpa only [he] using h919)
                exact hs
              have h924 : L 2 4 ∈ ([0] : List Nat) := by
                have he := r.even 2 (by decide) (by decide) 4 (by decide) (by decide)
                have hs := step_260 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨H 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.2)⟩ h922 (by simpa only [he] using h923)
                exact hs
              have h927 : False := by
                have he := r.low 2 (by decide) 3 (by decide) (by decide)
                have hs := step_261 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ h922 h924 (by simpa only [he] using h921)
                exact hs
              exact h927
          ·
            have h928 : L 2 2 ∈ ([1] : List Nat) := by simpa using hc5
            have h929 : A 2 3 ∈ ([14,15] : List Nat) := by
              have he := r.low 2 (by decide) 2 (by decide) (by decide)
              have hs := step_262 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ h591 (by simpa only [he] using h928)
              exact hs
            have h930 : A 2 3 ∈ ([14] : List Nat) := by
              have he := r.even 2 (by decide) (by decide) 2 (by decide) (by decide)
              have hs := step_263 ⟨A 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).1)⟩ ⟨L 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).2.1)⟩ ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨H 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).2.2)⟩ h510 h928 h929 h511 (by simpa only [he] using h567)
              exact hs
            have h931 : H 2 3 ∈ ([1] : List Nat) := by
              have he := r.high 2 (by decide) 3 (by decide) (by decide)
              have hs := step_264 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨H 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).2.2)⟩ h930 h511
              simpa only [he] using hs
            have h932 : A 2 4 ∈ ([4,5,6,14,15,16] : List Nat) := by
              have he := r.even 2 (by decide) (by decide) 3 (by decide) (by decide)
              have hs := step_265 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h930 h651 h931 (by simpa only [he] using h617)
              exact hs
            have h933 : A 3 3 ∈ ([10,11] : List Nat) := by
              have he := r.even 2 (by decide) (by decide) 3 (by decide) (by decide)
              have hs := step_266 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h930 h651 h931 (by simpa only [he] using h617)
              simpa only [he] using hs
            have h934 : A 3 4 ∈ ([7,8,12,13] : List Nat) := by
              have he := r.even 2 (by decide) (by decide) 4 (by decide) (by decide)
              have hs := step_267 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨H 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.2)⟩ h932 (by simpa only [he] using h750)
              simpa only [he] using hs
            have h935 : A 4 3 ∈ ([2,3] : List Nat) := by
              have he := r.odd 3 (by decide) (by decide) 3 (by decide) (by decide)
              have hs := step_268 ⟨A 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).1)⟩ ⟨L 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.1)⟩ ⟨H 3 2,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 2).2.2)⟩ h933 h515 (by simpa only [he] using h618)
              simpa only [he] using hs
            have h936 : L 4 2 ∈ ([0] : List Nat) := by
              have he := r.low 4 (by decide) 2 (by decide) (by decide)
              have hs := step_269 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨L 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.1)⟩ h935
              simpa only [he] using hs
            have h937 : A 4 3 ∈ ([3] : List Nat) := by
              have he := r.even 4 (by decide) (by decide) 2 (by decide) (by decide)
              have hs := step_270 ⟨A 4 2,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 2).1)⟩ ⟨L 4 2,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 2).2.1)⟩ ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨H 4 2,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 2).2.2)⟩ h518 h936 h935 h519 (by simpa only [he] using h569)
              exact hs
            have h938 : H 4 3 ∈ ([0] : List Nat) := by
              have he := r.high 4 (by decide) 3 (by decide) (by decide)
              have hs := step_271 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨H 4 2,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 2).2.2)⟩ h937 h519
              simpa only [he] using hs
            have h939 : A 4 4 ∈ ([7,8,17,18] : List Nat) := by
              have he := r.even 4 (by decide) (by decide) 3 (by decide) (by decide)
              have hs := step_272 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨L 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.1)⟩ ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨H 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.2)⟩ h937 h746 h938 (by simpa only [he] using h690)
              exact hs
            have h940 : A 1 3 ∈ ([6] : List Nat) := by
              have he := r.odd 1 (by decide) (by decide) 3 (by decide) (by decide)
              have hs := step_273 ⟨A 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).1)⟩ ⟨L 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.1)⟩ ⟨H 1 2,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 2).2.2)⟩ h614 h588 (by simpa only [he] using h930)
              exact hs
            have h941 : L 1 3 ∈ ([1] : List Nat) := by
              have he := r.odd 1 (by decide) (by decide) 3 (by decide) (by decide)
              have hs := step_274 ⟨A 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).1)⟩ ⟨L 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.1)⟩ ⟨H 1 2,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 2).2.2)⟩ h614 h588 (by simpa only [he] using h930)
              exact hs
            have h942 : A 1 4 ∈ ([2,3,7,8,12,13,17] : List Nat) := by
              have he := r.odd 1 (by decide) (by decide) 4 (by decide) (by decide)
              have hs := step_275 ⟨A 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).1)⟩ ⟨L 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.1)⟩ ⟨H 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.2)⟩ h650 h649 (by simpa only [he] using h932)
              exact hs
            have h943 : A 3 3 ∈ ([11] : List Nat) := by
              have he := r.odd 3 (by decide) (by decide) 3 (by decide) (by decide)
              have hs := step_276 ⟨A 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).1)⟩ ⟨L 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.1)⟩ ⟨H 3 2,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 2).2.2)⟩ h933 h515 (by simpa only [he] using h937)
              exact hs
            have h944 : L 3 3 ∈ ([0] : List Nat) := by
              have he := r.odd 3 (by decide) (by decide) 3 (by decide) (by decide)
              have hs := step_277 ⟨A 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).1)⟩ ⟨L 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.1)⟩ ⟨H 3 2,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 2).2.2)⟩ h933 h515 (by simpa only [he] using h937)
              exact hs
            have h945 : A 3 4 ∈ ([8,13] : List Nat) := by
              have he := r.odd 3 (by decide) (by decide) 4 (by decide) (by decide)
              have hs := step_278 ⟨A 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).1)⟩ ⟨L 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.1)⟩ ⟨H 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.2)⟩ h934 h616 (by simpa only [he] using h939)
              exact hs
            have h946 : A 0 4 ∈ ([16] : List Nat) := by
              have he := r.even 0 (by decide) (by decide) 3 (by decide) (by decide)
              have hs := step_279 ⟨A 0 3,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 3).1)⟩ ⟨L 0 3,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 3).2.1)⟩ ⟨A 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).1)⟩ ⟨H 0 3,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 3).2.2)⟩ h586 h612 h646 h587 (by simpa only [he] using h940)
              exact hs
            have h947 : A 1 4 ∈ ([12,13,17] : List Nat) := by
              have he := r.low 1 (by decide) 3 (by decide) (by decide)
              have hs := step_280 ⟨A 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).1)⟩ ⟨L 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.1)⟩ h942 (by simpa only [he] using h941)
              exact hs
            have h948 : A 0 5 ∈ ([4,5,6,14,15,16] : List Nat) := by
              have he := r.even 0 (by decide) (by decide) 4 (by decide) (by decide)
              have hs := step_281 ⟨A 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).1)⟩ ⟨L 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.1)⟩ ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨H 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.2)⟩ h946 h647 (by simpa only [he] using h947)
              exact hs
            have h949 : A 1 4 ∈ ([12,13] : List Nat) := by
              have he := r.even 0 (by decide) (by decide) 4 (by decide) (by decide)
              have hs := step_282 ⟨A 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).1)⟩ ⟨L 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.1)⟩ ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨H 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.2)⟩ h946 h647 (by simpa only [he] using h947)
              simpa only [he] using hs
            have h950 : H 1 4 ∈ ([1] : List Nat) := by
              have he := r.high 1 (by decide) 4 (by decide) (by decide)
              have hs := step_283 ⟨A 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).1)⟩ ⟨H 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.2)⟩ h949 h649
              simpa only [he] using hs
            have h951 : A 2 4 ∈ ([4,5,6] : List Nat) := by
              have he := r.odd 1 (by decide) (by decide) 4 (by decide) (by decide)
              have hs := step_284 ⟨A 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).1)⟩ ⟨L 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.1)⟩ ⟨H 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.2)⟩ h949 h649 (by simpa only [he] using h932)
              simpa only [he] using hs
            have h952 : A 2 4 ∈ ([5,6] : List Nat) := by
              have he := r.even 2 (by decide) (by decide) 3 (by decide) (by decide)
              have hs := step_285 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h930 h951 h931 (by simpa only [he] using h943)
              exact hs
            have h953 : A 3 4 ∈ ([8] : List Nat) := by
              have he := r.low 3 (by decide) 3 (by decide) (by decide)
              have hs := step_286 ⟨A 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).1)⟩ ⟨L 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.1)⟩ h945 (by simpa only [he] using h944)
              exact hs
            have h954 : A 2 5 ∈ ([0,1,2,3,10,11,12,13] : List Nat) := by
              have he := r.even 2 (by decide) (by decide) 4 (by decide) (by decide)
              have hs := step_287 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨H 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.2)⟩ h952 (by simpa only [he] using h953)
              exact hs
            have h956 : A 4 4 ∈ ([17,18] : List Nat) := by
              have he := r.odd 3 (by decide) (by decide) 4 (by decide) (by decide)
              have hs := step_160 ⟨A 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).1)⟩ ⟨L 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.1)⟩ ⟨H 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.2)⟩ h953 h616 (by simpa only [he] using h939)
              simpa only [he] using hs
            have h957 : A 1 5 ∈ ([4,5,6,7,8,9,10,11,12,13,14,15,16] : List Nat) := by
              have he := r.even 0 (by decide) (by decide) 5 (by decide) (by decide)
              have hs := step_288 ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨L 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.1)⟩ ⟨A 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).1)⟩ ⟨H 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.2)⟩ h948
              simpa only [he] using hs
            have h958 : A 1 5 ∈ ([4,5,6,9,10,11,14,15,16] : List Nat) := by
              have he := r.odd 1 (by decide) (by decide) 5 (by decide) (by decide)
              have hs := step_289 ⟨A 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).1)⟩ ⟨L 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).2.1)⟩ ⟨H 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.2)⟩ h957 h950 (by simpa only [he] using h954)
              exact hs
            have h959 : L 2 3 ∈ ([0] : List Nat) := by
              have he := r.low 2 (by decide) 3 (by decide) (by decide)
              have hs := step_290 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ h952
              simpa only [he] using hs
            have h960 : H 2 4 ∈ ([0] : List Nat) := by
              have he := r.high 2 (by decide) 4 (by decide) (by decide)
              have hs := step_291 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h952 h931
              simpa only [he] using hs
            have h961 : A 2 4 ∈ ([6] : List Nat) := by
              have he := r.even 2 (by decide) (by decide) 3 (by decide) (by decide)
              have hs := step_292 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h930 h959 h952 h931 (by simpa only [he] using h943)
              exact hs
            have h962 : A 2 5 ∈ ([1,2,11,12] : List Nat) := by
              have he := r.even 2 (by decide) (by decide) 4 (by decide) (by decide)
              have hs := step_293 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨H 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.2)⟩ h961 h954 h960 (by simpa only [he] using h953)
              exact hs
            have h963 : A 3 5 ∈ ([4,5,9,10] : List Nat) := by
              have he := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
              have hs := step_294 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h962 (by simpa only [he] using h763)
              simpa only [he] using hs
            have h964 : L 4 3 ∈ ([1] : List Nat) := by
              have he := r.low 4 (by decide) 3 (by decide) (by decide)
              have hs := step_161 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ h956
              simpa only [he] using hs
            have h965 : A 4 4 ∈ ([17] : List Nat) := by
              have he := r.even 4 (by decide) (by decide) 3 (by decide) (by decide)
              have hs := step_295 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨L 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.1)⟩ ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨H 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.2)⟩ h937 h964 h956 h938 (by simpa only [he] using h690)
              exact hs
            have h968 : A 1 5 ∈ ([5,10,15] : List Nat) := by
              have he := r.odd 1 (by decide) (by decide) 5 (by decide) (by decide)
              have hs := step_296 ⟨A 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).1)⟩ ⟨L 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).2.1)⟩ ⟨H 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.2)⟩ h958 h950 (by simpa only [he] using h962)
              exact hs
            have h969 : A 1 4 ∈ ([13] : List Nat) := by
              have he := r.odd 1 (by decide) (by decide) 4 (by decide) (by decide)
              have hs := step_297 ⟨A 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).1)⟩ ⟨L 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.1)⟩ ⟨H 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.2)⟩ h949 h649 (by simpa only [he] using h961)
              exact hs
            have h970 : L 1 4 ∈ ([0] : List Nat) := by
              have he := r.odd 1 (by decide) (by decide) 4 (by decide) (by decide)
              have hs := step_298 ⟨A 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).1)⟩ ⟨L 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.1)⟩ ⟨H 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.2)⟩ h949 h649 (by simpa only [he] using h961)
              exact hs
            have h971 : L 3 4 ∈ ([0] : List Nat) := by
              have he := r.odd 3 (by decide) (by decide) 4 (by decide) (by decide)
              have hs := step_166 ⟨A 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).1)⟩ ⟨L 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.1)⟩ ⟨H 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.2)⟩ h953 h616 (by simpa only [he] using h965)
              exact hs
            have h972 : A 1 5 ∈ ([5] : List Nat) := by
              have he := r.low 1 (by decide) 4 (by decide) (by decide)
              have hs := step_299 ⟨A 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).1)⟩ ⟨L 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).2.1)⟩ h968 (by simpa only [he] using h970)
              exact hs
            have h973 : H 1 5 ∈ ([0] : List Nat) := by
              have he := r.high 1 (by decide) 5 (by decide) (by decide)
              have hs := step_039 ⟨A 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).1)⟩ ⟨H 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.2)⟩ h972 h950
              simpa only [he] using hs
            have h974 : A 2 5 ∈ ([11,12] : List Nat) := by
              have he := r.odd 1 (by decide) (by decide) 5 (by decide) (by decide)
              have hs := step_300 ⟨A 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).1)⟩ ⟨L 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).2.1)⟩ ⟨H 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.2)⟩ h972 h950 (by simpa only [he] using h962)
              simpa only [he] using hs
            have h975 : A 0 5 ∈ ([5,6,15,16] : List Nat) := by
              have he := r.even 0 (by decide) (by decide) 4 (by decide) (by decide)
              have hs := step_301 ⟨A 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).1)⟩ ⟨L 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.1)⟩ ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨H 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.2)⟩ h946 h948 h647 (by simpa only [he] using h969)
              exact hs
            have h976 : A 3 5 ∈ ([4,5,9] : List Nat) := by
              have he := r.low 3 (by decide) 4 (by decide) (by decide)
              have hs := step_302 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ h963 (by simpa only [he] using h971)
              exact hs
            have h977 : A 0 5 ∈ ([5,15] : List Nat) := by
              have he := r.even 0 (by decide) (by decide) 5 (by decide) (by decide)
              have hs := step_303 ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨L 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.1)⟩ ⟨A 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).1)⟩ ⟨H 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.2)⟩ h975 (by simpa only [he] using h972)
              exact hs
            have h978 : L 0 5 ∈ ([0] : List Nat) := by
              have he := r.even 0 (by decide) (by decide) 5 (by decide) (by decide)
              have hs := step_304 ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨L 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.1)⟩ ⟨A 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).1)⟩ ⟨H 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.2)⟩ h975 (by simpa only [he] using h972)
              exact hs
            have h979 : A 0 6 ∈ ([0,9,10] : List Nat) := by
              have he := r.even 0 (by decide) (by decide) 5 (by decide) (by decide)
              have hs := step_305 ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨L 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.1)⟩ ⟨A 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).1)⟩ ⟨H 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.2)⟩ h975 (by simpa only [he] using h972)
              exact hs
            have h980 : L 2 4 ∈ ([1] : List Nat) := by
              have he := r.low 2 (by decide) 4 (by decide) (by decide)
              have hs := step_105 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ h974
              simpa only [he] using hs
            have h981 : A 2 5 ∈ ([11] : List Nat) := by
              have he := r.even 2 (by decide) (by decide) 4 (by decide) (by decide)
              have hs := step_306 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨H 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.2)⟩ h961 h980 h974 h960 (by simpa only [he] using h953)
              exact hs
            have h982 : H 2 5 ∈ ([1] : List Nat) := by
              have he := r.high 2 (by decide) 5 (by decide) (by decide)
              have hs := step_079 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨H 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.2)⟩ h981 h960
              simpa only [he] using hs
            have h983 : A 2 6 ∈ ([1,2,3,6,7,11,12,13,16,17] : List Nat) := by
              have he := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
              have hs := step_307 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h981 h982 (by simpa only [he] using h976)
              exact hs
            have h984 : L 0 4 ∈ ([1] : List Nat) := by
              have he := r.even 0 (by decide) (by decide) 4 (by decide) (by decide)
              have hs := step_308 ⟨A 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).1)⟩ ⟨L 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.1)⟩ ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨H 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.2)⟩ h946 h977 h647 (by simpa only [he] using h969)
              exact hs
            have h987 : A 0 6 ∈ ([0,9] : List Nat) := by
              have he := r.low 0 (by decide) 5 (by decide) (by decide)
              have hs := step_309 ⟨A 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).1)⟩ ⟨L 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).2.1)⟩ h979 (by simpa only [he] using h978)
              exact hs
            have h988 : L 1 5 ∈ ([0] : List Nat) := by
              have he := r.odd 1 (by decide) (by decide) 5 (by decide) (by decide)
              have hs := step_128 ⟨A 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).1)⟩ ⟨L 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).2.1)⟩ ⟨H 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.2)⟩ h972 h950 (by simpa only [he] using h981)
              exact hs
            have h989 : A 1 6 ∈ ([0,1,3,5,6,8,10,11,13,15,16,18] : List Nat) := by
              have he := r.odd 1 (by decide) (by decide) 6 (by decide) (by decide)
              have hs := step_310 ⟨A 1 6,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 6).1)⟩ ⟨L 1 6,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 6).2.1)⟩ ⟨H 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).2.2)⟩ h973 (by simpa only [he] using h983)
              exact hs
            have h991 : A 0 5 ∈ ([15] : List Nat) := by
              have he := r.low 0 (by decide) 4 (by decide) (by decide)
              have hs := step_311 ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨L 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.1)⟩ h977 h978 (by simpa only [he] using h984)
              exact hs
            have h994 : A 1 6 ∈ ([0,1,3,5,6,8] : List Nat) := by
              have he := r.low 1 (by decide) 5 (by decide) (by decide)
              have hs := step_150 ⟨A 1 6,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 6).1)⟩ ⟨L 1 6,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 6).2.1)⟩ h989 (by simpa only [he] using h988)
              exact hs
            have h996 : H 0 5 ∈ ([1] : List Nat) := by
              have he := r.high 0 (by decide) 5 (by decide) (by decide)
              have hs := step_312 ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨H 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.2)⟩ h991 h647
              simpa only [he] using hs
            have h998 : A 0 6 ∈ ([9] : List Nat) := by
              have he := r.even 0 (by decide) (by decide) 5 (by decide) (by decide)
              have hs := step_313 ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨L 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.1)⟩ ⟨A 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).1)⟩ ⟨H 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.2)⟩ h991 h978 h987 h996 (by simpa only [he] using h972)
              exact hs
            have h999 : H 0 6 ∈ ([1] : List Nat) := by
              have he := r.high 0 (by decide) 6 (by decide) (by decide)
              have hs := step_025 ⟨A 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).1)⟩ ⟨H 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.2)⟩ h998 h996
              simpa only [he] using hs
            have h1000 : L 0 6 ∈ ([0] : List Nat) := by
              have he := r.low 0 (by decide) 5 (by decide) (by decide)
              have hs := step_056 ⟨A 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).1)⟩ ⟨L 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).2.1)⟩ h998 (by simpa only [he] using h978)
              exact hs
            have h1001 : False := by
              have he := r.even 0 (by decide) (by decide) 6 (by decide) (by decide)
              have hs := step_314 ⟨A 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).1)⟩ ⟨L 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).2.1)⟩ ⟨A 0 7,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 7).1)⟩ ⟨H 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).2.2)⟩ h998 h1000 h999 (by simpa only [he] using h994)
              exact hs
            exact h1001
        ·
          have h1002 : A 5 5 ∈ ([6] : List Nat) := by simpa using hc4
          have cases14 : L 2 2=0 ∨ L 2 2=1 := by
            simpa only [List.mem_cons,List.not_mem_nil,or_false] using h71
          rcases cases14 with hc14 | hc14
          ·
            have h1016 : L 2 2 ∈ ([0] : List Nat) := by simpa using hc14
            have h1017 : A 2 3 ∈ ([4,5] : List Nat) := by
              have he := r.low 2 (by decide) 2 (by decide) (by decide)
              have hs := step_191 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ h591 (by simpa only [he] using h1016)
              exact hs
            have h1018 : A 2 3 ∈ ([5] : List Nat) := by
              have he := r.even 2 (by decide) (by decide) 2 (by decide) (by decide)
              have hs := step_192 ⟨A 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).1)⟩ ⟨L 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).2.1)⟩ ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨H 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).2.2)⟩ h510 h1016 h1017 h511 (by simpa only [he] using h567)
              exact hs
            have h1019 : H 2 3 ∈ ([0] : List Nat) := by
              have he := r.high 2 (by decide) 3 (by decide) (by decide)
              have hs := step_193 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨H 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).2.2)⟩ h1018 h511
              simpa only [he] using hs
            have h1020 : A 2 4 ∈ ([4,5,6,9,14,15,16] : List Nat) := by
              have he := r.even 2 (by decide) (by decide) 3 (by decide) (by decide)
              have hs := step_194 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h1018 h651 h1019 (by simpa only [he] using h617)
              exact hs
            have cases15 : L 4 2=0 ∨ L 4 2=1 := by
              simpa only [List.mem_cons,List.not_mem_nil,or_false] using h129
            rcases cases15 with hc15 | hc15
            ·
              have h1028 : L 4 2 ∈ ([0] : List Nat) := by simpa using hc15
              have cases16 : L 12 2=0 ∨ L 12 2=1 := by
                simpa only [List.mem_cons,List.not_mem_nil,or_false] using h361
              rcases cases16 with hc16 | hc16
              ·
                have h1066 : L 12 2 ∈ ([0] : List Nat) := by simpa using hc16
                have h1067 : A 12 3 ∈ ([3,4] : List Nat) := by
                  have he := r.low 12 (by decide) 2 (by decide) (by decide)
                  have hs := step_195 ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨L 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.1)⟩ h606 (by simpa only [he] using h1066)
                  exact hs
                have h1068 : A 12 3 ∈ ([4] : List Nat) := by
                  have he := r.even 12 (by decide) (by decide) 2 (by decide) (by decide)
                  have hs := step_196 ⟨A 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).1)⟩ ⟨L 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.1)⟩ ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨H 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.2)⟩ h545 h1066 h1067 h546 (by simpa only [he] using h580)
                  exact hs
                have h1069 : H 12 3 ∈ ([0] : List Nat) := by
                  have he := r.high 12 (by decide) 3 (by decide) (by decide)
                  have hs := step_174 ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨H 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.2)⟩ h1068 h546
                  simpa only [he] using hs
                have h1070 : A 12 4 ∈ ([1,2,11,12] : List Nat) := by
                  have he := r.even 12 (by decide) (by decide) 3 (by decide) (by decide)
                  have hs := step_197 ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨L 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.1)⟩ ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨H 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.2)⟩ h1068 h665 h1069 (by simpa only [he] using h637)
                  exact hs
                have h1071 : A 11 3 ∈ ([2] : List Nat) := by
                  have he := r.odd 11 (by decide) (by decide) 3 (by decide) (by decide)
                  have hs := step_198 ⟨A 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).1)⟩ ⟨L 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.1)⟩ ⟨H 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.2)⟩ h634 h542 (by simpa only [he] using h1068)
                  exact hs
                have h1072 : L 11 3 ∈ ([0] : List Nat) := by
                  have he := r.odd 11 (by decide) (by decide) 3 (by decide) (by decide)
                  have hs := step_199 ⟨A 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).1)⟩ ⟨L 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.1)⟩ ⟨H 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.2)⟩ h634 h542 (by simpa only [he] using h1068)
                  exact hs
                have h1073 : A 10 4 ∈ ([9,10] : List Nat) := by
                  have he := r.even 10 (by decide) (by decide) 3 (by decide) (by decide)
                  have hs := step_200 ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨L 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.1)⟩ ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨H 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.2)⟩ h632 h682 h663 (by simpa only [he] using h1071)
                  exact hs
                have h1074 : A 11 4 ∈ ([0,1,5,6] : List Nat) := by
                  have he := r.low 11 (by decide) 3 (by decide) (by decide)
                  have hs := step_201 ⟨A 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).1)⟩ ⟨L 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).2.1)⟩ h684 (by simpa only [he] using h1072)
                  exact hs
                have h1075 : A 9 4 ∈ ([4,5,9] : List Nat) := by
                  have he := r.odd 9 (by decide) (by decide) 4 (by decide) (by decide)
                  have hs := step_202 ⟨A 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).1)⟩ ⟨L 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).2.1)⟩ ⟨H 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.2)⟩ h681 h661 (by simpa only [he] using h1073)
                  exact hs
                have h1076 : A 10 5 ∈ ([0,3,4,5,9,10,13,14,15] : List Nat) := by
                  have he := r.even 10 (by decide) (by decide) 4 (by decide) (by decide)
                  have hs := step_203 ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨L 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.1)⟩ ⟨A 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).1)⟩ ⟨H 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.2)⟩ h1073 h683 (by simpa only [he] using h1074)
                  exact hs
                have h1078 : A 8 5 ∈ ([0,1,5] : List Nat) := by
                  have he := r.even 8 (by decide) (by decide) 4 (by decide) (by decide)
                  have hs := step_204 ⟨A 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).1)⟩ ⟨L 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.1)⟩ ⟨A 8 5,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 5).1)⟩ ⟨H 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.2)⟩ h736 h752 h753 h737 (by simpa only [he] using h1075)
                  exact hs
                have h1079 : A 9 5 ∈ ([0,1,2,4,5,6,7,9,10,11,12,14,15] : List Nat) := by
                  have he := r.odd 9 (by decide) (by decide) 5 (by decide) (by decide)
                  have hs := step_205 ⟨A 9 5,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 5).1)⟩ ⟨L 9 5,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 5).2.1)⟩ ⟨H 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).2.2)⟩ h739 h680 (by simpa only [he] using h1076)
                  exact hs
                have cases17 : A 10 4=9 ∨ A 10 4=10 := by
                  simpa only [List.mem_cons,List.not_mem_nil,or_false] using h1073
                rcases cases17 with hc17 | hc17
                ·
                  have h1081 : A 10 4 ∈ ([9] : List Nat) := by simpa using hc17
                  have h1082 : A 9 4 ∈ ([4,9] : List Nat) := by
                    have he := r.odd 9 (by decide) (by decide) 4 (by decide) (by decide)
                    have hs := step_206 ⟨A 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).1)⟩ ⟨L 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).2.1)⟩ ⟨H 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.2)⟩ h1075 h661 (by simpa only [he] using h1081)
                    exact hs
                  have h1083 : L 9 4 ∈ ([1] : List Nat) := by
                    have he := r.odd 9 (by decide) (by decide) 4 (by decide) (by decide)
                    have hs := step_207 ⟨A 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).1)⟩ ⟨L 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).2.1)⟩ ⟨H 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.2)⟩ h1075 h661 (by simpa only [he] using h1081)
                    exact hs
                  have h1085 : L 10 4 ∈ ([1] : List Nat) := by
                    have he := r.even 10 (by decide) (by decide) 4 (by decide) (by decide)
                    have hs := step_208 ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨L 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.1)⟩ ⟨A 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).1)⟩ ⟨H 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.2)⟩ h1081 h1076 h683 (by simpa only [he] using h1074)
                    exact hs
                  have h1086 : A 10 5 ∈ ([0,4,5,9,10,14,15] : List Nat) := by
                    have he := r.even 10 (by decide) (by decide) 4 (by decide) (by decide)
                    have hs := step_209 ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨L 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.1)⟩ ⟨A 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).1)⟩ ⟨H 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.2)⟩ h1081 h1076 h683 (by simpa only [he] using h1074)
                    exact hs
                  have h1087 : A 8 5 ∈ ([0,5] : List Nat) := by
                    have he := r.even 8 (by decide) (by decide) 4 (by decide) (by decide)
                    have hs := step_210 ⟨A 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).1)⟩ ⟨L 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.1)⟩ ⟨A 8 5,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 5).1)⟩ ⟨H 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.2)⟩ h736 h752 h1078 h737 (by simpa only [he] using h1082)
                    exact hs
                  have h1088 : A 9 4 ∈ ([4] : List Nat) := by
                    have he := r.low 9 (by decide) 3 (by decide) (by decide)
                    have hs := step_211 ⟨A 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).1)⟩ ⟨L 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).2.1)⟩ h1082 h1083 (by simpa only [he] using h662)
                    exact hs
                  have h1089 : A 9 5 ∈ ([9,10,11,12,14,15] : List Nat) := by
                    have he := r.low 9 (by decide) 4 (by decide) (by decide)
                    have hs := step_212 ⟨A 9 5,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 5).1)⟩ ⟨L 9 5,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 5).2.1)⟩ h1079 (by simpa only [he] using h1083)
                    exact hs
                  have h1090 : A 10 5 ∈ ([9,10,14,15] : List Nat) := by
                    have he := r.low 10 (by decide) 4 (by decide) (by decide)
                    have hs := step_213 ⟨A 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).1)⟩ ⟨L 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).2.1)⟩ h1086 (by simpa only [he] using h1085)
                    exact hs
                  have h1091 : A 9 5 ∈ ([9,14,15] : List Nat) := by
                    have he := r.odd 9 (by decide) (by decide) 5 (by decide) (by decide)
                    have hs := step_214 ⟨A 9 5,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 5).1)⟩ ⟨L 9 5,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 5).2.1)⟩ ⟨H 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).2.2)⟩ h1089 h680 (by simpa only [he] using h1090)
                    exact hs
                  have h1092 : A 10 5 ∈ ([9,10] : List Nat) := by
                    have he := r.odd 9 (by decide) (by decide) 5 (by decide) (by decide)
                    have hs := step_215 ⟨A 9 5,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 5).1)⟩ ⟨L 9 5,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 5).2.1)⟩ ⟨H 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).2.2)⟩ h1089 h680 (by simpa only [he] using h1090)
                    simpa only [he] using hs
                  have h1094 : A 8 5 ∈ ([0] : List Nat) := by
                    have he := r.even 8 (by decide) (by decide) 4 (by decide) (by decide)
                    have hs := step_216 ⟨A 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).1)⟩ ⟨L 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.1)⟩ ⟨A 8 5,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 5).1)⟩ ⟨H 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.2)⟩ h736 h752 h1087 h737 (by simpa only [he] using h1088)
                    exact hs
                  have h1096 : A 9 5 ∈ ([9] : List Nat) := by
                    have he := r.even 8 (by decide) (by decide) 5 (by decide) (by decide)
                    have hs := step_217 ⟨A 8 5,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 5).1)⟩ ⟨L 8 5,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 5).2.1)⟩ ⟨A 8 6,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 6).1)⟩ ⟨H 8 5,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 5).2.2)⟩ h1094 h754 (by simpa only [he] using h1091)
                    simpa only [he] using hs
                  have h1097 : L 9 5 ∈ ([1] : List Nat) := by
                    have he := r.low 9 (by decide) 4 (by decide) (by decide)
                    have hs := step_086 ⟨A 9 5,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 5).1)⟩ ⟨L 9 5,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 5).2.1)⟩ h1096 (by simpa only [he] using h1083)
                    exact hs
                  have h1100 : A 10 5 ∈ ([9] : List Nat) := by
                    have he := r.odd 9 (by decide) (by decide) 5 (by decide) (by decide)
                    have hs := step_218 ⟨A 9 5,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 5).1)⟩ ⟨L 9 5,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 5).2.1)⟩ ⟨H 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).2.2)⟩ h1096 h1097 h680 (by simpa only [he] using h1092)
                    simpa only [he] using hs
                  have h1101 : A 11 4 ∈ ([0] : List Nat) := by
                    have he := r.even 10 (by decide) (by decide) 4 (by decide) (by decide)
                    have hs := step_219 ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨L 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.1)⟩ ⟨A 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).1)⟩ ⟨H 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.2)⟩ h1081 h1085 h1100 h683 (by simpa only [he] using h1074)
                    simpa only [he] using hs
                  have h1110 : A 12 4 ∈ ([1] : List Nat) := by
                    have he := r.odd 11 (by decide) (by decide) 4 (by decide) (by decide)
                    have hs := step_220 ⟨A 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).1)⟩ ⟨L 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).2.1)⟩ ⟨H 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.2)⟩ h1101 h633 (by simpa only [he] using h1070)
                    simpa only [he] using hs
                  have h1123 : L 12 3 ∈ ([0] : List Nat) := by
                    have he := r.low 12 (by decide) 3 (by decide) (by decide)
                    have hs := step_221 ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨L 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).2.1)⟩ h1110
                    simpa only [he] using hs
                  have h1124 : False := by
                    have he := r.even 12 (by decide) (by decide) 3 (by decide) (by decide)
                    have hs := step_222 ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨L 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.1)⟩ ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨H 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.2)⟩ h1068 h1123 h1110 h1069 (by simpa only [he] using h637)
                    exact hs
                  exact h1124
                ·
                  have h1125 : A 10 4 ∈ ([10] : List Nat) := by simpa using hc17
                  have h1128 : L 10 3 ∈ ([1] : List Nat) := by
                    have he := r.low 10 (by decide) 3 (by decide) (by decide)
                    have hs := step_223 ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨L 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.1)⟩ h1125
                    simpa only [he] using hs
                  have h1129 : False := by
                    have he := r.even 10 (by decide) (by decide) 3 (by decide) (by decide)
                    have hs := step_224 ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨L 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.1)⟩ ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨H 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.2)⟩ h632 h1128 h1125 h663 (by simpa only [he] using h1071)
                    exact hs
                  exact h1129
              ·
                have h1130 : L 12 2 ∈ ([1] : List Nat) := by simpa using hc16
                have h1131 : A 12 3 ∈ ([13,14] : List Nat) := by
                  have he := r.low 12 (by decide) 2 (by decide) (by decide)
                  have hs := step_225 ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨L 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.1)⟩ h606 (by simpa only [he] using h1130)
                  exact hs
                have h1132 : A 12 3 ∈ ([13] : List Nat) := by
                  have he := r.even 12 (by decide) (by decide) 2 (by decide) (by decide)
                  have hs := step_226 ⟨A 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).1)⟩ ⟨L 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.1)⟩ ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨H 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.2)⟩ h545 h1130 h1131 h546 (by simpa only [he] using h580)
                  exact hs
                have h1133 : H 12 3 ∈ ([1] : List Nat) := by
                  have he := r.high 12 (by decide) 3 (by decide) (by decide)
                  have hs := step_227 ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨H 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.2)⟩ h1132 h546
                  simpa only [he] using hs
                have h1134 : A 12 4 ∈ ([1,2,11,12] : List Nat) := by
                  have he := r.even 12 (by decide) (by decide) 3 (by decide) (by decide)
                  have hs := step_228 ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨L 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.1)⟩ ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨H 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.2)⟩ h1132 h665 h1133 (by simpa only [he] using h637)
                  exact hs
                have h1135 : A 11 3 ∈ ([6] : List Nat) := by
                  have he := r.odd 11 (by decide) (by decide) 3 (by decide) (by decide)
                  have hs := step_229 ⟨A 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).1)⟩ ⟨L 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.1)⟩ ⟨H 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.2)⟩ h634 h542 (by simpa only [he] using h1132)
                  exact hs
                have h1136 : L 11 3 ∈ ([1] : List Nat) := by
                  have he := r.odd 11 (by decide) (by decide) 3 (by decide) (by decide)
                  have hs := step_230 ⟨A 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).1)⟩ ⟨L 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.1)⟩ ⟨H 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.2)⟩ h634 h542 (by simpa only [he] using h1132)
                  exact hs
                have h1137 : A 10 4 ∈ ([13,14] : List Nat) := by
                  have he := r.even 10 (by decide) (by decide) 3 (by decide) (by decide)
                  have hs := step_231 ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨L 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.1)⟩ ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨H 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.2)⟩ h632 h682 h663 (by simpa only [he] using h1135)
                  exact hs
                have h1138 : A 11 4 ∈ ([10,11,15,16] : List Nat) := by
                  have he := r.low 11 (by decide) 3 (by decide) (by decide)
                  have hs := step_232 ⟨A 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).1)⟩ ⟨L 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).2.1)⟩ h684 (by simpa only [he] using h1136)
                  exact hs
                have h1139 : A 9 4 ∈ ([6,7] : List Nat) := by
                  have he := r.odd 9 (by decide) (by decide) 4 (by decide) (by decide)
                  have hs := step_233 ⟨A 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).1)⟩ ⟨L 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).2.1)⟩ ⟨H 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.2)⟩ h681 h661 (by simpa only [he] using h1137)
                  exact hs
                have h1140 : L 10 3 ∈ ([1] : List Nat) := by
                  have he := r.low 10 (by decide) 3 (by decide) (by decide)
                  have hs := step_234 ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨L 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.1)⟩ h1137
                  simpa only [he] using hs
                have h1141 : A 10 4 ∈ ([13] : List Nat) := by
                  have he := r.even 10 (by decide) (by decide) 3 (by decide) (by decide)
                  have hs := step_235 ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨L 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.1)⟩ ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨H 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.2)⟩ h632 h1140 h1137 h663 (by simpa only [he] using h1135)
                  exact hs
                have h1142 : A 10 5 ∈ ([5,6,7,15,16,17] : List Nat) := by
                  have he := r.even 10 (by decide) (by decide) 4 (by decide) (by decide)
                  have hs := step_236 ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨L 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.1)⟩ ⟨A 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).1)⟩ ⟨H 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.2)⟩ h1141 h683 (by simpa only [he] using h1138)
                  exact hs
                have h1143 : A 11 4 ∈ ([10,11] : List Nat) := by
                  have he := r.even 10 (by decide) (by decide) 4 (by decide) (by decide)
                  have hs := step_237 ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨L 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.1)⟩ ⟨A 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).1)⟩ ⟨H 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.2)⟩ h1141 h683 (by simpa only [he] using h1138)
                  simpa only [he] using hs
                have h1145 : A 12 4 ∈ ([1,2] : List Nat) := by
                  have he := r.odd 11 (by decide) (by decide) 4 (by decide) (by decide)
                  have hs := step_238 ⟨A 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).1)⟩ ⟨L 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).2.1)⟩ ⟨H 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.2)⟩ h1143 h633 (by simpa only [he] using h1134)
                  simpa only [he] using hs
                have h1146 : A 8 5 ∈ ([2,3] : List Nat) := by
                  have he := r.even 8 (by decide) (by decide) 4 (by decide) (by decide)
                  have hs := step_239 ⟨A 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).1)⟩ ⟨L 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.1)⟩ ⟨A 8 5,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 5).1)⟩ ⟨H 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.2)⟩ h736 h752 h753 h737 (by simpa only [he] using h1139)
                  exact hs
                have h1147 : A 9 4 ∈ ([6] : List Nat) := by
                  have he := r.odd 9 (by decide) (by decide) 4 (by decide) (by decide)
                  have hs := step_240 ⟨A 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).1)⟩ ⟨L 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).2.1)⟩ ⟨H 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.2)⟩ h1139 h661 (by simpa only [he] using h1141)
                  exact hs
                have h1148 : L 9 4 ∈ ([1] : List Nat) := by
                  have he := r.odd 9 (by decide) (by decide) 4 (by decide) (by decide)
                  have hs := step_241 ⟨A 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).1)⟩ ⟨L 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).2.1)⟩ ⟨H 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.2)⟩ h1139 h661 (by simpa only [he] using h1141)
                  exact hs
                have h1149 : A 9 5 ∈ ([2,3,7,8,12,13] : List Nat) := by
                  have he := r.odd 9 (by decide) (by decide) 5 (by decide) (by decide)
                  have hs := step_242 ⟨A 9 5,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 5).1)⟩ ⟨L 9 5,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 5).2.1)⟩ ⟨H 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).2.2)⟩ h739 h680 (by simpa only [he] using h1142)
                  exact hs
                have h1151 : L 12 3 ∈ ([0] : List Nat) := by
                  have he := r.low 12 (by decide) 3 (by decide) (by decide)
                  have hs := step_243 ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨L 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).2.1)⟩ h1145
                  simpa only [he] using hs
                have h1152 : A 12 4 ∈ ([2] : List Nat) := by
                  have he := r.even 12 (by decide) (by decide) 3 (by decide) (by decide)
                  have hs := step_244 ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨L 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.1)⟩ ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨H 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.2)⟩ h1132 h1151 h1145 h1133 (by simpa only [he] using h637)
                  exact hs
                have h1156 : A 8 5 ∈ ([2] : List Nat) := by
                  have he := r.even 8 (by decide) (by decide) 4 (by decide) (by decide)
                  have hs := step_245 ⟨A 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).1)⟩ ⟨L 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.1)⟩ ⟨A 8 5,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 5).1)⟩ ⟨H 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.2)⟩ h736 h752 h1146 h737 (by simpa only [he] using h1147)
                  exact hs
                have h1158 : A 9 5 ∈ ([2,3,7,8,12] : List Nat) := by
                  have he := r.even 8 (by decide) (by decide) 5 (by decide) (by decide)
                  have hs := step_246 ⟨A 8 5,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 5).1)⟩ ⟨L 8 5,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 5).2.1)⟩ ⟨A 8 6,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 6).1)⟩ ⟨H 8 5,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 5).2.2)⟩ h1156 h754 (by simpa only [he] using h1149)
                  simpa only [he] using hs
                have h1159 : A 9 5 ∈ ([12] : List Nat) := by
                  have he := r.low 9 (by decide) 4 (by decide) (by decide)
                  have hs := step_247 ⟨A 9 5,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 5).1)⟩ ⟨L 9 5,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 5).2.1)⟩ h1158 (by simpa only [he] using h1148)
                  exact hs
                have h1162 : A 10 5 ∈ ([5] : List Nat) := by
                  have he := r.odd 9 (by decide) (by decide) 5 (by decide) (by decide)
                  have hs := step_248 ⟨A 9 5,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 5).1)⟩ ⟨L 9 5,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 5).2.1)⟩ ⟨H 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).2.2)⟩ h1159 h680 (by simpa only [he] using h1142)
                  simpa only [he] using hs
                have h1164 : A 11 4 ∈ ([11] : List Nat) := by
                  have he := r.odd 11 (by decide) (by decide) 4 (by decide) (by decide)
                  have hs := step_249 ⟨A 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).1)⟩ ⟨L 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).2.1)⟩ ⟨H 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.2)⟩ h1143 h633 (by simpa only [he] using h1152)
                  exact hs
                have h1175 : L 10 4 ∈ ([0] : List Nat) := by
                  have he := r.low 10 (by decide) 4 (by decide) (by decide)
                  have hs := step_250 ⟨A 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).1)⟩ ⟨L 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).2.1)⟩ h1162
                  simpa only [he] using hs
                have h1176 : False := by
                  have he := r.even 10 (by decide) (by decide) 4 (by decide) (by decide)
                  have hs := step_251 ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨L 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.1)⟩ ⟨A 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).1)⟩ ⟨H 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.2)⟩ h1141 h1175 h1162 h683 (by simpa only [he] using h1164)
                  exact hs
                exact h1176
            ·
              have h1177 : L 4 2 ∈ ([1] : List Nat) := by simpa using hc15
              have h1178 : A 4 3 ∈ ([12] : List Nat) := by
                have he := r.low 4 (by decide) 2 (by decide) (by decide)
                have hs := step_252 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨L 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.1)⟩ h618 (by simpa only [he] using h1177)
                exact hs
              have h1179 : H 4 3 ∈ ([1] : List Nat) := by
                have he := r.high 4 (by decide) 3 (by decide) (by decide)
                have hs := step_069 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨H 4 2,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 2).2.2)⟩ h1178 h519
                simpa only [he] using hs
              have h1180 : A 4 4 ∈ ([7,8,17,18] : List Nat) := by
                have he := r.even 4 (by decide) (by decide) 3 (by decide) (by decide)
                have hs := step_253 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨L 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.1)⟩ ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨H 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.2)⟩ h1178 h746 h1179 (by simpa only [he] using h690)
                exact hs
              have h1186 : A 3 3 ∈ ([15] : List Nat) := by
                have he := r.odd 3 (by decide) (by decide) 3 (by decide) (by decide)
                have hs := step_254 ⟨A 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).1)⟩ ⟨L 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.1)⟩ ⟨H 3 2,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 2).2.2)⟩ h617 h515 (by simpa only [he] using h1178)
                exact hs
              have h1187 : L 3 3 ∈ ([1] : List Nat) := by
                have he := r.odd 3 (by decide) (by decide) 3 (by decide) (by decide)
                have hs := step_255 ⟨A 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).1)⟩ ⟨L 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.1)⟩ ⟨H 3 2,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 2).2.2)⟩ h617 h515 (by simpa only [he] using h1178)
                exact hs
              have h1188 : A 3 4 ∈ ([3,8,13,18] : List Nat) := by
                have he := r.odd 3 (by decide) (by decide) 4 (by decide) (by decide)
                have hs := step_256 ⟨A 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).1)⟩ ⟨L 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.1)⟩ ⟨H 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.2)⟩ h750 h616 (by simpa only [he] using h1180)
                exact hs
              have h1191 : L 2 3 ∈ ([1] : List Nat) := by
                have he := r.even 2 (by decide) (by decide) 3 (by decide) (by decide)
                have hs := step_257 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h1018 h1020 h1019 (by simpa only [he] using h1186)
                exact hs
              have h1192 : A 2 4 ∈ ([9] : List Nat) := by
                have he := r.even 2 (by decide) (by decide) 3 (by decide) (by decide)
                have hs := step_258 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h1018 h1020 h1019 (by simpa only [he] using h1186)
                exact hs
              have h1193 : A 3 4 ∈ ([13,18] : List Nat) := by
                have he := r.low 3 (by decide) 3 (by decide) (by decide)
                have hs := step_259 ⟨A 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).1)⟩ ⟨L 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.1)⟩ h1188 (by simpa only [he] using h1187)
                exact hs
              have h1194 : L 2 4 ∈ ([0] : List Nat) := by
                have he := r.even 2 (by decide) (by decide) 4 (by decide) (by decide)
                have hs := step_260 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨H 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.2)⟩ h1192 (by simpa only [he] using h1193)
                exact hs
              have h1197 : False := by
                have he := r.low 2 (by decide) 3 (by decide) (by decide)
                have hs := step_261 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ h1192 h1194 (by simpa only [he] using h1191)
                exact hs
              exact h1197
          ·
            have h1198 : L 2 2 ∈ ([1] : List Nat) := by simpa using hc14
            have h1199 : A 2 3 ∈ ([14,15] : List Nat) := by
              have he := r.low 2 (by decide) 2 (by decide) (by decide)
              have hs := step_262 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ h591 (by simpa only [he] using h1198)
              exact hs
            have h1200 : A 2 3 ∈ ([14] : List Nat) := by
              have he := r.even 2 (by decide) (by decide) 2 (by decide) (by decide)
              have hs := step_263 ⟨A 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).1)⟩ ⟨L 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).2.1)⟩ ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨H 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).2.2)⟩ h510 h1198 h1199 h511 (by simpa only [he] using h567)
              exact hs
            have h1201 : H 2 3 ∈ ([1] : List Nat) := by
              have he := r.high 2 (by decide) 3 (by decide) (by decide)
              have hs := step_264 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨H 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).2.2)⟩ h1200 h511
              simpa only [he] using hs
            have h1202 : A 2 4 ∈ ([4,5,6,14,15,16] : List Nat) := by
              have he := r.even 2 (by decide) (by decide) 3 (by decide) (by decide)
              have hs := step_265 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h1200 h651 h1201 (by simpa only [he] using h617)
              exact hs
            have h1203 : A 3 3 ∈ ([10,11] : List Nat) := by
              have he := r.even 2 (by decide) (by decide) 3 (by decide) (by decide)
              have hs := step_266 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h1200 h651 h1201 (by simpa only [he] using h617)
              simpa only [he] using hs
            have h1204 : A 3 4 ∈ ([7,8,12,13] : List Nat) := by
              have he := r.even 2 (by decide) (by decide) 4 (by decide) (by decide)
              have hs := step_267 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨H 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.2)⟩ h1202 (by simpa only [he] using h750)
              simpa only [he] using hs
            have h1205 : A 4 3 ∈ ([2,3] : List Nat) := by
              have he := r.odd 3 (by decide) (by decide) 3 (by decide) (by decide)
              have hs := step_268 ⟨A 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).1)⟩ ⟨L 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.1)⟩ ⟨H 3 2,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 2).2.2)⟩ h1203 h515 (by simpa only [he] using h618)
              simpa only [he] using hs
            have h1206 : L 4 2 ∈ ([0] : List Nat) := by
              have he := r.low 4 (by decide) 2 (by decide) (by decide)
              have hs := step_269 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨L 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.1)⟩ h1205
              simpa only [he] using hs
            have h1207 : A 4 3 ∈ ([3] : List Nat) := by
              have he := r.even 4 (by decide) (by decide) 2 (by decide) (by decide)
              have hs := step_270 ⟨A 4 2,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 2).1)⟩ ⟨L 4 2,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 2).2.1)⟩ ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨H 4 2,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 2).2.2)⟩ h518 h1206 h1205 h519 (by simpa only [he] using h569)
              exact hs
            have h1208 : H 4 3 ∈ ([0] : List Nat) := by
              have he := r.high 4 (by decide) 3 (by decide) (by decide)
              have hs := step_271 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨H 4 2,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 2).2.2)⟩ h1207 h519
              simpa only [he] using hs
            have h1209 : A 4 4 ∈ ([7,8,17,18] : List Nat) := by
              have he := r.even 4 (by decide) (by decide) 3 (by decide) (by decide)
              have hs := step_272 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨L 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.1)⟩ ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨H 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.2)⟩ h1207 h746 h1208 (by simpa only [he] using h690)
              exact hs
            have h1210 : A 4 5 ∈ ([0,1,9,10,11] : List Nat) := by
              have he := r.even 4 (by decide) (by decide) 4 (by decide) (by decide)
              have hs := step_315 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h1209 h742 (by simpa only [he] using h719)
              exact hs
            have h1215 : A 1 3 ∈ ([6] : List Nat) := by
              have he := r.odd 1 (by decide) (by decide) 3 (by decide) (by decide)
              have hs := step_273 ⟨A 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).1)⟩ ⟨L 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.1)⟩ ⟨H 1 2,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 2).2.2)⟩ h614 h588 (by simpa only [he] using h1200)
              exact hs
            have h1216 : L 1 3 ∈ ([1] : List Nat) := by
              have he := r.odd 1 (by decide) (by decide) 3 (by decide) (by decide)
              have hs := step_274 ⟨A 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).1)⟩ ⟨L 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.1)⟩ ⟨H 1 2,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 2).2.2)⟩ h614 h588 (by simpa only [he] using h1200)
              exact hs
            have h1217 : A 1 4 ∈ ([2,3,7,8,12,13,17] : List Nat) := by
              have he := r.odd 1 (by decide) (by decide) 4 (by decide) (by decide)
              have hs := step_275 ⟨A 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).1)⟩ ⟨L 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.1)⟩ ⟨H 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.2)⟩ h650 h649 (by simpa only [he] using h1202)
              exact hs
            have h1218 : A 3 3 ∈ ([11] : List Nat) := by
              have he := r.odd 3 (by decide) (by decide) 3 (by decide) (by decide)
              have hs := step_276 ⟨A 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).1)⟩ ⟨L 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.1)⟩ ⟨H 3 2,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 2).2.2)⟩ h1203 h515 (by simpa only [he] using h1207)
              exact hs
            have h1219 : L 3 3 ∈ ([0] : List Nat) := by
              have he := r.odd 3 (by decide) (by decide) 3 (by decide) (by decide)
              have hs := step_277 ⟨A 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).1)⟩ ⟨L 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.1)⟩ ⟨H 3 2,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 2).2.2)⟩ h1203 h515 (by simpa only [he] using h1207)
              exact hs
            have h1220 : A 3 4 ∈ ([8,13] : List Nat) := by
              have he := r.odd 3 (by decide) (by decide) 4 (by decide) (by decide)
              have hs := step_278 ⟨A 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).1)⟩ ⟨L 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.1)⟩ ⟨H 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.2)⟩ h1204 h616 (by simpa only [he] using h1209)
              exact hs
            have h1221 : A 3 5 ∈ ([0,4,5,9,10,14,15] : List Nat) := by
              have he := r.odd 3 (by decide) (by decide) 5 (by decide) (by decide)
              have hs := step_190 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ ⟨H 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.2)⟩ h745 (by simpa only [he] using h1210)
              exact hs
            have h1223 : A 0 4 ∈ ([16] : List Nat) := by
              have he := r.even 0 (by decide) (by decide) 3 (by decide) (by decide)
              have hs := step_279 ⟨A 0 3,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 3).1)⟩ ⟨L 0 3,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 3).2.1)⟩ ⟨A 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).1)⟩ ⟨H 0 3,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 3).2.2)⟩ h586 h612 h646 h587 (by simpa only [he] using h1215)
              exact hs
            have h1224 : A 1 4 ∈ ([12,13,17] : List Nat) := by
              have he := r.low 1 (by decide) 3 (by decide) (by decide)
              have hs := step_280 ⟨A 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).1)⟩ ⟨L 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.1)⟩ h1217 (by simpa only [he] using h1216)
              exact hs
            have h1225 : A 0 5 ∈ ([4,5,6,14,15,16] : List Nat) := by
              have he := r.even 0 (by decide) (by decide) 4 (by decide) (by decide)
              have hs := step_281 ⟨A 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).1)⟩ ⟨L 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.1)⟩ ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨H 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.2)⟩ h1223 h647 (by simpa only [he] using h1224)
              exact hs
            have h1226 : A 1 4 ∈ ([12,13] : List Nat) := by
              have he := r.even 0 (by decide) (by decide) 4 (by decide) (by decide)
              have hs := step_282 ⟨A 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).1)⟩ ⟨L 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.1)⟩ ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨H 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.2)⟩ h1223 h647 (by simpa only [he] using h1224)
              simpa only [he] using hs
            have h1227 : H 1 4 ∈ ([1] : List Nat) := by
              have he := r.high 1 (by decide) 4 (by decide) (by decide)
              have hs := step_283 ⟨A 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).1)⟩ ⟨H 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.2)⟩ h1226 h649
              simpa only [he] using hs
            have h1228 : A 2 4 ∈ ([4,5,6] : List Nat) := by
              have he := r.odd 1 (by decide) (by decide) 4 (by decide) (by decide)
              have hs := step_284 ⟨A 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).1)⟩ ⟨L 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.1)⟩ ⟨H 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.2)⟩ h1226 h649 (by simpa only [he] using h1202)
              simpa only [he] using hs
            have h1229 : A 2 4 ∈ ([5,6] : List Nat) := by
              have he := r.even 2 (by decide) (by decide) 3 (by decide) (by decide)
              have hs := step_285 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h1200 h1228 h1201 (by simpa only [he] using h1218)
              exact hs
            have h1230 : A 3 4 ∈ ([8] : List Nat) := by
              have he := r.low 3 (by decide) 3 (by decide) (by decide)
              have hs := step_286 ⟨A 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).1)⟩ ⟨L 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.1)⟩ h1220 (by simpa only [he] using h1219)
              exact hs
            have h1231 : A 2 5 ∈ ([0,1,2,3,10,11,12,13] : List Nat) := by
              have he := r.even 2 (by decide) (by decide) 4 (by decide) (by decide)
              have hs := step_287 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨H 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.2)⟩ h1229 (by simpa only [he] using h1230)
              exact hs
            have h1233 : A 4 4 ∈ ([17,18] : List Nat) := by
              have he := r.odd 3 (by decide) (by decide) 4 (by decide) (by decide)
              have hs := step_160 ⟨A 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).1)⟩ ⟨L 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.1)⟩ ⟨H 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.2)⟩ h1230 h616 (by simpa only [he] using h1209)
              simpa only [he] using hs
            have h1234 : A 3 5 ∈ ([0,4,5,9,10] : List Nat) := by
              have he := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
              have hs := step_316 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h1231 (by simpa only [he] using h1221)
              simpa only [he] using hs
            have h1235 : A 1 5 ∈ ([4,5,6,7,8,9,10,11,12,13,14,15,16] : List Nat) := by
              have he := r.even 0 (by decide) (by decide) 5 (by decide) (by decide)
              have hs := step_288 ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨L 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.1)⟩ ⟨A 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).1)⟩ ⟨H 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.2)⟩ h1225
              simpa only [he] using hs
            have h1236 : A 1 5 ∈ ([4,5,6,9,10,11,14,15,16] : List Nat) := by
              have he := r.odd 1 (by decide) (by decide) 5 (by decide) (by decide)
              have hs := step_289 ⟨A 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).1)⟩ ⟨L 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).2.1)⟩ ⟨H 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.2)⟩ h1235 h1227 (by simpa only [he] using h1231)
              exact hs
            have h1237 : L 2 3 ∈ ([0] : List Nat) := by
              have he := r.low 2 (by decide) 3 (by decide) (by decide)
              have hs := step_290 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ h1229
              simpa only [he] using hs
            have h1238 : H 2 4 ∈ ([0] : List Nat) := by
              have he := r.high 2 (by decide) 4 (by decide) (by decide)
              have hs := step_291 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h1229 h1201
              simpa only [he] using hs
            have h1239 : A 2 4 ∈ ([6] : List Nat) := by
              have he := r.even 2 (by decide) (by decide) 3 (by decide) (by decide)
              have hs := step_292 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h1200 h1237 h1229 h1201 (by simpa only [he] using h1218)
              exact hs
            have h1240 : A 2 5 ∈ ([1,2,11,12] : List Nat) := by
              have he := r.even 2 (by decide) (by decide) 4 (by decide) (by decide)
              have hs := step_293 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨H 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.2)⟩ h1239 h1231 h1238 (by simpa only [he] using h1230)
              exact hs
            have h1241 : L 4 3 ∈ ([1] : List Nat) := by
              have he := r.low 4 (by decide) 3 (by decide) (by decide)
              have hs := step_161 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ h1233
              simpa only [he] using hs
            have h1242 : A 4 4 ∈ ([17] : List Nat) := by
              have he := r.even 4 (by decide) (by decide) 3 (by decide) (by decide)
              have hs := step_295 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨L 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.1)⟩ ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨H 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.2)⟩ h1207 h1241 h1233 h1208 (by simpa only [he] using h690)
              exact hs
            have h1245 : A 3 5 ∈ ([4,5,9,10] : List Nat) := by
              have he := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
              have hs := step_317 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h1240 (by simpa only [he] using h1234)
              simpa only [he] using hs
            have h1246 : A 1 5 ∈ ([5,10,15] : List Nat) := by
              have he := r.odd 1 (by decide) (by decide) 5 (by decide) (by decide)
              have hs := step_296 ⟨A 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).1)⟩ ⟨L 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).2.1)⟩ ⟨H 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.2)⟩ h1236 h1227 (by simpa only [he] using h1240)
              exact hs
            have h1247 : A 1 4 ∈ ([13] : List Nat) := by
              have he := r.odd 1 (by decide) (by decide) 4 (by decide) (by decide)
              have hs := step_297 ⟨A 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).1)⟩ ⟨L 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.1)⟩ ⟨H 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.2)⟩ h1226 h649 (by simpa only [he] using h1239)
              exact hs
            have h1248 : L 1 4 ∈ ([0] : List Nat) := by
              have he := r.odd 1 (by decide) (by decide) 4 (by decide) (by decide)
              have hs := step_298 ⟨A 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).1)⟩ ⟨L 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.1)⟩ ⟨H 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.2)⟩ h1226 h649 (by simpa only [he] using h1239)
              exact hs
            have h1249 : L 3 4 ∈ ([0] : List Nat) := by
              have he := r.odd 3 (by decide) (by decide) 4 (by decide) (by decide)
              have hs := step_166 ⟨A 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).1)⟩ ⟨L 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.1)⟩ ⟨H 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.2)⟩ h1230 h616 (by simpa only [he] using h1242)
              exact hs
            have h1251 : A 3 5 ∈ ([4,5,9] : List Nat) := by
              have he := r.low 3 (by decide) 4 (by decide) (by decide)
              have hs := step_302 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ h1245 (by simpa only [he] using h1249)
              exact hs
            have h1253 : A 1 5 ∈ ([5] : List Nat) := by
              have he := r.low 1 (by decide) 4 (by decide) (by decide)
              have hs := step_299 ⟨A 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).1)⟩ ⟨L 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).2.1)⟩ h1246 (by simpa only [he] using h1248)
              exact hs
            have h1254 : H 1 5 ∈ ([0] : List Nat) := by
              have he := r.high 1 (by decide) 5 (by decide) (by decide)
              have hs := step_039 ⟨A 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).1)⟩ ⟨H 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.2)⟩ h1253 h1227
              simpa only [he] using hs
            have h1255 : A 2 5 ∈ ([11,12] : List Nat) := by
              have he := r.odd 1 (by decide) (by decide) 5 (by decide) (by decide)
              have hs := step_300 ⟨A 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).1)⟩ ⟨L 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).2.1)⟩ ⟨H 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.2)⟩ h1253 h1227 (by simpa only [he] using h1240)
              simpa only [he] using hs
            have h1256 : A 0 5 ∈ ([5,6,15,16] : List Nat) := by
              have he := r.even 0 (by decide) (by decide) 4 (by decide) (by decide)
              have hs := step_301 ⟨A 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).1)⟩ ⟨L 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.1)⟩ ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨H 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.2)⟩ h1223 h1225 h647 (by simpa only [he] using h1247)
              exact hs
            have h1260 : A 2 6 ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18] : List Nat) := by
              have he := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
              have hs := step_318 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h1255 (by simpa only [he] using h1251)
              exact hs
            have h1262 : A 0 5 ∈ ([5,15] : List Nat) := by
              have he := r.even 0 (by decide) (by decide) 5 (by decide) (by decide)
              have hs := step_303 ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨L 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.1)⟩ ⟨A 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).1)⟩ ⟨H 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.2)⟩ h1256 (by simpa only [he] using h1253)
              exact hs
            have h1263 : L 0 5 ∈ ([0] : List Nat) := by
              have he := r.even 0 (by decide) (by decide) 5 (by decide) (by decide)
              have hs := step_304 ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨L 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.1)⟩ ⟨A 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).1)⟩ ⟨H 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.2)⟩ h1256 (by simpa only [he] using h1253)
              exact hs
            have h1264 : A 0 6 ∈ ([0,9,10] : List Nat) := by
              have he := r.even 0 (by decide) (by decide) 5 (by decide) (by decide)
              have hs := step_305 ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨L 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.1)⟩ ⟨A 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).1)⟩ ⟨H 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.2)⟩ h1256 (by simpa only [he] using h1253)
              exact hs
            have h1265 : L 2 4 ∈ ([1] : List Nat) := by
              have he := r.low 2 (by decide) 4 (by decide) (by decide)
              have hs := step_105 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ h1255
              simpa only [he] using hs
            have h1266 : A 2 5 ∈ ([11] : List Nat) := by
              have he := r.even 2 (by decide) (by decide) 4 (by decide) (by decide)
              have hs := step_306 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨H 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.2)⟩ h1239 h1265 h1255 h1238 (by simpa only [he] using h1230)
              exact hs
            have h1267 : H 2 5 ∈ ([1] : List Nat) := by
              have he := r.high 2 (by decide) 5 (by decide) (by decide)
              have hs := step_079 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨H 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.2)⟩ h1266 h1238
              simpa only [he] using hs
            have h1268 : L 0 4 ∈ ([1] : List Nat) := by
              have he := r.even 0 (by decide) (by decide) 4 (by decide) (by decide)
              have hs := step_308 ⟨A 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).1)⟩ ⟨L 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.1)⟩ ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨H 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.2)⟩ h1223 h1262 h647 (by simpa only [he] using h1247)
              exact hs
            have h1271 : A 2 6 ∈ ([1,2,3,6,7,11,12,13,16,17] : List Nat) := by
              have he := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
              have hs := step_319 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h1266 h1260 h1267 (by simpa only [he] using h1251)
              exact hs
            have h1274 : A 0 6 ∈ ([0,9] : List Nat) := by
              have he := r.low 0 (by decide) 5 (by decide) (by decide)
              have hs := step_309 ⟨A 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).1)⟩ ⟨L 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).2.1)⟩ h1264 (by simpa only [he] using h1263)
              exact hs
            have h1275 : L 1 5 ∈ ([0] : List Nat) := by
              have he := r.odd 1 (by decide) (by decide) 5 (by decide) (by decide)
              have hs := step_128 ⟨A 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).1)⟩ ⟨L 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).2.1)⟩ ⟨H 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.2)⟩ h1253 h1227 (by simpa only [he] using h1266)
              exact hs
            have h1276 : A 0 5 ∈ ([15] : List Nat) := by
              have he := r.low 0 (by decide) 4 (by decide) (by decide)
              have hs := step_311 ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨L 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.1)⟩ h1262 h1263 (by simpa only [he] using h1268)
              exact hs
            have h1277 : A 1 6 ∈ ([0,1,3,5,6,8,10,11,13,15,16,18] : List Nat) := by
              have he := r.odd 1 (by decide) (by decide) 6 (by decide) (by decide)
              have hs := step_310 ⟨A 1 6,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 6).1)⟩ ⟨L 1 6,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 6).2.1)⟩ ⟨H 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).2.2)⟩ h1254 (by simpa only [he] using h1271)
              exact hs
            have h1280 : A 1 6 ∈ ([0,1,3,5,6,8] : List Nat) := by
              have he := r.low 1 (by decide) 5 (by decide) (by decide)
              have hs := step_150 ⟨A 1 6,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 6).1)⟩ ⟨L 1 6,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 6).2.1)⟩ h1277 (by simpa only [he] using h1275)
              exact hs
            have h1281 : H 0 5 ∈ ([1] : List Nat) := by
              have he := r.high 0 (by decide) 5 (by decide) (by decide)
              have hs := step_312 ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨H 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.2)⟩ h1276 h647
              simpa only [he] using hs
            have h1283 : A 0 6 ∈ ([9] : List Nat) := by
              have he := r.even 0 (by decide) (by decide) 5 (by decide) (by decide)
              have hs := step_313 ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨L 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.1)⟩ ⟨A 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).1)⟩ ⟨H 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.2)⟩ h1276 h1263 h1274 h1281 (by simpa only [he] using h1253)
              exact hs
            have h1284 : H 0 6 ∈ ([1] : List Nat) := by
              have he := r.high 0 (by decide) 6 (by decide) (by decide)
              have hs := step_025 ⟨A 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).1)⟩ ⟨H 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.2)⟩ h1283 h1281
              simpa only [he] using hs
            have h1285 : L 0 6 ∈ ([0] : List Nat) := by
              have he := r.low 0 (by decide) 5 (by decide) (by decide)
              have hs := step_056 ⟨A 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).1)⟩ ⟨L 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).2.1)⟩ h1283 (by simpa only [he] using h1263)
              exact hs
            have h1286 : False := by
              have he := r.even 0 (by decide) (by decide) 6 (by decide) (by decide)
              have hs := step_314 ⟨A 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).1)⟩ ⟨L 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).2.1)⟩ ⟨A 0 7,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 7).1)⟩ ⟨H 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).2.2)⟩ h1283 h1285 h1284 (by simpa only [he] using h1280)
              exact hs
            exact h1286
      ·
        have h1287 : A 7 4 ∈ ([16] : List Nat) := by simpa using hc3
        have h1288 : A 6 5 ∈ ([7,8,17,18] : List Nat) := by
          have he := r.even 6 (by decide) (by decide) 4 (by decide) (by decide)
          have hs := step_320 ⟨A 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).1)⟩ ⟨L 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).2.1)⟩ ⟨A 6 5,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 5).1)⟩ ⟨H 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).2.2)⟩ h723 h725 h724 (by simpa only [he] using h1287)
          exact hs
        have h1289 : A 7 5 ∈ ([7,9,10,11,12,14,15,16,17] : List Nat) := by
          have he := r.even 6 (by decide) (by decide) 5 (by decide) (by decide)
          have hs := step_321 ⟨A 6 5,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 5).1)⟩ ⟨L 6 5,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 5).2.1)⟩ ⟨A 6 6,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 6).1)⟩ ⟨H 6 5,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 5).2.2)⟩ h1288 (by simpa only [he] using h726)
          simpa only [he] using hs
        have h1290 : A 8 4 ∈ ([13,14] : List Nat) := by
          have he := r.odd 7 (by decide) (by decide) 4 (by decide) (by decide)
          have hs := step_322 ⟨A 7 4,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 4).1)⟩ ⟨L 7 4,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 4).2.1)⟩ ⟨H 7 3,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 3).2.2)⟩ h1287 h658 (by simpa only [he] using h659)
          simpa only [he] using hs
        have h1291 : L 8 3 ∈ ([1] : List Nat) := by
          have he := r.low 8 (by decide) 3 (by decide) (by decide)
          have hs := step_234 ⟨A 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).1)⟩ ⟨L 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.1)⟩ h1290
          simpa only [he] using hs
        have h1292 : A 8 4 ∈ ([13] : List Nat) := by
          have he := r.even 8 (by decide) (by decide) 3 (by decide) (by decide)
          have hs := step_323 ⟨A 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).1)⟩ ⟨L 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).2.1)⟩ ⟨A 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).1)⟩ ⟨H 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).2.2)⟩ h600 h1291 h1290 h626 (by simpa only [he] using h629)
          exact hs
        have h1293 : H 8 4 ∈ ([1] : List Nat) := by
          have he := r.high 8 (by decide) 4 (by decide) (by decide)
          have hs := step_227 ⟨A 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).1)⟩ ⟨H 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).2.2)⟩ h1292 h626
          simpa only [he] using hs
        have h1294 : A 8 5 ∈ ([0,1,2,3,4,5,9,10,11,12,13,14,15] : List Nat) := by
          have he := r.even 8 (by decide) (by decide) 4 (by decide) (by decide)
          have hs := step_324 ⟨A 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).1)⟩ ⟨L 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.1)⟩ ⟨A 8 5,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 5).1)⟩ ⟨H 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.2)⟩ h1292 h688 h1293 (by simpa only [he] using h681)
          exact hs
        have h1296 : L 7 4 ∈ ([0] : List Nat) := by
          have he := r.odd 7 (by decide) (by decide) 4 (by decide) (by decide)
          have hs := step_325 ⟨A 7 4,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 4).1)⟩ ⟨L 7 4,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 4).2.1)⟩ ⟨H 7 3,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 3).2.2)⟩ h1287 h658 (by simpa only [he] using h1292)
          exact hs
        have h1297 : A 7 5 ∈ ([7,9] : List Nat) := by
          have he := r.low 7 (by decide) 4 (by decide) (by decide)
          have hs := step_326 ⟨A 7 5,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 5).1)⟩ ⟨L 7 5,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 5).2.1)⟩ h1289 (by simpa only [he] using h1296)
          exact hs
        have h1299 : A 8 5 ∈ ([0,9,15] : List Nat) := by
          have he := r.odd 7 (by decide) (by decide) 5 (by decide) (by decide)
          have hs := step_327 ⟨A 7 5,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 5).1)⟩ ⟨L 7 5,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 5).2.1)⟩ ⟨H 7 4,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 4).2.2)⟩ h1297 h697 (by simpa only [he] using h1294)
          simpa only [he] using hs
        have h1301 : A 9 4 ∈ ([4,5,9] : List Nat) := by
          have he := r.even 8 (by decide) (by decide) 4 (by decide) (by decide)
          have hs := step_328 ⟨A 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).1)⟩ ⟨L 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.1)⟩ ⟨A 8 5,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 5).1)⟩ ⟨H 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.2)⟩ h1292 h1299 h1293 (by simpa only [he] using h681)
          simpa only [he] using hs
        have h1302 : A 10 4 ∈ ([9,10] : List Nat) := by
          have he := r.odd 9 (by decide) (by decide) 4 (by decide) (by decide)
          have hs := step_329 ⟨A 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).1)⟩ ⟨L 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).2.1)⟩ ⟨H 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.2)⟩ h1301 h661 (by simpa only [he] using h682)
          simpa only [he] using hs
        have h1303 : A 11 3 ∈ ([1,2] : List Nat) := by
          have he := r.even 10 (by decide) (by decide) 3 (by decide) (by decide)
          have hs := step_330 ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨L 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.1)⟩ ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨H 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.2)⟩ h632 h1302 h663 (by simpa only [he] using h634)
          simpa only [he] using hs
        have h1304 : A 10 5 ∈ ([0,1,3,4,5,6,8,9,10,11,13,14,15,16,18] : List Nat) := by
          have he := r.even 10 (by decide) (by decide) 4 (by decide) (by decide)
          have hs := step_331 ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨L 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.1)⟩ ⟨A 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).1)⟩ ⟨H 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.2)⟩ h1302 h683 (by simpa only [he] using h684)
          exact hs
        have h1305 : A 12 3 ∈ ([3,4] : List Nat) := by
          have he := r.odd 11 (by decide) (by decide) 3 (by decide) (by decide)
          have hs := step_332 ⟨A 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).1)⟩ ⟨L 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.1)⟩ ⟨H 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.2)⟩ h1303 h542 (by simpa only [he] using h606)
          simpa only [he] using hs
        have h1306 : L 12 2 ∈ ([0] : List Nat) := by
          have he := r.low 12 (by decide) 2 (by decide) (by decide)
          have hs := step_172 ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨L 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.1)⟩ h1305
          simpa only [he] using hs
        have h1307 : A 12 3 ∈ ([4] : List Nat) := by
          have he := r.even 12 (by decide) (by decide) 2 (by decide) (by decide)
          have hs := step_196 ⟨A 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).1)⟩ ⟨L 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.1)⟩ ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨H 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.2)⟩ h545 h1306 h1305 h546 (by simpa only [he] using h580)
          exact hs
        have h1308 : H 12 3 ∈ ([0] : List Nat) := by
          have he := r.high 12 (by decide) 3 (by decide) (by decide)
          have hs := step_174 ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨H 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.2)⟩ h1307 h546
          simpa only [he] using hs
        have h1309 : A 12 4 ∈ ([1,2,11,12] : List Nat) := by
          have he := r.even 12 (by decide) (by decide) 3 (by decide) (by decide)
          have hs := step_197 ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨L 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.1)⟩ ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨H 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.2)⟩ h1307 h665 h1308 (by simpa only [he] using h637)
          exact hs
        have h1310 : A 11 3 ∈ ([2] : List Nat) := by
          have he := r.odd 11 (by decide) (by decide) 3 (by decide) (by decide)
          have hs := step_333 ⟨A 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).1)⟩ ⟨L 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.1)⟩ ⟨H 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.2)⟩ h1303 h542 (by simpa only [he] using h1307)
          exact hs
        have h1311 : L 11 3 ∈ ([0] : List Nat) := by
          have he := r.odd 11 (by decide) (by decide) 3 (by decide) (by decide)
          have hs := step_334 ⟨A 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).1)⟩ ⟨L 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.1)⟩ ⟨H 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.2)⟩ h1303 h542 (by simpa only [he] using h1307)
          exact hs
        have h1312 : A 11 4 ∈ ([0,1,5,6] : List Nat) := by
          have he := r.low 11 (by decide) 3 (by decide) (by decide)
          have hs := step_201 ⟨A 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).1)⟩ ⟨L 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).2.1)⟩ h684 (by simpa only [he] using h1311)
          exact hs
        have h1313 : A 10 5 ∈ ([0,3,4,5,9,10,13,14,15] : List Nat) := by
          have he := r.even 10 (by decide) (by decide) 4 (by decide) (by decide)
          have hs := step_335 ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨L 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.1)⟩ ⟨A 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).1)⟩ ⟨H 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.2)⟩ h1302 h1304 h683 (by simpa only [he] using h1312)
          exact hs
        have h1315 : A 9 5 ∈ ([0,1,2,4,5,6,7,9,10,11,12,14,15,16,17] : List Nat) := by
          have he := r.odd 9 (by decide) (by decide) 5 (by decide) (by decide)
          have hs := step_336 ⟨A 9 5,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 5).1)⟩ ⟨L 9 5,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 5).2.1)⟩ ⟨H 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).2.2)⟩ h680 (by simpa only [he] using h1313)
          exact hs
        have cases23 : A 10 4=9 ∨ A 10 4=10 := by
          simpa only [List.mem_cons,List.not_mem_nil,or_false] using h1302
        rcases cases23 with hc23 | hc23
        ·
          have h1316 : A 10 4 ∈ ([9] : List Nat) := by simpa using hc23
          have h1317 : A 9 4 ∈ ([4,9] : List Nat) := by
            have he := r.odd 9 (by decide) (by decide) 4 (by decide) (by decide)
            have hs := step_206 ⟨A 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).1)⟩ ⟨L 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).2.1)⟩ ⟨H 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.2)⟩ h1301 h661 (by simpa only [he] using h1316)
            exact hs
          have h1318 : L 9 4 ∈ ([1] : List Nat) := by
            have he := r.odd 9 (by decide) (by decide) 4 (by decide) (by decide)
            have hs := step_207 ⟨A 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).1)⟩ ⟨L 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).2.1)⟩ ⟨H 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.2)⟩ h1301 h661 (by simpa only [he] using h1316)
            exact hs
          have h1320 : L 10 4 ∈ ([1] : List Nat) := by
            have he := r.even 10 (by decide) (by decide) 4 (by decide) (by decide)
            have hs := step_208 ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨L 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.1)⟩ ⟨A 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).1)⟩ ⟨H 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.2)⟩ h1316 h1313 h683 (by simpa only [he] using h1312)
            exact hs
          have h1321 : A 10 5 ∈ ([0,4,5,9,10,14,15] : List Nat) := by
            have he := r.even 10 (by decide) (by decide) 4 (by decide) (by decide)
            have hs := step_209 ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨L 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.1)⟩ ⟨A 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).1)⟩ ⟨H 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.2)⟩ h1316 h1313 h683 (by simpa only [he] using h1312)
            exact hs
          have h1322 : A 9 4 ∈ ([4] : List Nat) := by
            have he := r.low 9 (by decide) 3 (by decide) (by decide)
            have hs := step_211 ⟨A 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).1)⟩ ⟨L 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).2.1)⟩ h1317 h1318 (by simpa only [he] using h662)
            exact hs
          have h1323 : A 9 5 ∈ ([9,10,11,12,14,15,16,17] : List Nat) := by
            have he := r.low 9 (by decide) 4 (by decide) (by decide)
            have hs := step_337 ⟨A 9 5,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 5).1)⟩ ⟨L 9 5,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 5).2.1)⟩ h1315 (by simpa only [he] using h1318)
            exact hs
          have h1324 : A 10 5 ∈ ([9,10,14,15] : List Nat) := by
            have he := r.low 10 (by decide) 4 (by decide) (by decide)
            have hs := step_213 ⟨A 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).1)⟩ ⟨L 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).2.1)⟩ h1321 (by simpa only [he] using h1320)
            exact hs
          have h1325 : A 9 5 ∈ ([9,14,15,17] : List Nat) := by
            have he := r.odd 9 (by decide) (by decide) 5 (by decide) (by decide)
            have hs := step_338 ⟨A 9 5,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 5).1)⟩ ⟨L 9 5,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 5).2.1)⟩ ⟨H 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).2.2)⟩ h1323 h680 (by simpa only [he] using h1324)
            exact hs
          have h1326 : A 8 5 ∈ ([0,9] : List Nat) := by
            have he := r.even 8 (by decide) (by decide) 4 (by decide) (by decide)
            have hs := step_339 ⟨A 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).1)⟩ ⟨L 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.1)⟩ ⟨A 8 5,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 5).1)⟩ ⟨H 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.2)⟩ h1292 h1299 h1293 (by simpa only [he] using h1322)
            exact hs
          have h1327 : A 8 6 ∈ ([0,4,5,6,7,8,9,10,14,15,16,17,18] : List Nat) := by
            have he := r.even 8 (by decide) (by decide) 5 (by decide) (by decide)
            have hs := step_340 ⟨A 8 5,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 5).1)⟩ ⟨L 8 5,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 5).2.1)⟩ ⟨A 8 6,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 6).1)⟩ ⟨H 8 5,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 5).2.2)⟩ h1326 (by simpa only [he] using h1325)
            exact hs
          have h1329 : A 7 5 ∈ ([9] : List Nat) := by
            have he := r.odd 7 (by decide) (by decide) 5 (by decide) (by decide)
            have hs := step_341 ⟨A 7 5,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 5).1)⟩ ⟨L 7 5,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 5).2.1)⟩ ⟨H 7 4,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 4).2.2)⟩ h1297 h697 (by simpa only [he] using h1326)
            exact hs
          have h1330 : L 7 5 ∈ ([0] : List Nat) := by
            have he := r.low 7 (by decide) 4 (by decide) (by decide)
            have hs := step_056 ⟨A 7 5,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 5).1)⟩ ⟨L 7 5,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 5).2.1)⟩ h1329 (by simpa only [he] using h1296)
            exact hs
          have h1332 : A 8 5 ∈ ([9] : List Nat) := by
            have he := r.odd 7 (by decide) (by decide) 5 (by decide) (by decide)
            have hs := step_342 ⟨A 7 5,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 5).1)⟩ ⟨L 7 5,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 5).2.1)⟩ ⟨H 7 4,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 4).2.2)⟩ h1329 h1330 h697 (by simpa only [he] using h1326)
            simpa only [he] using hs
          have h1335 : L 8 4 ∈ ([1] : List Nat) := by
            have he := r.even 8 (by decide) (by decide) 4 (by decide) (by decide)
            have hs := step_343 ⟨A 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).1)⟩ ⟨L 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.1)⟩ ⟨A 8 5,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 5).1)⟩ ⟨H 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.2)⟩ h1292 h1332 h1293 (by simpa only [he] using h1322)
            exact hs
          have h1336 : H 8 5 ∈ ([1] : List Nat) := by
            have he := r.high 8 (by decide) 5 (by decide) (by decide)
            have hs := step_025 ⟨A 8 5,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 5).1)⟩ ⟨H 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.2)⟩ h1332 h1293
            simpa only [he] using hs
          have h1337 : A 8 6 ∈ ([4,5,7,8,9,14,15,17,18] : List Nat) := by
            have he := r.even 8 (by decide) (by decide) 5 (by decide) (by decide)
            have hs := step_344 ⟨A 8 5,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 5).1)⟩ ⟨L 8 5,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 5).2.1)⟩ ⟨A 8 6,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 6).1)⟩ ⟨H 8 5,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 5).2.2)⟩ h1332 h1327 h1336 (by simpa only [he] using h1325)
            exact hs
          have h1338 : L 8 5 ∈ ([1] : List Nat) := by
            have he := r.low 8 (by decide) 4 (by decide) (by decide)
            have hs := step_086 ⟨A 8 5,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 5).1)⟩ ⟨L 8 5,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 5).2.1)⟩ h1332 (by simpa only [he] using h1335)
            exact hs
          have h1339 : A 8 6 ∈ ([9,14,15,17,18] : List Nat) := by
            have he := r.low 8 (by decide) 5 (by decide) (by decide)
            have hs := step_345 ⟨A 8 6,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 6).1)⟩ ⟨L 8 6,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 6).2.1)⟩ h1337 (by simpa only [he] using h1338)
            exact hs
          have h1341 : A 9 5 ∈ ([9] : List Nat) := by
            have he := r.even 8 (by decide) (by decide) 5 (by decide) (by decide)
            have hs := step_346 ⟨A 8 5,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 5).1)⟩ ⟨L 8 5,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 5).2.1)⟩ ⟨A 8 6,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 6).1)⟩ ⟨H 8 5,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 5).2.2)⟩ h1332 h1338 h1339 h1336 (by simpa only [he] using h1325)
            simpa only [he] using hs
          have h1346 : L 9 5 ∈ ([1] : List Nat) := by
            have he := r.low 9 (by decide) 4 (by decide) (by decide)
            have hs := step_086 ⟨A 9 5,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 5).1)⟩ ⟨L 9 5,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 5).2.1)⟩ h1341 (by simpa only [he] using h1318)
            exact hs
          have h1348 : A 10 5 ∈ ([9] : List Nat) := by
            have he := r.odd 9 (by decide) (by decide) 5 (by decide) (by decide)
            have hs := step_347 ⟨A 9 5,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 5).1)⟩ ⟨L 9 5,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 5).2.1)⟩ ⟨H 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).2.2)⟩ h1341 h1346 h680 (by simpa only [he] using h1324)
            simpa only [he] using hs
          have h1354 : A 11 4 ∈ ([0] : List Nat) := by
            have he := r.even 10 (by decide) (by decide) 4 (by decide) (by decide)
            have hs := step_219 ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨L 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.1)⟩ ⟨A 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).1)⟩ ⟨H 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.2)⟩ h1316 h1320 h1348 h683 (by simpa only [he] using h1312)
            simpa only [he] using hs
          have h1359 : A 12 4 ∈ ([1] : List Nat) := by
            have he := r.odd 11 (by decide) (by decide) 4 (by decide) (by decide)
            have hs := step_220 ⟨A 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).1)⟩ ⟨L 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).2.1)⟩ ⟨H 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.2)⟩ h1354 h633 (by simpa only [he] using h1309)
            simpa only [he] using hs
          have h1366 : L 12 3 ∈ ([0] : List Nat) := by
            have he := r.low 12 (by decide) 3 (by decide) (by decide)
            have hs := step_221 ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨L 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).2.1)⟩ h1359
            simpa only [he] using hs
          have h1367 : False := by
            have he := r.even 12 (by decide) (by decide) 3 (by decide) (by decide)
            have hs := step_222 ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨L 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.1)⟩ ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨H 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.2)⟩ h1307 h1366 h1359 h1308 (by simpa only [he] using h637)
            exact hs
          exact h1367
        ·
          have h1368 : A 10 4 ∈ ([10] : List Nat) := by simpa using hc23
          have h1371 : L 10 3 ∈ ([1] : List Nat) := by
            have he := r.low 10 (by decide) 3 (by decide) (by decide)
            have hs := step_223 ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨L 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.1)⟩ h1368
            simpa only [he] using hs
          have h1372 : False := by
            have he := r.even 10 (by decide) (by decide) 3 (by decide) (by decide)
            have hs := step_224 ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨L 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.1)⟩ ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨H 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.2)⟩ h632 h1371 h1368 h663 (by simpa only [he] using h1310)
            exact hs
          exact h1372
  ·
    have h1373 : A 6 3 ∈ ([7] : List Nat) := by simpa using hc0
    have h1374 : A 5 3 ∈ ([13] : List Nat) := by
      have he := r.odd 5 (by decide) (by decide) 3 (by decide) (by decide)
      have hs := step_348 ⟨A 5 3,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 3).1)⟩ ⟨L 5 3,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 3).2.1)⟩ ⟨H 5 2,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 2).2.2)⟩ h655 h523 (by simpa only [he] using h1373)
      exact hs
    have h1375 : L 5 3 ∈ ([1] : List Nat) := by
      have he := r.odd 5 (by decide) (by decide) 3 (by decide) (by decide)
      have hs := step_349 ⟨A 5 3,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 3).1)⟩ ⟨L 5 3,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 3).2.1)⟩ ⟨H 5 2,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 2).2.2)⟩ h655 h523 (by simpa only [he] using h1373)
      exact hs
    have h1377 : A 6 4 ∈ ([2,3,12,13] : List Nat) := by
      have he := r.even 6 (by decide) (by decide) 3 (by decide) (by decide)
      have hs := step_350 ⟨A 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).1)⟩ ⟨L 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).2.1)⟩ ⟨A 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).1)⟩ ⟨H 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).2.2)⟩ h1373 h657 h656 (by simpa only [he] using h625)
      exact hs
    have h1381 : A 4 3 ∈ ([3] : List Nat) := by
      have he := r.even 4 (by decide) (by decide) 3 (by decide) (by decide)
      have hs := step_351 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨L 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.1)⟩ ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨H 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.2)⟩ h618 h675 (by simpa only [he] using h1374)
      exact hs
    have h1382 : L 4 3 ∈ ([1] : List Nat) := by
      have he := r.even 4 (by decide) (by decide) 3 (by decide) (by decide)
      have hs := step_352 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨L 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.1)⟩ ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨H 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.2)⟩ h618 h675 (by simpa only [he] using h1374)
      exact hs
    have h1383 : A 4 4 ∈ ([8,9,18] : List Nat) := by
      have he := r.even 4 (by decide) (by decide) 3 (by decide) (by decide)
      have hs := step_353 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨L 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.1)⟩ ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨H 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.2)⟩ h618 h675 (by simpa only [he] using h1374)
      exact hs
    have h1384 : A 5 4 ∈ ([10,11,13,15,16,18] : List Nat) := by
      have he := r.low 5 (by decide) 3 (by decide) (by decide)
      have hs := step_354 ⟨A 5 4,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 4).1)⟩ ⟨L 5 4,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 4).2.1)⟩ h676 (by simpa only [he] using h1375)
      exact hs
    have h1385 : A 5 4 ∈ ([10,11,15,16] : List Nat) := by
      have he := r.odd 5 (by decide) (by decide) 4 (by decide) (by decide)
      have hs := step_355 ⟨A 5 4,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 4).1)⟩ ⟨L 5 4,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 4).2.1)⟩ ⟨H 5 3,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 3).2.2)⟩ h1384 h654 (by simpa only [he] using h1377)
      exact hs
    have h1390 : H 4 3 ∈ ([0] : List Nat) := by
      have he := r.high 4 (by decide) 3 (by decide) (by decide)
      have hs := step_271 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨H 4 2,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 2).2.2)⟩ h1381 h519
      simpa only [he] using hs
    have h1391 : A 4 4 ∈ ([9] : List Nat) := by
      have he := r.even 4 (by decide) (by decide) 3 (by decide) (by decide)
      have hs := step_356 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨L 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.1)⟩ ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨H 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.2)⟩ h1381 h1382 h1383 h1390 (by simpa only [he] using h1374)
      exact hs
    have h1392 : L 4 4 ∈ ([1] : List Nat) := by
      have he := r.low 4 (by decide) 3 (by decide) (by decide)
      have hs := step_086 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ h1391 (by simpa only [he] using h1382)
      exact hs
    have h1395 : H 4 4 ∈ ([0] : List Nat) := by
      have he := r.high 4 (by decide) 4 (by decide) (by decide)
      have hs := step_068 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨H 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.2)⟩ h1391 h1390
      simpa only [he] using hs
    have h1396 : False := by
      have he := r.even 4 (by decide) (by decide) 4 (by decide) (by decide)
      have hs := step_357 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h1391 h1392 h1395 (by simpa only [he] using h1385)
      exact hs
    exact h1396

theorem stencil_excluded (A L H : Nat → Nat → Nat)
    (r : Rules A L H) (values : Values A) (inlets : Inlets L) : False :=
  stencil_excluded_with_highs A L H r values inlets
    (highs_forced A L H r values inlets)

#print axioms stencil_excluded_with_highs
#print axioms stencil_excluded
end UniformSixRelaxationProbe.EvenFourSixEighteenTurn

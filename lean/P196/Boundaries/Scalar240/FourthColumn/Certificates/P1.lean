import P196.Boundaries.Scalar240.FourthColumn.FourthData

/-! Exact original filter equality, split into small concrete input blocks. -/
namespace W20ScalarT240.FourthCertificates.P1
set_option autoImplicit false
set_option maxHeartbeats 256000000
set_option maxRecDepth 20000
set_option Elab.async false
attribute [local irreducible] fourthStages fourthDomain fourthPairB

private def keep (stage a : Nat) : Bool :=
  (fourthDomain stage 0).any (fun b => fourthPairB 0 b a) &&
  (fourthDomain stage 2).any (fun b => fourthPairB 1 a b)

private theorem stage0_block0 :
    ([4389,4390,4391,4392,4393,4394,4395,4396,4397,4398,4399,4400,4401,4402,4403,4404] : List Nat).filter (keep 0) = [4398] := by
  decide +kernel

private theorem stage0_block1 :
    ([4405,4406,4407,4408,4409,4410,4411,4412,4413,4414,4415,4416,4417,4418,4419,4420] : List Nat).filter (keep 0) = [4408,4409,4410,4411,4412,4413,4414,4415,4416,4417] := by
  decide +kernel

private theorem stage0_block2 :
    ([4421,4422,4423,4424,4425,4426,4446,4447,4448,4449,4450,4451,4452,4453,4454,4455] : List Nat).filter (keep 0) = [4455] := by
  decide +kernel

private theorem stage0_block3 :
    ([4456,4457,4458,4459,4460,4461,4462,4463,4464,4465,4466,4467,4468,4469,4470,4471] : List Nat).filter (keep 0) = [4456,4457,4458] := by
  decide +kernel

private theorem stage0_block4 :
    ([4472,4473,4474,4475,4476,4477,4478,4479,4480,4481,4482,4483,4503,4504,4505,4506] : List Nat).filter (keep 0) = [4474,4475,4476,4477,4478] := by
  decide +kernel

private theorem stage0_block5 :
    ([4507,4508,4509,4510,4511,4512,4513,4514,4515,4516,4517,4518,4519,4520,4521,6004] : List Nat).filter (keep 0) = [4507,4508,4509,4510,4511,4512] := by
  decide +kernel

private theorem stage0_block6 :
    ([6005,6006,6007,6008,6009,6010,6011,6012,6013,6014,6015,6016,6017,6018,6019,6020] : List Nat).filter (keep 0) = [6007,6008,6009,6010,6011,6012,6013] := by
  decide +kernel

private theorem stage0_block7 :
    ([6021,6022,6023,6024,6025,6026,6027,6028,6029,6030,6031,6032,6033,6034,6035,6036] : List Nat).filter (keep 0) = [6027,6028,6029,6030,6031,6032] := by
  decide +kernel

private theorem stage0_block8 :
    ([6037,6038,6039,6040,6041,6080,6081,6082,6083,6084,6085,6086,6087,6088,6089,6090] : List Nat).filter (keep 0) = [6089,6090] := by
  decide +kernel

private theorem stage0_block9 :
    ([6091,6092,6093,6094,6095,6096,6097,6098,6099,6100,6101,6102,6103,6104,6105,6106] : List Nat).filter (keep 0) = [6091,6092,6093,6094,6095,6096,6097,6098] := by
  decide +kernel

private theorem stage0_block10 :
    ([6107,6108,6109,6110,6111,6112,6113,6114,6115,6116,6117] : List Nat).filter (keep 0) = [6108,6109,6110,6111,6112,6113,6114,6115,6116,6117] := by
  decide +kernel

private theorem stage0 :
    fourthDomain 1 1 = fourthPrune 0 1 := by
  have partition : fourthDomain 0 1 =
      ([4389,4390,4391,4392,4393,4394,4395,4396,4397,4398,4399,4400,4401,4402,4403,4404] : List Nat) ++ ([4405,4406,4407,4408,4409,4410,4411,4412,4413,4414,4415,4416,4417,4418,4419,4420] : List Nat) ++ ([4421,4422,4423,4424,4425,4426,4446,4447,4448,4449,4450,4451,4452,4453,4454,4455] : List Nat) ++ ([4456,4457,4458,4459,4460,4461,4462,4463,4464,4465,4466,4467,4468,4469,4470,4471] : List Nat) ++ ([4472,4473,4474,4475,4476,4477,4478,4479,4480,4481,4482,4483,4503,4504,4505,4506] : List Nat) ++ ([4507,4508,4509,4510,4511,4512,4513,4514,4515,4516,4517,4518,4519,4520,4521,6004] : List Nat) ++ ([6005,6006,6007,6008,6009,6010,6011,6012,6013,6014,6015,6016,6017,6018,6019,6020] : List Nat) ++ ([6021,6022,6023,6024,6025,6026,6027,6028,6029,6030,6031,6032,6033,6034,6035,6036] : List Nat) ++ ([6037,6038,6039,6040,6041,6080,6081,6082,6083,6084,6085,6086,6087,6088,6089,6090] : List Nat) ++ ([6091,6092,6093,6094,6095,6096,6097,6098,6099,6100,6101,6102,6103,6104,6105,6106] : List Nat) ++ ([6107,6108,6109,6110,6111,6112,6113,6114,6115,6116,6117] : List Nat) := by decide +kernel
  change fourthDomain 1 1 = (fourthDomain 0 1).filter (keep 0)
  rw [partition]
  simp only [List.filter_append]
  rw [stage0_block0, stage0_block1, stage0_block2, stage0_block3, stage0_block4, stage0_block5, stage0_block6, stage0_block7, stage0_block8, stage0_block9, stage0_block10]
  decide +kernel
#print axioms stage0

private theorem stage1_block0 :
    ([4398,4408,4409,4410,4411,4412,4413,4414,4415,4416,4417,4455,4456,4457,4458,4474] : List Nat).filter (keep 1) = [4412,4413,4414,4415,4416,4458] := by
  decide +kernel

private theorem stage1_block1 :
    ([4475,4476,4477,4478,4507,4508,4509,4510,4511,4512,6007,6008,6009,6010,6011,6012] : List Nat).filter (keep 1) = [4477,4478,4507,4508,4509,4510,4511,4512,6007,6008,6010,6011] := by
  decide +kernel

private theorem stage1_block2 :
    ([6013,6027,6028,6029,6030,6031,6032,6089,6090,6091,6092,6093,6094,6095,6096,6097] : List Nat).filter (keep 1) = [6013,6027,6029,6030,6032,6091,6092,6093,6096,6097] := by
  decide +kernel

private theorem stage1_block3 :
    ([6098,6108,6109,6110,6111,6112,6113,6114,6115,6116,6117] : List Nat).filter (keep 1) = [6111,6112,6115,6116] := by
  decide +kernel

private theorem stage1 :
    fourthDomain 2 1 = fourthPrune 1 1 := by
  have partition : fourthDomain 1 1 =
      ([4398,4408,4409,4410,4411,4412,4413,4414,4415,4416,4417,4455,4456,4457,4458,4474] : List Nat) ++ ([4475,4476,4477,4478,4507,4508,4509,4510,4511,4512,6007,6008,6009,6010,6011,6012] : List Nat) ++ ([6013,6027,6028,6029,6030,6031,6032,6089,6090,6091,6092,6093,6094,6095,6096,6097] : List Nat) ++ ([6098,6108,6109,6110,6111,6112,6113,6114,6115,6116,6117] : List Nat) := by decide +kernel
  change fourthDomain 2 1 = (fourthDomain 1 1).filter (keep 1)
  rw [partition]
  simp only [List.filter_append]
  rw [stage1_block0, stage1_block1, stage1_block2, stage1_block3]
  decide +kernel
#print axioms stage1

private theorem stage2_block0 :
    ([4412,4413,4414,4415,4416,4458,4477,4478,4507,4508,4509,4510,4511,4512,6007,6008] : List Nat).filter (keep 2) = [4412,4413,4414,4415,4416,4458,4477,4478,4508,4509,4510,4511,4512,6007,6008] := by
  decide +kernel

private theorem stage2_block1 :
    ([6010,6011,6013,6027,6029,6030,6032,6091,6092,6093,6096,6097,6111,6112,6115,6116] : List Nat).filter (keep 2) = [6010,6011,6013,6027,6029,6030,6032,6091,6092,6093,6096,6097,6111,6112,6115,6116] := by
  decide +kernel

private theorem stage2 :
    fourthDomain 3 1 = fourthPrune 2 1 := by
  have partition : fourthDomain 2 1 =
      ([4412,4413,4414,4415,4416,4458,4477,4478,4507,4508,4509,4510,4511,4512,6007,6008] : List Nat) ++ ([6010,6011,6013,6027,6029,6030,6032,6091,6092,6093,6096,6097,6111,6112,6115,6116] : List Nat) := by decide +kernel
  change fourthDomain 3 1 = (fourthDomain 2 1).filter (keep 2)
  rw [partition]
  simp only [List.filter_append]
  rw [stage2_block0, stage2_block1]
  decide +kernel
#print axioms stage2

private theorem stage3_block0 :
    ([4412,4413,4414,4415,4416,4458,4477,4478,4508,4509,4510,4511,4512,6007,6008,6010] : List Nat).filter (keep 3) = [4412,4413,4414,4415,4416,4458,4477,4478,4508,4509,4510,4511,4512,6007,6008,6010] := by
  decide +kernel

private theorem stage3_block1 :
    ([6011,6013,6027,6029,6030,6032,6091,6092,6093,6096,6097,6111,6112,6115,6116] : List Nat).filter (keep 3) = [6011,6013,6027,6029,6030,6032,6091,6092,6093,6096,6097,6111,6112,6115,6116] := by
  decide +kernel

private theorem stage3 :
    fourthDomain 4 1 = fourthPrune 3 1 := by
  have partition : fourthDomain 3 1 =
      ([4412,4413,4414,4415,4416,4458,4477,4478,4508,4509,4510,4511,4512,6007,6008,6010] : List Nat) ++ ([6011,6013,6027,6029,6030,6032,6091,6092,6093,6096,6097,6111,6112,6115,6116] : List Nat) := by decide +kernel
  change fourthDomain 4 1 = (fourthDomain 3 1).filter (keep 3)
  rw [partition]
  simp only [List.filter_append]
  rw [stage3_block0, stage3_block1]
  decide +kernel
#print axioms stage3

private theorem stage4_block0 :
    ([4412,4413,4414,4415,4416,4458,4477,4478,4508,4509,4510,4511,4512,6007,6008,6010] : List Nat).filter (keep 4) = [4412,4413,4414,4415,4416,4458,4477,4478,4508,4509,4510,4511,4512,6007,6008,6010] := by
  decide +kernel

private theorem stage4_block1 :
    ([6011,6013,6027,6029,6030,6032,6091,6092,6093,6096,6097,6111,6112,6115,6116] : List Nat).filter (keep 4) = [6011,6013,6027,6029,6030,6032,6091,6092,6093,6096,6097,6111,6112,6115,6116] := by
  decide +kernel

private theorem stage4 :
    fourthDomain 5 1 = fourthPrune 4 1 := by
  have partition : fourthDomain 4 1 =
      ([4412,4413,4414,4415,4416,4458,4477,4478,4508,4509,4510,4511,4512,6007,6008,6010] : List Nat) ++ ([6011,6013,6027,6029,6030,6032,6091,6092,6093,6096,6097,6111,6112,6115,6116] : List Nat) := by decide +kernel
  change fourthDomain 5 1 = (fourthDomain 4 1).filter (keep 4)
  rw [partition]
  simp only [List.filter_append]
  rw [stage4_block0, stage4_block1]
  decide +kernel
#print axioms stage4

private theorem stage5_block0 :
    ([4412,4413,4414,4415,4416,4458,4477,4478,4508,4509,4510,4511,4512,6007,6008,6010] : List Nat).filter (keep 5) = [4412,4413,4414,4415,4416,4458,4477,4478,4508,4509,4510,4511,4512,6007,6008,6010] := by
  decide +kernel

private theorem stage5_block1 :
    ([6011,6013,6027,6029,6030,6032,6091,6092,6093,6096,6097,6111,6112,6115,6116] : List Nat).filter (keep 5) = [6011,6013,6027,6029,6030,6032,6091,6092,6093,6096,6097,6111,6112,6115,6116] := by
  decide +kernel

private theorem stage5 :
    fourthDomain 6 1 = fourthPrune 5 1 := by
  have partition : fourthDomain 5 1 =
      ([4412,4413,4414,4415,4416,4458,4477,4478,4508,4509,4510,4511,4512,6007,6008,6010] : List Nat) ++ ([6011,6013,6027,6029,6030,6032,6091,6092,6093,6096,6097,6111,6112,6115,6116] : List Nat) := by decide +kernel
  change fourthDomain 6 1 = (fourthDomain 5 1).filter (keep 5)
  rw [partition]
  simp only [List.filter_append]
  rw [stage5_block0, stage5_block1]
  decide +kernel
#print axioms stage5

private theorem stage6_block0 :
    ([4412,4413,4414,4415,4416,4458,4477,4478,4508,4509,4510,4511,4512,6007,6008,6010] : List Nat).filter (keep 6) = [4412,4413,4414,4415,4416,4458,4477,4478,4508,4509,4510,4511,4512,6007,6008,6010] := by
  decide +kernel

private theorem stage6_block1 :
    ([6011,6013,6027,6029,6030,6032,6091,6092,6093,6096,6097,6111,6112,6115,6116] : List Nat).filter (keep 6) = [6011,6013,6027,6029,6030,6032,6091,6092,6093,6096,6097,6111,6112,6115,6116] := by
  decide +kernel

private theorem stage6 :
    fourthDomain 7 1 = fourthPrune 6 1 := by
  have partition : fourthDomain 6 1 =
      ([4412,4413,4414,4415,4416,4458,4477,4478,4508,4509,4510,4511,4512,6007,6008,6010] : List Nat) ++ ([6011,6013,6027,6029,6030,6032,6091,6092,6093,6096,6097,6111,6112,6115,6116] : List Nat) := by decide +kernel
  change fourthDomain 7 1 = (fourthDomain 6 1).filter (keep 6)
  rw [partition]
  simp only [List.filter_append]
  rw [stage6_block0, stage6_block1]
  decide +kernel
#print axioms stage6

private theorem stage7_block0 :
    ([4412,4413,4414,4415,4416,4458,4477,4478,4508,4509,4510,4511,4512,6007,6008,6010] : List Nat).filter (keep 7) = [4412,4413,4414,4415,4416,4458,4477,4478,4508,4509,4510,4511,4512,6007,6008,6010] := by
  decide +kernel

private theorem stage7_block1 :
    ([6011,6013,6027,6029,6030,6032,6091,6092,6093,6096,6097,6111,6112,6115,6116] : List Nat).filter (keep 7) = [6011,6013,6027,6029,6030,6032,6091,6092,6093,6096,6097,6111,6112,6115,6116] := by
  decide +kernel

private theorem stage7 :
    fourthDomain 8 1 = fourthPrune 7 1 := by
  have partition : fourthDomain 7 1 =
      ([4412,4413,4414,4415,4416,4458,4477,4478,4508,4509,4510,4511,4512,6007,6008,6010] : List Nat) ++ ([6011,6013,6027,6029,6030,6032,6091,6092,6093,6096,6097,6111,6112,6115,6116] : List Nat) := by decide +kernel
  change fourthDomain 8 1 = (fourthDomain 7 1).filter (keep 7)
  rw [partition]
  simp only [List.filter_append]
  rw [stage7_block0, stage7_block1]
  decide +kernel
#print axioms stage7

theorem prune_checked (k : Fin 8) :
    fourthDomain (k.val+1) 1 = fourthPrune k.val 1 := by
  have hk : k.val=0 ∨ k.val=1 ∨ k.val=2 ∨ k.val=3 ∨ k.val=4 ∨ k.val=5 ∨ k.val=6 ∨ k.val=7 := by omega
  rcases hk with hk|hk|hk|hk|hk|hk|hk|hk
  · simpa only [hk] using stage0
  · simpa only [hk] using stage1
  · simpa only [hk] using stage2
  · simpa only [hk] using stage3
  · simpa only [hk] using stage4
  · simpa only [hk] using stage5
  · simpa only [hk] using stage6
  · simpa only [hk] using stage7

#print axioms prune_checked
end W20ScalarT240.FourthCertificates.P1

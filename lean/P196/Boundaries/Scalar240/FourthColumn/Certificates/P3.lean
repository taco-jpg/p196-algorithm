import P196.Boundaries.Scalar240.FourthColumn.FourthData

/-! Exact original filter equality, split into small concrete input blocks. -/
namespace W20ScalarT240.FourthCertificates.P3
set_option autoImplicit false
set_option maxHeartbeats 256000000
set_option maxRecDepth 20000
set_option Elab.async false
attribute [local irreducible] fourthStages fourthDomain fourthPairB

private def keep (stage a : Nat) : Bool :=
  (fourthDomain stage 2).any (fun b => fourthPairB 2 b a) &&
  (fourthDomain stage 4).any (fun b => fourthPairB 3 a b)

private theorem stage0_block0 :
    ([3781,3782,3783,3784,3785,3786,3787,3788,3789,3790,3791,3792,3793,3794,3795,3796] : List Nat).filter (keep 0) = [3790,3791,3792,3793,3794,3795] := by
  decide +kernel

private theorem stage0_block1 :
    ([3797,3798,3799,3800,3801,3802,3803,3804,3805,3806,3807,3808,3809,3810,3811,3812] : List Nat).filter (keep 0) = [3809,3810,3811,3812] := by
  decide +kernel

private theorem stage0_block2 :
    ([3813,3814,3815,3816,3817,3818,3819,3820,3821,3822,3823,3824,3825,3826,3827,3828] : List Nat).filter (keep 0) = [3813,3814,3815,3828] := by
  decide +kernel

private theorem stage0_block3 :
    ([3829,3830,3831,3832,3833,3834,3835,3836,3837,3838,3839,3840,3841,3842,3843,3844] : List Nat).filter (keep 0) = [3829,3830,3831,3832,3833,3834,3835] := by
  decide +kernel

private theorem stage0_block4 :
    ([3845,3846,3847,3848,3849,3850,3851,3852,3853,3854,3855,3856,3895,3896,3897,3898] : List Nat).filter (keep 0) = [3847,3848,3849,3850,3851,3852,3853,3854,3855,3895,3896,3897,3898] := by
  decide +kernel

private theorem stage0_block5 :
    ([3899,3900,3901,3902,3903,3904,3905,3906,3907,3908,3909,3910,3911,3912,3913,4560] : List Nat).filter (keep 0) = [3899,3900,3901,3902,3903,3904] := by
  decide +kernel

private theorem stage0_block6 :
    ([4561,4562,4563,4564,4565,4566,4567,4568,4569,4570,4571,4572,4573,4574,4575,4576] : List Nat).filter (keep 0) = [4569,4570,4571,4572,4573,4574,4575] := by
  decide +kernel

private theorem stage0_block7 :
    ([4577,4578,4579,4580,4581,4582,4583,4584,4585,4586,4587,4588,4589,4590,4591,4592] : List Nat).filter (keep 0) = [4588,4589,4590,4591,4592] := by
  decide +kernel

private theorem stage0_block8 :
    ([4593,4594,4595,4596,4597,4598,4599,4600,4601,4602,4603,4604,4605,4606,4607,4608] : List Nat).filter (keep 0) = [4593,4594,4595,4604,4605,4606,4607] := by
  decide +kernel

private theorem stage0_block9 :
    ([4609,4610,4611,4612,4613,4614,4615,4616,4655,4656,4657,4658,4659,4660,4661,4662] : List Nat).filter (keep 0) = [4655,4656,4657,4658,4659,4660,4661,4662] := by
  decide +kernel

private theorem stage0_block10 :
    ([4663,4664,4665,4666,4667,4668,4669,4670,4671,4672,4673,5415,5416,5417,5418,5419] : List Nat).filter (keep 0) = [4663,4664] := by
  decide +kernel

private theorem stage0_block11 :
    ([5420,5421,5422,5423,5424,5425,5426,5427,5428,5429,5430,5431,5432,5433,5434,5435] : List Nat).filter (keep 0) = [5424,5425] := by
  decide +kernel

private theorem stage0_block12 :
    ([5436,5437,5438,5439,5440,5441,5442,5443,5444,5445,5446,5447,5448,5449,5450,5451] : List Nat).filter (keep 0) = [5443,5444,5445] := by
  decide +kernel

private theorem stage0_block13 :
    ([5452,5453,5454,5455,5456,5457,5458,5459,5460,5461,5462,5463,5464,5465,5466,5467] : List Nat).filter (keep 0) = [5462,5463,5464,5465] := by
  decide +kernel

private theorem stage0_block14 :
    ([5468,5469,5470,5471,5491,5492,5493,5494,5495,5496,5497,5498,5499,5500,5501,5502] : List Nat).filter (keep 0) = [5495,5496,5497,5498,5499,5500] := by
  decide +kernel

private theorem stage0_block15 :
    ([5503,5504,5505,5506,5507,5508,5509,5510,5511,5512,5513,5514,5515,5516,5517,5518] : List Nat).filter (keep 0) = [5515,5516,5517,5518] := by
  decide +kernel

private theorem stage0_block16 :
    ([5519,5520,5521,5522,5523,5524,5525,5526,5527,5528,5529,5530,5531,5532,5533,5534] : List Nat).filter (keep 0) = [5519] := by
  decide +kernel

private theorem stage0_block17 :
    ([5535,5536,5537,5538,5539,5540,5541,5542,5543,5544,5545,5546,5547,5548,5549,5550] : List Nat).filter (keep 0) = [5535,5536,5537,5538] := by
  decide +kernel

private theorem stage0_block18 :
    ([5551,5552,5553,5554,5555,5556,5557,5558,5559,5560,5561,5562,5563,5564,5565,5566] : List Nat).filter (keep 0) = [5555,5556,5557] := by
  decide +kernel

private theorem stage0_block19 :
    ([5586,5587,5588,5589,5590,5591,5592,5593,5594,5595,5596,5597,5598,5599,5600,5601] : List Nat).filter (keep 0) = [5586,5587,5588,5589,5590,5591,5592,5593,5594,5595] := by
  decide +kernel

private theorem stage0_block20 :
    ([5602,5603,5604] : List Nat).filter (keep 0) = [] := by
  decide +kernel

private theorem stage0 :
    fourthDomain 1 3 = fourthPrune 0 3 := by
  have partition : fourthDomain 0 3 =
      ([3781,3782,3783,3784,3785,3786,3787,3788,3789,3790,3791,3792,3793,3794,3795,3796] : List Nat) ++ ([3797,3798,3799,3800,3801,3802,3803,3804,3805,3806,3807,3808,3809,3810,3811,3812] : List Nat) ++ ([3813,3814,3815,3816,3817,3818,3819,3820,3821,3822,3823,3824,3825,3826,3827,3828] : List Nat) ++ ([3829,3830,3831,3832,3833,3834,3835,3836,3837,3838,3839,3840,3841,3842,3843,3844] : List Nat) ++ ([3845,3846,3847,3848,3849,3850,3851,3852,3853,3854,3855,3856,3895,3896,3897,3898] : List Nat) ++ ([3899,3900,3901,3902,3903,3904,3905,3906,3907,3908,3909,3910,3911,3912,3913,4560] : List Nat) ++ ([4561,4562,4563,4564,4565,4566,4567,4568,4569,4570,4571,4572,4573,4574,4575,4576] : List Nat) ++ ([4577,4578,4579,4580,4581,4582,4583,4584,4585,4586,4587,4588,4589,4590,4591,4592] : List Nat) ++ ([4593,4594,4595,4596,4597,4598,4599,4600,4601,4602,4603,4604,4605,4606,4607,4608] : List Nat) ++ ([4609,4610,4611,4612,4613,4614,4615,4616,4655,4656,4657,4658,4659,4660,4661,4662] : List Nat) ++ ([4663,4664,4665,4666,4667,4668,4669,4670,4671,4672,4673,5415,5416,5417,5418,5419] : List Nat) ++ ([5420,5421,5422,5423,5424,5425,5426,5427,5428,5429,5430,5431,5432,5433,5434,5435] : List Nat) ++ ([5436,5437,5438,5439,5440,5441,5442,5443,5444,5445,5446,5447,5448,5449,5450,5451] : List Nat) ++ ([5452,5453,5454,5455,5456,5457,5458,5459,5460,5461,5462,5463,5464,5465,5466,5467] : List Nat) ++ ([5468,5469,5470,5471,5491,5492,5493,5494,5495,5496,5497,5498,5499,5500,5501,5502] : List Nat) ++ ([5503,5504,5505,5506,5507,5508,5509,5510,5511,5512,5513,5514,5515,5516,5517,5518] : List Nat) ++ ([5519,5520,5521,5522,5523,5524,5525,5526,5527,5528,5529,5530,5531,5532,5533,5534] : List Nat) ++ ([5535,5536,5537,5538,5539,5540,5541,5542,5543,5544,5545,5546,5547,5548,5549,5550] : List Nat) ++ ([5551,5552,5553,5554,5555,5556,5557,5558,5559,5560,5561,5562,5563,5564,5565,5566] : List Nat) ++ ([5586,5587,5588,5589,5590,5591,5592,5593,5594,5595,5596,5597,5598,5599,5600,5601] : List Nat) ++ ([5602,5603,5604] : List Nat) := by decide +kernel
  change fourthDomain 1 3 = (fourthDomain 0 3).filter (keep 0)
  rw [partition]
  simp only [List.filter_append]
  rw [stage0_block0, stage0_block1, stage0_block2, stage0_block3, stage0_block4, stage0_block5, stage0_block6, stage0_block7, stage0_block8, stage0_block9, stage0_block10, stage0_block11, stage0_block12, stage0_block13, stage0_block14, stage0_block15, stage0_block16, stage0_block17, stage0_block18, stage0_block19, stage0_block20]
  decide +kernel
#print axioms stage0

private theorem stage1_block0 :
    ([3790,3791,3792,3793,3794,3795,3809,3810,3811,3812,3813,3814,3815,3828,3829,3830] : List Nat).filter (keep 1) = [3790,3791,3792,3793,3794,3795,3809,3810,3811,3812,3813,3814,3815,3828,3829,3830] := by
  decide +kernel

private theorem stage1_block1 :
    ([3831,3832,3833,3834,3835,3847,3848,3849,3850,3851,3852,3853,3854,3855,3895,3896] : List Nat).filter (keep 1) = [3831,3832,3833,3834,3835,3847,3848,3849,3850,3851,3852,3853,3854,3855,3895,3896] := by
  decide +kernel

private theorem stage1_block2 :
    ([3897,3898,3899,3900,3901,3902,3903,3904,4569,4570,4571,4572,4573,4574,4575,4588] : List Nat).filter (keep 1) = [3897,3898,3899,3900,3901,3902,3903,3904,4569,4570,4571,4572,4573,4574,4575,4588] := by
  decide +kernel

private theorem stage1_block3 :
    ([4589,4590,4591,4592,4593,4594,4595,4604,4605,4606,4607,4655,4656,4657,4658,4659] : List Nat).filter (keep 1) = [4589,4590,4591,4592,4593,4594,4595,4604,4605,4606,4607,4655,4656,4657,4658,4659] := by
  decide +kernel

private theorem stage1_block4 :
    ([4660,4661,4662,4663,4664,5424,5425,5443,5444,5445,5462,5463,5464,5465,5495,5496] : List Nat).filter (keep 1) = [4660,4661,4662,4663,4664,5424,5425,5443,5444,5445,5462,5463,5464,5465,5495,5496] := by
  decide +kernel

private theorem stage1_block5 :
    ([5497,5498,5499,5500,5515,5516,5517,5518,5519,5535,5536,5537,5538,5555,5556,5557] : List Nat).filter (keep 1) = [5497,5498,5499,5500,5515,5516,5517,5518,5519,5535,5536,5537,5538,5555,5556,5557] := by
  decide +kernel

private theorem stage1_block6 :
    ([5586,5587,5588,5589,5590,5591,5592,5593,5594,5595] : List Nat).filter (keep 1) = [5590,5591,5592,5593,5594,5595] := by
  decide +kernel

private theorem stage1 :
    fourthDomain 2 3 = fourthPrune 1 3 := by
  have partition : fourthDomain 1 3 =
      ([3790,3791,3792,3793,3794,3795,3809,3810,3811,3812,3813,3814,3815,3828,3829,3830] : List Nat) ++ ([3831,3832,3833,3834,3835,3847,3848,3849,3850,3851,3852,3853,3854,3855,3895,3896] : List Nat) ++ ([3897,3898,3899,3900,3901,3902,3903,3904,4569,4570,4571,4572,4573,4574,4575,4588] : List Nat) ++ ([4589,4590,4591,4592,4593,4594,4595,4604,4605,4606,4607,4655,4656,4657,4658,4659] : List Nat) ++ ([4660,4661,4662,4663,4664,5424,5425,5443,5444,5445,5462,5463,5464,5465,5495,5496] : List Nat) ++ ([5497,5498,5499,5500,5515,5516,5517,5518,5519,5535,5536,5537,5538,5555,5556,5557] : List Nat) ++ ([5586,5587,5588,5589,5590,5591,5592,5593,5594,5595] : List Nat) := by decide +kernel
  change fourthDomain 2 3 = (fourthDomain 1 3).filter (keep 1)
  rw [partition]
  simp only [List.filter_append]
  rw [stage1_block0, stage1_block1, stage1_block2, stage1_block3, stage1_block4, stage1_block5, stage1_block6]
  decide +kernel
#print axioms stage1

private theorem stage2_block0 :
    ([3790,3791,3792,3793,3794,3795,3809,3810,3811,3812,3813,3814,3815,3828,3829,3830] : List Nat).filter (keep 2) = [3790,3791,3792,3793,3794,3795,3809,3810,3811,3812,3813,3814,3815] := by
  decide +kernel

private theorem stage2_block1 :
    ([3831,3832,3833,3834,3835,3847,3848,3849,3850,3851,3852,3853,3854,3855,3895,3896] : List Nat).filter (keep 2) = [3831,3832,3833,3835,3849,3850,3851,3852,3853,3854,3855,3895,3896] := by
  decide +kernel

private theorem stage2_block2 :
    ([3897,3898,3899,3900,3901,3902,3903,3904,4569,4570,4571,4572,4573,4574,4575,4588] : List Nat).filter (keep 2) = [3897,3898,3899,3900,3901,3902,3904,4569,4570,4571,4574,4575,4588] := by
  decide +kernel

private theorem stage2_block3 :
    ([4589,4590,4591,4592,4593,4594,4595,4604,4605,4606,4607,4655,4656,4657,4658,4659] : List Nat).filter (keep 2) = [4589,4593,4607,4655,4656,4659] := by
  decide +kernel

private theorem stage2_block4 :
    ([4660,4661,4662,4663,4664,5424,5425,5443,5444,5445,5462,5463,5464,5465,5495,5496] : List Nat).filter (keep 2) = [4660,4664,5425,5443,5462,5464,5465,5495,5496] := by
  decide +kernel

private theorem stage2_block5 :
    ([5497,5498,5499,5500,5515,5516,5517,5518,5519,5535,5536,5537,5538,5555,5556,5557] : List Nat).filter (keep 2) = [5497,5498,5499,5500,5515,5516,5517,5518,5536,5537,5538,5555,5556,5557] := by
  decide +kernel

private theorem stage2_block6 :
    ([5590,5591,5592,5593,5594,5595] : List Nat).filter (keep 2) = [5590,5591,5592,5593,5594,5595] := by
  decide +kernel

private theorem stage2 :
    fourthDomain 3 3 = fourthPrune 2 3 := by
  have partition : fourthDomain 2 3 =
      ([3790,3791,3792,3793,3794,3795,3809,3810,3811,3812,3813,3814,3815,3828,3829,3830] : List Nat) ++ ([3831,3832,3833,3834,3835,3847,3848,3849,3850,3851,3852,3853,3854,3855,3895,3896] : List Nat) ++ ([3897,3898,3899,3900,3901,3902,3903,3904,4569,4570,4571,4572,4573,4574,4575,4588] : List Nat) ++ ([4589,4590,4591,4592,4593,4594,4595,4604,4605,4606,4607,4655,4656,4657,4658,4659] : List Nat) ++ ([4660,4661,4662,4663,4664,5424,5425,5443,5444,5445,5462,5463,5464,5465,5495,5496] : List Nat) ++ ([5497,5498,5499,5500,5515,5516,5517,5518,5519,5535,5536,5537,5538,5555,5556,5557] : List Nat) ++ ([5590,5591,5592,5593,5594,5595] : List Nat) := by decide +kernel
  change fourthDomain 3 3 = (fourthDomain 2 3).filter (keep 2)
  rw [partition]
  simp only [List.filter_append]
  rw [stage2_block0, stage2_block1, stage2_block2, stage2_block3, stage2_block4, stage2_block5, stage2_block6]
  decide +kernel
#print axioms stage2

private theorem stage3_block0 :
    ([3790,3791,3792,3793,3794,3795,3809,3810,3811,3812,3813,3814,3815,3831,3832,3833] : List Nat).filter (keep 3) = [3790,3791,3793,3794,3795,3809,3810,3811,3812,3813,3815,3831,3832,3833] := by
  decide +kernel

private theorem stage3_block1 :
    ([3835,3849,3850,3851,3852,3853,3854,3855,3895,3896,3897,3898,3899,3900,3901,3902] : List Nat).filter (keep 3) = [3835,3850,3851,3852,3854,3855,3895,3896,3897,3898,3899,3900,3901,3902] := by
  decide +kernel

private theorem stage3_block2 :
    ([3904,4569,4570,4571,4574,4575,4588,4589,4593,4607,4655,4656,4659,4660,4664,5425] : List Nat).filter (keep 3) = [3904,4569,4588,4589,4593,4607,4659,4664,5425] := by
  decide +kernel

private theorem stage3_block3 :
    ([5443,5462,5464,5465,5495,5496,5497,5498,5499,5500,5515,5516,5517,5518,5536,5537] : List Nat).filter (keep 3) = [5443,5462,5465,5495,5496,5498,5499,5515,5516,5517,5518,5536,5537] := by
  decide +kernel

private theorem stage3_block4 :
    ([5538,5555,5556,5557,5590,5591,5592,5593,5594,5595] : List Nat).filter (keep 3) = [5555,5556,5590,5591,5592,5593,5595] := by
  decide +kernel

private theorem stage3 :
    fourthDomain 4 3 = fourthPrune 3 3 := by
  have partition : fourthDomain 3 3 =
      ([3790,3791,3792,3793,3794,3795,3809,3810,3811,3812,3813,3814,3815,3831,3832,3833] : List Nat) ++ ([3835,3849,3850,3851,3852,3853,3854,3855,3895,3896,3897,3898,3899,3900,3901,3902] : List Nat) ++ ([3904,4569,4570,4571,4574,4575,4588,4589,4593,4607,4655,4656,4659,4660,4664,5425] : List Nat) ++ ([5443,5462,5464,5465,5495,5496,5497,5498,5499,5500,5515,5516,5517,5518,5536,5537] : List Nat) ++ ([5538,5555,5556,5557,5590,5591,5592,5593,5594,5595] : List Nat) := by decide +kernel
  change fourthDomain 4 3 = (fourthDomain 3 3).filter (keep 3)
  rw [partition]
  simp only [List.filter_append]
  rw [stage3_block0, stage3_block1, stage3_block2, stage3_block3, stage3_block4]
  decide +kernel
#print axioms stage3

private theorem stage4_block0 :
    ([3790,3791,3793,3794,3795,3809,3810,3811,3812,3813,3815,3831,3832,3833,3835,3850] : List Nat).filter (keep 4) = [3790,3791,3793,3794,3795,3809,3810,3811,3812,3813,3815,3831,3832,3833,3835,3850] := by
  decide +kernel

private theorem stage4_block1 :
    ([3851,3852,3854,3855,3895,3896,3897,3898,3899,3900,3901,3902,3904,4569,4588,4589] : List Nat).filter (keep 4) = [3851,3852,3854,3855,3895,3896,3897,3898,3899,3900,3901,3902,3904,4569,4588,4589] := by
  decide +kernel

private theorem stage4_block2 :
    ([4593,4607,4659,4664,5425,5443,5462,5465,5495,5496,5498,5499,5515,5516,5517,5518] : List Nat).filter (keep 4) = [4593,4607,4659,4664,5425,5443,5462,5465,5495,5496,5498,5499,5515,5516,5517,5518] := by
  decide +kernel

private theorem stage4_block3 :
    ([5536,5537,5555,5556,5590,5591,5592,5593,5595] : List Nat).filter (keep 4) = [5536,5537,5555,5556,5590,5591,5592,5593,5595] := by
  decide +kernel

private theorem stage4 :
    fourthDomain 5 3 = fourthPrune 4 3 := by
  have partition : fourthDomain 4 3 =
      ([3790,3791,3793,3794,3795,3809,3810,3811,3812,3813,3815,3831,3832,3833,3835,3850] : List Nat) ++ ([3851,3852,3854,3855,3895,3896,3897,3898,3899,3900,3901,3902,3904,4569,4588,4589] : List Nat) ++ ([4593,4607,4659,4664,5425,5443,5462,5465,5495,5496,5498,5499,5515,5516,5517,5518] : List Nat) ++ ([5536,5537,5555,5556,5590,5591,5592,5593,5595] : List Nat) := by decide +kernel
  change fourthDomain 5 3 = (fourthDomain 4 3).filter (keep 4)
  rw [partition]
  simp only [List.filter_append]
  rw [stage4_block0, stage4_block1, stage4_block2, stage4_block3]
  decide +kernel
#print axioms stage4

private theorem stage5_block0 :
    ([3790,3791,3793,3794,3795,3809,3810,3811,3812,3813,3815,3831,3832,3833,3835,3850] : List Nat).filter (keep 5) = [3790,3791,3793,3794,3795,3809,3810,3811,3812,3813,3815,3831,3832,3833,3835,3850] := by
  decide +kernel

private theorem stage5_block1 :
    ([3851,3852,3854,3855,3895,3896,3897,3898,3899,3900,3901,3902,3904,4569,4588,4589] : List Nat).filter (keep 5) = [3851,3852,3854,3855,3895,3896,3897,3898,3899,3900,3901,3902,3904,4569,4588,4589] := by
  decide +kernel

private theorem stage5_block2 :
    ([4593,4607,4659,4664,5425,5443,5462,5465,5495,5496,5498,5499,5515,5516,5517,5518] : List Nat).filter (keep 5) = [4593,4607,4659,4664,5425,5443,5462,5465,5495,5496,5498,5499,5515,5516,5517,5518] := by
  decide +kernel

private theorem stage5_block3 :
    ([5536,5537,5555,5556,5590,5591,5592,5593,5595] : List Nat).filter (keep 5) = [5536,5537,5555,5556,5590,5591,5592,5593,5595] := by
  decide +kernel

private theorem stage5 :
    fourthDomain 6 3 = fourthPrune 5 3 := by
  have partition : fourthDomain 5 3 =
      ([3790,3791,3793,3794,3795,3809,3810,3811,3812,3813,3815,3831,3832,3833,3835,3850] : List Nat) ++ ([3851,3852,3854,3855,3895,3896,3897,3898,3899,3900,3901,3902,3904,4569,4588,4589] : List Nat) ++ ([4593,4607,4659,4664,5425,5443,5462,5465,5495,5496,5498,5499,5515,5516,5517,5518] : List Nat) ++ ([5536,5537,5555,5556,5590,5591,5592,5593,5595] : List Nat) := by decide +kernel
  change fourthDomain 6 3 = (fourthDomain 5 3).filter (keep 5)
  rw [partition]
  simp only [List.filter_append]
  rw [stage5_block0, stage5_block1, stage5_block2, stage5_block3]
  decide +kernel
#print axioms stage5

private theorem stage6_block0 :
    ([3790,3791,3793,3794,3795,3809,3810,3811,3812,3813,3815,3831,3832,3833,3835,3850] : List Nat).filter (keep 6) = [3790,3791,3793,3794,3795,3809,3810,3811,3812,3813,3815,3831,3832,3833,3835,3850] := by
  decide +kernel

private theorem stage6_block1 :
    ([3851,3852,3854,3855,3895,3896,3897,3898,3899,3900,3901,3902,3904,4569,4588,4589] : List Nat).filter (keep 6) = [3851,3852,3854,3855,3895,3896,3897,3898,3899,3900,3901,3902,3904,4569,4588,4589] := by
  decide +kernel

private theorem stage6_block2 :
    ([4593,4607,4659,4664,5425,5443,5462,5465,5495,5496,5498,5499,5515,5516,5517,5518] : List Nat).filter (keep 6) = [4593,4607,4659,4664,5425,5443,5462,5465,5495,5496,5498,5499,5515,5516,5517,5518] := by
  decide +kernel

private theorem stage6_block3 :
    ([5536,5537,5555,5556,5590,5591,5592,5593,5595] : List Nat).filter (keep 6) = [5536,5537,5555,5556,5590,5591,5592,5593,5595] := by
  decide +kernel

private theorem stage6 :
    fourthDomain 7 3 = fourthPrune 6 3 := by
  have partition : fourthDomain 6 3 =
      ([3790,3791,3793,3794,3795,3809,3810,3811,3812,3813,3815,3831,3832,3833,3835,3850] : List Nat) ++ ([3851,3852,3854,3855,3895,3896,3897,3898,3899,3900,3901,3902,3904,4569,4588,4589] : List Nat) ++ ([4593,4607,4659,4664,5425,5443,5462,5465,5495,5496,5498,5499,5515,5516,5517,5518] : List Nat) ++ ([5536,5537,5555,5556,5590,5591,5592,5593,5595] : List Nat) := by decide +kernel
  change fourthDomain 7 3 = (fourthDomain 6 3).filter (keep 6)
  rw [partition]
  simp only [List.filter_append]
  rw [stage6_block0, stage6_block1, stage6_block2, stage6_block3]
  decide +kernel
#print axioms stage6

private theorem stage7_block0 :
    ([3790,3791,3793,3794,3795,3809,3810,3811,3812,3813,3815,3831,3832,3833,3835,3850] : List Nat).filter (keep 7) = [3790,3791,3793,3794,3795,3809,3810,3811,3812,3813,3815,3831,3832,3833,3835,3850] := by
  decide +kernel

private theorem stage7_block1 :
    ([3851,3852,3854,3855,3895,3896,3897,3898,3899,3900,3901,3902,3904,4569,4588,4589] : List Nat).filter (keep 7) = [3851,3852,3854,3855,3895,3896,3897,3898,3899,3900,3901,3902,3904,4569,4588,4589] := by
  decide +kernel

private theorem stage7_block2 :
    ([4593,4607,4659,4664,5425,5443,5462,5465,5495,5496,5498,5499,5515,5516,5517,5518] : List Nat).filter (keep 7) = [4593,4607,4659,4664,5425,5443,5462,5465,5495,5496,5498,5499,5515,5516,5517,5518] := by
  decide +kernel

private theorem stage7_block3 :
    ([5536,5537,5555,5556,5590,5591,5592,5593,5595] : List Nat).filter (keep 7) = [5536,5537,5555,5556,5590,5591,5592,5593,5595] := by
  decide +kernel

private theorem stage7 :
    fourthDomain 8 3 = fourthPrune 7 3 := by
  have partition : fourthDomain 7 3 =
      ([3790,3791,3793,3794,3795,3809,3810,3811,3812,3813,3815,3831,3832,3833,3835,3850] : List Nat) ++ ([3851,3852,3854,3855,3895,3896,3897,3898,3899,3900,3901,3902,3904,4569,4588,4589] : List Nat) ++ ([4593,4607,4659,4664,5425,5443,5462,5465,5495,5496,5498,5499,5515,5516,5517,5518] : List Nat) ++ ([5536,5537,5555,5556,5590,5591,5592,5593,5595] : List Nat) := by decide +kernel
  change fourthDomain 8 3 = (fourthDomain 7 3).filter (keep 7)
  rw [partition]
  simp only [List.filter_append]
  rw [stage7_block0, stage7_block1, stage7_block2, stage7_block3]
  decide +kernel
#print axioms stage7

theorem prune_checked (k : Fin 8) :
    fourthDomain (k.val+1) 3 = fourthPrune k.val 3 := by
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
end W20ScalarT240.FourthCertificates.P3

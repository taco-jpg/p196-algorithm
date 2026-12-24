import P196.Boundaries.Scalar240.FourthColumn.FourthData

/-! Exact original filter equality, split into small concrete input blocks. -/
namespace W20ScalarT240.FourthCertificates.P4
set_option autoImplicit false
set_option maxHeartbeats 256000000
set_option maxRecDepth 20000
set_option Elab.async false
attribute [local irreducible] fourthStages fourthDomain fourthPairB

private def keep (stage a : Nat) : Bool :=
  (fourthDomain stage 3).any (fun b => fourthPairB 3 b a) &&
  (fourthDomain stage 5).any (fun b => fourthPairB 4 a b)

private theorem stage0_block0 :
    ([722,723,724,725,726,727,728,729,730,731,732,733,734,735,736,737] : List Nat).filter (keep 0) = [722,723,724,725,726,727,728,729,730,731,732,733,734,735,736,737] := by
  decide +kernel

private theorem stage0_block1 :
    ([738,739,740,760,761,762,763,764,765,766,767,768,769,770,771,772] : List Nat).filter (keep 0) = [738,739,740,760,761,762,763,764,765,766,767,768,769,770,771,772] := by
  decide +kernel

private theorem stage0_block2 :
    ([773,774,775,776,777,778,798,799,800,801,802,803,804,805,806,807] : List Nat).filter (keep 0) = [773,774,775,776,777,778,798,799,800,801,802,803,804,805,806,807] := by
  decide +kernel

private theorem stage0_block3 :
    ([808,809,810,811,812,813,814,815,816,836,837,838,839,840,841,842] : List Nat).filter (keep 0) = [808,809,810,811,812,813,814,815,816,836,837,838,839,840,841,842] := by
  decide +kernel

private theorem stage0_block4 :
    ([843,844,845,846,847,848,849,850,851,852,853,854,931,932,933,934] : List Nat).filter (keep 0) = [843,844,845,846,847,848,849,850,851,852,853,854,932,933,934] := by
  decide +kernel

private theorem stage0_block5 :
    ([935,936,937,938,939,940,941,942,943,944,945,946,947,948,949,2280] : List Nat).filter (keep 0) = [935,936,937,938,939,940,941,942,943,944,945,946,947,948,949,2280] := by
  decide +kernel

private theorem stage0_block6 :
    ([2281,2282,2283,2284,2285,2286,2287,2288,2289,2290,2291,2292,2293,2294,2295,2296] : List Nat).filter (keep 0) = [2281,2282,2283,2284,2285,2286,2287,2288,2289,2290,2291,2292,2293,2294,2295,2296] := by
  decide +kernel

private theorem stage0_block7 :
    ([2297,2298,2318,2319,2320,2321,2322,2323,2324,2325,2326,2327,2328,2329,2330,2331] : List Nat).filter (keep 0) = [2297,2298,2318,2319,2320,2321,2322,2323,2324,2325,2326,2327,2328,2329,2330,2331] := by
  decide +kernel

private theorem stage0_block8 :
    ([2332,2333,2334,2335,2336,2337,2338,2339,2340,2341,2342,2343,2344,2345,2346,2347] : List Nat).filter (keep 0) = [2332,2333,2334,2335,2336,2346,2347] := by
  decide +kernel

private theorem stage0_block9 :
    ([2348,2349,2350,2351,2352,2353,2354,2355,2451,2452,2453,2454,2455,2456,2457,2458] : List Nat).filter (keep 0) = [2348,2349,2350,2351,2352,2353,2354,2355,2452,2453,2454,2455,2456,2457,2458] := by
  decide +kernel

private theorem stage0_block10 :
    ([2459,2460,2461,2462,2463,2464,2465,2466,2467,2468,2469,4009,4010,4011,4012,4013] : List Nat).filter (keep 0) = [2459,2460,2461,2462,2463,2464,2465,2466,2467,2468,2469,4009,4010,4011,4012,4013] := by
  decide +kernel

private theorem stage0_block11 :
    ([4014,4015,4016,4017,4018,4019,4020,4021,4022,4023,4024,4025,4026,4027,4047,4048] : List Nat).filter (keep 0) = [4014,4015,4016,4017,4018,4019,4020,4021,4022,4023,4024,4025,4026,4047,4048] := by
  decide +kernel

private theorem stage0_block12 :
    ([4049,4050,4051,4052,4053,4054,4055,4056,4057,4058,4059,4060,4061,4062,4063,4064] : List Nat).filter (keep 0) = [4049,4050,4051,4052,4053,4054,4055,4056,4057,4058,4059,4060,4061,4062,4063,4064] := by
  decide +kernel

private theorem stage0_block13 :
    ([4065,4085,4086,4087,4088,4089,4090,4091,4092,4093,4094,4095,4096,4097,4098,4099] : List Nat).filter (keep 0) = [4085,4086,4087,4088,4089,4090,4091,4092,4093,4094,4095,4096,4097,4098,4099] := by
  decide +kernel

private theorem stage0_block14 :
    ([4100,4101,4102,4103,4142,4143,4144,4145,4146,4147,4148,4149,4150,4151,4152,4153] : List Nat).filter (keep 0) = [4100,4101,4102,4151,4152,4153] := by
  decide +kernel

private theorem stage0_block15 :
    ([4154,4155,4156,4157,4158,4159,4160,4180,4181,4182,4183,4184,4185,4186,4187,4188] : List Nat).filter (keep 0) = [4154,4155,4156,4157,4158,4159,4160,4180,4181,4182,4183,4184,4185,4186,4187,4188] := by
  decide +kernel

private theorem stage0_block16 :
    ([4189,4190,4191,4192,4193,4194,4195,4196,4197,4198,4218,4219,4220,4221,4222,4223] : List Nat).filter (keep 0) = [4189,4190,4191,4192,4193,4194,4195,4196,4197,4198,4218,4219,4220,4221,4222,4223] := by
  decide +kernel

private theorem stage0_block17 :
    ([4224,4225,4226,4227,4228,4229,4230,4231,4232,4233,4234,4235,4236,4256,4257,4258] : List Nat).filter (keep 0) = [4224,4225,4226,4227,4228,4229,4230,4231,4232,4233,4234,4235,4236,4256,4257,4258] := by
  decide +kernel

private theorem stage0_block18 :
    ([4259,4260,4261,4262,4263,4264,4265,4266,4267,4268,4269,4270,4271,4272,4273,4274] : List Nat).filter (keep 0) = [4259,4260,4261,4262,4263,4264,4265,4266,4267,4268,4269,4270,4271,4272,4273,4274] := by
  decide +kernel

private theorem stage0 :
    fourthDomain 1 4 = fourthPrune 0 4 := by
  have partition : fourthDomain 0 4 =
      ([722,723,724,725,726,727,728,729,730,731,732,733,734,735,736,737] : List Nat) ++ ([738,739,740,760,761,762,763,764,765,766,767,768,769,770,771,772] : List Nat) ++ ([773,774,775,776,777,778,798,799,800,801,802,803,804,805,806,807] : List Nat) ++ ([808,809,810,811,812,813,814,815,816,836,837,838,839,840,841,842] : List Nat) ++ ([843,844,845,846,847,848,849,850,851,852,853,854,931,932,933,934] : List Nat) ++ ([935,936,937,938,939,940,941,942,943,944,945,946,947,948,949,2280] : List Nat) ++ ([2281,2282,2283,2284,2285,2286,2287,2288,2289,2290,2291,2292,2293,2294,2295,2296] : List Nat) ++ ([2297,2298,2318,2319,2320,2321,2322,2323,2324,2325,2326,2327,2328,2329,2330,2331] : List Nat) ++ ([2332,2333,2334,2335,2336,2337,2338,2339,2340,2341,2342,2343,2344,2345,2346,2347] : List Nat) ++ ([2348,2349,2350,2351,2352,2353,2354,2355,2451,2452,2453,2454,2455,2456,2457,2458] : List Nat) ++ ([2459,2460,2461,2462,2463,2464,2465,2466,2467,2468,2469,4009,4010,4011,4012,4013] : List Nat) ++ ([4014,4015,4016,4017,4018,4019,4020,4021,4022,4023,4024,4025,4026,4027,4047,4048] : List Nat) ++ ([4049,4050,4051,4052,4053,4054,4055,4056,4057,4058,4059,4060,4061,4062,4063,4064] : List Nat) ++ ([4065,4085,4086,4087,4088,4089,4090,4091,4092,4093,4094,4095,4096,4097,4098,4099] : List Nat) ++ ([4100,4101,4102,4103,4142,4143,4144,4145,4146,4147,4148,4149,4150,4151,4152,4153] : List Nat) ++ ([4154,4155,4156,4157,4158,4159,4160,4180,4181,4182,4183,4184,4185,4186,4187,4188] : List Nat) ++ ([4189,4190,4191,4192,4193,4194,4195,4196,4197,4198,4218,4219,4220,4221,4222,4223] : List Nat) ++ ([4224,4225,4226,4227,4228,4229,4230,4231,4232,4233,4234,4235,4236,4256,4257,4258] : List Nat) ++ ([4259,4260,4261,4262,4263,4264,4265,4266,4267,4268,4269,4270,4271,4272,4273,4274] : List Nat) := by decide +kernel
  change fourthDomain 1 4 = (fourthDomain 0 4).filter (keep 0)
  rw [partition]
  simp only [List.filter_append]
  rw [stage0_block0, stage0_block1, stage0_block2, stage0_block3, stage0_block4, stage0_block5, stage0_block6, stage0_block7, stage0_block8, stage0_block9, stage0_block10, stage0_block11, stage0_block12, stage0_block13, stage0_block14, stage0_block15, stage0_block16, stage0_block17, stage0_block18]
  decide +kernel
#print axioms stage0

private theorem stage1_block0 :
    ([722,723,724,725,726,727,728,729,730,731,732,733,734,735,736,737] : List Nat).filter (keep 1) = [722,723,724,725,726,727,728,729,730,731,732] := by
  decide +kernel

private theorem stage1_block1 :
    ([738,739,740,760,761,762,763,764,765,766,767,768,769,770,771,772] : List Nat).filter (keep 1) = [760,761,762,763,764,765,766,767,770,771,772] := by
  decide +kernel

private theorem stage1_block2 :
    ([773,774,775,776,777,778,798,799,800,801,802,803,804,805,806,807] : List Nat).filter (keep 1) = [803,804,805,806,807] := by
  decide +kernel

private theorem stage1_block3 :
    ([808,809,810,811,812,813,814,815,816,836,837,838,839,840,841,842] : List Nat).filter (keep 1) = [812,839,840,841,842] := by
  decide +kernel

private theorem stage1_block4 :
    ([843,844,845,846,847,848,849,850,851,852,853,854,932,933,934,935] : List Nat).filter (keep 1) = [843,844,845,848,849,850,851,852,932,933,934,935] := by
  decide +kernel

private theorem stage1_block5 :
    ([936,937,938,939,940,941,942,943,944,945,946,947,948,949,2280,2281] : List Nat).filter (keep 1) = [936,937,938,940,941,942,943,944,945,946,947,2280,2281] := by
  decide +kernel

private theorem stage1_block6 :
    ([2282,2283,2284,2285,2286,2287,2288,2289,2290,2291,2292,2293,2294,2295,2296,2297] : List Nat).filter (keep 1) = [2282,2283,2290,2291,2292] := by
  decide +kernel

private theorem stage1_block7 :
    ([2298,2318,2319,2320,2321,2322,2323,2324,2325,2326,2327,2328,2329,2330,2331,2332] : List Nat).filter (keep 1) = [2318,2319,2328] := by
  decide +kernel

private theorem stage1_block8 :
    ([2333,2334,2335,2336,2346,2347,2348,2349,2350,2351,2352,2353,2354,2355,2452,2453] : List Nat).filter (keep 1) = [2346,2452,2453] := by
  decide +kernel

private theorem stage1_block9 :
    ([2454,2455,2456,2457,2458,2459,2460,2461,2462,2463,2464,2465,2466,2467,2468,2469] : List Nat).filter (keep 1) = [2454,2460,2461,2462,2463] := by
  decide +kernel

private theorem stage1_block10 :
    ([4009,4010,4011,4012,4013,4014,4015,4016,4017,4018,4019,4020,4021,4022,4023,4024] : List Nat).filter (keep 1) = [4009,4010] := by
  decide +kernel

private theorem stage1_block11 :
    ([4025,4026,4047,4048,4049,4050,4051,4052,4053,4054,4055,4056,4057,4058,4059,4060] : List Nat).filter (keep 1) = [4056] := by
  decide +kernel

private theorem stage1_block12 :
    ([4061,4062,4063,4064,4085,4086,4087,4088,4089,4090,4091,4092,4093,4094,4095,4096] : List Nat).filter (keep 1) = [4088,4089,4090,4094] := by
  decide +kernel

private theorem stage1_block13 :
    ([4097,4098,4099,4100,4101,4102,4151,4152,4153,4154,4155,4156,4157,4158,4159,4160] : List Nat).filter (keep 1) = [4151,4152,4153,4154,4155,4156,4157,4158,4159,4160] := by
  decide +kernel

private theorem stage1_block14 :
    ([4180,4181,4182,4183,4184,4185,4186,4187,4188,4189,4190,4191,4192,4193,4194,4195] : List Nat).filter (keep 1) = [4190,4191,4192,4193,4194,4195] := by
  decide +kernel

private theorem stage1_block15 :
    ([4196,4197,4198,4218,4219,4220,4221,4222,4223,4224,4225,4226,4227,4228,4229,4230] : List Nat).filter (keep 1) = [4196] := by
  decide +kernel

private theorem stage1_block16 :
    ([4231,4232,4233,4234,4235,4236,4256,4257,4258,4259,4260,4261,4262,4263,4264,4265] : List Nat).filter (keep 1) = [4232,4233,4234,4235,4236] := by
  decide +kernel

private theorem stage1_block17 :
    ([4266,4267,4268,4269,4270,4271,4272,4273,4274] : List Nat).filter (keep 1) = [4270,4271,4272,4273,4274] := by
  decide +kernel

private theorem stage1 :
    fourthDomain 2 4 = fourthPrune 1 4 := by
  have partition : fourthDomain 1 4 =
      ([722,723,724,725,726,727,728,729,730,731,732,733,734,735,736,737] : List Nat) ++ ([738,739,740,760,761,762,763,764,765,766,767,768,769,770,771,772] : List Nat) ++ ([773,774,775,776,777,778,798,799,800,801,802,803,804,805,806,807] : List Nat) ++ ([808,809,810,811,812,813,814,815,816,836,837,838,839,840,841,842] : List Nat) ++ ([843,844,845,846,847,848,849,850,851,852,853,854,932,933,934,935] : List Nat) ++ ([936,937,938,939,940,941,942,943,944,945,946,947,948,949,2280,2281] : List Nat) ++ ([2282,2283,2284,2285,2286,2287,2288,2289,2290,2291,2292,2293,2294,2295,2296,2297] : List Nat) ++ ([2298,2318,2319,2320,2321,2322,2323,2324,2325,2326,2327,2328,2329,2330,2331,2332] : List Nat) ++ ([2333,2334,2335,2336,2346,2347,2348,2349,2350,2351,2352,2353,2354,2355,2452,2453] : List Nat) ++ ([2454,2455,2456,2457,2458,2459,2460,2461,2462,2463,2464,2465,2466,2467,2468,2469] : List Nat) ++ ([4009,4010,4011,4012,4013,4014,4015,4016,4017,4018,4019,4020,4021,4022,4023,4024] : List Nat) ++ ([4025,4026,4047,4048,4049,4050,4051,4052,4053,4054,4055,4056,4057,4058,4059,4060] : List Nat) ++ ([4061,4062,4063,4064,4085,4086,4087,4088,4089,4090,4091,4092,4093,4094,4095,4096] : List Nat) ++ ([4097,4098,4099,4100,4101,4102,4151,4152,4153,4154,4155,4156,4157,4158,4159,4160] : List Nat) ++ ([4180,4181,4182,4183,4184,4185,4186,4187,4188,4189,4190,4191,4192,4193,4194,4195] : List Nat) ++ ([4196,4197,4198,4218,4219,4220,4221,4222,4223,4224,4225,4226,4227,4228,4229,4230] : List Nat) ++ ([4231,4232,4233,4234,4235,4236,4256,4257,4258,4259,4260,4261,4262,4263,4264,4265] : List Nat) ++ ([4266,4267,4268,4269,4270,4271,4272,4273,4274] : List Nat) := by decide +kernel
  change fourthDomain 2 4 = (fourthDomain 1 4).filter (keep 1)
  rw [partition]
  simp only [List.filter_append]
  rw [stage1_block0, stage1_block1, stage1_block2, stage1_block3, stage1_block4, stage1_block5, stage1_block6, stage1_block7, stage1_block8, stage1_block9, stage1_block10, stage1_block11, stage1_block12, stage1_block13, stage1_block14, stage1_block15, stage1_block16, stage1_block17]
  decide +kernel
#print axioms stage1

private theorem stage2_block0 :
    ([722,723,724,725,726,727,728,729,730,731,732,760,761,762,763,764] : List Nat).filter (keep 2) = [722,723,724,727,728,729,732,760,762,764] := by
  decide +kernel

private theorem stage2_block1 :
    ([765,766,767,770,771,772,803,804,805,806,807,812,839,840,841,842] : List Nat).filter (keep 2) = [765,766,767,771,803,804,805,806,807,812,841,842] := by
  decide +kernel

private theorem stage2_block2 :
    ([843,844,845,848,849,850,851,852,932,933,934,935,936,937,938,940] : List Nat).filter (keep 2) = [844,845,850,851,933,935,936,937,938,940] := by
  decide +kernel

private theorem stage2_block3 :
    ([941,942,943,944,945,946,947,2280,2281,2282,2283,2290,2291,2292,2318,2319] : List Nat).filter (keep 2) = [942,944,945,946,947,2280,2318,2319] := by
  decide +kernel

private theorem stage2_block4 :
    ([2328,2346,2452,2453,2454,2460,2461,2462,2463,4009,4010,4056,4088,4089,4090,4094] : List Nat).filter (keep 2) = [2328,2346,2460,4009,4056,4090,4094] := by
  decide +kernel

private theorem stage2_block5 :
    ([4151,4152,4153,4154,4155,4156,4157,4158,4159,4160,4190,4191,4192,4193,4194,4195] : List Nat).filter (keep 2) = [4151,4152,4153,4156,4157,4158,4191,4193,4194,4195] := by
  decide +kernel

private theorem stage2_block6 :
    ([4196,4232,4233,4234,4235,4236,4270,4271,4272,4273,4274] : List Nat).filter (keep 2) = [4196,4232,4233,4234,4235,4270,4271,4273] := by
  decide +kernel

private theorem stage2 :
    fourthDomain 3 4 = fourthPrune 2 4 := by
  have partition : fourthDomain 2 4 =
      ([722,723,724,725,726,727,728,729,730,731,732,760,761,762,763,764] : List Nat) ++ ([765,766,767,770,771,772,803,804,805,806,807,812,839,840,841,842] : List Nat) ++ ([843,844,845,848,849,850,851,852,932,933,934,935,936,937,938,940] : List Nat) ++ ([941,942,943,944,945,946,947,2280,2281,2282,2283,2290,2291,2292,2318,2319] : List Nat) ++ ([2328,2346,2452,2453,2454,2460,2461,2462,2463,4009,4010,4056,4088,4089,4090,4094] : List Nat) ++ ([4151,4152,4153,4154,4155,4156,4157,4158,4159,4160,4190,4191,4192,4193,4194,4195] : List Nat) ++ ([4196,4232,4233,4234,4235,4236,4270,4271,4272,4273,4274] : List Nat) := by decide +kernel
  change fourthDomain 3 4 = (fourthDomain 2 4).filter (keep 2)
  rw [partition]
  simp only [List.filter_append]
  rw [stage2_block0, stage2_block1, stage2_block2, stage2_block3, stage2_block4, stage2_block5, stage2_block6]
  decide +kernel
#print axioms stage2

private theorem stage3_block0 :
    ([722,723,724,727,728,729,732,760,762,764,765,766,767,771,803,804] : List Nat).filter (keep 3) = [722,723,724,727,728,729,732,760,762,764,765,766,767,771,803,804] := by
  decide +kernel

private theorem stage3_block1 :
    ([805,806,807,812,841,842,844,845,850,851,933,935,936,937,938,940] : List Nat).filter (keep 3) = [805,806,807,812,841,842,844,845,850,851,933,935,936,937,938,940] := by
  decide +kernel

private theorem stage3_block2 :
    ([942,944,945,946,947,2280,2318,2319,2328,2346,2460,4009,4056,4090,4094,4151] : List Nat).filter (keep 3) = [942,944,945,946,947,2280,2318,2319,2328,2346,2460,4009,4056,4090,4094,4151] := by
  decide +kernel

private theorem stage3_block3 :
    ([4152,4153,4156,4157,4158,4191,4193,4194,4195,4196,4232,4233,4234,4235,4270,4271] : List Nat).filter (keep 3) = [4152,4153,4156,4157,4158,4191,4193,4194,4195,4196,4232,4233,4234,4235,4270,4271] := by
  decide +kernel

private theorem stage3_block4 :
    ([4273] : List Nat).filter (keep 3) = [4273] := by
  decide +kernel

private theorem stage3 :
    fourthDomain 4 4 = fourthPrune 3 4 := by
  have partition : fourthDomain 3 4 =
      ([722,723,724,727,728,729,732,760,762,764,765,766,767,771,803,804] : List Nat) ++ ([805,806,807,812,841,842,844,845,850,851,933,935,936,937,938,940] : List Nat) ++ ([942,944,945,946,947,2280,2318,2319,2328,2346,2460,4009,4056,4090,4094,4151] : List Nat) ++ ([4152,4153,4156,4157,4158,4191,4193,4194,4195,4196,4232,4233,4234,4235,4270,4271] : List Nat) ++ ([4273] : List Nat) := by decide +kernel
  change fourthDomain 4 4 = (fourthDomain 3 4).filter (keep 3)
  rw [partition]
  simp only [List.filter_append]
  rw [stage3_block0, stage3_block1, stage3_block2, stage3_block3, stage3_block4]
  decide +kernel
#print axioms stage3

private theorem stage4_block0 :
    ([722,723,724,727,728,729,732,760,762,764,765,766,767,771,803,804] : List Nat).filter (keep 4) = [722,723,724,727,728,729,732,760,762,764,765,766,767,771,803,804] := by
  decide +kernel

private theorem stage4_block1 :
    ([805,806,807,812,841,842,844,845,850,851,933,935,936,937,938,940] : List Nat).filter (keep 4) = [805,806,807,812,841,842,844,845,850,851,933,935,936,937,938,940] := by
  decide +kernel

private theorem stage4_block2 :
    ([942,944,945,946,947,2280,2318,2319,2328,2346,2460,4009,4056,4090,4094,4151] : List Nat).filter (keep 4) = [942,944,945,946,947,2280,2318,2319,2328,2346,2460,4009,4056,4090,4094,4151] := by
  decide +kernel

private theorem stage4_block3 :
    ([4152,4153,4156,4157,4158,4191,4193,4194,4195,4196,4232,4233,4234,4235,4270,4271] : List Nat).filter (keep 4) = [4152,4153,4156,4157,4158,4191,4193,4194,4195,4196,4232,4233,4234,4235,4270,4271] := by
  decide +kernel

private theorem stage4_block4 :
    ([4273] : List Nat).filter (keep 4) = [4273] := by
  decide +kernel

private theorem stage4 :
    fourthDomain 5 4 = fourthPrune 4 4 := by
  have partition : fourthDomain 4 4 =
      ([722,723,724,727,728,729,732,760,762,764,765,766,767,771,803,804] : List Nat) ++ ([805,806,807,812,841,842,844,845,850,851,933,935,936,937,938,940] : List Nat) ++ ([942,944,945,946,947,2280,2318,2319,2328,2346,2460,4009,4056,4090,4094,4151] : List Nat) ++ ([4152,4153,4156,4157,4158,4191,4193,4194,4195,4196,4232,4233,4234,4235,4270,4271] : List Nat) ++ ([4273] : List Nat) := by decide +kernel
  change fourthDomain 5 4 = (fourthDomain 4 4).filter (keep 4)
  rw [partition]
  simp only [List.filter_append]
  rw [stage4_block0, stage4_block1, stage4_block2, stage4_block3, stage4_block4]
  decide +kernel
#print axioms stage4

private theorem stage5_block0 :
    ([722,723,724,727,728,729,732,760,762,764,765,766,767,771,803,804] : List Nat).filter (keep 5) = [722,723,724,727,728,729,732,760,762,764,765,766,767,771,803,804] := by
  decide +kernel

private theorem stage5_block1 :
    ([805,806,807,812,841,842,844,845,850,851,933,935,936,937,938,940] : List Nat).filter (keep 5) = [805,806,807,812,841,842,844,845,850,851,933,935,936,937,938,940] := by
  decide +kernel

private theorem stage5_block2 :
    ([942,944,945,946,947,2280,2318,2319,2328,2346,2460,4009,4056,4090,4094,4151] : List Nat).filter (keep 5) = [942,944,945,946,947,2280,2318,2319,2328,2346,2460,4009,4056,4090,4094,4151] := by
  decide +kernel

private theorem stage5_block3 :
    ([4152,4153,4156,4157,4158,4191,4193,4194,4195,4196,4232,4233,4234,4235,4270,4271] : List Nat).filter (keep 5) = [4152,4153,4156,4157,4158,4191,4193,4194,4195,4196,4232,4233,4234,4235,4270,4271] := by
  decide +kernel

private theorem stage5_block4 :
    ([4273] : List Nat).filter (keep 5) = [4273] := by
  decide +kernel

private theorem stage5 :
    fourthDomain 6 4 = fourthPrune 5 4 := by
  have partition : fourthDomain 5 4 =
      ([722,723,724,727,728,729,732,760,762,764,765,766,767,771,803,804] : List Nat) ++ ([805,806,807,812,841,842,844,845,850,851,933,935,936,937,938,940] : List Nat) ++ ([942,944,945,946,947,2280,2318,2319,2328,2346,2460,4009,4056,4090,4094,4151] : List Nat) ++ ([4152,4153,4156,4157,4158,4191,4193,4194,4195,4196,4232,4233,4234,4235,4270,4271] : List Nat) ++ ([4273] : List Nat) := by decide +kernel
  change fourthDomain 6 4 = (fourthDomain 5 4).filter (keep 5)
  rw [partition]
  simp only [List.filter_append]
  rw [stage5_block0, stage5_block1, stage5_block2, stage5_block3, stage5_block4]
  decide +kernel
#print axioms stage5

private theorem stage6_block0 :
    ([722,723,724,727,728,729,732,760,762,764,765,766,767,771,803,804] : List Nat).filter (keep 6) = [722,723,724,727,728,729,732,760,762,764,765,766,767,771,803,804] := by
  decide +kernel

private theorem stage6_block1 :
    ([805,806,807,812,841,842,844,845,850,851,933,935,936,937,938,940] : List Nat).filter (keep 6) = [805,806,807,812,841,842,844,845,850,851,933,935,936,937,938,940] := by
  decide +kernel

private theorem stage6_block2 :
    ([942,944,945,946,947,2280,2318,2319,2328,2346,2460,4009,4056,4090,4094,4151] : List Nat).filter (keep 6) = [942,944,945,946,947,2280,2318,2319,2328,2346,2460,4009,4056,4090,4094,4151] := by
  decide +kernel

private theorem stage6_block3 :
    ([4152,4153,4156,4157,4158,4191,4193,4194,4195,4196,4232,4233,4234,4235,4270,4271] : List Nat).filter (keep 6) = [4152,4153,4156,4157,4158,4191,4193,4194,4195,4196,4232,4233,4234,4235,4270,4271] := by
  decide +kernel

private theorem stage6_block4 :
    ([4273] : List Nat).filter (keep 6) = [4273] := by
  decide +kernel

private theorem stage6 :
    fourthDomain 7 4 = fourthPrune 6 4 := by
  have partition : fourthDomain 6 4 =
      ([722,723,724,727,728,729,732,760,762,764,765,766,767,771,803,804] : List Nat) ++ ([805,806,807,812,841,842,844,845,850,851,933,935,936,937,938,940] : List Nat) ++ ([942,944,945,946,947,2280,2318,2319,2328,2346,2460,4009,4056,4090,4094,4151] : List Nat) ++ ([4152,4153,4156,4157,4158,4191,4193,4194,4195,4196,4232,4233,4234,4235,4270,4271] : List Nat) ++ ([4273] : List Nat) := by decide +kernel
  change fourthDomain 7 4 = (fourthDomain 6 4).filter (keep 6)
  rw [partition]
  simp only [List.filter_append]
  rw [stage6_block0, stage6_block1, stage6_block2, stage6_block3, stage6_block4]
  decide +kernel
#print axioms stage6

private theorem stage7_block0 :
    ([722,723,724,727,728,729,732,760,762,764,765,766,767,771,803,804] : List Nat).filter (keep 7) = [722,723,724,727,728,729,732,760,762,764,765,766,767,771,803,804] := by
  decide +kernel

private theorem stage7_block1 :
    ([805,806,807,812,841,842,844,845,850,851,933,935,936,937,938,940] : List Nat).filter (keep 7) = [805,806,807,812,841,842,844,845,850,851,933,935,936,937,938,940] := by
  decide +kernel

private theorem stage7_block2 :
    ([942,944,945,946,947,2280,2318,2319,2328,2346,2460,4009,4056,4090,4094,4151] : List Nat).filter (keep 7) = [942,944,945,946,947,2280,2318,2319,2328,2346,2460,4009,4056,4090,4094,4151] := by
  decide +kernel

private theorem stage7_block3 :
    ([4152,4153,4156,4157,4158,4191,4193,4194,4195,4196,4232,4233,4234,4235,4270,4271] : List Nat).filter (keep 7) = [4152,4153,4156,4157,4158,4191,4193,4194,4195,4196,4232,4233,4234,4235,4270,4271] := by
  decide +kernel

private theorem stage7_block4 :
    ([4273] : List Nat).filter (keep 7) = [4273] := by
  decide +kernel

private theorem stage7 :
    fourthDomain 8 4 = fourthPrune 7 4 := by
  have partition : fourthDomain 7 4 =
      ([722,723,724,727,728,729,732,760,762,764,765,766,767,771,803,804] : List Nat) ++ ([805,806,807,812,841,842,844,845,850,851,933,935,936,937,938,940] : List Nat) ++ ([942,944,945,946,947,2280,2318,2319,2328,2346,2460,4009,4056,4090,4094,4151] : List Nat) ++ ([4152,4153,4156,4157,4158,4191,4193,4194,4195,4196,4232,4233,4234,4235,4270,4271] : List Nat) ++ ([4273] : List Nat) := by decide +kernel
  change fourthDomain 8 4 = (fourthDomain 7 4).filter (keep 7)
  rw [partition]
  simp only [List.filter_append]
  rw [stage7_block0, stage7_block1, stage7_block2, stage7_block3, stage7_block4]
  decide +kernel
#print axioms stage7

theorem prune_checked (k : Fin 8) :
    fourthDomain (k.val+1) 4 = fourthPrune k.val 4 := by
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
end W20ScalarT240.FourthCertificates.P4

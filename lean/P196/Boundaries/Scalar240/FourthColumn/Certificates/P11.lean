import P196.Boundaries.Scalar240.FourthColumn.FourthData

/-! Exact original filter equality, split into small concrete input blocks. -/
namespace W20ScalarT240.FourthCertificates.P11
set_option autoImplicit false
set_option maxHeartbeats 256000000
set_option maxRecDepth 20000
set_option Elab.async false
attribute [local irreducible] fourthStages fourthDomain fourthPairB

private def keep (stage a : Nat) : Bool :=
  (fourthDomain stage 10).any (fun b => fourthPairB 10 b a) &&
  (fourthDomain stage 0).any (fun b => fourthPairB 11 a b)

private theorem stage0_block0 :
    ([722,723,724,725,726,727,728,729,730,731,732,733,734,735,736,737] : List Nat).filter (keep 0) = [722,723,724,725,726,727,728,729,730,731] := by
  decide +kernel

private theorem stage0_block1 :
    ([738,739,740,741,742,743,744,745,746,747,748,749,750,751,752,753] : List Nat).filter (keep 0) = [741,742,743,744,745,746,747,748,749,750,751,752] := by
  decide +kernel

private theorem stage0_block2 :
    ([754,755,756,757,758,759,760,761,762,763,764,765,766,767,768,769] : List Nat).filter (keep 0) = [769] := by
  decide +kernel

private theorem stage0_block3 :
    ([770,771,772,773,774,775,776,777,778,817,818,819,820,821,822,823] : List Nat).filter (keep 0) = [770,771,772] := by
  decide +kernel

private theorem stage0_block4 :
    ([824,825,826,827,828,829,830,831,832,833,834,835,836,837,838,839] : List Nat).filter (keep 0) = [826,827,828,829,830,831,832] := by
  decide +kernel

private theorem stage0_block5 :
    ([840,841,842,843,844,845,846,847,848,849,850,851,852,853,854,855] : List Nat).filter (keep 0) = [841,842,843,844,845] := by
  decide +kernel

private theorem stage0_block6 :
    ([856,857,858,859,860,861,862,863,864,865,866,867,868,869,870,871] : List Nat).filter (keep 0) = [861,862,863,864] := by
  decide +kernel

private theorem stage0_block7 :
    ([872,873,1482,1483,1484,1485,1486,1487,1488,1489,1490,1491,1492,1493,1494,1495] : List Nat).filter (keep 0) = [1482,1483,1484,1485,1486,1487,1488,1489,1490,1491,1492] := by
  decide +kernel

private theorem stage0_block8 :
    ([1496,1497,1498,1499,1500,1520,1521,1522,1523,1524,1525,1526,1527,1528,1529,1530] : List Nat).filter (keep 0) = [1521,1522,1523,1524,1525,1526,1527,1528,1529,1530] := by
  decide +kernel

private theorem stage0_block9 :
    ([1531,1532,1533,1534,1535,1536,1537,1538,1558,1559,1560,1561,1562,1563,1564,1565] : List Nat).filter (keep 0) = [1531,1532] := by
  decide +kernel

private theorem stage0_block10 :
    ([1566,1567,1568,1569,1570,1571,1572,1573,1574,1575,1576,1577,1578,1579,1580,1581] : List Nat).filter (keep 0) = [1567,1568,1569,1570,1571,1572,1581] := by
  decide +kernel

private theorem stage0_block11 :
    ([1582,1583,1584,1585,1586,1587,1588,1589,1590,1591,1592,1593,1594,1595,1596,1597] : List Nat).filter (keep 0) = [1582,1583,1584,1585,1586] := by
  decide +kernel

private theorem stage0_block12 :
    ([1598,1599,1600,1601,1602,1603,1604,1605,1606,1607,1608,1609,1610,1611,1612,1613] : List Nat).filter (keep 0) = [1605,1606,1607,1608,1609,1610,1611,1612] := by
  decide +kernel

private theorem stage0_block13 :
    ([1614,1615,1616,1617,1618,1619,1620,1621,1622,1623,1624,1625,1626,1627,1628,1629] : List Nat).filter (keep 0) = [1621,1622,1623,1624] := by
  decide +kernel

private theorem stage0_block14 :
    ([1630,1631,1632,1633,2337,2338,2339,2340,2341,2342,2343,2344,2345,2346,2347,2348] : List Nat).filter (keep 0) = [2346,2347,2348] := by
  decide +kernel

private theorem stage0_block15 :
    ([2349,2350,2351,2352,2353,2354,2355,2356,2357,2358,2359,2360,2361,2362,2363,2364] : List Nat).filter (keep 0) = [2349,2350,2351,2352,2361,2362,2363,2364] := by
  decide +kernel

private theorem stage0_block16 :
    ([2365,2366,2367,2368,2369,2370,2371,2372,2373,2374,2375,2376,2377,2378,2379,2380] : List Nat).filter (keep 0) = [2365] := by
  decide +kernel

private theorem stage0_block17 :
    ([2381,2382,2383,2384,2385,2386,2387,2388,2389,2390,2391,2392,2393,2394,2395,2396] : List Nat).filter (keep 0) = [2381,2382,2383,2384,2385,2386,2387,2388,2389,2390,2391,2392] := by
  decide +kernel

private theorem stage0_block18 :
    ([2397,2398,2399,2400,2401,2402,2403,2404,2405,2406,2407,2408,2409,2410,2411,2412] : List Nat).filter (keep 0) = [2403,2404,2405,2406,2407,2408,2409,2410,2411,2412] := by
  decide +kernel

private theorem stage0_block19 :
    ([2432,2433,2434,2435,2436,2437,2438,2439,2440,2441,2442,2443,2444,2445,2446,2447] : List Nat).filter (keep 0) = [2441] := by
  decide +kernel

private theorem stage0_block20 :
    ([2448,2449,2450,3116,3117,3118,3119,3120,3121,3122,3123,3124,3125,3126,3127,3128] : List Nat).filter (keep 0) = [3121,3122,3123,3124,3125,3126,3127,3128] := by
  decide +kernel

private theorem stage0_block21 :
    ([3129,3130,3131,3132,3133,3134,3154,3155,3156,3157,3158,3159,3160,3161,3162,3163] : List Nat).filter (keep 0) = [3129,3130,3131,3132,3161,3162,3163] := by
  decide +kernel

private theorem stage0_block22 :
    ([3164,3165,3166,3167,3168,3169,3170,3171,3172,3192,3193,3194,3195,3196,3197,3198] : List Nat).filter (keep 0) = [] := by
  decide +kernel

private theorem stage0_block23 :
    ([3199,3200,3201,3202,3203,3204,3205,3206,3207,3208,3209,3210] : List Nat).filter (keep 0) = [3201] := by
  decide +kernel

private theorem stage0 :
    fourthDomain 1 11 = fourthPrune 0 11 := by
  have partition : fourthDomain 0 11 =
      ([722,723,724,725,726,727,728,729,730,731,732,733,734,735,736,737] : List Nat) ++ ([738,739,740,741,742,743,744,745,746,747,748,749,750,751,752,753] : List Nat) ++ ([754,755,756,757,758,759,760,761,762,763,764,765,766,767,768,769] : List Nat) ++ ([770,771,772,773,774,775,776,777,778,817,818,819,820,821,822,823] : List Nat) ++ ([824,825,826,827,828,829,830,831,832,833,834,835,836,837,838,839] : List Nat) ++ ([840,841,842,843,844,845,846,847,848,849,850,851,852,853,854,855] : List Nat) ++ ([856,857,858,859,860,861,862,863,864,865,866,867,868,869,870,871] : List Nat) ++ ([872,873,1482,1483,1484,1485,1486,1487,1488,1489,1490,1491,1492,1493,1494,1495] : List Nat) ++ ([1496,1497,1498,1499,1500,1520,1521,1522,1523,1524,1525,1526,1527,1528,1529,1530] : List Nat) ++ ([1531,1532,1533,1534,1535,1536,1537,1538,1558,1559,1560,1561,1562,1563,1564,1565] : List Nat) ++ ([1566,1567,1568,1569,1570,1571,1572,1573,1574,1575,1576,1577,1578,1579,1580,1581] : List Nat) ++ ([1582,1583,1584,1585,1586,1587,1588,1589,1590,1591,1592,1593,1594,1595,1596,1597] : List Nat) ++ ([1598,1599,1600,1601,1602,1603,1604,1605,1606,1607,1608,1609,1610,1611,1612,1613] : List Nat) ++ ([1614,1615,1616,1617,1618,1619,1620,1621,1622,1623,1624,1625,1626,1627,1628,1629] : List Nat) ++ ([1630,1631,1632,1633,2337,2338,2339,2340,2341,2342,2343,2344,2345,2346,2347,2348] : List Nat) ++ ([2349,2350,2351,2352,2353,2354,2355,2356,2357,2358,2359,2360,2361,2362,2363,2364] : List Nat) ++ ([2365,2366,2367,2368,2369,2370,2371,2372,2373,2374,2375,2376,2377,2378,2379,2380] : List Nat) ++ ([2381,2382,2383,2384,2385,2386,2387,2388,2389,2390,2391,2392,2393,2394,2395,2396] : List Nat) ++ ([2397,2398,2399,2400,2401,2402,2403,2404,2405,2406,2407,2408,2409,2410,2411,2412] : List Nat) ++ ([2432,2433,2434,2435,2436,2437,2438,2439,2440,2441,2442,2443,2444,2445,2446,2447] : List Nat) ++ ([2448,2449,2450,3116,3117,3118,3119,3120,3121,3122,3123,3124,3125,3126,3127,3128] : List Nat) ++ ([3129,3130,3131,3132,3133,3134,3154,3155,3156,3157,3158,3159,3160,3161,3162,3163] : List Nat) ++ ([3164,3165,3166,3167,3168,3169,3170,3171,3172,3192,3193,3194,3195,3196,3197,3198] : List Nat) ++ ([3199,3200,3201,3202,3203,3204,3205,3206,3207,3208,3209,3210] : List Nat) := by decide +kernel
  change fourthDomain 1 11 = (fourthDomain 0 11).filter (keep 0)
  rw [partition]
  simp only [List.filter_append]
  rw [stage0_block0, stage0_block1, stage0_block2, stage0_block3, stage0_block4, stage0_block5, stage0_block6, stage0_block7, stage0_block8, stage0_block9, stage0_block10, stage0_block11, stage0_block12, stage0_block13, stage0_block14, stage0_block15, stage0_block16, stage0_block17, stage0_block18, stage0_block19, stage0_block20, stage0_block21, stage0_block22, stage0_block23]
  decide +kernel
#print axioms stage0

private theorem stage1_block0 :
    ([722,723,724,725,726,727,728,729,730,731,741,742,743,744,745,746] : List Nat).filter (keep 1) = [722,723,724,725,726,727,728,729,730,731,741,742,743,744,745,746] := by
  decide +kernel

private theorem stage1_block1 :
    ([747,748,749,750,751,752,769,770,771,772,826,827,828,829,830,831] : List Nat).filter (keep 1) = [747,748,749,750,751,752,769,770,771,772,826,827,828,829,830,831] := by
  decide +kernel

private theorem stage1_block2 :
    ([832,841,842,843,844,845,861,862,863,864,1482,1483,1484,1485,1486,1487] : List Nat).filter (keep 1) = [832,841,842,843,844,845,861,862,863,864,1482,1483,1484,1485,1486,1487] := by
  decide +kernel

private theorem stage1_block3 :
    ([1488,1489,1490,1491,1492,1521,1522,1523,1524,1525,1526,1527,1528,1529,1530,1531] : List Nat).filter (keep 1) = [1488,1489,1490,1491,1492,1521,1522,1523,1524,1525,1526,1527,1528,1529,1530,1531] := by
  decide +kernel

private theorem stage1_block4 :
    ([1532,1567,1568,1569,1570,1571,1572,1581,1582,1583,1584,1585,1586,1605,1606,1607] : List Nat).filter (keep 1) = [1532,1567,1568,1569,1570,1571,1572,1581,1582,1583,1584,1585,1586,1605,1606,1607] := by
  decide +kernel

private theorem stage1_block5 :
    ([1608,1609,1610,1611,1612,1621,1622,1623,1624,2346,2347,2348,2349,2350,2351,2352] : List Nat).filter (keep 1) = [1608,1609,1610,1611,1612,1621,1622,1623,1624,2346,2347,2348,2349,2350,2351,2352] := by
  decide +kernel

private theorem stage1_block6 :
    ([2361,2362,2363,2364,2365,2381,2382,2383,2384,2385,2386,2387,2388,2389,2390,2391] : List Nat).filter (keep 1) = [2361,2362,2363,2364,2365,2381,2382,2383,2384,2385,2386,2387,2388,2389,2390,2391] := by
  decide +kernel

private theorem stage1_block7 :
    ([2392,2403,2404,2405,2406,2407,2408,2409,2410,2411,2412,2441,3121,3122,3123,3124] : List Nat).filter (keep 1) = [2392,2403,2404,2405,2406,2407,2408,2409,2410,2411,2412,2441,3121,3122,3123,3124] := by
  decide +kernel

private theorem stage1_block8 :
    ([3125,3126,3127,3128,3129,3130,3131,3132,3161,3162,3163,3201] : List Nat).filter (keep 1) = [3125,3126,3127,3128,3129,3130,3131,3132,3161,3162,3163,3201] := by
  decide +kernel

private theorem stage1 :
    fourthDomain 2 11 = fourthPrune 1 11 := by
  have partition : fourthDomain 1 11 =
      ([722,723,724,725,726,727,728,729,730,731,741,742,743,744,745,746] : List Nat) ++ ([747,748,749,750,751,752,769,770,771,772,826,827,828,829,830,831] : List Nat) ++ ([832,841,842,843,844,845,861,862,863,864,1482,1483,1484,1485,1486,1487] : List Nat) ++ ([1488,1489,1490,1491,1492,1521,1522,1523,1524,1525,1526,1527,1528,1529,1530,1531] : List Nat) ++ ([1532,1567,1568,1569,1570,1571,1572,1581,1582,1583,1584,1585,1586,1605,1606,1607] : List Nat) ++ ([1608,1609,1610,1611,1612,1621,1622,1623,1624,2346,2347,2348,2349,2350,2351,2352] : List Nat) ++ ([2361,2362,2363,2364,2365,2381,2382,2383,2384,2385,2386,2387,2388,2389,2390,2391] : List Nat) ++ ([2392,2403,2404,2405,2406,2407,2408,2409,2410,2411,2412,2441,3121,3122,3123,3124] : List Nat) ++ ([3125,3126,3127,3128,3129,3130,3131,3132,3161,3162,3163,3201] : List Nat) := by decide +kernel
  change fourthDomain 2 11 = (fourthDomain 1 11).filter (keep 1)
  rw [partition]
  simp only [List.filter_append]
  rw [stage1_block0, stage1_block1, stage1_block2, stage1_block3, stage1_block4, stage1_block5, stage1_block6, stage1_block7, stage1_block8]
  decide +kernel
#print axioms stage1

private theorem stage2_block0 :
    ([722,723,724,725,726,727,728,729,730,731,741,742,743,744,745,746] : List Nat).filter (keep 2) = [722,723,724,725,726,727,728,729,730,731,744,745] := by
  decide +kernel

private theorem stage2_block1 :
    ([747,748,749,750,751,752,769,770,771,772,826,827,828,829,830,831] : List Nat).filter (keep 2) = [749,750,770,771,772,830,831] := by
  decide +kernel

private theorem stage2_block2 :
    ([832,841,842,843,844,845,861,862,863,864,1482,1483,1484,1485,1486,1487] : List Nat).filter (keep 2) = [843,844,845,1482,1483,1484,1487] := by
  decide +kernel

private theorem stage2_block3 :
    ([1488,1489,1490,1491,1492,1521,1522,1523,1524,1525,1526,1527,1528,1529,1530,1531] : List Nat).filter (keep 2) = [1488,1489,1492,1521,1522,1523,1524,1525,1526,1527,1528,1529,1530,1531] := by
  decide +kernel

private theorem stage2_block4 :
    ([1532,1567,1568,1569,1570,1571,1572,1581,1582,1583,1584,1585,1586,1605,1606,1607] : List Nat).filter (keep 2) = [1532,1567,1568,1569,1570,1572,1581,1582,1583,1606,1607] := by
  decide +kernel

private theorem stage2_block5 :
    ([1608,1609,1610,1611,1612,1621,1622,1623,1624,2346,2347,2348,2349,2350,2351,2352] : List Nat).filter (keep 2) = [1608,1609,1610,1611,1612,1621,1622,1623,1624,2346,2351,2352] := by
  decide +kernel

private theorem stage2_block6 :
    ([2361,2362,2363,2364,2365,2381,2382,2383,2384,2385,2386,2387,2388,2389,2390,2391] : List Nat).filter (keep 2) = [2362,2363,2364,2365,2382,2383,2384,2387,2388,2389] := by
  decide +kernel

private theorem stage2_block7 :
    ([2392,2403,2404,2405,2406,2407,2408,2409,2410,2411,2412,2441,3121,3122,3123,3124] : List Nat).filter (keep 2) = [2392,2403,2404,2405,2408,2409,2410,3121,3122] := by
  decide +kernel

private theorem stage2_block8 :
    ([3125,3126,3127,3128,3129,3130,3131,3132,3161,3162,3163,3201] : List Nat).filter (keep 2) = [3125,3126,3127,3130,3131,3132,3162,3163,3201] := by
  decide +kernel

private theorem stage2 :
    fourthDomain 3 11 = fourthPrune 2 11 := by
  have partition : fourthDomain 2 11 =
      ([722,723,724,725,726,727,728,729,730,731,741,742,743,744,745,746] : List Nat) ++ ([747,748,749,750,751,752,769,770,771,772,826,827,828,829,830,831] : List Nat) ++ ([832,841,842,843,844,845,861,862,863,864,1482,1483,1484,1485,1486,1487] : List Nat) ++ ([1488,1489,1490,1491,1492,1521,1522,1523,1524,1525,1526,1527,1528,1529,1530,1531] : List Nat) ++ ([1532,1567,1568,1569,1570,1571,1572,1581,1582,1583,1584,1585,1586,1605,1606,1607] : List Nat) ++ ([1608,1609,1610,1611,1612,1621,1622,1623,1624,2346,2347,2348,2349,2350,2351,2352] : List Nat) ++ ([2361,2362,2363,2364,2365,2381,2382,2383,2384,2385,2386,2387,2388,2389,2390,2391] : List Nat) ++ ([2392,2403,2404,2405,2406,2407,2408,2409,2410,2411,2412,2441,3121,3122,3123,3124] : List Nat) ++ ([3125,3126,3127,3128,3129,3130,3131,3132,3161,3162,3163,3201] : List Nat) := by decide +kernel
  change fourthDomain 3 11 = (fourthDomain 2 11).filter (keep 2)
  rw [partition]
  simp only [List.filter_append]
  rw [stage2_block0, stage2_block1, stage2_block2, stage2_block3, stage2_block4, stage2_block5, stage2_block6, stage2_block7, stage2_block8]
  decide +kernel
#print axioms stage2

private theorem stage3_block0 :
    ([722,723,724,725,726,727,728,729,730,731,744,745,749,750,770,771] : List Nat).filter (keep 3) = [724,725,726,728,729,730,745,750,770,771] := by
  decide +kernel

private theorem stage3_block1 :
    ([772,830,831,843,844,845,1482,1483,1484,1487,1488,1489,1492,1521,1522,1523] : List Nat).filter (keep 3) = [772,845,1482,1483,1484,1487,1488,1489,1492,1521,1522] := by
  decide +kernel

private theorem stage3_block2 :
    ([1524,1525,1526,1527,1528,1529,1530,1531,1532,1567,1568,1569,1570,1572,1581,1582] : List Nat).filter (keep 3) = [1524,1526,1527,1528,1529,1531,1532,1567,1568,1569,1570,1572,1581,1582] := by
  decide +kernel

private theorem stage3_block3 :
    ([1583,1606,1607,1608,1609,1610,1611,1612,1621,1622,1623,1624,2346,2351,2352,2362] : List Nat).filter (keep 3) = [1583,1607,1608,1610,1612,1621,1623,2362] := by
  decide +kernel

private theorem stage3_block4 :
    ([2363,2364,2365,2382,2383,2384,2387,2388,2389,2392,2403,2404,2405,2408,2409,2410] : List Nat).filter (keep 3) = [2363,2364,2384,2389,2403,2404,2405,2408,2409,2410] := by
  decide +kernel

private theorem stage3_block5 :
    ([3121,3122,3125,3126,3127,3130,3131,3132,3162,3163,3201] : List Nat).filter (keep 3) = [3121,3122,3126,3127,3130,3131,3132,3162,3163,3201] := by
  decide +kernel

private theorem stage3 :
    fourthDomain 4 11 = fourthPrune 3 11 := by
  have partition : fourthDomain 3 11 =
      ([722,723,724,725,726,727,728,729,730,731,744,745,749,750,770,771] : List Nat) ++ ([772,830,831,843,844,845,1482,1483,1484,1487,1488,1489,1492,1521,1522,1523] : List Nat) ++ ([1524,1525,1526,1527,1528,1529,1530,1531,1532,1567,1568,1569,1570,1572,1581,1582] : List Nat) ++ ([1583,1606,1607,1608,1609,1610,1611,1612,1621,1622,1623,1624,2346,2351,2352,2362] : List Nat) ++ ([2363,2364,2365,2382,2383,2384,2387,2388,2389,2392,2403,2404,2405,2408,2409,2410] : List Nat) ++ ([3121,3122,3125,3126,3127,3130,3131,3132,3162,3163,3201] : List Nat) := by decide +kernel
  change fourthDomain 4 11 = (fourthDomain 3 11).filter (keep 3)
  rw [partition]
  simp only [List.filter_append]
  rw [stage3_block0, stage3_block1, stage3_block2, stage3_block3, stage3_block4, stage3_block5]
  decide +kernel
#print axioms stage3

private theorem stage4_block0 :
    ([724,725,726,728,729,730,745,750,770,771,772,845,1482,1483,1484,1487] : List Nat).filter (keep 4) = [724,725,726,728,729,730,745,750,770,771,772,845,1482,1483,1484,1487] := by
  decide +kernel

private theorem stage4_block1 :
    ([1488,1489,1492,1521,1522,1524,1526,1527,1528,1529,1531,1532,1567,1568,1569,1570] : List Nat).filter (keep 4) = [1488,1489,1492,1521,1522,1524,1526,1527,1528,1529,1531,1532,1567,1568,1569,1570] := by
  decide +kernel

private theorem stage4_block2 :
    ([1572,1581,1582,1583,1607,1608,1610,1612,1621,1623,2362,2363,2364,2384,2389,2403] : List Nat).filter (keep 4) = [1572,1581,1582,1583,1607,1608,1610,1612,1621,1623,2362,2363,2364,2384,2389,2403] := by
  decide +kernel

private theorem stage4_block3 :
    ([2404,2405,2408,2409,2410,3121,3122,3126,3127,3130,3131,3132,3162,3163,3201] : List Nat).filter (keep 4) = [2404,2405,2408,2409,2410,3121,3122,3126,3127,3130,3131,3132,3162,3163,3201] := by
  decide +kernel

private theorem stage4 :
    fourthDomain 5 11 = fourthPrune 4 11 := by
  have partition : fourthDomain 4 11 =
      ([724,725,726,728,729,730,745,750,770,771,772,845,1482,1483,1484,1487] : List Nat) ++ ([1488,1489,1492,1521,1522,1524,1526,1527,1528,1529,1531,1532,1567,1568,1569,1570] : List Nat) ++ ([1572,1581,1582,1583,1607,1608,1610,1612,1621,1623,2362,2363,2364,2384,2389,2403] : List Nat) ++ ([2404,2405,2408,2409,2410,3121,3122,3126,3127,3130,3131,3132,3162,3163,3201] : List Nat) := by decide +kernel
  change fourthDomain 5 11 = (fourthDomain 4 11).filter (keep 4)
  rw [partition]
  simp only [List.filter_append]
  rw [stage4_block0, stage4_block1, stage4_block2, stage4_block3]
  decide +kernel
#print axioms stage4

private theorem stage5_block0 :
    ([724,725,726,728,729,730,745,750,770,771,772,845,1482,1483,1484,1487] : List Nat).filter (keep 5) = [724,725,726,728,729,730,745,750,770,771,772,845,1482,1483,1484,1487] := by
  decide +kernel

private theorem stage5_block1 :
    ([1488,1489,1492,1521,1522,1524,1526,1527,1528,1529,1531,1532,1567,1568,1569,1570] : List Nat).filter (keep 5) = [1488,1489,1492,1521,1522,1524,1526,1527,1528,1529,1531,1532,1567,1568,1569,1570] := by
  decide +kernel

private theorem stage5_block2 :
    ([1572,1581,1582,1583,1607,1608,1610,1612,1621,1623,2362,2363,2364,2384,2389,2403] : List Nat).filter (keep 5) = [1572,1581,1582,1583,1607,1608,1610,1612,1621,1623,2362,2363,2364,2384,2389,2403] := by
  decide +kernel

private theorem stage5_block3 :
    ([2404,2405,2408,2409,2410,3121,3122,3126,3127,3130,3131,3132,3162,3163,3201] : List Nat).filter (keep 5) = [2404,2405,2408,2409,2410,3121,3122,3126,3127,3130,3131,3132,3162,3163,3201] := by
  decide +kernel

private theorem stage5 :
    fourthDomain 6 11 = fourthPrune 5 11 := by
  have partition : fourthDomain 5 11 =
      ([724,725,726,728,729,730,745,750,770,771,772,845,1482,1483,1484,1487] : List Nat) ++ ([1488,1489,1492,1521,1522,1524,1526,1527,1528,1529,1531,1532,1567,1568,1569,1570] : List Nat) ++ ([1572,1581,1582,1583,1607,1608,1610,1612,1621,1623,2362,2363,2364,2384,2389,2403] : List Nat) ++ ([2404,2405,2408,2409,2410,3121,3122,3126,3127,3130,3131,3132,3162,3163,3201] : List Nat) := by decide +kernel
  change fourthDomain 6 11 = (fourthDomain 5 11).filter (keep 5)
  rw [partition]
  simp only [List.filter_append]
  rw [stage5_block0, stage5_block1, stage5_block2, stage5_block3]
  decide +kernel
#print axioms stage5

private theorem stage6_block0 :
    ([724,725,726,728,729,730,745,750,770,771,772,845,1482,1483,1484,1487] : List Nat).filter (keep 6) = [724,725,726,728,729,730,745,750,770,771,772,845,1482,1483,1484,1487] := by
  decide +kernel

private theorem stage6_block1 :
    ([1488,1489,1492,1521,1522,1524,1526,1527,1528,1529,1531,1532,1567,1568,1569,1570] : List Nat).filter (keep 6) = [1488,1489,1492,1521,1522,1524,1526,1527,1528,1529,1531,1532,1567,1568,1569,1570] := by
  decide +kernel

private theorem stage6_block2 :
    ([1572,1581,1582,1583,1607,1608,1610,1612,1621,1623,2362,2363,2364,2384,2389,2403] : List Nat).filter (keep 6) = [1572,1581,1582,1583,1607,1608,1610,1612,1621,1623,2362,2363,2364,2384,2389,2403] := by
  decide +kernel

private theorem stage6_block3 :
    ([2404,2405,2408,2409,2410,3121,3122,3126,3127,3130,3131,3132,3162,3163,3201] : List Nat).filter (keep 6) = [2404,2405,2408,2409,2410,3121,3122,3126,3127,3130,3131,3132,3162,3163,3201] := by
  decide +kernel

private theorem stage6 :
    fourthDomain 7 11 = fourthPrune 6 11 := by
  have partition : fourthDomain 6 11 =
      ([724,725,726,728,729,730,745,750,770,771,772,845,1482,1483,1484,1487] : List Nat) ++ ([1488,1489,1492,1521,1522,1524,1526,1527,1528,1529,1531,1532,1567,1568,1569,1570] : List Nat) ++ ([1572,1581,1582,1583,1607,1608,1610,1612,1621,1623,2362,2363,2364,2384,2389,2403] : List Nat) ++ ([2404,2405,2408,2409,2410,3121,3122,3126,3127,3130,3131,3132,3162,3163,3201] : List Nat) := by decide +kernel
  change fourthDomain 7 11 = (fourthDomain 6 11).filter (keep 6)
  rw [partition]
  simp only [List.filter_append]
  rw [stage6_block0, stage6_block1, stage6_block2, stage6_block3]
  decide +kernel
#print axioms stage6

private theorem stage7_block0 :
    ([724,725,726,728,729,730,745,750,770,771,772,845,1482,1483,1484,1487] : List Nat).filter (keep 7) = [724,725,726,728,729,730,745,750,770,771,772,845,1482,1483,1484,1487] := by
  decide +kernel

private theorem stage7_block1 :
    ([1488,1489,1492,1521,1522,1524,1526,1527,1528,1529,1531,1532,1567,1568,1569,1570] : List Nat).filter (keep 7) = [1488,1489,1492,1521,1522,1524,1526,1527,1528,1529,1531,1532,1567,1568,1569,1570] := by
  decide +kernel

private theorem stage7_block2 :
    ([1572,1581,1582,1583,1607,1608,1610,1612,1621,1623,2362,2363,2364,2384,2389,2403] : List Nat).filter (keep 7) = [1572,1581,1582,1583,1607,1608,1610,1612,1621,1623,2362,2363,2364,2384,2389,2403] := by
  decide +kernel

private theorem stage7_block3 :
    ([2404,2405,2408,2409,2410,3121,3122,3126,3127,3130,3131,3132,3162,3163,3201] : List Nat).filter (keep 7) = [2404,2405,2408,2409,2410,3121,3122,3126,3127,3130,3131,3132,3162,3163,3201] := by
  decide +kernel

private theorem stage7 :
    fourthDomain 8 11 = fourthPrune 7 11 := by
  have partition : fourthDomain 7 11 =
      ([724,725,726,728,729,730,745,750,770,771,772,845,1482,1483,1484,1487] : List Nat) ++ ([1488,1489,1492,1521,1522,1524,1526,1527,1528,1529,1531,1532,1567,1568,1569,1570] : List Nat) ++ ([1572,1581,1582,1583,1607,1608,1610,1612,1621,1623,2362,2363,2364,2384,2389,2403] : List Nat) ++ ([2404,2405,2408,2409,2410,3121,3122,3126,3127,3130,3131,3132,3162,3163,3201] : List Nat) := by decide +kernel
  change fourthDomain 8 11 = (fourthDomain 7 11).filter (keep 7)
  rw [partition]
  simp only [List.filter_append]
  rw [stage7_block0, stage7_block1, stage7_block2, stage7_block3]
  decide +kernel
#print axioms stage7

theorem prune_checked (k : Fin 8) :
    fourthDomain (k.val+1) 11 = fourthPrune k.val 11 := by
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
end W20ScalarT240.FourthCertificates.P11

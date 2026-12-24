import P196.Boundaries.Scalar240.FourthColumn.FourthData

/-! Exact original filter equality, split into small concrete input blocks. -/
namespace W20ScalarT240.FourthCertificates.P8
set_option autoImplicit false
set_option maxHeartbeats 256000000
set_option maxRecDepth 20000
set_option Elab.async false
attribute [local irreducible] fourthStages fourthDomain fourthPairB

private def keep (stage a : Nat) : Bool :=
  (fourthDomain stage 7).any (fun b => fourthPairB 7 b a) &&
  (fourthDomain stage 9).any (fun b => fourthPairB 8 a b)

private theorem stage0_block0 :
    ([1938,1939,1940,1941,1942,1943,1944,1945,1946,1947,1948,1949,1950,1951,1952,1953] : List Nat).filter (keep 0) = [1938,1939,1940,1941,1942,1943,1944,1945,1946,1947,1948,1949,1950,1951,1952,1953] := by
  decide +kernel

private theorem stage0_block1 :
    ([1954,1955,1956,1976,1977,1978,1979,1980,1981,1982,1983,1984,1985,1986,1987,1988] : List Nat).filter (keep 0) = [1954,1955,1956,1985,1986,1987,1988] := by
  decide +kernel

private theorem stage0_block2 :
    ([1989,1990,1991,1992,1993,1994,2052,2053,2054,2055,2056,2057,2058,2059,2060,2061] : List Nat).filter (keep 0) = [1989,1990,1991,1992,1993,1994,2052,2053,2054,2055,2056,2057,2058,2059,2060,2061] := by
  decide +kernel

private theorem stage0_block3 :
    ([2062,2063,2064,2065,2066,2067,2068,2069,2070,2071,2072,2073,2074,2075,2076,2077] : List Nat).filter (keep 0) = [2062,2063,2064,2065,2066,2067,2068,2069,2070,2071,2072,2073,2074,2075,2076,2077] := by
  decide +kernel

private theorem stage0_block4 :
    ([2078,2079,2080,2081,2082,2083,2084,2085,2086,2087,2088,2089,2090,2091,2092,2093] : List Nat).filter (keep 0) = [2078,2079,2080,2081,2082,2083,2084,2085,2086,2087,2088,2090,2091,2092,2093] := by
  decide +kernel

private theorem stage0_block5 :
    ([2094,2095,2096,2097,2098,2099,2100,2101,2102,2103,2104,2105,2106,2107,2108,2109] : List Nat).filter (keep 0) = [2094,2095,2096,2097,2098,2099,2100,2101,2102,2103,2104,2105,2106,2107,2108,2109] := by
  decide +kernel

private theorem stage0_block6 :
    ([2110,2111,2112,2113,2114,2115,2116,2117,2118,2119,2120,2121,2122,2123,2124,2125] : List Nat).filter (keep 0) = [2110,2111,2112,2113,2114,2115,2116,2117,2118,2119,2120,2121,2122,2123,2124,2125] := by
  decide +kernel

private theorem stage0_block7 :
    ([2126,2127,5130,5131,5132,5133,5134,5135,5136,5137,5138,5139,5140,5141,5142,5143] : List Nat).filter (keep 0) = [2126,5130,5131,5132,5133,5134,5135,5136,5137,5138,5139,5140,5141,5142,5143] := by
  decide +kernel

private theorem stage0_block8 :
    ([5144,5145,5146,5147,5148,5149,5150,5151,5152,5153,5154,5155,5156,5157,5158,5159] : List Nat).filter (keep 0) = [5144,5145,5146,5147,5148,5150,5151,5152,5153,5154,5155,5156,5157,5158,5159] := by
  decide +kernel

private theorem stage0_block9 :
    ([5160,5161,5162,5163,5164,5165,5166,5167,5168,5169,5170,5171,5172,5173,5174,5175] : List Nat).filter (keep 0) = [5160,5161,5162,5163,5164,5165,5166,5167,5168,5169,5170,5171,5172,5173,5174,5175] := by
  decide +kernel

private theorem stage0_block10 :
    ([5176,5177,5178,5179,5180,5181,5182,5183,5184,5185,5186,5187,5188,5189,5190,5191] : List Nat).filter (keep 0) = [5176,5177,5178,5179,5180,5181,5182,5183,5184,5185,5186,5188,5189,5190,5191] := by
  decide +kernel

private theorem stage0_block11 :
    ([5192,5193,5194,5195,5196,5197,5198,5199,5200,5201,5202,5203,5204,5205,5301,5302] : List Nat).filter (keep 0) = [5192,5193,5194,5195,5196,5197,5198,5199,5200,5201,5202,5203,5204,5205,5302] := by
  decide +kernel

private theorem stage0_block12 :
    ([5303,5304,5305,5306,5307,5308,5309,5310,5311,5312,5313,5314,5315,5316,5317,5318] : List Nat).filter (keep 0) = [5303,5304,5305,5306,5307,5308,5309,5310,5311,5312,5313,5314,5315,5316,5317,5318] := by
  decide +kernel

private theorem stage0_block13 :
    ([5319,5320,5321,5322,5323,5324,5325,5326,5327,5328,5329,5330,5331,5332,5333,5334] : List Nat).filter (keep 0) = [5319,5320,5321,5322,5323,5324,5325,5326,5327,5328,5329,5330,5331,5332,5333,5334] := by
  decide +kernel

private theorem stage0_block14 :
    ([5335,5336,5337,5338,5339,5340,5341,5342,5343,5344,5345,5346,5347,5348,5349,5350] : List Nat).filter (keep 0) = [5335,5336,5337,5338,5340,5341,5342,5343,5344,5345,5346,5347,5348,5349,5350] := by
  decide +kernel

private theorem stage0_block15 :
    ([5351,5352,5353,5354,5355,5356,5357,5358,5359,5360,5361,5362,5363,5364,5365,5366] : List Nat).filter (keep 0) = [5351,5352,5353,5354,5355,5356,5357,5358,5359,5360,5361,5362,5363,5364,5365,5366] := by
  decide +kernel

private theorem stage0_block16 :
    ([5367,5368,5369,5370,5371,5372,5373,5374,5375,5376] : List Nat).filter (keep 0) = [5367,5368,5369,5370,5371,5372,5373,5374,5375,5376] := by
  decide +kernel

private theorem stage0 :
    fourthDomain 1 8 = fourthPrune 0 8 := by
  have partition : fourthDomain 0 8 =
      ([1938,1939,1940,1941,1942,1943,1944,1945,1946,1947,1948,1949,1950,1951,1952,1953] : List Nat) ++ ([1954,1955,1956,1976,1977,1978,1979,1980,1981,1982,1983,1984,1985,1986,1987,1988] : List Nat) ++ ([1989,1990,1991,1992,1993,1994,2052,2053,2054,2055,2056,2057,2058,2059,2060,2061] : List Nat) ++ ([2062,2063,2064,2065,2066,2067,2068,2069,2070,2071,2072,2073,2074,2075,2076,2077] : List Nat) ++ ([2078,2079,2080,2081,2082,2083,2084,2085,2086,2087,2088,2089,2090,2091,2092,2093] : List Nat) ++ ([2094,2095,2096,2097,2098,2099,2100,2101,2102,2103,2104,2105,2106,2107,2108,2109] : List Nat) ++ ([2110,2111,2112,2113,2114,2115,2116,2117,2118,2119,2120,2121,2122,2123,2124,2125] : List Nat) ++ ([2126,2127,5130,5131,5132,5133,5134,5135,5136,5137,5138,5139,5140,5141,5142,5143] : List Nat) ++ ([5144,5145,5146,5147,5148,5149,5150,5151,5152,5153,5154,5155,5156,5157,5158,5159] : List Nat) ++ ([5160,5161,5162,5163,5164,5165,5166,5167,5168,5169,5170,5171,5172,5173,5174,5175] : List Nat) ++ ([5176,5177,5178,5179,5180,5181,5182,5183,5184,5185,5186,5187,5188,5189,5190,5191] : List Nat) ++ ([5192,5193,5194,5195,5196,5197,5198,5199,5200,5201,5202,5203,5204,5205,5301,5302] : List Nat) ++ ([5303,5304,5305,5306,5307,5308,5309,5310,5311,5312,5313,5314,5315,5316,5317,5318] : List Nat) ++ ([5319,5320,5321,5322,5323,5324,5325,5326,5327,5328,5329,5330,5331,5332,5333,5334] : List Nat) ++ ([5335,5336,5337,5338,5339,5340,5341,5342,5343,5344,5345,5346,5347,5348,5349,5350] : List Nat) ++ ([5351,5352,5353,5354,5355,5356,5357,5358,5359,5360,5361,5362,5363,5364,5365,5366] : List Nat) ++ ([5367,5368,5369,5370,5371,5372,5373,5374,5375,5376] : List Nat) := by decide +kernel
  change fourthDomain 1 8 = (fourthDomain 0 8).filter (keep 0)
  rw [partition]
  simp only [List.filter_append]
  rw [stage0_block0, stage0_block1, stage0_block2, stage0_block3, stage0_block4, stage0_block5, stage0_block6, stage0_block7, stage0_block8, stage0_block9, stage0_block10, stage0_block11, stage0_block12, stage0_block13, stage0_block14, stage0_block15, stage0_block16]
  decide +kernel
#print axioms stage0

private theorem stage1_block0 :
    ([1938,1939,1940,1941,1942,1943,1944,1945,1946,1947,1948,1949,1950,1951,1952,1953] : List Nat).filter (keep 1) = [] := by
  decide +kernel

private theorem stage1_block1 :
    ([1954,1955,1956,1985,1986,1987,1988,1989,1990,1991,1992,1993,1994,2052,2053,2054] : List Nat).filter (keep 1) = [1956,1985,1986,1987,1988,1989,1990,1991,1992,1993,1994] := by
  decide +kernel

private theorem stage1_block2 :
    ([2055,2056,2057,2058,2059,2060,2061,2062,2063,2064,2065,2066,2067,2068,2069,2070] : List Nat).filter (keep 1) = [2057,2058,2059,2060,2066,2067,2068,2069,2070] := by
  decide +kernel

private theorem stage1_block3 :
    ([2071,2072,2073,2074,2075,2076,2077,2078,2079,2080,2081,2082,2083,2084,2085,2086] : List Nat).filter (keep 1) = [2075,2076] := by
  decide +kernel

private theorem stage1_block4 :
    ([2087,2088,2090,2091,2092,2093,2094,2095,2096,2097,2098,2099,2100,2101,2102,2103] : List Nat).filter (keep 1) = [2094,2095,2096,2097,2098,2102,2103] := by
  decide +kernel

private theorem stage1_block5 :
    ([2104,2105,2106,2107,2108,2109,2110,2111,2112,2113,2114,2115,2116,2117,2118,2119] : List Nat).filter (keep 1) = [2104,2105,2106,2107,2108,2111,2112,2113,2114,2115,2116] := by
  decide +kernel

private theorem stage1_block6 :
    ([2120,2121,2122,2123,2124,2125,2126,5130,5131,5132,5133,5134,5135,5136,5137,5138] : List Nat).filter (keep 1) = [5135,5136,5137,5138] := by
  decide +kernel

private theorem stage1_block7 :
    ([5139,5140,5141,5142,5143,5144,5145,5146,5147,5148,5150,5151,5152,5153,5154,5155] : List Nat).filter (keep 1) = [] := by
  decide +kernel

private theorem stage1_block8 :
    ([5156,5157,5158,5159,5160,5161,5162,5163,5164,5165,5166,5167,5168,5169,5170,5171] : List Nat).filter (keep 1) = [5156,5157,5158,5162,5163,5164,5165,5166,5167,5171] := by
  decide +kernel

private theorem stage1_block9 :
    ([5172,5173,5174,5175,5176,5177,5178,5179,5180,5181,5182,5183,5184,5185,5186,5188] : List Nat).filter (keep 1) = [5172,5173,5174,5175,5176,5177] := by
  decide +kernel

private theorem stage1_block10 :
    ([5189,5190,5191,5192,5193,5194,5195,5196,5197,5198,5199,5200,5201,5202,5203,5204] : List Nat).filter (keep 1) = [5196,5198,5199,5200,5201,5202,5203,5204] := by
  decide +kernel

private theorem stage1_block11 :
    ([5205,5302,5303,5304,5305,5306,5307,5308,5309,5310,5311,5312,5313,5314,5315,5316] : List Nat).filter (keep 1) = [5205,5316] := by
  decide +kernel

private theorem stage1_block12 :
    ([5317,5318,5319,5320,5321,5322,5323,5324,5325,5326,5327,5328,5329,5330,5331,5332] : List Nat).filter (keep 1) = [5317,5318,5319,5324,5325,5326,5327,5328] := by
  decide +kernel

private theorem stage1_block13 :
    ([5333,5334,5335,5336,5337,5338,5340,5341,5342,5343,5344,5345,5346,5347,5348,5349] : List Nat).filter (keep 1) = [5333,5334,5335,5336,5337,5338] := by
  decide +kernel

private theorem stage1_block14 :
    ([5350,5351,5352,5353,5354,5355,5356,5357,5358,5359,5360,5361,5362,5363,5364,5365] : List Nat).filter (keep 1) = [5356,5357,5360,5361,5362,5363,5364,5365] := by
  decide +kernel

private theorem stage1_block15 :
    ([5366,5367,5368,5369,5370,5371,5372,5373,5374,5375,5376] : List Nat).filter (keep 1) = [5366,5369,5370,5371,5372,5373,5374,5375,5376] := by
  decide +kernel

private theorem stage1 :
    fourthDomain 2 8 = fourthPrune 1 8 := by
  have partition : fourthDomain 1 8 =
      ([1938,1939,1940,1941,1942,1943,1944,1945,1946,1947,1948,1949,1950,1951,1952,1953] : List Nat) ++ ([1954,1955,1956,1985,1986,1987,1988,1989,1990,1991,1992,1993,1994,2052,2053,2054] : List Nat) ++ ([2055,2056,2057,2058,2059,2060,2061,2062,2063,2064,2065,2066,2067,2068,2069,2070] : List Nat) ++ ([2071,2072,2073,2074,2075,2076,2077,2078,2079,2080,2081,2082,2083,2084,2085,2086] : List Nat) ++ ([2087,2088,2090,2091,2092,2093,2094,2095,2096,2097,2098,2099,2100,2101,2102,2103] : List Nat) ++ ([2104,2105,2106,2107,2108,2109,2110,2111,2112,2113,2114,2115,2116,2117,2118,2119] : List Nat) ++ ([2120,2121,2122,2123,2124,2125,2126,5130,5131,5132,5133,5134,5135,5136,5137,5138] : List Nat) ++ ([5139,5140,5141,5142,5143,5144,5145,5146,5147,5148,5150,5151,5152,5153,5154,5155] : List Nat) ++ ([5156,5157,5158,5159,5160,5161,5162,5163,5164,5165,5166,5167,5168,5169,5170,5171] : List Nat) ++ ([5172,5173,5174,5175,5176,5177,5178,5179,5180,5181,5182,5183,5184,5185,5186,5188] : List Nat) ++ ([5189,5190,5191,5192,5193,5194,5195,5196,5197,5198,5199,5200,5201,5202,5203,5204] : List Nat) ++ ([5205,5302,5303,5304,5305,5306,5307,5308,5309,5310,5311,5312,5313,5314,5315,5316] : List Nat) ++ ([5317,5318,5319,5320,5321,5322,5323,5324,5325,5326,5327,5328,5329,5330,5331,5332] : List Nat) ++ ([5333,5334,5335,5336,5337,5338,5340,5341,5342,5343,5344,5345,5346,5347,5348,5349] : List Nat) ++ ([5350,5351,5352,5353,5354,5355,5356,5357,5358,5359,5360,5361,5362,5363,5364,5365] : List Nat) ++ ([5366,5367,5368,5369,5370,5371,5372,5373,5374,5375,5376] : List Nat) := by decide +kernel
  change fourthDomain 2 8 = (fourthDomain 1 8).filter (keep 1)
  rw [partition]
  simp only [List.filter_append]
  rw [stage1_block0, stage1_block1, stage1_block2, stage1_block3, stage1_block4, stage1_block5, stage1_block6, stage1_block7, stage1_block8, stage1_block9, stage1_block10, stage1_block11, stage1_block12, stage1_block13, stage1_block14, stage1_block15]
  decide +kernel
#print axioms stage1

private theorem stage2_block0 :
    ([1956,1985,1986,1987,1988,1989,1990,1991,1992,1993,1994,2057,2058,2059,2060,2066] : List Nat).filter (keep 2) = [1985,1986,1987,1988,1989,1990,1991,1992,1993,2057,2058,2060,2066] := by
  decide +kernel

private theorem stage2_block1 :
    ([2067,2068,2069,2070,2075,2076,2094,2095,2096,2097,2098,2102,2103,2104,2105,2106] : List Nat).filter (keep 2) = [2067,2069,2070,2075,2076,2096,2097,2098,2105,2106] := by
  decide +kernel

private theorem stage2_block2 :
    ([2107,2108,2111,2112,2113,2114,2115,2116,5135,5136,5137,5138,5156,5157,5158,5162] : List Nat).filter (keep 2) = [2107,2114,2115,2116,5135,5136,5138,5156,5157,5158,5162] := by
  decide +kernel

private theorem stage2_block3 :
    ([5163,5164,5165,5166,5167,5171,5172,5173,5174,5175,5176,5177,5196,5198,5199,5200] : List Nat).filter (keep 2) = [5163,5164,5165,5166,5174,5175,5176,5177,5196] := by
  decide +kernel

private theorem stage2_block4 :
    ([5201,5202,5203,5204,5205,5316,5317,5318,5319,5324,5325,5326,5327,5328,5333,5334] : List Nat).filter (keep 2) = [5201,5202,5203,5316,5318,5319,5324,5325,5326,5327,5328,5333,5334] := by
  decide +kernel

private theorem stage2_block5 :
    ([5335,5336,5337,5338,5356,5357,5360,5361,5362,5363,5364,5365,5366,5369,5370,5371] : List Nat).filter (keep 2) = [5335,5336,5337,5356,5363,5364,5365] := by
  decide +kernel

private theorem stage2_block6 :
    ([5372,5373,5374,5375,5376] : List Nat).filter (keep 2) = [5372,5373,5374] := by
  decide +kernel

private theorem stage2 :
    fourthDomain 3 8 = fourthPrune 2 8 := by
  have partition : fourthDomain 2 8 =
      ([1956,1985,1986,1987,1988,1989,1990,1991,1992,1993,1994,2057,2058,2059,2060,2066] : List Nat) ++ ([2067,2068,2069,2070,2075,2076,2094,2095,2096,2097,2098,2102,2103,2104,2105,2106] : List Nat) ++ ([2107,2108,2111,2112,2113,2114,2115,2116,5135,5136,5137,5138,5156,5157,5158,5162] : List Nat) ++ ([5163,5164,5165,5166,5167,5171,5172,5173,5174,5175,5176,5177,5196,5198,5199,5200] : List Nat) ++ ([5201,5202,5203,5204,5205,5316,5317,5318,5319,5324,5325,5326,5327,5328,5333,5334] : List Nat) ++ ([5335,5336,5337,5338,5356,5357,5360,5361,5362,5363,5364,5365,5366,5369,5370,5371] : List Nat) ++ ([5372,5373,5374,5375,5376] : List Nat) := by decide +kernel
  change fourthDomain 3 8 = (fourthDomain 2 8).filter (keep 2)
  rw [partition]
  simp only [List.filter_append]
  rw [stage2_block0, stage2_block1, stage2_block2, stage2_block3, stage2_block4, stage2_block5, stage2_block6]
  decide +kernel
#print axioms stage2

private theorem stage3_block0 :
    ([1985,1986,1987,1988,1989,1990,1991,1992,1993,2057,2058,2060,2066,2067,2069,2070] : List Nat).filter (keep 3) = [1985,1986,1987,1988,1989,1990,1991,1992,1993,2057,2058,2060,2066,2067,2069,2070] := by
  decide +kernel

private theorem stage3_block1 :
    ([2075,2076,2096,2097,2098,2105,2106,2107,2114,2115,2116,5135,5136,5138,5156,5157] : List Nat).filter (keep 3) = [2075,2076,2096,2097,2098,2105,2106,2107,2114,2115,2116,5135,5136,5138,5156,5157] := by
  decide +kernel

private theorem stage3_block2 :
    ([5158,5162,5163,5164,5165,5166,5174,5175,5176,5177,5196,5201,5202,5203,5316,5318] : List Nat).filter (keep 3) = [5158,5162,5163,5164,5165,5166,5174,5175,5176,5177,5196,5201,5202,5203,5316,5318] := by
  decide +kernel

private theorem stage3_block3 :
    ([5319,5324,5325,5326,5327,5328,5333,5334,5335,5336,5337,5356,5363,5364,5365,5372] : List Nat).filter (keep 3) = [5319,5324,5325,5326,5327,5328,5333,5334,5335,5336,5337,5356,5363,5364,5365,5372] := by
  decide +kernel

private theorem stage3_block4 :
    ([5373,5374] : List Nat).filter (keep 3) = [5373,5374] := by
  decide +kernel

private theorem stage3 :
    fourthDomain 4 8 = fourthPrune 3 8 := by
  have partition : fourthDomain 3 8 =
      ([1985,1986,1987,1988,1989,1990,1991,1992,1993,2057,2058,2060,2066,2067,2069,2070] : List Nat) ++ ([2075,2076,2096,2097,2098,2105,2106,2107,2114,2115,2116,5135,5136,5138,5156,5157] : List Nat) ++ ([5158,5162,5163,5164,5165,5166,5174,5175,5176,5177,5196,5201,5202,5203,5316,5318] : List Nat) ++ ([5319,5324,5325,5326,5327,5328,5333,5334,5335,5336,5337,5356,5363,5364,5365,5372] : List Nat) ++ ([5373,5374] : List Nat) := by decide +kernel
  change fourthDomain 4 8 = (fourthDomain 3 8).filter (keep 3)
  rw [partition]
  simp only [List.filter_append]
  rw [stage3_block0, stage3_block1, stage3_block2, stage3_block3, stage3_block4]
  decide +kernel
#print axioms stage3

private theorem stage4_block0 :
    ([1985,1986,1987,1988,1989,1990,1991,1992,1993,2057,2058,2060,2066,2067,2069,2070] : List Nat).filter (keep 4) = [1985,1986,1987,1988,1989,1990,1991,1992,1993,2057,2058,2060,2066,2067,2069,2070] := by
  decide +kernel

private theorem stage4_block1 :
    ([2075,2076,2096,2097,2098,2105,2106,2107,2114,2115,2116,5135,5136,5138,5156,5157] : List Nat).filter (keep 4) = [2075,2076,2096,2097,2098,2105,2106,2107,2114,2115,2116,5135,5136,5138,5156,5157] := by
  decide +kernel

private theorem stage4_block2 :
    ([5158,5162,5163,5164,5165,5166,5174,5175,5176,5177,5196,5201,5202,5203,5316,5318] : List Nat).filter (keep 4) = [5158,5162,5163,5164,5165,5166,5174,5175,5176,5177,5196,5201,5202,5203,5316,5318] := by
  decide +kernel

private theorem stage4_block3 :
    ([5319,5324,5325,5326,5327,5328,5333,5334,5335,5336,5337,5356,5363,5364,5365,5372] : List Nat).filter (keep 4) = [5319,5324,5325,5326,5327,5328,5333,5334,5335,5336,5337,5356,5363,5364,5365,5372] := by
  decide +kernel

private theorem stage4_block4 :
    ([5373,5374] : List Nat).filter (keep 4) = [5373,5374] := by
  decide +kernel

private theorem stage4 :
    fourthDomain 5 8 = fourthPrune 4 8 := by
  have partition : fourthDomain 4 8 =
      ([1985,1986,1987,1988,1989,1990,1991,1992,1993,2057,2058,2060,2066,2067,2069,2070] : List Nat) ++ ([2075,2076,2096,2097,2098,2105,2106,2107,2114,2115,2116,5135,5136,5138,5156,5157] : List Nat) ++ ([5158,5162,5163,5164,5165,5166,5174,5175,5176,5177,5196,5201,5202,5203,5316,5318] : List Nat) ++ ([5319,5324,5325,5326,5327,5328,5333,5334,5335,5336,5337,5356,5363,5364,5365,5372] : List Nat) ++ ([5373,5374] : List Nat) := by decide +kernel
  change fourthDomain 5 8 = (fourthDomain 4 8).filter (keep 4)
  rw [partition]
  simp only [List.filter_append]
  rw [stage4_block0, stage4_block1, stage4_block2, stage4_block3, stage4_block4]
  decide +kernel
#print axioms stage4

private theorem stage5_block0 :
    ([1985,1986,1987,1988,1989,1990,1991,1992,1993,2057,2058,2060,2066,2067,2069,2070] : List Nat).filter (keep 5) = [1985,1986,1987,1988,1989,1990,1991,1992,1993,2057,2058,2060,2066,2067,2069] := by
  decide +kernel

private theorem stage5_block1 :
    ([2075,2076,2096,2097,2098,2105,2106,2107,2114,2115,2116,5135,5136,5138,5156,5157] : List Nat).filter (keep 5) = [2075,2076,2096,2097,2105,2106,2114,2115,2116,5135,5136,5138,5156,5157] := by
  decide +kernel

private theorem stage5_block2 :
    ([5158,5162,5163,5164,5165,5166,5174,5175,5176,5177,5196,5201,5202,5203,5316,5318] : List Nat).filter (keep 5) = [5158,5162,5163,5164,5165,5166,5174,5175,5177,5196,5201,5202,5203,5316,5318] := by
  decide +kernel

private theorem stage5_block3 :
    ([5319,5324,5325,5326,5327,5328,5333,5334,5335,5336,5337,5356,5363,5364,5365,5372] : List Nat).filter (keep 5) = [5324,5325,5326,5327,5328,5333,5334,5335,5336,5337,5363,5364,5365,5372] := by
  decide +kernel

private theorem stage5_block4 :
    ([5373,5374] : List Nat).filter (keep 5) = [5373,5374] := by
  decide +kernel

private theorem stage5 :
    fourthDomain 6 8 = fourthPrune 5 8 := by
  have partition : fourthDomain 5 8 =
      ([1985,1986,1987,1988,1989,1990,1991,1992,1993,2057,2058,2060,2066,2067,2069,2070] : List Nat) ++ ([2075,2076,2096,2097,2098,2105,2106,2107,2114,2115,2116,5135,5136,5138,5156,5157] : List Nat) ++ ([5158,5162,5163,5164,5165,5166,5174,5175,5176,5177,5196,5201,5202,5203,5316,5318] : List Nat) ++ ([5319,5324,5325,5326,5327,5328,5333,5334,5335,5336,5337,5356,5363,5364,5365,5372] : List Nat) ++ ([5373,5374] : List Nat) := by decide +kernel
  change fourthDomain 6 8 = (fourthDomain 5 8).filter (keep 5)
  rw [partition]
  simp only [List.filter_append]
  rw [stage5_block0, stage5_block1, stage5_block2, stage5_block3, stage5_block4]
  decide +kernel
#print axioms stage5

private theorem stage6_block0 :
    ([1985,1986,1987,1988,1989,1990,1991,1992,1993,2057,2058,2060,2066,2067,2069,2075] : List Nat).filter (keep 6) = [1985,1986,1987,1988,1989,1990,1991,1992,1993,2057,2058,2060,2066,2067,2069,2075] := by
  decide +kernel

private theorem stage6_block1 :
    ([2076,2096,2097,2105,2106,2114,2115,2116,5135,5136,5138,5156,5157,5158,5162,5163] : List Nat).filter (keep 6) = [2076,2096,2097,2105,2106,2114,2115,2116,5135,5136,5138,5156,5157,5158,5162,5163] := by
  decide +kernel

private theorem stage6_block2 :
    ([5164,5165,5166,5174,5175,5177,5196,5201,5202,5203,5316,5318,5324,5325,5326,5327] : List Nat).filter (keep 6) = [5164,5165,5166,5174,5175,5196,5201,5202,5203,5316,5318,5324,5325,5326,5327] := by
  decide +kernel

private theorem stage6_block3 :
    ([5328,5333,5334,5335,5336,5337,5363,5364,5365,5372,5373,5374] : List Nat).filter (keep 6) = [5328,5333,5334,5335,5336,5337,5363,5364,5365,5372,5373,5374] := by
  decide +kernel

private theorem stage6 :
    fourthDomain 7 8 = fourthPrune 6 8 := by
  have partition : fourthDomain 6 8 =
      ([1985,1986,1987,1988,1989,1990,1991,1992,1993,2057,2058,2060,2066,2067,2069,2075] : List Nat) ++ ([2076,2096,2097,2105,2106,2114,2115,2116,5135,5136,5138,5156,5157,5158,5162,5163] : List Nat) ++ ([5164,5165,5166,5174,5175,5177,5196,5201,5202,5203,5316,5318,5324,5325,5326,5327] : List Nat) ++ ([5328,5333,5334,5335,5336,5337,5363,5364,5365,5372,5373,5374] : List Nat) := by decide +kernel
  change fourthDomain 7 8 = (fourthDomain 6 8).filter (keep 6)
  rw [partition]
  simp only [List.filter_append]
  rw [stage6_block0, stage6_block1, stage6_block2, stage6_block3]
  decide +kernel
#print axioms stage6

private theorem stage7_block0 :
    ([1985,1986,1987,1988,1989,1990,1991,1992,1993,2057,2058,2060,2066,2067,2069,2075] : List Nat).filter (keep 7) = [1985,1986,1987,1988,1989,1990,1991,1992,1993,2057,2058,2060,2066,2067,2069,2075] := by
  decide +kernel

private theorem stage7_block1 :
    ([2076,2096,2097,2105,2106,2114,2115,2116,5135,5136,5138,5156,5157,5158,5162,5163] : List Nat).filter (keep 7) = [2076,2096,2097,2105,2106,2114,2115,2116,5135,5136,5138,5156,5157,5158,5162,5163] := by
  decide +kernel

private theorem stage7_block2 :
    ([5164,5165,5166,5174,5175,5196,5201,5202,5203,5316,5318,5324,5325,5326,5327,5328] : List Nat).filter (keep 7) = [5164,5165,5166,5174,5175,5196,5201,5202,5203,5316,5318,5324,5325,5326,5327,5328] := by
  decide +kernel

private theorem stage7_block3 :
    ([5333,5334,5335,5336,5337,5363,5364,5365,5372,5373,5374] : List Nat).filter (keep 7) = [5333,5334,5335,5336,5337,5363,5364,5365,5372,5373,5374] := by
  decide +kernel

private theorem stage7 :
    fourthDomain 8 8 = fourthPrune 7 8 := by
  have partition : fourthDomain 7 8 =
      ([1985,1986,1987,1988,1989,1990,1991,1992,1993,2057,2058,2060,2066,2067,2069,2075] : List Nat) ++ ([2076,2096,2097,2105,2106,2114,2115,2116,5135,5136,5138,5156,5157,5158,5162,5163] : List Nat) ++ ([5164,5165,5166,5174,5175,5196,5201,5202,5203,5316,5318,5324,5325,5326,5327,5328] : List Nat) ++ ([5333,5334,5335,5336,5337,5363,5364,5365,5372,5373,5374] : List Nat) := by decide +kernel
  change fourthDomain 8 8 = (fourthDomain 7 8).filter (keep 7)
  rw [partition]
  simp only [List.filter_append]
  rw [stage7_block0, stage7_block1, stage7_block2, stage7_block3]
  decide +kernel
#print axioms stage7

theorem prune_checked (k : Fin 8) :
    fourthDomain (k.val+1) 8 = fourthPrune k.val 8 := by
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
end W20ScalarT240.FourthCertificates.P8

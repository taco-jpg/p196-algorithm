import P196.Boundaries.Scalar240.FourthColumn.FourthData

/-! Exact original filter equality, split into small concrete input blocks. -/
namespace W20ScalarT240.FourthCertificates.P2
set_option autoImplicit false
set_option maxHeartbeats 256000000
set_option maxRecDepth 20000
set_option Elab.async false
attribute [local irreducible] fourthStages fourthDomain fourthPairB

private def keep (stage a : Nat) : Bool :=
  (fourthDomain stage 1).any (fun b => fourthPairB 1 b a) &&
  (fourthDomain stage 3).any (fun b => fourthPairB 2 a b)

private theorem stage0_block0 :
    ([1938,1939,1940,1941,1942,1943,1944,1945,1946,1947,1948,1949,1950,1951,1952,1953] : List Nat).filter (keep 0) = [1943,1944,1945,1947,1952,1953] := by
  decide +kernel

private theorem stage0_block1 :
    ([1954,1955,1956,1976,1977,1978,1979,1980,1981,1982,1983,1984,1985,1986,1987,1988] : List Nat).filter (keep 0) = [1954,1985,1986,1987,1988] := by
  decide +kernel

private theorem stage0_block2 :
    ([1989,1990,1991,1992,1993,1994,2071,2072,2073,2074,2075,2076,2077,2078,2079,2080] : List Nat).filter (keep 0) = [1990,1991,1992,1993,2075,2076,2077,2078] := by
  decide +kernel

private theorem stage0_block3 :
    ([2081,2082,2083,2084,2085,2086,2087,2088,2089,2109,2110,2111,2112,2113,2114,2115] : List Nat).filter (keep 0) = [2084,2085,2086,2087,2114,2115] := by
  decide +kernel

private theorem stage0_block4 :
    ([2116,2117,2118,2119,2120,2121,2122,2123,2124,2125,2126,2127,5149,5150,5151,5152] : List Nat).filter (keep 0) = [2116,2123,2124,2125] := by
  decide +kernel

private theorem stage0_block5 :
    ([5153,5154,5155,5156,5157,5158,5159,5160,5161,5162,5163,5164,5165,5166,5167,5187] : List Nat).filter (keep 0) = [5153,5154,5155,5156,5158,5162,5163,5164,5165] := by
  decide +kernel

private theorem stage0_block6 :
    ([5188,5189,5190,5191,5192,5193,5194,5195,5196,5197,5198,5199,5200,5201,5202,5203] : List Nat).filter (keep 0) = [5192,5193,5194,5196,5201,5202,5203] := by
  decide +kernel

private theorem stage0_block7 :
    ([5204,5205,5320,5321,5322,5323,5324,5325,5326,5327,5328,5329,5330,5331,5332,5333] : List Nat).filter (keep 0) = [5324,5325,5326,5327,5333] := by
  decide +kernel

private theorem stage0_block8 :
    ([5334,5335,5336,5337,5338,5358,5359,5360,5361,5362,5363,5364,5365,5366,5367,5368] : List Nat).filter (keep 0) = [5334,5335,5336,5363,5364,5365] := by
  decide +kernel

private theorem stage0_block9 :
    ([5369,5370,5371,5372,5373,5374,5375,5376] : List Nat).filter (keep 0) = [5372,5373,5374] := by
  decide +kernel

private theorem stage0 :
    fourthDomain 1 2 = fourthPrune 0 2 := by
  have partition : fourthDomain 0 2 =
      ([1938,1939,1940,1941,1942,1943,1944,1945,1946,1947,1948,1949,1950,1951,1952,1953] : List Nat) ++ ([1954,1955,1956,1976,1977,1978,1979,1980,1981,1982,1983,1984,1985,1986,1987,1988] : List Nat) ++ ([1989,1990,1991,1992,1993,1994,2071,2072,2073,2074,2075,2076,2077,2078,2079,2080] : List Nat) ++ ([2081,2082,2083,2084,2085,2086,2087,2088,2089,2109,2110,2111,2112,2113,2114,2115] : List Nat) ++ ([2116,2117,2118,2119,2120,2121,2122,2123,2124,2125,2126,2127,5149,5150,5151,5152] : List Nat) ++ ([5153,5154,5155,5156,5157,5158,5159,5160,5161,5162,5163,5164,5165,5166,5167,5187] : List Nat) ++ ([5188,5189,5190,5191,5192,5193,5194,5195,5196,5197,5198,5199,5200,5201,5202,5203] : List Nat) ++ ([5204,5205,5320,5321,5322,5323,5324,5325,5326,5327,5328,5329,5330,5331,5332,5333] : List Nat) ++ ([5334,5335,5336,5337,5338,5358,5359,5360,5361,5362,5363,5364,5365,5366,5367,5368] : List Nat) ++ ([5369,5370,5371,5372,5373,5374,5375,5376] : List Nat) := by decide +kernel
  change fourthDomain 1 2 = (fourthDomain 0 2).filter (keep 0)
  rw [partition]
  simp only [List.filter_append]
  rw [stage0_block0, stage0_block1, stage0_block2, stage0_block3, stage0_block4, stage0_block5, stage0_block6, stage0_block7, stage0_block8, stage0_block9]
  decide +kernel
#print axioms stage0

private theorem stage1_block0 :
    ([1943,1944,1945,1947,1952,1953,1954,1985,1986,1987,1988,1990,1991,1992,1993,2075] : List Nat).filter (keep 1) = [1985,1986,1987,1988,1990,1991,1992,1993,2075] := by
  decide +kernel

private theorem stage1_block1 :
    ([2076,2077,2078,2084,2085,2086,2087,2114,2115,2116,2123,2124,2125,5153,5154,5155] : List Nat).filter (keep 1) = [2076,2114,2115,2116] := by
  decide +kernel

private theorem stage1_block2 :
    ([5156,5158,5162,5163,5164,5165,5192,5193,5194,5196,5201,5202,5203,5324,5325,5326] : List Nat).filter (keep 1) = [5156,5158,5162,5163,5164,5165,5196,5201,5202,5203,5324,5325,5326] := by
  decide +kernel

private theorem stage1_block3 :
    ([5327,5333,5334,5335,5336,5363,5364,5365,5372,5373,5374] : List Nat).filter (keep 1) = [5327,5333,5334,5335,5336,5363,5364,5365,5372,5373,5374] := by
  decide +kernel

private theorem stage1 :
    fourthDomain 2 2 = fourthPrune 1 2 := by
  have partition : fourthDomain 1 2 =
      ([1943,1944,1945,1947,1952,1953,1954,1985,1986,1987,1988,1990,1991,1992,1993,2075] : List Nat) ++ ([2076,2077,2078,2084,2085,2086,2087,2114,2115,2116,2123,2124,2125,5153,5154,5155] : List Nat) ++ ([5156,5158,5162,5163,5164,5165,5192,5193,5194,5196,5201,5202,5203,5324,5325,5326] : List Nat) ++ ([5327,5333,5334,5335,5336,5363,5364,5365,5372,5373,5374] : List Nat) := by decide +kernel
  change fourthDomain 2 2 = (fourthDomain 1 2).filter (keep 1)
  rw [partition]
  simp only [List.filter_append]
  rw [stage1_block0, stage1_block1, stage1_block2, stage1_block3]
  decide +kernel
#print axioms stage1

private theorem stage2_block0 :
    ([1985,1986,1987,1988,1990,1991,1992,1993,2075,2076,2114,2115,2116,5156,5158,5162] : List Nat).filter (keep 2) = [1985,1986,1987,1988,1990,1991,1992,1993,2075,2076,2114,2115,2116,5156,5158,5162] := by
  decide +kernel

private theorem stage2_block1 :
    ([5163,5164,5165,5196,5201,5202,5203,5324,5325,5326,5327,5333,5334,5335,5336,5363] : List Nat).filter (keep 2) = [5163,5164,5165,5196,5201,5202,5203,5324,5325,5326,5327,5333,5334,5335,5336,5363] := by
  decide +kernel

private theorem stage2_block2 :
    ([5364,5365,5372,5373,5374] : List Nat).filter (keep 2) = [5364,5365,5372,5373,5374] := by
  decide +kernel

private theorem stage2 :
    fourthDomain 3 2 = fourthPrune 2 2 := by
  have partition : fourthDomain 2 2 =
      ([1985,1986,1987,1988,1990,1991,1992,1993,2075,2076,2114,2115,2116,5156,5158,5162] : List Nat) ++ ([5163,5164,5165,5196,5201,5202,5203,5324,5325,5326,5327,5333,5334,5335,5336,5363] : List Nat) ++ ([5364,5365,5372,5373,5374] : List Nat) := by decide +kernel
  change fourthDomain 3 2 = (fourthDomain 2 2).filter (keep 2)
  rw [partition]
  simp only [List.filter_append]
  rw [stage2_block0, stage2_block1, stage2_block2]
  decide +kernel
#print axioms stage2

private theorem stage3_block0 :
    ([1985,1986,1987,1988,1990,1991,1992,1993,2075,2076,2114,2115,2116,5156,5158,5162] : List Nat).filter (keep 3) = [1985,1986,1987,1988,1990,1991,1992,1993,2075,2076,2114,2115,2116,5156,5158,5162] := by
  decide +kernel

private theorem stage3_block1 :
    ([5163,5164,5165,5196,5201,5202,5203,5324,5325,5326,5327,5333,5334,5335,5336,5363] : List Nat).filter (keep 3) = [5163,5164,5165,5196,5201,5202,5203,5324,5325,5326,5327,5333,5334,5335,5336,5363] := by
  decide +kernel

private theorem stage3_block2 :
    ([5364,5365,5372,5373,5374] : List Nat).filter (keep 3) = [5364,5365,5372,5373,5374] := by
  decide +kernel

private theorem stage3 :
    fourthDomain 4 2 = fourthPrune 3 2 := by
  have partition : fourthDomain 3 2 =
      ([1985,1986,1987,1988,1990,1991,1992,1993,2075,2076,2114,2115,2116,5156,5158,5162] : List Nat) ++ ([5163,5164,5165,5196,5201,5202,5203,5324,5325,5326,5327,5333,5334,5335,5336,5363] : List Nat) ++ ([5364,5365,5372,5373,5374] : List Nat) := by decide +kernel
  change fourthDomain 4 2 = (fourthDomain 3 2).filter (keep 3)
  rw [partition]
  simp only [List.filter_append]
  rw [stage3_block0, stage3_block1, stage3_block2]
  decide +kernel
#print axioms stage3

private theorem stage4_block0 :
    ([1985,1986,1987,1988,1990,1991,1992,1993,2075,2076,2114,2115,2116,5156,5158,5162] : List Nat).filter (keep 4) = [1985,1986,1987,1988,1990,1991,1992,1993,2075,2076,2114,2115,2116,5156,5158,5162] := by
  decide +kernel

private theorem stage4_block1 :
    ([5163,5164,5165,5196,5201,5202,5203,5324,5325,5326,5327,5333,5334,5335,5336,5363] : List Nat).filter (keep 4) = [5163,5164,5165,5196,5201,5202,5203,5324,5325,5326,5327,5333,5334,5335,5336,5363] := by
  decide +kernel

private theorem stage4_block2 :
    ([5364,5365,5372,5373,5374] : List Nat).filter (keep 4) = [5364,5365,5372,5373,5374] := by
  decide +kernel

private theorem stage4 :
    fourthDomain 5 2 = fourthPrune 4 2 := by
  have partition : fourthDomain 4 2 =
      ([1985,1986,1987,1988,1990,1991,1992,1993,2075,2076,2114,2115,2116,5156,5158,5162] : List Nat) ++ ([5163,5164,5165,5196,5201,5202,5203,5324,5325,5326,5327,5333,5334,5335,5336,5363] : List Nat) ++ ([5364,5365,5372,5373,5374] : List Nat) := by decide +kernel
  change fourthDomain 5 2 = (fourthDomain 4 2).filter (keep 4)
  rw [partition]
  simp only [List.filter_append]
  rw [stage4_block0, stage4_block1, stage4_block2]
  decide +kernel
#print axioms stage4

private theorem stage5_block0 :
    ([1985,1986,1987,1988,1990,1991,1992,1993,2075,2076,2114,2115,2116,5156,5158,5162] : List Nat).filter (keep 5) = [1985,1986,1987,1988,1990,1991,1992,1993,2075,2076,2114,2115,2116,5156,5158,5162] := by
  decide +kernel

private theorem stage5_block1 :
    ([5163,5164,5165,5196,5201,5202,5203,5324,5325,5326,5327,5333,5334,5335,5336,5363] : List Nat).filter (keep 5) = [5163,5164,5165,5196,5201,5202,5203,5324,5325,5326,5327,5333,5334,5335,5336,5363] := by
  decide +kernel

private theorem stage5_block2 :
    ([5364,5365,5372,5373,5374] : List Nat).filter (keep 5) = [5364,5365,5372,5373,5374] := by
  decide +kernel

private theorem stage5 :
    fourthDomain 6 2 = fourthPrune 5 2 := by
  have partition : fourthDomain 5 2 =
      ([1985,1986,1987,1988,1990,1991,1992,1993,2075,2076,2114,2115,2116,5156,5158,5162] : List Nat) ++ ([5163,5164,5165,5196,5201,5202,5203,5324,5325,5326,5327,5333,5334,5335,5336,5363] : List Nat) ++ ([5364,5365,5372,5373,5374] : List Nat) := by decide +kernel
  change fourthDomain 6 2 = (fourthDomain 5 2).filter (keep 5)
  rw [partition]
  simp only [List.filter_append]
  rw [stage5_block0, stage5_block1, stage5_block2]
  decide +kernel
#print axioms stage5

private theorem stage6_block0 :
    ([1985,1986,1987,1988,1990,1991,1992,1993,2075,2076,2114,2115,2116,5156,5158,5162] : List Nat).filter (keep 6) = [1985,1986,1987,1988,1990,1991,1992,1993,2075,2076,2114,2115,2116,5156,5158,5162] := by
  decide +kernel

private theorem stage6_block1 :
    ([5163,5164,5165,5196,5201,5202,5203,5324,5325,5326,5327,5333,5334,5335,5336,5363] : List Nat).filter (keep 6) = [5163,5164,5165,5196,5201,5202,5203,5324,5325,5326,5327,5333,5334,5335,5336,5363] := by
  decide +kernel

private theorem stage6_block2 :
    ([5364,5365,5372,5373,5374] : List Nat).filter (keep 6) = [5364,5365,5372,5373,5374] := by
  decide +kernel

private theorem stage6 :
    fourthDomain 7 2 = fourthPrune 6 2 := by
  have partition : fourthDomain 6 2 =
      ([1985,1986,1987,1988,1990,1991,1992,1993,2075,2076,2114,2115,2116,5156,5158,5162] : List Nat) ++ ([5163,5164,5165,5196,5201,5202,5203,5324,5325,5326,5327,5333,5334,5335,5336,5363] : List Nat) ++ ([5364,5365,5372,5373,5374] : List Nat) := by decide +kernel
  change fourthDomain 7 2 = (fourthDomain 6 2).filter (keep 6)
  rw [partition]
  simp only [List.filter_append]
  rw [stage6_block0, stage6_block1, stage6_block2]
  decide +kernel
#print axioms stage6

private theorem stage7_block0 :
    ([1985,1986,1987,1988,1990,1991,1992,1993,2075,2076,2114,2115,2116,5156,5158,5162] : List Nat).filter (keep 7) = [1985,1986,1987,1988,1990,1991,1992,1993,2075,2076,2114,2115,2116,5156,5158,5162] := by
  decide +kernel

private theorem stage7_block1 :
    ([5163,5164,5165,5196,5201,5202,5203,5324,5325,5326,5327,5333,5334,5335,5336,5363] : List Nat).filter (keep 7) = [5163,5164,5165,5196,5201,5202,5203,5324,5325,5326,5327,5333,5334,5335,5336,5363] := by
  decide +kernel

private theorem stage7_block2 :
    ([5364,5365,5372,5373,5374] : List Nat).filter (keep 7) = [5364,5365,5372,5373,5374] := by
  decide +kernel

private theorem stage7 :
    fourthDomain 8 2 = fourthPrune 7 2 := by
  have partition : fourthDomain 7 2 =
      ([1985,1986,1987,1988,1990,1991,1992,1993,2075,2076,2114,2115,2116,5156,5158,5162] : List Nat) ++ ([5163,5164,5165,5196,5201,5202,5203,5324,5325,5326,5327,5333,5334,5335,5336,5363] : List Nat) ++ ([5364,5365,5372,5373,5374] : List Nat) := by decide +kernel
  change fourthDomain 8 2 = (fourthDomain 7 2).filter (keep 7)
  rw [partition]
  simp only [List.filter_append]
  rw [stage7_block0, stage7_block1, stage7_block2]
  decide +kernel
#print axioms stage7

theorem prune_checked (k : Fin 8) :
    fourthDomain (k.val+1) 2 = fourthPrune k.val 2 := by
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
end W20ScalarT240.FourthCertificates.P2

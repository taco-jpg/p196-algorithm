import P196.Actual196NongrowthAdjacency.PriorElevenEarlierThirdPrecursors

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false

#check (P196.Actual196NongrowthAdjacency.PriorElevenEarlierThirdPrecursors.actual196_prior_eleven_earlier_third_precursors :
  ∀
    (t A K R W : Nat) (q f r g : Nat → Nat) (_ht : 6 ≤ t)
    (_hq : Canonical (orbit 196 (t - 6)) q A)
    (_hf : Canonical (orbit 196 (t - 5)) f K)
    (_hr : Canonical (orbit 196 (t - 4)) r R)
    (_hg : Canonical (orbit 196 (t - 3)) g W)
    (_hf0 : columnSum f K 0 = 18)
    (_hf1 : columnSum f K 1 = 18)
    (_hfcarry : carry (columnSum f K) K = 1)
    (_hrcarry : carry (columnSum r R) R = 1)
    (_hr1 : columnSum r R 1 = 18)
    (_hresidual : columnSum g W 2 ∈ [8,9,15,16,17,18]),
    A = K ∧
    nextWidth (columnSum q A) A = K ∧
    (∀ i, i < K →
      nextColumns (columnSum q A) A i = columnSum f K i) ∧
    carry (columnSum q A) A = 0 ∧
    columnSum q A 0 = 9 ∧ columnSum q A 1 = 9 ∧
    carry (columnSum q A) 1 = 0 ∧
    carry (columnSum q A) 2 = 0 ∧
    carry (columnSum q A) 3 = 0 ∧
    carry (columnSum q A) (A - 1) = 0 ∧
    carry (columnSum q A) (A - 2) = 0 ∧
    columnSum q A 2 + carry (columnSum q A) (A - 3) ≤ 9 ∧
    columnSum f K 2 =
      2 * columnSum q A 2 + carry (columnSum q A) (A - 3) ∧
    (columnSum q A 2, columnSum f K 2, columnSum r R 2,
      columnSum g W 2, carry (columnSum q A) (A - 3)) ∈
      ([(0,0,9,8,0), (0,0,9,9,0), (3,6,15,15,0), (3,7,16,16,1), (4,8,17,17,0), (4,9,8,17,1), (4,9,9,8,1), (4,9,9,9,1), (7,15,15,15,1), (8,16,16,16,0), (8,17,17,17,1), (9,18,18,18,0)] : List (Nat × Nat × Nat × Nat × Nat)) ∧
    (columnSum f K 2 = 9 →
      columnSum r R 2 = 8 + carry (columnSum f K) (K - 3)) ∧
    (columnSum r R 2 = 9 →
      columnSum g W 2 = 8 + carry (columnSum r R) (R - 3)))

#print axioms P196.Actual196NongrowthAdjacency.PriorElevenEarlierThirdPrecursors.actual196_prior_eleven_earlier_third_precursors

import P196.Actual196NongrowthAdjacency.PriorElevenThirdPrecursors
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
#check (P196.Actual196NongrowthAdjacency.PriorElevenThirdPrecursors.actual196_prior_eleven_non_ten_third_precursors :
  ∀ (t K R W : Nat) (f r g : Nat → Nat) (_ht : 5 ≤ t)
    (_hf : Canonical (orbit 196 (t - 5)) f K)
    (_hr : Canonical (orbit 196 (t - 4)) r R)
    (_hg : Canonical (orbit 196 (t - 3)) g W)
    (_hfcarry : carry (columnSum f K) K = 1)
    (_hrcarry : carry (columnSum r R) R = 1)
    (_hf1 : columnSum f K 1 = 18)
    (_hr1 : columnSum r R 1 = 18)
    (_hresidual : columnSum g W 2 ∈ [8,9,15,16,17,18]),
    (columnSum f K 2, columnSum r R 2, columnSum g W 2) ∈
      ([(0,9,8), (0,9,9), (6,15,15), (7,16,16), (8,17,17), (9,8,17), (9,9,8), (9,9,9), (15,15,15), (16,16,16), (17,17,17), (18,18,18)] : List (Nat × Nat × Nat)) ∧
    (columnSum f K 2 = 9 →
      columnSum r R 2 = 8 + carry (columnSum f K) (K - 3)) ∧
    (columnSum r R 2 = 9 →
      columnSum g W 2 = 8 + carry (columnSum r R) (R - 3)))
#print axioms P196.Actual196NongrowthAdjacency.PriorElevenThirdPrecursors.actual196_prior_eleven_non_ten_third_precursors

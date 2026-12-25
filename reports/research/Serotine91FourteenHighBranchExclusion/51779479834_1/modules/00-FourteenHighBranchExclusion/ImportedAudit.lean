import P196.Direct196Nongrowth.FourteenHighBranchExclusion

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
set_option autoImplicit false
set_option Elab.async false

example
    (n : Nat) (c b f : Nat → Nat) (Y X U : Nat)
    (hc : Canonical n c Y) (hb : Canonical (step n) b X)
    (hf : Canonical (step (step n)) f U)
    (hU : 6 ≤ U) (h0 : columnSum f U 0 = 18)
    (h1 : columnSum f U 1 = 16) (h2 : columnSum f U 2 = 13)
    (h3 : columnSum f U 3 = 17) : False :=
  P196.Direct196Nongrowth.FourteenHighBranchExclusion.canonical_two_steps_no_high_branch n c b f Y X U hc hb hf hU h0 h1 h2 h3

example
    (n t : Nat) (hn : 0 < n) (ht : 2 ≤ t)
    (f : Nat → Nat) (U : Nat) (hf : Canonical (orbit n t) f U)
    (hU : 6 ≤ U) (h0 : columnSum f U 0 = 18)
    (h1 : columnSum f U 1 = 16) (h2 : columnSum f U 2 = 13)
    (h3 : columnSum f U 3 = 17) : False :=
  P196.Direct196Nongrowth.FourteenHighBranchExclusion.numeric_after_two_no_high_branch n t hn ht f U hf hU h0 h1 h2 h3

example
    (t : Nat) (f : Nat → Nat) (U : Nat)
    (hf : Canonical (orbit 196 t) f U) (hU : 6 ≤ U)
    (h0 : columnSum f U 0 = 18) (h1 : columnSum f U 1 = 16)
    (h2 : columnSum f U 2 = 13) (h3 : columnSum f U 3 = 17) : False :=
  P196.Direct196Nongrowth.FourteenHighBranchExclusion.actual196_no_high_branch t f U hf hU h0 h1 h2 h3

example
    (t : Nat) (c b f a e d : Nat → Nat) (Y X U V W L : Nat)
    (hc : Canonical (orbit 196 (t-5)) c Y)
    (hb : Canonical (orbit 196 (t-4)) b X)
    (hf : Canonical (orbit 196 (t-3)) f U)
    (ha : Canonical (orbit 196 (t-2)) a V)
    (he : Canonical (orbit 196 (t-1)) e W)
    (hd : Canonical (orbit 196 t) d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 1) (h1 : columnSum d L 1 = 7)
    (h2 : columnSum d L 2 = 15) (h3 : columnSum d L 3 = 14) :
    ((4 ≤ W ∧ L = W+1 ∧ carry (columnSum e W) W = 1 ∧
  (columnSum e W) 0 = 10 ∧ (columnSum e W) 1 = 6 ∧ (columnSum e W) 2 = 9 ∧ (columnSum e W) 3 + 9 = 14 ∧
  carry (columnSum e W) 1 = 1 ∧ carry (columnSum e W) 2 = 0 ∧ carry (columnSum e W) 3 = 0 ∧ carry (columnSum e W) 4 = 0 ∧
  carry (columnSum e W) (W-1) = 0 ∧ carry (columnSum e W) (W-2) = 0 ∧ carry (columnSum e W) (W-3) = 0) ∧
      columnSum e W 3 = 5 ∧
      (7 ≤ V ∧ W = V+1 ∧ carry (columnSum a V) V = 1 ∧
  (columnSum a V) 0 = 9 ∧ (columnSum a V) 1 = 16 ∧
  carry (columnSum a V) 1 = 0 ∧ carry (columnSum a V) 2 = 1 ∧ carry (columnSum a V) (V-1) = 1 ∧
  (((columnSum a V) 2 = 2 ∧ carry (columnSum a V) 3 = 0 ∧ carry (columnSum a V) (V-2) = 0) ∨
   ((columnSum a V) 2 = 11 ∧ carry (columnSum a V) 3 = 1 ∧ carry (columnSum a V) (V-2) = 1)) ∧
  (((columnSum a V) 3 = 3 ∧ carry (columnSum a V) 4 = 0 ∧ carry (columnSum a V) (V-3) = 0) ∨
   ((columnSum a V) 3 = 12 ∧ carry (columnSum a V) 4 = 1 ∧ carry (columnSum a V) (V-3) = 1))) ∧ L = V+2 ∧
      columnSum a V 2 = 11 ∧
      carry (columnSum a V) 3 = 1 ∧ carry (columnSum a V) (V-2) = 1 ∧
      6 ≤ U ∧ carry (columnSum f U) U = 1 ∧ V = U+1 ∧
      columnSum f U 0 = 18 ∧ L = U+3 ∧
      ((columnSum a V 3 = 3 ∧
    (6 ≤ U ∧ (columnSum f U) 0 = 18 ∧ carry (columnSum f U) 1 = 1 ∧
  (((columnSum f U) 1 = 7 ∧ carry (columnSum f U) 2 = 0 ∧ carry (columnSum f U) (U-1) = 0) ∨
   ((columnSum f U) 1 = 16 ∧ carry (columnSum f U) 2 = 1 ∧ carry (columnSum f U) (U-1) = 1)) ∧
  (((columnSum f U) 2 = 4 ∧ carry (columnSum f U) 3 = 0 ∧ carry (columnSum f U) (U-2) = 0) ∨
   ((columnSum f U) 2 = 13 ∧ carry (columnSum f U) 3 = 1 ∧ carry (columnSum f U) (U-2) = 1)) ∧
  ((0 = 0 ∧ (columnSum f U) 2 = 13 ∧ carry (columnSum f U) 3 = 1 ∧ carry (columnSum f U) (U-2) = 1 ∧
      (columnSum f U) 3 = 9 ∧ carry (columnSum f U) 4 = 1 ∧ carry (columnSum f U) (U-3) = 0 ∧ carry (columnSum f U) (U-4) = 0) ∨
   (0 = 1 ∧
      (((columnSum f U) 3 = 8 ∧ carry (columnSum f U) 4 = 0 ∧ carry (columnSum f U) (U-3) = 0) ∨
       ((columnSum f U) 3 = 17 ∧ carry (columnSum f U) 4 = 1 ∧ carry (columnSum f U) (U-3) = 1))))) ∧
    9 ≤ columnSum a V 4 + 2*0) ∨
  (columnSum a V 3 = 12 ∧
    (6 ≤ U ∧ (columnSum f U) 0 = 18 ∧ carry (columnSum f U) 1 = 1 ∧
  (((columnSum f U) 1 = 7 ∧ carry (columnSum f U) 2 = 0 ∧ carry (columnSum f U) (U-1) = 0) ∨
   ((columnSum f U) 1 = 16 ∧ carry (columnSum f U) 2 = 1 ∧ carry (columnSum f U) (U-1) = 1)) ∧
  (((columnSum f U) 2 = 4 ∧ carry (columnSum f U) 3 = 0 ∧ carry (columnSum f U) (U-2) = 0) ∨
   ((columnSum f U) 2 = 13 ∧ carry (columnSum f U) 3 = 1 ∧ carry (columnSum f U) (U-2) = 1)) ∧
  ((1 = 0 ∧ (columnSum f U) 2 = 13 ∧ carry (columnSum f U) 3 = 1 ∧ carry (columnSum f U) (U-2) = 1 ∧
      (columnSum f U) 3 = 9 ∧ carry (columnSum f U) 4 = 1 ∧ carry (columnSum f U) (U-3) = 0 ∧ carry (columnSum f U) (U-4) = 0) ∨
   (1 = 1 ∧
      (((columnSum f U) 3 = 8 ∧ carry (columnSum f U) 4 = 0 ∧ carry (columnSum f U) (U-3) = 0) ∨
       ((columnSum f U) 3 = 17 ∧ carry (columnSum f U) 4 = 1 ∧ carry (columnSum f U) (U-3) = 1))))) ∧
    9 ≤ columnSum a V 4 + 2*1)) ∧
      6 ≤ X ∧ 6 ≤ Y ∧ U = X ∧ X = Y ∧
      columnSum b X 0 = 9 ∧ columnSum c Y 0 = 4 ∧
      carry (columnSum b X) X = 0 ∧ carry (columnSum b X) (X-1) = 0 ∧
      carry (columnSum c Y) Y = 0 ∧ carry (columnSum c Y) (Y-1) = 1 ∧
      ((columnSum b X 1 = 3 ∧ (columnSum b X 2 = 12 ∨ columnSum b X 2 = 16)) ∨
      (columnSum b X 1 = 8 ∧ (columnSum b X 2 = 2 ∨ columnSum b X 2 = 6))) ∧ L = Y+3 ∧
      [carry (columnSum c Y) Y,carry (columnSum b X) X,
        carry (columnSum f U) U,carry (columnSum a V) V,
        carry (columnSum e W) W] = [0,0,1,1,1]) ∧
      ¬ (columnSum f U 1 = 16 ∧ columnSum f U 2 = 13 ∧ columnSum f U 3 = 17) :=
  P196.Direct196Nongrowth.FourteenHighBranchExclusion.actual196_refined_clock00111 t c b f a e d Y X U V W L hc hb hf ha he hd hL h0 h1 h2 h3

#print axioms P196.Direct196Nongrowth.FourteenHighBranchExclusion.canonical_two_steps_no_high_branch
#print axioms P196.Direct196Nongrowth.FourteenHighBranchExclusion.numeric_after_two_no_high_branch
#print axioms P196.Direct196Nongrowth.FourteenHighBranchExclusion.actual196_no_high_branch
#print axioms P196.Direct196Nongrowth.FourteenHighBranchExclusion.actual196_refined_clock00111

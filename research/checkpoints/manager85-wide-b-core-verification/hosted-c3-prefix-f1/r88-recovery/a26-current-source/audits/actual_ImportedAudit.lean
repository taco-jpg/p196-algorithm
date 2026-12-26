import P196.Direct196Nongrowth.ActualFirstHitMarkerOneJointRelation

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open Direct196Nongrowth.GlobalFrontier
open Direct196Nongrowth.ActualFirstHitMarkerOneJointRelation

set_option autoImplicit false
set_option Elab.async false
set_option pp.all true
set_option pp.universes true

example (t L W : Nat)
    (d e g : Nat → Nat) (ht : 110 ≤ t)
    (hrun : NongrowthRun t L 4 d e)
    (hg : Canonical (orbit 196 (t - 4)) g W)
    (hov : carry (columnSum g W) W = 1)
    (he1 : columnSum e L 1 = 0) (he3 : columnSum e L 3 = 0)
    (he4 : columnSum e L 4 = 10)
    (hlow : ∀ i, i < L → columnSum d L i ≤ 9) :
    ∃ (h : Nat → Nat) (U j : Nat),
      Canonical (orbit 196 (t - 5)) h U ∧
      carry (columnSum h U) U = 1 ∧ U + 1 = W ∧ W + 1 = L ∧
      (∀ i, i < W → nextColumns (columnSum h U) U i = columnSum g W i) ∧
      (∀ i, i < L → nextColumns (columnSum g W) W i = columnSum e L i) ∧
      columnSum h U 0 = 9 ∧ columnSum h U 1 = 9 ∧
      columnSum h U 2 = 10 ∧ columnSum h U 3 = 9 ∧
      columnSum h U 4 = 9 ∧ columnSum g W 4 = 9 ∧
      carry (columnSum g W) 4 = 0 ∧ carry (columnSum g W) (W - 4) = 1 ∧
      carry (columnSum h U) (U - 4) = 0 ∧ 29 ≤ U ∧
      5 ≤ j ∧ j < U - 4 ∧ columnSum h U j ≤ 8 ∧
      (∀ i, 4 ≤ i → i < j → columnSum h U i = 9) ∧
      (∀ i, 4 ≤ i → i ≤ j →
        carry (columnSum h U) i = 1 ∧ carry (columnSum h U) (U - i) = 0) ∧
      (∀ i, 4 ≤ i → i < j → columnSum g W i = 9) ∧
      columnSum g W j = columnSum h U j + 10 ∧
      10 ≤ columnSum g W j ∧ columnSum g W j ≤ 18 ∧
      ((j = 5 ∧
          (columnSum h U j = 0 ∨ columnSum h U j = 1 ∨
            columnSum h U j = 2 ∨ columnSum h U j = 4 ∨
            columnSum h U j = 5 ∨ columnSum h U j = 7)) ∨
        (6 ≤ j ∧
          ((columnSum h U j = 4 ∧
            (columnSum h U (j+1) = 5 ∨ columnSum h U (j+1) = 7 ∨
              columnSum h U (j+1) = 8 ∨ columnSum h U (j+1) = 14 ∨
              columnSum h U (j+1) = 16 ∨ columnSum h U (j+1) = 17) ∧
            (columnSum e L (j+1) = 4 ∨ columnSum e L (j+1) = 7 ∨
              columnSum e L (j+1) = 8)) ∨
          (columnSum h U j = 7 ∧
            (columnSum h U (j+1) ≠ 1 ∧ columnSum h U (j+1) ≠ 5 ∧
              columnSum h U (j+1) ≠ 10 ∧ columnSum h U (j+1) ≠ 14) ∧
            (columnSum e L (j+1) = 7 ∨ columnSum e L (j+1) = 8 ∨
              columnSum e L (j+1) = 9 ∨ columnSum e L (j+1) = 10 ∨
              columnSum e L (j+1) = 12 ∨ columnSum e L (j+1) = 13 ∨
              columnSum e L (j+1) = 14 ∨ columnSum e L (j+1) = 15) ∧
            (columnSum h U (j+1) = 9 →
              carry (columnSum h U) (U-(j+2)) = 0))) ∧
          (columnSum h U j = 4 → columnSum e L (j+1) = 4 →
            nextColumns (columnSum e L) L (j+1) = 9 ∧
            nextColumns (nextColumns (columnSum e L) L) L (j+1) = 9 ∧
            nextColumns (nextColumns (nextColumns (columnSum e L) L) L) L
              (j+1) = 9 ∧
            carry (columnSum e L) (L-(j+2)) = 1 ∧
            carry (nextColumns (columnSum e L) L) (L-(j+2)) = 1 ∧
            carry (nextColumns (nextColumns (columnSum e L) L) L)
              (L-(j+2)) = 1))) ∧
      (j = 5 → columnSum h U j = 1 →
        columnSum g W 6 = 7 ∧
        columnSum e L 6 = 9 ∧
        (columnSum e L 7 = 9 ∨ columnSum e L 7 = 14 ∨ columnSum e L 7 = 17) ∧
        nextColumns (columnSum e L) L 5 = 4 ∧
        nextColumns (nextColumns (columnSum e L) L) L 5 = 9 ∧
        nextColumns (nextColumns (nextColumns (columnSum e L) L) L) L 5 = 9 ∧
        nextColumns (columnSum e L) L 6 = 9 ∧
        nextColumns (nextColumns (columnSum e L) L) L 6 = 9 ∧
        nextColumns (nextColumns (nextColumns (columnSum e L) L) L) L 6 = 9 ∧
        carry (columnSum e L) (L-6) = 1 ∧
        carry (nextColumns (columnSum e L) L) (L-6) = 1 ∧
        carry (nextColumns (nextColumns (columnSum e L) L) L) (L-6) = 1 ∧
        carry (columnSum e L) (L-7) = 1 ∧
        carry (nextColumns (columnSum e L) L) (L-7) = 1 ∧
        carry (nextColumns (nextColumns (columnSum e L) L) L) (L-7) = 1 ∧
        carry (columnSum g W) 7 = 0 ∧ carry (columnSum g W) (W-6) = 0 ∧
        ((columnSum h U 6 = 6 ∧ carry (columnSum h U) 7 = 0 ∧
            carry (columnSum h U) (U-6) = 0) ∨
          (columnSum h U 6 = 15 ∧ carry (columnSum h U) 7 = 1 ∧
            carry (columnSum h U) (U-6) = 1))) := by
  exact actual196_four_run_zero13_ten_marker_one_joint_relation t L W d e g ht hrun hg hov he1 he3 he4 hlow

#check @actual196_four_run_zero13_ten_marker_one_joint_relation
#print axioms actual196_four_run_zero13_ten_marker_one_joint_relation

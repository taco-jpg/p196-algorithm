import P196.Direct196Nongrowth.GSixEightTwoFourNineTwoHParents

open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization
open SevenColumnProjection
open P196.Direct196Nongrowth.GSixEightTwoFourNineTwoHParents

set_option autoImplicit false

example
    (n t : Nat) (hn : 0<n) (ht : 9≤t)
    (h g : Nat→Nat) (J K : Nat)
    (hh : Canonical (orbit n (t-1)) h J)
    (hg : Canonical (orbit n t) g K) (hK : 5≤K)
    (hWord : columnSum g K 0=6 ∧ columnSum g K 1=8 ∧
      columnSum g K 2=2 ∧ columnSum g K 3=4 ∧ columnSum g K 4=9) :
    (10≤K ∧ 9≤J ∧ nextWidth (columnSum h J) J=K ∧
      (∀ i, i<K → nextColumns (columnSum h J) J i=columnSum g K i) ∧
      backCarry (columnSum h J) J 5≤1 ∧
      ((carry (columnSum h J) J=0 ∧ J=K ∧ (columnSum h J) 0=3 ∧ (columnSum h J) 1=4 ∧ (columnSum h J) 2=1 ∧ (columnSum h J) 3=2 ∧ (columnSum h J) 4=4 ∧
      carry (columnSum h J) 1=0 ∧ carry (columnSum h J) 2=0 ∧ carry (columnSum h J) 3=0 ∧ carry (columnSum h J) 4=0 ∧ carry (columnSum h J) 5=0 ∧
      backCarry (columnSum h J) J 1=0 ∧ backCarry (columnSum h J) J 2=0 ∧ backCarry (columnSum h J) J 3=0 ∧
      backCarry (columnSum h J) J 4=0 ∧ backCarry (columnSum h J) J 5=1) ∨
       (carry (columnSum h J) J=1 ∧ K=J+1 ∧ (columnSum h J) 0=15 ∧ carry (columnSum h J) 1=1 ∧ (((columnSum h J) 1=2 ∧ carry (columnSum h J) 2=0 ∧ backCarry (columnSum h J) J 1=0 ∧
        (columnSum h J) 2=0 ∧ carry (columnSum h J) 3=0 ∧ backCarry (columnSum h J) J 2=0 ∧ (((columnSum h J) 3=4 ∧ carry (columnSum h J) 4=0 ∧ backCarry (columnSum h J) J 3=0) ∨
       ((columnSum h J) 3=13 ∧ carry (columnSum h J) 4=1 ∧ backCarry (columnSum h J) J 3=1))) ∨
      ((columnSum h J) 1=11 ∧ carry (columnSum h J) 2=1 ∧ backCarry (columnSum h J) J 1=1 ∧
        (columnSum h J) 2=0 ∧ carry (columnSum h J) 3=0 ∧ backCarry (columnSum h J) J 2=0 ∧ (((columnSum h J) 3=4 ∧ carry (columnSum h J) 4=0 ∧ backCarry (columnSum h J) J 3=0) ∨
       ((columnSum h J) 3=13 ∧ carry (columnSum h J) 4=1 ∧ backCarry (columnSum h J) J 3=1))) ∨
      ((columnSum h J) 1=11 ∧ carry (columnSum h J) 2=1 ∧ backCarry (columnSum h J) J 1=1 ∧
        (columnSum h J) 2=9 ∧ carry (columnSum h J) 3=1 ∧ backCarry (columnSum h J) J 2=1 ∧
        (columnSum h J) 3=13 ∧ carry (columnSum h J) 4=1 ∧ backCarry (columnSum h J) J 3=1)) ∧ (((columnSum h J) 4=5 ∧ carry (columnSum h J) 5=0 ∧ backCarry (columnSum h J) J 4=0) ∨
       ((columnSum h J) 4=14 ∧ carry (columnSum h J) 5=1 ∧ backCarry (columnSum h J) J 4=1))))) ∧
    carry (columnSum h J) J = 1 ∧ K = J + 1 ∧
      columnSum h J 0 = 15 ∧ columnSum h J 1 = 11 ∧
      columnSum h J 2 = 9 ∧ columnSum h J 3 = 13 ∧
      carry (columnSum h J) 1 = 1 ∧ carry (columnSum h J) 2 = 1 ∧
      carry (columnSum h J) 3 = 1 ∧ carry (columnSum h J) 4 = 1 ∧
      backCarry (columnSum h J) J 1 = 1 ∧
      backCarry (columnSum h J) J 2 = 1 ∧
      backCarry (columnSum h J) J 3 = 1 ∧
      ((columnSum h J 4 = 5 ∧ carry (columnSum h J) 5 = 0 ∧
         backCarry (columnSum h J) J 4 = 0) ∨
       (columnSum h J 4 = 14 ∧ carry (columnSum h J) 5 = 1 ∧
         backCarry (columnSum h J) J 4 = 1)) ∧
      backCarry (columnSum h J) J 5 ≤ 1 := by
  exact g_six_eight_two_four_nine_two_h_parents n t hn ht h g J K hh hg hK hWord

#print axioms g_six_eight_two_four_nine_two_h_parents

import P196.Direct196Overflow.BHighCarryShortBlock
open Direct196Overflow.BSavedSevenPathEighthObstructions
set_option autoImplicit false
example (variant : Fin 2) (qD qA qB qC : Nat → Nat) (nD nA nB nC : Nat)
    (rowD : SevenRow nD qD [4,18,5,12,5,12,7])
    (rowA : SevenRow nA qA [2,9,2,16,2,6,3])
    (rowB : SevenRow nB qB [1,4,11,7,11,2,11])
    (rowC : SevenRow nC qC [10,3+9*variant.val,17,9,1,1,9])
    (stepA : PhysicalStep nA nD qA qD)
    (stepB : PhysicalStep nB nA qB qA)
    (stepC : PhysicalStep nC nB qC qB) : False :=
  Direct196Overflow.BHighCarryShortBlock.high_carry_three_edges_impossible variant qD qA qB qC nD nA nB nC rowD rowA rowB rowC stepA stepB stepC
#print axioms Direct196Overflow.BHighCarryShortBlock.high_carry_three_edges_impossible

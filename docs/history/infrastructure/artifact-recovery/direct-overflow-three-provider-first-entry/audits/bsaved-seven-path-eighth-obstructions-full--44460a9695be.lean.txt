import P196.Direct196Overflow.BSavedSevenPathEighthObstructions
open DecimalDigits FoldedDecimal NormalizationBridge SevenColumnProjection
open Direct196Overflow.BSavedSevenPathEighthObstructions
set_option autoImplicit false
set_option maxRecDepth 100000

example (n : Nat) (q : Nat → Nat) (w : List Nat) : Direct196Overflow.BSavedSevenPathEighthObstructions.SevenRow n q w = (7≤n ∧ Admissible n q ∧ wordPrefix q 7=w) := rfl

example (L M : Nat) (q r : Nat → Nat) : Direct196Overflow.BSavedSevenPathEighthObstructions.PhysicalStep L M q r = (nextWidth q L=M ∧ ∀ i,i<M → nextColumns q L i=r i) := rfl

example (qD qA qB qC : Nat → Nat) (nD nA nB nC : Nat)
    (rowD : SevenRow nD qD [6,0,18,14,18,1,14])
    (rowA : SevenRow nA qA [3,0,9,7,9,0,17])
    (rowB : SevenRow nB qB [1,10,9,3,4,10,8])
    (rowC : SevenRow nC qC [10,18,9,12,1,18,9])
    (stepA : PhysicalStep nA nD qA qD)
    (stepB : PhysicalStep nB nA qB qA)
    (stepC : PhysicalStep nC nB qC qB) : False := Direct196Overflow.BSavedSevenPathEighthObstructions.saved_bridge_three_edges_impossible qD qA qB qC nD nA nB nC rowD rowA rowB rowC stepA stepB stepC

example (qB qC qD qE qF : Nat → Nat) (nB nC nD nE nF : Nat)
    (rowB : SevenRow nB qB [12,16,6,7,2,18,14])
    (rowC : SevenRow nC qC [6,8,3,3,11,8,17])
    (rowD : SevenRow nD qD [15,11,10,11,18,9,7])
    (rowE : SevenRow nE qE [7,15,14,15,8,14,13])
    (rowF : SevenRow nF qF [16,17,6,18,9,4,18])
    (stepC : PhysicalStep nC nB qC qB)
    (stepD : PhysicalStep nD nC qD qC)
    (stepE : PhysicalStep nE nD qE qD)
    (stepF : PhysicalStep nF nE qF qE) : False := Direct196Overflow.BSavedSevenPathEighthObstructions.saved_cycle_four_edges_impossible qB qC qD qE qF nB nC nD nE nF rowB rowC rowD rowE rowF stepC stepD stepE stepF

#print axioms Direct196Overflow.BSavedSevenPathEighthObstructions.saved_bridge_three_edges_impossible
#print axioms Direct196Overflow.BSavedSevenPathEighthObstructions.saved_cycle_four_edges_impossible
#print axioms Direct196Overflow.BSavedSevenPathEighthObstructions.SevenRow
#print axioms Direct196Overflow.BSavedSevenPathEighthObstructions.PhysicalStep

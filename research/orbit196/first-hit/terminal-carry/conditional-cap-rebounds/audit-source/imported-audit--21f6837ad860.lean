import P196.CapActualFifteenEightFourteenAncestorModes

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open SevenColumn (OverflowTail NoOverflow)
open CapActualFifteenEightFourteenAncestorModes
set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @CapActualFifteenEightFourteenAncestorModes.actual_two_two_one_two_large_fifth_impossible
example
    (t L W : Nat) (d : Nat → Nat) (hL : 5≤L) (hW : 12≤W)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[2,2,1,2,W]) : False := by
  exact @CapActualFifteenEightFourteenAncestorModes.actual_two_two_one_two_large_fifth_impossible t L W d hL hW hd hp
#print axioms CapActualFifteenEightFourteenAncestorModes.actual_two_two_one_two_large_fifth_impossible

#check @CapActualFifteenEightFourteenAncestorModes.actual_four_four_two_five_large_fifth_growing_only
example
    (t L V : Nat) (d : Nat → Nat) (hL : 5≤L) (hV : 10≤V)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[4,4,2,5,V]) :
    0<t ∧ ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ t-1<t ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      K+1=L ∧ DecimalDigits.carry (columnSum e K) K=1 ∧
      (columnSum e K) 0=13 ∧
      OverflowTail [4,2,5,V] (segment (columnSum e K) 1 4) 13 1 1 := by
  exact @CapActualFifteenEightFourteenAncestorModes.actual_four_four_two_five_large_fifth_growing_only t L V d hL hV hd hp
#print axioms CapActualFifteenEightFourteenAncestorModes.actual_four_four_two_five_large_fifth_growing_only

#check @CapActualFifteenEightFourteenAncestorModes.actual_eight_eight_four_eleven_small_incoming
example
    (t L U : Nat) (d : Nat → Nat) (hL : 5≤L) (hU : U≤7)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[8,8,4,11,U]) :
    EightEightSmallIncomingHistory t L U d := by
  exact @CapActualFifteenEightFourteenAncestorModes.actual_eight_eight_four_eleven_small_incoming t L U d hL hU hd hp
#print axioms CapActualFifteenEightFourteenAncestorModes.actual_eight_eight_four_eleven_small_incoming

#check @CapActualFifteenEightFourteenAncestorModes.actual_fifteen_eight_fourteen_incoming_modes
example
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[15,8,14,4,9]) :
    FifteenEightIncomingHistory t L d := by
  exact @CapActualFifteenEightFourteenAncestorModes.actual_fifteen_eight_fourteen_incoming_modes t L d hL hd hp
#print axioms CapActualFifteenEightFourteenAncestorModes.actual_fifteen_eight_fourteen_incoming_modes

#check @CapActualFifteenEightFourteenAncestorModes.actual_six_fourteen_thirteen_fifth_ancestor_modes
example
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[6,14,13,9,14]) :
    0<t ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ t-1<t ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      K+1=L ∧ DecimalDigits.carry (columnSum e K) K=1 ∧
      wordPrefix (columnSum e K) 5=[15,8,14,4,9] ∧
      OverflowTail [14,13,9,14] (segment (columnSum e K) 1 4) 15 1 1 ∧
      FifteenEightIncomingHistory (t-1) K e := by
  exact @CapActualFifteenEightFourteenAncestorModes.actual_six_fourteen_thirteen_fifth_ancestor_modes t L d hL hd hp
#print axioms CapActualFifteenEightFourteenAncestorModes.actual_six_fourteen_thirteen_fifth_ancestor_modes

#check @CapActualFifteenEightFourteenAncestorModes.actual_two_two_one_two_large_fifth_impossible
#check @CapActualFifteenEightFourteenAncestorModes.actual_four_four_two_five_large_fifth_growing_only
#check @CapActualFifteenEightFourteenAncestorModes.actual_eight_eight_four_eleven_small_incoming
#check @CapActualFifteenEightFourteenAncestorModes.actual_fifteen_eight_fourteen_incoming_modes
#check @CapActualFifteenEightFourteenAncestorModes.actual_six_fourteen_thirteen_fifth_ancestor_modes

import P196.CapActualFourFourTwoFiveThirdEleven

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open SevenColumn (OverflowTail NoOverflow)
open CapActualFifteenEightFourteenAncestorModes
open CapActualFourFourTwoFiveThirdEleven
set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @CapActualFourFourTwoFiveThirdEleven.actual_six_ten_zero_impossible
example
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[6,10,0]) : False := by
  exact @CapActualFourFourTwoFiveThirdEleven.actual_six_ten_zero_impossible t L d hL hd hp
#print axioms CapActualFourFourTwoFiveThirdEleven.actual_six_ten_zero_impossible

#check @CapActualFourFourTwoFiveThirdEleven.actual_thirteen_zero_two_impossible
example
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[13,0,2]) : False := by
  exact @CapActualFourFourTwoFiveThirdEleven.actual_thirteen_zero_two_impossible t L d hL hd hp
#print axioms CapActualFourFourTwoFiveThirdEleven.actual_thirteen_zero_two_impossible

#check @CapActualFourFourTwoFiveThirdEleven.actual_four_four_two_five_third_eleven
example
    (t L V : Nat) (d : Nat → Nat) (hL : 5≤L) (hV : 10≤V)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[4,4,2,5,V]) :
    FourFourThirdElevenHistory t L V d := by
  exact @CapActualFourFourTwoFiveThirdEleven.actual_four_four_two_five_third_eleven t L V d hL hV hd hp
#print axioms CapActualFourFourTwoFiveThirdEleven.actual_four_four_two_five_third_eleven

#check @CapActualFourFourTwoFiveThirdEleven.actual_eight_eight_four_eleven_small_third_eleven
example
    (t L U : Nat) (d : Nat → Nat) (hL : 5≤L) (hU : U≤7)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[8,8,4,11,U]) :
    EightEightThirdElevenHistory t L U d := by
  exact @CapActualFourFourTwoFiveThirdEleven.actual_eight_eight_four_eleven_small_third_eleven t L U d hL hU hd hp
#print axioms CapActualFourFourTwoFiveThirdEleven.actual_eight_eight_four_eleven_small_third_eleven

#check @CapActualFourFourTwoFiveThirdEleven.actual_six_fourteen_thirteen_fifth_third_eleven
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
      FifteenEightThirdElevenHistory (t-1) K e := by
  exact @CapActualFourFourTwoFiveThirdEleven.actual_six_fourteen_thirteen_fifth_third_eleven t L d hL hd hp
#print axioms CapActualFourFourTwoFiveThirdEleven.actual_six_fourteen_thirteen_fifth_third_eleven

#check @CapActualFourFourTwoFiveThirdEleven.actual_six_ten_zero_impossible
#check @CapActualFourFourTwoFiveThirdEleven.actual_thirteen_zero_two_impossible
#check @CapActualFourFourTwoFiveThirdEleven.actual_four_four_two_five_third_eleven
#check @CapActualFourFourTwoFiveThirdEleven.actual_eight_eight_four_eleven_small_third_eleven
#check @CapActualFourFourTwoFiveThirdEleven.actual_six_fourteen_thirteen_fifth_third_eleven

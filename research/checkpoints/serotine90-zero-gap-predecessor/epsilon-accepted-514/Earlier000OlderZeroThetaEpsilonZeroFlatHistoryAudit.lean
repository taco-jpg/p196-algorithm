import P196.Direct196Nongrowth.Earlier000OlderZeroThetaEpsilonZeroFlatHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection OverflowCarryNormalization
open SevenColumn (NoOverflow)
open P196.Direct196Nongrowth.Earlier000OlderSixNineZeroThetaGrowing
open P196.Direct196Nongrowth.Earlier000OlderZeroThetaEpsilonZeroFlatHistory
set_option autoImplicit false
set_option Elab.async false
example : NoOverflow [15,3,0,1,18] [7,11,9,10,8] 0 0 :=
  epsilon_zero_unequal_bits_local_witness
example :
    ¬ (∀ (c d : Nat) (s : List Nat), c < 2 → d < 2 → c ≤ d →
      NoOverflow [15,3,0,1+9*c,9+9*d] s 0 0 → c = d) :=
  epsilon_zero_equal_bits_not_forced

example
    (c d : Nat) (s : List Nat) (hc : c < 2) (hd : d < 2) (hcd : c ≤ d)
    (h : NoOverflow [15,3,0,1+9*c,9+9*d] s 0 0) :
    ((c = 0 ∧ d = 0 ∧ (s = [7,11,9,10,4] ∨ s = [7,11,9,10,9])) ∨
     (c = 0 ∧ d = 1 ∧ s = [7,11,9,10,8]) ∨
     (c = 1 ∧ d = 1 ∧ s = [7,11,9,14,18])) :=
  nongrowing_fifteen_three_zero_fifth_cases c d s hc hd hcd h

example
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hPorts : ((columnSum d L) 0 = 15 ∧ DecimalDigits.carry (columnSum d L) 1 = 1 ∧
  (columnSum d L) 1 = 3+9*DecimalDigits.carry (columnSum d L) (L-1) ∧ DecimalDigits.carry (columnSum d L) 2 = DecimalDigits.carry (columnSum d L) (L-1) ∧
  ((0 = 0 ∧
    (columnSum d L) 2 = 9*DecimalDigits.carry (columnSum d L) (L-2) ∧ DecimalDigits.carry (columnSum d L) 3 = DecimalDigits.carry (columnSum d L) (L-2) ∧
    DecimalDigits.carry (columnSum d L) (L-2) ≤ DecimalDigits.carry (columnSum d L) (L-1) ∧
    (columnSum d L) 3 = 1+9*DecimalDigits.carry (columnSum d L) (L-3) ∧ DecimalDigits.carry (columnSum d L) 4 = DecimalDigits.carry (columnSum d L) (L-3) ∧
    (columnSum d L) 4 = 9+9*DecimalDigits.carry (columnSum d L) (L-4) ∧ DecimalDigits.carry (columnSum d L) 5 = DecimalDigits.carry (columnSum d L) (L-4) ∧
    DecimalDigits.carry (columnSum d L) (L-3) ≤ DecimalDigits.carry (columnSum d L) (L-4) ∧
    (DecimalDigits.carry (columnSum d L) (L-4) = 0 → DecimalDigits.carry (columnSum d L) (L-5) = 0)) ∨
   (0 = 1 ∧
    (columnSum d L) 2 = 4+9*DecimalDigits.carry (columnSum d L) (L-2) ∧ DecimalDigits.carry (columnSum d L) 3 = DecimalDigits.carry (columnSum d L) (L-2) ∧
    (columnSum d L) 3 = 7+9*DecimalDigits.carry (columnSum d L) (L-3) ∧ DecimalDigits.carry (columnSum d L) 4 = DecimalDigits.carry (columnSum d L) (L-3) ∧
    (columnSum d L) 4 = 2+9*DecimalDigits.carry (columnSum d L) (L-4) ∧ DecimalDigits.carry (columnSum d L) 5 = DecimalDigits.carry (columnSum d L) (L-4))))) :
    (((columnSum d L) 0 = 15 ∧ DecimalDigits.carry (columnSum d L) 1 = 1 ∧
  (columnSum d L) 1 = 3+9*DecimalDigits.carry (columnSum d L) (L-1) ∧ DecimalDigits.carry (columnSum d L) 2 = DecimalDigits.carry (columnSum d L) (L-1) ∧
  ((0 = 0 ∧
    (columnSum d L) 2 = 9*DecimalDigits.carry (columnSum d L) (L-2) ∧ DecimalDigits.carry (columnSum d L) 3 = DecimalDigits.carry (columnSum d L) (L-2) ∧
    DecimalDigits.carry (columnSum d L) (L-2) ≤ DecimalDigits.carry (columnSum d L) (L-1) ∧
    (columnSum d L) 3 = 1+9*DecimalDigits.carry (columnSum d L) (L-3) ∧ DecimalDigits.carry (columnSum d L) 4 = DecimalDigits.carry (columnSum d L) (L-3) ∧
    (columnSum d L) 4 = 9+9*DecimalDigits.carry (columnSum d L) (L-4) ∧ DecimalDigits.carry (columnSum d L) 5 = DecimalDigits.carry (columnSum d L) (L-4) ∧
    DecimalDigits.carry (columnSum d L) (L-3) ≤ DecimalDigits.carry (columnSum d L) (L-4) ∧
    (DecimalDigits.carry (columnSum d L) (L-4) = 0 → DecimalDigits.carry (columnSum d L) (L-5) = 0)) ∨
   (0 = 1 ∧
    (columnSum d L) 2 = 4+9*DecimalDigits.carry (columnSum d L) (L-2) ∧ DecimalDigits.carry (columnSum d L) 3 = DecimalDigits.carry (columnSum d L) (L-2) ∧
    (columnSum d L) 3 = 7+9*DecimalDigits.carry (columnSum d L) (L-3) ∧ DecimalDigits.carry (columnSum d L) 4 = DecimalDigits.carry (columnSum d L) (L-3) ∧
    (columnSum d L) 4 = 2+9*DecimalDigits.carry (columnSum d L) (L-4) ∧ DecimalDigits.carry (columnSum d L) 5 = DecimalDigits.carry (columnSum d L) (L-4)))) ∧
      DecimalDigits.carry (columnSum d L) (L-1) = 0 ∧
      DecimalDigits.carry (columnSum d L) (L-2) = 0 ∧
      DecimalDigits.carry (columnSum d L) 2 = 0 ∧
      DecimalDigits.carry (columnSum d L) 3 = 0 ∧
      wordPrefix (columnSum d L) 3 = [15,3,0]) ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      NoOverflow [15,3,0,1+9*DecimalDigits.carry (columnSum d L) (L-3),
        9+9*DecimalDigits.carry (columnSum d L) (L-4)]
        (wordPrefix (columnSum e K) 5) 0 0 ∧
      ((DecimalDigits.carry (columnSum d L) (L-3) = 0 ∧
        DecimalDigits.carry (columnSum d L) (L-4) = 0 ∧
        (wordPrefix (columnSum e K) 5 = [7,11,9,10,4] ∨
         wordPrefix (columnSum e K) 5 = [7,11,9,10,9])) ∨
       (DecimalDigits.carry (columnSum d L) (L-3) = 0 ∧
        DecimalDigits.carry (columnSum d L) (L-4) = 1 ∧
         wordPrefix (columnSum e K) 5 = [7,11,9,10,8]) ∨
       (DecimalDigits.carry (columnSum d L) (L-3) = 1 ∧
        DecimalDigits.carry (columnSum d L) (L-4) = 1 ∧
         wordPrefix (columnSum e K) 5 = [7,11,9,14,18])) :=
  actual_zero_theta_epsilon_zero_flat_history t L d hL hd hPorts

#print axioms epsilon_zero_unequal_bits_local_witness
#print axioms epsilon_zero_equal_bits_not_forced
#print axioms nongrowing_fifteen_three_zero_fifth_cases
#print axioms actual_zero_theta_epsilon_zero_flat_history

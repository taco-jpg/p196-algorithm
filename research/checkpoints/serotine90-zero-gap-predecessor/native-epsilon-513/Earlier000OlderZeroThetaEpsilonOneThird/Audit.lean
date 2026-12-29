import P196.Direct196Nongrowth.Earlier000OlderZeroThetaEpsilonOneThird
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection OverflowCarryNormalization
open SevenColumn (NoOverflow)
open P196.Direct196Nongrowth.Earlier000OlderZeroThetaEpsilonOneThird
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

example
    (b c : Nat) (s : List Nat) (hb : b < 2) (hc : c < 2)
    (h : NoOverflow [15,3,4,7+9*b,2+9*c] s 0 0) :
    s = [7,11,11,13+4*b,10*b+5*c] := by
  exact nongrowing_fifteen_three_four_bit_tail b c s hb hc h

example
    (t L : Nat) (d : Nat → Nat)
    (hL : 6 ≤ L) (hd : Canonical (orbit 196 t) d L)
    (hPorts : ((columnSum d L) 0 = 15 ∧ carry (columnSum d L) 1 = 1 ∧
  (columnSum d L) 1 = 3+9*carry (columnSum d L) (L-1) ∧ carry (columnSum d L) 2 = carry (columnSum d L) (L-1) ∧
  (((1 : Nat) = 0 ∧
    (columnSum d L) 2 = 9*carry (columnSum d L) (L-2) ∧ carry (columnSum d L) 3 = carry (columnSum d L) (L-2) ∧
    carry (columnSum d L) (L-2) ≤ carry (columnSum d L) (L-1) ∧
    (columnSum d L) 3 = 1+9*carry (columnSum d L) (L-3) ∧ carry (columnSum d L) 4 = carry (columnSum d L) (L-3) ∧
    (columnSum d L) 4 = 9+9*carry (columnSum d L) (L-4) ∧ carry (columnSum d L) 5 = carry (columnSum d L) (L-4) ∧
    carry (columnSum d L) (L-3) ≤ carry (columnSum d L) (L-4) ∧
    (carry (columnSum d L) (L-4) = 0 → carry (columnSum d L) (L-5) = 0)) ∨
   ((1 : Nat) = 1 ∧
    (columnSum d L) 2 = 4+9*carry (columnSum d L) (L-2) ∧ carry (columnSum d L) 3 = carry (columnSum d L) (L-2) ∧
    (columnSum d L) 3 = 7+9*carry (columnSum d L) (L-3) ∧ carry (columnSum d L) 4 = carry (columnSum d L) (L-3) ∧
    (columnSum d L) 4 = 2+9*carry (columnSum d L) (L-4) ∧ carry (columnSum d L) 5 = carry (columnSum d L) (L-4))))) :
    (((columnSum d L) 0 = 15 ∧ carry (columnSum d L) 1 = 1 ∧
  (columnSum d L) 1 = 3+9*carry (columnSum d L) (L-1) ∧ carry (columnSum d L) 2 = carry (columnSum d L) (L-1) ∧
  (((1 : Nat) = 0 ∧
    (columnSum d L) 2 = 9*carry (columnSum d L) (L-2) ∧ carry (columnSum d L) 3 = carry (columnSum d L) (L-2) ∧
    carry (columnSum d L) (L-2) ≤ carry (columnSum d L) (L-1) ∧
    (columnSum d L) 3 = 1+9*carry (columnSum d L) (L-3) ∧ carry (columnSum d L) 4 = carry (columnSum d L) (L-3) ∧
    (columnSum d L) 4 = 9+9*carry (columnSum d L) (L-4) ∧ carry (columnSum d L) 5 = carry (columnSum d L) (L-4) ∧
    carry (columnSum d L) (L-3) ≤ carry (columnSum d L) (L-4) ∧
    (carry (columnSum d L) (L-4) = 0 → carry (columnSum d L) (L-5) = 0)) ∨
   ((1 : Nat) = 1 ∧
    (columnSum d L) 2 = 4+9*carry (columnSum d L) (L-2) ∧ carry (columnSum d L) 3 = carry (columnSum d L) (L-2) ∧
    (columnSum d L) 3 = 7+9*carry (columnSum d L) (L-3) ∧ carry (columnSum d L) 4 = carry (columnSum d L) (L-3) ∧
    (columnSum d L) 4 = 2+9*carry (columnSum d L) (L-4) ∧ carry (columnSum d L) 5 = carry (columnSum d L) (L-4)))) ∧
    DecimalDigits.carry (columnSum d L) (L-1) = 0 ∧
    DecimalDigits.carry (columnSum d L) (L-2) = 0 ∧
    DecimalDigits.carry (columnSum d L) 2 = 0 ∧
    DecimalDigits.carry (columnSum d L) 3 = 0 ∧
    wordPrefix (columnSum d L) 3 = [15,3,4] ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      NoOverflow [15,3,4,columnSum d L 3] (wordPrefix (columnSum e K) 4) 0 0 ∧
      wordPrefix (columnSum e K) 3 = [7,11,11]) ∧
    ∃ e K,
      (Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
        nextWidth (columnSum e K) K = L ∧
        (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
        DecimalDigits.carry (columnSum e K) K = 0 ∧
        NoOverflow [15,3,4,columnSum d L 3] (wordPrefix (columnSum e K) 4) 0 0 ∧
        wordPrefix (columnSum e K) 3 = [7,11,11]) ∧
      DecimalDigits.carry (columnSum d L) (L-3) = 0 ∧
      DecimalDigits.carry (columnSum d L) 4 = 0 ∧
      wordPrefix (columnSum d L) 5 =
        [15,3,4,7,2+9*DecimalDigits.carry (columnSum d L) (L-4)] ∧
      NoOverflow [15,3,4,7,2+9*DecimalDigits.carry (columnSum d L) (L-4)]
        (wordPrefix (columnSum e K) 5) 0 0 ∧
      wordPrefix (columnSum e K) 5 =
        [7,11,11,13,5*DecimalDigits.carry (columnSum d L) (L-4)] := by
  exact actual_zero_theta_epsilon_one_third_zero_bit t L d hL hd hPorts

#print axioms P196.Direct196Nongrowth.Earlier000OlderZeroThetaEpsilonOneThird.nongrowing_fifteen_three_four_bit_tail
#print axioms P196.Direct196Nongrowth.Earlier000OlderZeroThetaEpsilonOneThird.actual_zero_theta_epsilon_one_third_zero_bit

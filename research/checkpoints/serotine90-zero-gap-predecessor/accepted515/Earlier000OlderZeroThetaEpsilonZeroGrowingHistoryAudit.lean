import P196.Direct196Nongrowth.Earlier000OlderZeroThetaEpsilonZeroGrowingHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection OverflowCarryNormalization
open SevenColumn (NoOverflow)
open P196.Direct196Nongrowth.Earlier000OlderSixNineZeroThetaGrowing
open P196.Direct196Nongrowth.Earlier000OlderZeroThetaEpsilonZeroFlatHistory
open P196.Direct196Nongrowth.Earlier000SevenElevenNineGrowing
open _root_.Direct196Overflow.BSixteenThirteenTripleReturn (SixteenThirteenEarlierAt)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

open P196.Direct196Nongrowth.Earlier000OlderZeroThetaEpsilonZeroGrowingHistory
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
    ((((columnSum d L) 0 = 15 ∧ DecimalDigits.carry (columnSum d L) 1 = 1 ∧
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
         wordPrefix (columnSum e K) 5 = [7,11,9,14,18]))) ∧
    ∃ e K, (Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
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
         wordPrefix (columnSum e K) 5 = [7,11,9,14,18]))) ∧
      wordPrefix (columnSum e K) 3 = [7,11,9] ∧
      7 ≤ L ∧ 9 ≤ t ∧
      ∃ p J, Canonical (orbit 196 (t-2)) p J ∧
      Admissible J (columnSum p J) ∧ J+1 = K ∧
      6 ≤ J ∧ 7 ≤ K ∧ 8 ≤ t-1 ∧
      nextWidth (columnSum p J) J = K ∧
      (∀ i, i < K → nextColumns (columnSum p J) J i = columnSum e K i) ∧
      carry (columnSum p J) J = 1 ∧
      (wordPrefix (columnSum p J) 3 =
        [16,4+9*carry (columnSum p J) (J-1),5+9*carry (columnSum p J) (J-2)] ∧
        carry (columnSum p J) 1 = 1 ∧ carry (columnSum p J) (J-1) ≤ 1 ∧
        carry (columnSum p J) (J-2) ≤ 1 ∧
        carry (columnSum p J) 2 = carry (columnSum p J) (J-1) ∧
        carry (columnSum p J) 3 = carry (columnSum p J) (J-2)) ∧
      carry (columnSum p J) (J-1) = 1 ∧ carry (columnSum p J) 2 = 1 ∧
      wordPrefix (columnSum p J) 3 =
        [16,13,5+9*carry (columnSum p J) (J-2)] ∧
      SixteenThirteenEarlierAt (t-2) J (carry (columnSum p J) (J-2)) p :=
  actual_zero_theta_epsilon_zero_growing_history t L d hL hd hPorts
#print axioms actual_zero_theta_epsilon_zero_growing_history

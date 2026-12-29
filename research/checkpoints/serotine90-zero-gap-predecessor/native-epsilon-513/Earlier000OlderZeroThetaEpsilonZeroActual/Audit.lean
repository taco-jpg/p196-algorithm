import P196.Direct196Nongrowth.Earlier000OlderZeroThetaEpsilonZeroActual
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000OlderSixNineZeroThetaGrowing
open P196.Direct196Nongrowth.Earlier000OlderZeroThetaEpsilonZeroActual
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
example (t L x : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [15,12,0,x]) : False :=
  actual_fifteen_twelve_zero_impossible t L x d hL hd hp
example (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [15,12,9,10,18]) : False :=
  actual_fifteen_twelve_nine_ten_eighteen_impossible t L d hL hd hp
example (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hports : ((columnSum d L) 0 = 15 ∧ DecimalDigits.carry (columnSum d L) 1 = 1 ∧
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
    ((columnSum d L) 0 = 15 ∧ DecimalDigits.carry (columnSum d L) 1 = 1 ∧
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
    wordPrefix (columnSum d L) 3 = [15,3,0] :=
  actual_zero_theta_epsilon_zero_leading_zero_bits t L d hL hd hports
#print axioms actual_fifteen_twelve_zero_impossible
#print axioms actual_fifteen_twelve_nine_ten_eighteen_impossible
#print axioms actual_zero_theta_epsilon_zero_leading_zero_bits

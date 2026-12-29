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
    (hports : SixNineZeroThetaGrowingPorts (columnSum d L) L 0) :
    SixNineZeroThetaGrowingPorts (columnSum d L) L 0 ∧
    DecimalDigits.carry (columnSum d L) (L-1) = 0 ∧
    DecimalDigits.carry (columnSum d L) (L-2) = 0 ∧
    DecimalDigits.carry (columnSum d L) 2 = 0 ∧
    DecimalDigits.carry (columnSum d L) 3 = 0 ∧
    wordPrefix (columnSum d L) 3 = [15,3,0] :=
  actual_zero_theta_epsilon_zero_leading_zero_bits t L d hL hd hports
#print axioms actual_fifteen_twelve_zero_impossible
#print axioms actual_fifteen_twelve_nine_ten_eighteen_impossible
#print axioms actual_zero_theta_epsilon_zero_leading_zero_bits

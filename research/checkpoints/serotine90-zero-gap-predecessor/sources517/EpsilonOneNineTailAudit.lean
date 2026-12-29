import P196.Direct196Nongrowth.Earlier000EpsilonOneNineTailObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open SevenColumnProjection
open P196.Direct196Nongrowth.Earlier000EpsilonOneNineTailObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 300000

example
    (b : Nat) (hb : b ≤ 1)
    (hEmit : 11 = (5 + 1) % 10 + (5 + b) % 10) : b = 0 := by
  exact five_eleven_reverse_zero b hb hEmit

example
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (hL : 5 ≤ L) (hFlat : carry q L = 0)
    (hPrefix : wordPrefix q 5 = [7,11,11,13,5])
    (hOut : nextColumns q L 4 = 11) :
    carry q (L - 5) = 0 := by
  exact fixed_flat_fifth_reverse_zero q L ha hL hFlat hPrefix hOut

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
    (columnSum d L) 4 = 2+9*carry (columnSum d L) (L-4) ∧ carry (columnSum d L) 5 = carry (columnSum d L) (L-4))))) : False := by
  exact actual_zero_theta_epsilon_one_impossible t L d hL hd hPorts

#print axioms five_eleven_reverse_zero
#print axioms fixed_flat_fifth_reverse_zero
#print axioms actual_zero_theta_epsilon_one_impossible

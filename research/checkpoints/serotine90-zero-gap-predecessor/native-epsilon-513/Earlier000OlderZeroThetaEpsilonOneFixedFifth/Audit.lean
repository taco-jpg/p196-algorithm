import P196.Direct196Nongrowth.Earlier000OlderZeroThetaEpsilonOneFixedFifth
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail)
open P196.Direct196Nongrowth.Earlier000OlderZeroThetaEpsilonOneFixedFifth
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

example
    (v : Nat) (s : List Nat)
    (h : OverflowTail [11,11,13,v] s 16 1 1) : 5 ≤ v := by
  exact seven_eleven_eleven_thirteen_fifth_lower v s h

example
    (t L v : Nat) (d : Nat → Nat)
    (hL : 6 ≤ L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [7,11,11,13,v]) : 5 ≤ v := by
  exact actual_seven_eleven_eleven_thirteen_fifth_lower t L v d hL hd hp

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
    ((((columnSum d L) 0 = 15 ∧ carry (columnSum d L) 1 = 1 ∧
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
        [7,11,11,13,5*DecimalDigits.carry (columnSum d L) (L-4)]) ∧
    ∃ e K,
      ((Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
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
        [7,11,11,13,5*DecimalDigits.carry (columnSum d L) (L-4)]) ∧
      DecimalDigits.carry (columnSum d L) (L-4) = 1 ∧
      DecimalDigits.carry (columnSum d L) 5 = 1 ∧
      wordPrefix (columnSum d L) 5 = [15,3,4,7,11] ∧
      NoOverflow [15,3,4,7,11] (wordPrefix (columnSum e K) 5) 0 0 ∧
      wordPrefix (columnSum e K) 5 = [7,11,11,13,5] := by
  exact actual_zero_theta_epsilon_one_fixed_fifth t L d hL hd hPorts

#print axioms P196.Direct196Nongrowth.Earlier000OlderZeroThetaEpsilonOneFixedFifth.seven_eleven_eleven_thirteen_fifth_lower
#print axioms P196.Direct196Nongrowth.Earlier000OlderZeroThetaEpsilonOneFixedFifth.actual_seven_eleven_eleven_thirteen_fifth_lower
#print axioms P196.Direct196Nongrowth.Earlier000OlderZeroThetaEpsilonOneFixedFifth.actual_zero_theta_epsilon_one_fixed_fifth

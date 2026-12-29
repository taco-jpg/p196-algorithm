import P196.Direct196Nongrowth.Earlier000SevenElevenElevenThirteenFiveGrowing
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000SevenElevenElevenThirteenFiveGrowing
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

example
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 5 ≤ L)
    (ho : carry q L = 1)
    (hpref : wordPrefix (nextColumns q L) 5 = [7,11,11,13,5]) :
    (wordPrefix q 5 = [16,4+9*carry q (L-1),7+9*carry q (L-2),15,9] ∧
  carry q 1 = 1 ∧ carry q (L-1) ≤ 1 ∧ carry q (L-2) ≤ 1 ∧
  carry q 2 = carry q (L-1) ∧ carry q 3 = carry q (L-2) ∧
  carry q (L-3) = 1 ∧ carry q 4 = 1 ∧
  carry q (L-4) = 0 ∧ carry q 5 = 1 ∧ carry q (L-5) = 0) := by
  exact growing_seven_eleven_eleven_thirteen_five_ports q L ha hL ho hpref

example
    (t L : Nat) (d : Nat → Nat)
    (hL : 6 ≤ L) (hd : Canonical (orbit 196 t) d L)
    (hpref : wordPrefix (columnSum d L) 5 = [7,11,11,13,5]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      Admissible K (columnSum e K) ∧ K+1 = L ∧ 5 ≤ K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      carry (columnSum e K) K = 1 ∧
      (wordPrefix (columnSum e K) 5 = [16,4+9*carry (columnSum e K) (K-1),7+9*carry (columnSum e K) (K-2),15,9] ∧
  carry (columnSum e K) 1 = 1 ∧ carry (columnSum e K) (K-1) ≤ 1 ∧ carry (columnSum e K) (K-2) ≤ 1 ∧
  carry (columnSum e K) 2 = carry (columnSum e K) (K-1) ∧ carry (columnSum e K) 3 = carry (columnSum e K) (K-2) ∧
  carry (columnSum e K) (K-3) = 1 ∧ carry (columnSum e K) 4 = 1 ∧
  carry (columnSum e K) (K-4) = 0 ∧ carry (columnSum e K) 5 = 1 ∧ carry (columnSum e K) (K-5) = 0) := by
  exact actual_seven_eleven_eleven_thirteen_five_growing_predecessor t L d hL hd hpref

#print axioms P196.Direct196Nongrowth.Earlier000SevenElevenElevenThirteenFiveGrowing.growing_seven_eleven_eleven_thirteen_five_ports
#print axioms P196.Direct196Nongrowth.Earlier000SevenElevenElevenThirteenFiveGrowing.actual_seven_eleven_eleven_thirteen_five_growing_predecessor

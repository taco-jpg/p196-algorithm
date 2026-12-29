import P196.Direct196Nongrowth.Earlier000SevenElevenNineGrowing
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection OverflowCarryNormalization
open _root_.Direct196Overflow.BSixteenThirteenTripleReturn (SixteenThirteenEarlierAt)
open P196.Direct196Nongrowth.Earlier000SevenElevenNineGrowing
set_option autoImplicit false
set_option Elab.async false

example
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 3 ≤ L)
    (ho : carry q L = 1)
    (hpref : wordPrefix (nextColumns q L) 3 = [7,11,9]) :
    (wordPrefix q 3 = [16,4+9*carry q (L-1),5+9*carry q (L-2)] ∧
      carry q 1 = 1 ∧ carry q (L-1) ≤ 1 ∧ carry q (L-2) ≤ 1 ∧
      carry q 2 = carry q (L-1) ∧ carry q 3 = carry q (L-2)) :=
  growing_seven_eleven_nine_ports q L ha hL ho hpref

example
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hpref : wordPrefix (columnSum d L) 3 = [7,11,9]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      Admissible K (columnSum e K) ∧ K+1 = L ∧
      6 ≤ K ∧ 7 ≤ L ∧ 8 ≤ t ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      carry (columnSum e K) K = 1 ∧
      (wordPrefix (columnSum e K) 3 = [16,4+9*carry (columnSum e K) (K-1),5+9*carry (columnSum e K) (K-2)] ∧
      carry (columnSum e K) 1 = 1 ∧ carry (columnSum e K) (K-1) ≤ 1 ∧ carry (columnSum e K) (K-2) ≤ 1 ∧
      carry (columnSum e K) 2 = carry (columnSum e K) (K-1) ∧ carry (columnSum e K) 3 = carry (columnSum e K) (K-2)) ∧
      carry (columnSum e K) (K-1) = 1 ∧ carry (columnSum e K) 2 = 1 ∧
      wordPrefix (columnSum e K) 3 =
        [16,13,5+9*carry (columnSum e K) (K-2)] ∧
      SixteenThirteenEarlierAt (t-1) K (carry (columnSum e K) (K-2)) e :=
  actual_seven_eleven_nine_growing_ancestry t L d hL hd hpref

#print axioms growing_seven_eleven_nine_ports
#print axioms actual_seven_eleven_nine_growing_ancestry

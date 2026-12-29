import P196.Actual196NongrowthAdjacency.NineSeventeenElevenHighSelection

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge SevenColumnProjection
open SevenColumn (OverflowTail)
set_option autoImplicit false
set_option Elab.async false

example
    (k W : Nat) (d : Nat → Nat) (hW : 7≤W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4=[9,17,11,6]) :
    ∃ (e : Nat → Nat) (K p b c : Nat),
      Canonical (orbit 196 (k-1)) e K ∧ Admissible K (columnSum e K) ∧
      K+1=W ∧ 6≤K ∧ p<2 ∧ b<2 ∧ c<2 ∧ nextWidth (columnSum e K) K=W ∧
      (∀ i, i<W → nextColumns (columnSum e K) K i=columnSum d W i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      wordPrefix (columnSum e K) 4=[18,8+9*p,3+9*b,3+9*c] ∧
      DecimalDigits.carry (columnSum e K) 1=1 ∧
      DecimalDigits.carry (columnSum e K) 2=p ∧
      DecimalDigits.carry (columnSum e K) 3=b ∧
      DecimalDigits.carry (columnSum e K) 4=c ∧
      DecimalDigits.carry (columnSum e K) (K-1)=p ∧
      DecimalDigits.carry (columnSum e K) (K-2)=b ∧
      DecimalDigits.carry (columnSum e K) (K-3)=c ∧
      OverflowTail [17,11,6] (segment (columnSum e K) 1 3) 18 1 1 ∧
      (K=6 → b=c) ∧ (K=7 → c=1) ∧ p=1 ∧
      wordPrefix (columnSum e K) 4=[18,17,3+9*b,3+9*c] := by
  exact P196.Actual196NongrowthAdjacency.NineSeventeenElevenHighSelection.actual196_nine_seventeen_eleven_six_high_selection k W d hW hcanon hprefix

#print axioms P196.Actual196NongrowthAdjacency.NineSeventeenElevenHighSelection.actual196_nine_seventeen_eleven_six_high_selection

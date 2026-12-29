import P196.Actual196NongrowthAdjacency.TwoNineTenHighSelection

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection
open Agent107.FoldedTransducer
open Direct196Overflow.BTenEighteenZeroNineReturn

example
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3 = [2,9,10]) :
    4 ≤ k ∧ 6 ≤ W ∧ 3 ≤ columnSum d W 3 ∧
    ∃ (p : Nat → Nat) (L : Nat),
      Canonical (orbit 196 (k-1)) p L ∧
      Admissible L (columnSum p L) ∧
      L+1 = W ∧ 5 ≤ L ∧ 3 ≤ k-1 ∧
      nextWidth (columnSum p L) L = W ∧
      (∀ i, i < W → nextColumns (columnSum p L) L i = columnSum d W i) ∧
      carry (columnSum p L) L = 1 ∧
      ∃ (b c e : Nat), b ≤ 1 ∧ c ≤ 1 ∧ e ≤ 1 ∧
        wordPrefix (columnSum p L) 3 = [11,7,3+9*b] ∧
        carry (columnSum p L) 0 = 0 ∧
        carry (columnSum p L) 1 = 1 ∧
        carry (columnSum p L) 2 = 0 ∧
        carry (columnSum p L) 3 = b ∧
        carry (columnSum p L) (L-1) = 0 ∧
        carry (columnSum p L) (L-2) = b ∧
        carry (columnSum p L) (L-3) = c ∧
        carry (columnSum p L) (L-4) = e ∧
        carry (columnSum p L) 4 = (columnSum p L 3+b)/10 ∧
        c = (columnSum p L 3+e)/10 ∧
        columnSum d W 3 =
          (columnSum p L 3+b)%10+(3+9*b+c)%10 ∧
        (W=6 → b=1 ∧ columnSum p L 3=7 ∧ c=0 ∧ columnSum d W 3=10) ∧
        b=1 ∧ 6≤L ∧ 7≤W ∧ wordPrefix (columnSum p L) 4=[11,7,12,0] ∧
        columnSum p L 3=0 ∧ c=0 ∧ columnSum d W 3=3 :=
  P196.Actual196NongrowthAdjacency.TwoNineTenHighSelection.actual196_two_nine_ten_high_growing_history k W d hcanon hprefix

#print axioms P196.Actual196NongrowthAdjacency.TwoNineTenHighSelection.actual196_two_nine_ten_high_growing_history

example
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3=[2,9,10]) : columnSum d W 3=3 :=
  P196.Actual196NongrowthAdjacency.TwoNineTenHighSelection.actual196_two_nine_ten_fourth_eq_three k W d hcanon hprefix

#print axioms P196.Actual196NongrowthAdjacency.TwoNineTenHighSelection.actual196_two_nine_ten_fourth_eq_three

example
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3=[5,9,0]) :
    FiveNineEarlierAt k W 0 d ∧ 5 ≤ k ∧ 7 ≤ W ∧ 7 ≤ columnSum d W 3 ∧
    ∃ (q : Nat → Nat) (R : Nat),
      Canonical (orbit 196 (k-1)) q R ∧ Admissible R (columnSum q R) ∧
      R=W ∧ 7 ≤ R ∧ nextWidth (columnSum q R) R=W ∧
      (∀ i, i<W → nextColumns (columnSum q R) R i=columnSum d W i) ∧
      carry (columnSum q R) R=0 ∧ wordPrefix (columnSum q R) 3=[2,9,10] ∧
      [carry (columnSum q R) 0,carry (columnSum q R) 1,
       carry (columnSum q R) 2,carry (columnSum q R) 3]=[0,0,0,1] ∧
      [carry (columnSum q R) R,carry (columnSum q R) (R-1),
       carry (columnSum q R) (R-2),carry (columnSum q R) (R-3)]=[0,1,1,0] ∧
      actualState R (columnSum q R) 1=⟨0,0,1,-1,true⟩ ∧
      actualState R (columnSum q R) 2=⟨0,0,1,-1,true⟩ ∧
      actualState R (columnSum q R) 3=⟨0,1,0,-1,true⟩ ∧
      (R=5 ∨ 7≤R) ∧
      (4 ≤ (k-1) ∧ 6 ≤ R ∧ 3 ≤ columnSum q R 3 ∧
    ∃ (s : Nat → Nat) (J : Nat),
      Canonical (orbit 196 ((k-1)-1)) s J ∧
      Admissible J (columnSum s J) ∧
      J+1 = R ∧ 5 ≤ J ∧ 3 ≤ (k-1)-1 ∧
      nextWidth (columnSum s J) J = R ∧
      (∀ i, i < R → nextColumns (columnSum s J) J i = columnSum q R i) ∧
      carry (columnSum s J) J = 1 ∧
      ∃ (b c e : Nat), b ≤ 1 ∧ c ≤ 1 ∧ e ≤ 1 ∧
        wordPrefix (columnSum s J) 3 = [11,7,3+9*b] ∧
        carry (columnSum s J) 0 = 0 ∧
        carry (columnSum s J) 1 = 1 ∧
        carry (columnSum s J) 2 = 0 ∧
        carry (columnSum s J) 3 = b ∧
        carry (columnSum s J) (J-1) = 0 ∧
        carry (columnSum s J) (J-2) = b ∧
        carry (columnSum s J) (J-3) = c ∧
        carry (columnSum s J) (J-4) = e ∧
        carry (columnSum s J) 4 = (columnSum s J 3+b)/10 ∧
        c = (columnSum s J 3+e)/10 ∧
        columnSum q R 3 =
          (columnSum s J 3+b)%10+(3+9*b+c)%10 ∧
        (R=6 → b=1 ∧ columnSum s J 3=7 ∧ c=0 ∧ columnSum q R 3=10)) ∧
      ∃ f : Nat, f≤1 ∧ f=carry (columnSum q R) (R-4) ∧
        carry (columnSum q R) 4=(columnSum q R 3+1)/10 ∧
        0=(columnSum q R 3+f)/10 ∧
        columnSum d W 3+10*carry (columnSum q R) 4=2*columnSum q R 3+1+f ∧
        3≤columnSum q R 3 ∧ columnSum q R 3≤9 ∧
        (columnSum q R 3=9 → f=0 ∧ columnSum d W 3=9) ∧
        columnSum q R 3=3 ∧ columnSum d W 3=7+f ∧
        (columnSum d W 3=7 ∨ columnSum d W 3=8) :=
  P196.Actual196NongrowthAdjacency.TwoNineTenHighSelection.actual196_five_nine_zero_selected_fourth_history k W d hcanon hprefix

#print axioms P196.Actual196NongrowthAdjacency.TwoNineTenHighSelection.actual196_five_nine_zero_selected_fourth_history

example
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3=[5,9,0]) :
    columnSum d W 3=7 ∨ columnSum d W 3=8 :=
  P196.Actual196NongrowthAdjacency.TwoNineTenHighSelection.actual196_five_nine_zero_fourth_seven_or_eight k W d hcanon hprefix

#print axioms P196.Actual196NongrowthAdjacency.TwoNineTenHighSelection.actual196_five_nine_zero_fourth_seven_or_eight


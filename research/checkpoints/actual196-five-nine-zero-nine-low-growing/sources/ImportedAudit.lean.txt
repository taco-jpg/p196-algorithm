import P196.Actual196NongrowthAdjacency.FiveNineZeroNineLowGrowing

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection
open Agent107.FoldedTransducer
open Direct196Overflow.BTenEighteenZeroNineReturn
open Actual196FourteenSourceNineReturnSlice
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 400000

example
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4=[5,9,0,9]) :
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
        (R=6 → b=1 ∧ columnSum s J 3=7 ∧ c=0 ∧ columnSum q R 3=10) ∧
        6≤J ∧ b=0 ∧ wordPrefix (columnSum s J) 3=[11,7,3] ∧
        ((columnSum q R 3=4 ∧ columnSum s J 3=1+9*c) ∨
         (columnSum q R 3=9 ∧ columnSum s J 3=6+9*c))) ∧
      ∃ f : Nat, f≤1 ∧ f=carry (columnSum q R) (R-4) ∧
        carry (columnSum q R) 4=(columnSum q R 3+1)/10 ∧
        0=(columnSum q R 3+f)/10 ∧
        columnSum d W 3+10*carry (columnSum q R) 4=2*columnSum q R 3+1+f ∧
        3≤columnSum q R 3 ∧ columnSum q R 3≤9 ∧
        (columnSum q R 3=9 → f=0 ∧ columnSum d W 3=9) ∧
        f=0 ∧ (columnSum q R 3=4 ∨ columnSum q R 3=9) :=
  P196.Actual196NongrowthAdjacency.FiveNineZeroNineLowGrowing.actual196_five_nine_zero_nine_low_growing_history k W d hcanon hprefix

#print axioms P196.Actual196NongrowthAdjacency.FiveNineZeroNineLowGrowing.actual196_five_nine_zero_nine_low_growing_history

example
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4=[10,18,0,18]) :
    TenEighteenEarlierAt k W 0 d ∧ 6 ≤ k ∧ 7 ≤ W ∧ 14 ≤ columnSum d W 3 ∧
    ∃ (p : Nat → Nat) (L : Nat),
      Canonical (orbit 196 (k-1)) p L ∧ Admissible L (columnSum p L) ∧
      L=W ∧ 7≤L ∧ nextWidth (columnSum p L) L=W ∧
      (∀ i, i<W → nextColumns (columnSum p L) L i=columnSum d W i) ∧
      carry (columnSum p L) L=0 ∧ wordPrefix (columnSum p L) 3=[5,9,0] ∧
      [carry (columnSum p L) 0,carry (columnSum p L) 1,
       carry (columnSum p L) 2,carry (columnSum p L) 3]=[0,0,0,0] ∧
      [carry (columnSum p L) L,carry (columnSum p L) (L-1),
       carry (columnSum p L) (L-2),carry (columnSum p L) (L-3)]=[0,0,0,0] ∧
      actualState L (columnSum p L) 1=⟨0,0,0,-1,true⟩ ∧
      actualState L (columnSum p L) 2=⟨0,0,0,-1,true⟩ ∧
      actualState L (columnSum p L) 3=⟨0,0,0,-1,true⟩ ∧
      SevenColumn.NoOverflow [10,18,0,columnSum d W 3]
        (wordPrefix (columnSum p L) 4) 0 0 ∧
      (FiveNineEarlierAt (k-1) L 0 p ∧ 5 ≤ (k-1) ∧ 7 ≤ L ∧ 7 ≤ columnSum p L 3 ∧
    ∃ (q : Nat → Nat) (R : Nat),
      Canonical (orbit 196 ((k-1)-1)) q R ∧ Admissible R (columnSum q R) ∧
      R=L ∧ 7 ≤ R ∧ nextWidth (columnSum q R) R=L ∧
      (∀ i, i<L → nextColumns (columnSum q R) R i=columnSum p L i) ∧
      carry (columnSum q R) R=0 ∧ wordPrefix (columnSum q R) 3=[2,9,10] ∧
      [carry (columnSum q R) 0,carry (columnSum q R) 1,
       carry (columnSum q R) 2,carry (columnSum q R) 3]=[0,0,0,1] ∧
      [carry (columnSum q R) R,carry (columnSum q R) (R-1),
       carry (columnSum q R) (R-2),carry (columnSum q R) (R-3)]=[0,1,1,0] ∧
      actualState R (columnSum q R) 1=⟨0,0,1,-1,true⟩ ∧
      actualState R (columnSum q R) 2=⟨0,0,1,-1,true⟩ ∧
      actualState R (columnSum q R) 3=⟨0,1,0,-1,true⟩ ∧
      (R=5 ∨ 7≤R) ∧
      (4 ≤ ((k-1)-1) ∧ 6 ≤ R ∧ 3 ≤ columnSum q R 3 ∧
    ∃ (s : Nat → Nat) (J : Nat),
      Canonical (orbit 196 (((k-1)-1)-1)) s J ∧
      Admissible J (columnSum s J) ∧
      J+1 = R ∧ 5 ≤ J ∧ 3 ≤ ((k-1)-1)-1 ∧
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
        (R=6 → b=1 ∧ columnSum s J 3=7 ∧ c=0 ∧ columnSum q R 3=10) ∧
        6≤J ∧ b=0 ∧ wordPrefix (columnSum s J) 3=[11,7,3] ∧
        ((columnSum q R 3=4 ∧ columnSum s J 3=1+9*c) ∨
         (columnSum q R 3=9 ∧ columnSum s J 3=6+9*c))) ∧
      ∃ f : Nat, f≤1 ∧ f=carry (columnSum q R) (R-4) ∧
        carry (columnSum q R) 4=(columnSum q R 3+1)/10 ∧
        0=(columnSum q R 3+f)/10 ∧
        columnSum p L 3+10*carry (columnSum q R) 4=2*columnSum q R 3+1+f ∧
        3≤columnSum q R 3 ∧ columnSum q R 3≤9 ∧
        (columnSum q R 3=9 → f=0 ∧ columnSum p L 3=9) ∧
        f=0 ∧ (columnSum q R 3=4 ∨ columnSum q R 3=9)) ∧
      ∃ c : Nat, c<2 ∧ carry (columnSum p L) (L-4)=c ∧
        (columnSum p L 3+c)/10=0 ∧
        columnSum d W 3=columnSum p L 3%10+(columnSum p L 3+c)%10 ∧
        actualState L (columnSum p L) 4=⟨0,columnSum p L 3/10,c,-1,true⟩ ∧
        columnSum p L 3≤9 ∧ columnSum d W 3=2*columnSum p L 3+c ∧
        (columnSum p L 3=9 → c=0 ∧ columnSum d W 3=18) ∧
        columnSum p L 3=9 ∧ c=0 :=
  P196.Actual196NongrowthAdjacency.FiveNineZeroNineLowGrowing.actual196_ten_eighteen_zero_eighteen_low_growing_history k W d hcanon hprefix

#print axioms P196.Actual196NongrowthAdjacency.FiveNineZeroNineLowGrowing.actual196_ten_eighteen_zero_eighteen_low_growing_history

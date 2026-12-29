import P196.Actual196NongrowthAdjacency.FourteenThirteenZeroNineIncoming

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection
open Agent107.FoldedTransducer

example
    (k W z : Nat) (d : Nat → Nat) (hz : z<2)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3=[14,13,9*z]) :
    5≤k ∧ 6≤W ∧
    ∃ (p : Nat → Nat) (L : Nat),
      Canonical (orbit 196 (k-1)) p L ∧ Admissible L (columnSum p L) ∧
      L=W ∧ nextWidth (columnSum p L) L=W ∧
      (∀ i, i<W → nextColumns (columnSum p L) L i=columnSum d W i) ∧
      carry (columnSum p L) L=0 ∧
      SevenColumn.NoOverflow [14,13,9*z,columnSum d W 3]
        (wordPrefix (columnSum p L) 4) 0 0 ∧
      ∃ (v a b f : Nat), a≤1 ∧ b≤1 ∧ f≤1 ∧
        wordPrefix (columnSum p L) 3=[7,6,v] ∧
        [carry (columnSum p L) 0,carry (columnSum p L) 1,
         carry (columnSum p L) 2,carry (columnSum p L) 3]=[0,0,0,a] ∧
        [carry (columnSum p L) L,carry (columnSum p L) (L-1),
         carry (columnSum p L) (L-2),carry (columnSum p L) (L-3)]=[0,0,1,b] ∧
        actualState L (columnSum p L) 1=⟨0,0,0,-1,true⟩ ∧
        actualState L (columnSum p L) 2=⟨0,0,1,-1,true⟩ ∧
        actualState L (columnSum p L) 3=⟨0,a,b,-1,true⟩ ∧
        f=carry (columnSum p L) (L-4) ∧
        carry (columnSum p L) 4=(columnSum p L 3+a)/10 ∧
        b=(columnSum p L 3+f)/10 ∧
        columnSum d W 3+10*(carry (columnSum p L) 4+b)=
          2*columnSum p L 3+a+f ∧
        ∃ (e : Nat → Nat) (K : Nat),
          Canonical (orbit 196 ((k-1)-1)) e K ∧ Admissible K (columnSum e K) ∧
          K+1=L ∧ 5≤K ∧ nextWidth (columnSum e K) K=L ∧
          (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum p L i) ∧
          carry (columnSum e K) K=1 ∧
          SevenColumn.OverflowTail [6,v,columnSum p L 3]
            (segment (columnSum e K) 1 3) 16 1 1 ∧
          ∃ (u c n g : Nat), c≤1 ∧ n≤1 ∧ g≤1 ∧ u≤9 ∧ u+n<10 ∧
            wordPrefix (columnSum e K) 3=[16,9,u] ∧
            [carry (columnSum e K) 0,carry (columnSum e K) 1,
             carry (columnSum e K) 2,carry (columnSum e K) 3]=[0,1,1,c] ∧
            [carry (columnSum e K) K,carry (columnSum e K) (K-1),
             carry (columnSum e K) (K-2),carry (columnSum e K) (K-3)]=[1,0,0,n] ∧
            actualState K (columnSum e K) 1=⟨1,1,0,6,true⟩ ∧
            actualState K (columnSum e K) 2=⟨1,1,0,9,true⟩ ∧
            actualState K (columnSum e K) 3=⟨1,c,n,Int.ofNat (u+n),true⟩ ∧
            c=(u+1)/10 ∧ g=carry (columnSum e K) (K-4) ∧
            carry (columnSum e K) 4=(columnSum e K 3+c)/10 ∧
            n=(columnSum e K 3+g)/10 ∧
            columnSum p L 3=(columnSum e K 3+c)%10+(u+n)%10 ∧
            ((z=0 ∧ v=10 ∧ a=1 ∧ b=0 ∧ u=0 ∧ c=0) ∨
             (z=1 ∧ v=9 ∧ a=0 ∧ b=1 ∧ u=9 ∧ c=1) ∨
             (z=1 ∧ v=14 ∧ a=1 ∧ b=1 ∧ u=4 ∧ c=0)) ∧
            (W=6 → z=1 ∧ v=14 ∧ a=1 ∧ b=1 ∧ u=4 ∧ c=0) :=
  P196.Actual196NongrowthAdjacency.FourteenThirteenZeroNineIncoming.actual196_fourteen_thirteen_zero_nine_incoming_history k W z d hz hcanon hprefix

#print axioms P196.Actual196NongrowthAdjacency.FourteenThirteenZeroNineIncoming.actual196_fourteen_thirteen_zero_nine_incoming_history

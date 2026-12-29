import P196.Actual196NongrowthAdjacency.TenSevenTenEightIncoming

namespace P196.Root95TenSevenTenEightAudit
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000


example
    (k W : Nat) (d : Nat → Nat) (hW : 6≤W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4=[10,7,10,8]) :
    ∃ (e : Nat → Nat) (K b c : Nat),
      Canonical (orbit 196 (k-1)) e K ∧ Admissible K (columnSum e K) ∧
      K+1=W ∧ 5≤K ∧ b<2 ∧ nextWidth (columnSum e K) K=W ∧
      (∀ i, i<W → nextColumns (columnSum e K) K i=columnSum d W i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      wordPrefix (columnSum e K) 3=[9,17,2+9*b] ∧
      OverflowTail [7,10] (segment (columnSum e K) 1 2) 9 0 1 ∧
      7≤K ∧ c<2 ∧ wordPrefix (columnSum e K) 4=[9,17,2+9*b,6+9*c] ∧
      DecimalDigits.carry (columnSum e K) 1=0 ∧
      DecimalDigits.carry (columnSum e K) 2=1 ∧
      DecimalDigits.carry (columnSum e K) 3=b ∧
      DecimalDigits.carry (columnSum e K) 4=c ∧
      DecimalDigits.carry (columnSum e K) (K-1)=1 ∧
      DecimalDigits.carry (columnSum e K) (K-2)=b ∧
      DecimalDigits.carry (columnSum e K) (K-3)=c ∧
      OverflowTail [7,10,8] (segment (columnSum e K) 1 3) 9 0 1 ∧
      (K=7 → c=0) := by
  exact P196.Actual196NongrowthAdjacency.TenSevenTenEightIncoming.actual196_ten_seven_ten_eight_growing_history k W d hW hcanon hprefix

example
    (k W : Nat) (d : Nat → Nat) (hW : 8≤W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4=[1,8,8,9]) :
    ∃ (e : Nat → Nat) (K p r : Nat),
      Canonical (orbit 196 (k-1)) e K ∧ Admissible K (columnSum e K) ∧
      K+1=W ∧ 7≤K ∧ p<2 ∧ r<2 ∧ nextWidth (columnSum e K) K=W ∧
      (∀ i, i<W → nextColumns (columnSum e K) K i=columnSum d W i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      wordPrefix (columnSum e K) 4=[10,7+9*p,10,8+9*r] ∧
      DecimalDigits.carry (columnSum e K) 1=1 ∧
      DecimalDigits.carry (columnSum e K) 2=p ∧
      DecimalDigits.carry (columnSum e K) 3=1 ∧
      DecimalDigits.carry (columnSum e K) 4=r ∧
      DecimalDigits.carry (columnSum e K) (K-1)=p ∧
      DecimalDigits.carry (columnSum e K) (K-2)=1 ∧
      DecimalDigits.carry (columnSum e K) (K-3)=r ∧
      OverflowTail [8,8,9] (segment (columnSum e K) 1 3) 10 1 1 ∧
      (p=0 → r=0) ∧ (K=7 → r=0) ∧
      (p=0 →
        ∃ (a : Nat → Nat) (N b c : Nat),
          Canonical (orbit 196 ((k-1)-1)) a N ∧ Admissible N (columnSum a N) ∧
          N+1=K ∧ 5≤N ∧ b<2 ∧ nextWidth (columnSum a N) N=K ∧
          (∀ i, i<K → nextColumns (columnSum a N) N i=columnSum e K i) ∧
          DecimalDigits.carry (columnSum a N) N=1 ∧
          wordPrefix (columnSum a N) 3=[9,17,2+9*b] ∧
          OverflowTail [7,10] (segment (columnSum a N) 1 2) 9 0 1 ∧
          7≤N ∧ c<2 ∧ wordPrefix (columnSum a N) 4=[9,17,2+9*b,6+9*c] ∧
          DecimalDigits.carry (columnSum a N) 1=0 ∧
          DecimalDigits.carry (columnSum a N) 2=1 ∧
          DecimalDigits.carry (columnSum a N) 3=b ∧
          DecimalDigits.carry (columnSum a N) 4=c ∧
          DecimalDigits.carry (columnSum a N) (N-1)=1 ∧
          DecimalDigits.carry (columnSum a N) (N-2)=b ∧
          DecimalDigits.carry (columnSum a N) (N-3)=c ∧
          OverflowTail [7,10,8] (segment (columnSum a N) 1 3) 9 0 1 ∧
          (N=7 → c=0)) := by
  exact P196.Actual196NongrowthAdjacency.TenSevenTenEightIncoming.actual196_one_eight_eight_nine_zero_history k W d hW hcanon hprefix

end P196.Root95TenSevenTenEightAudit

#print axioms P196.Actual196NongrowthAdjacency.TenSevenTenEightIncoming.actual196_ten_seven_ten_eight_growing_history
#print axioms P196.Actual196NongrowthAdjacency.TenSevenTenEightIncoming.actual196_one_eight_eight_nine_zero_history

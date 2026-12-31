import P196.Direct196Overflow.BFiveFourteenTenFiveFourHighSixth

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false

example (t n v : Nat) (d : Nat → Nat) (room : 6≤n) (high : 9≤v)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 6=[5,14,10,5,4,v]) :
    v≤10 ∧ ∃ e K a b c z r,
      Canonical (orbit 196 (t-1)) e K ∧ Admissible K (columnSum e K) ∧
      6≤K ∧ K+1=n ∧ nextWidth (columnSum e K) K=n ∧
      (∀ i,i<n → nextColumns (columnSum e K) K i=columnSum d n i) ∧
      carry (columnSum e K) K=1 ∧
      a<2 ∧ b<2 ∧ c<2 ∧ z<2 ∧ r<2 ∧ b≤a ∧ b≤c ∧ c≤z ∧
      wordPrefix (columnSum e K) 6=[14,18,10,4+9*a,9*b,9+9*c] ∧
      v=9+(1-c)*z ∧ (c=0 → r=z) ∧
      carry (columnSum e K) 1=1 ∧ carry (columnSum e K) 2=1 ∧
      carry (columnSum e K) 3=1 ∧ carry (columnSum e K) 4=a ∧
      carry (columnSum e K) 5=b ∧ carry (columnSum e K) 6=c ∧
      carry (columnSum e K) (K-1)=1 ∧ carry (columnSum e K) (K-2)=1 ∧
      carry (columnSum e K) (K-3)=a ∧ carry (columnSum e K) (K-4)=b ∧
      carry (columnSum e K) (K-5)=z ∧ carry (columnSum e K) (K-6)=r :=
  Direct196Overflow.BFiveFourteenTenFiveFourHighSixth.actual_five_fourteen_ten_five_four_high_sixth_history t n v d room high can head

#print axioms Direct196Overflow.BFiveFourteenTenFiveFourHighSixth.actual_five_fourteen_ten_five_four_high_sixth_history

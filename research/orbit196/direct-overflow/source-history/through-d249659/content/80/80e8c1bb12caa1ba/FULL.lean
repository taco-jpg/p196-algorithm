import P196.Direct196Overflow.BFiveNineTenFifteenNineNineSeventhLate
open Direct196Overflow.BFiveNineTenFifteenNineNineSeventhLate
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Agent107.FoldedTransducer
open _root_.Direct196Overflow.BFiveNineTenFifteenNineNineSeventhProjection
  (NeutralSeventhProjectionAt TwoFourteenFourteenSeventeenNineSeventhProjectionAt
   FiveNineTenFifteenNineNineSeventhProjectionAt
   actual_five_nine_ten_fifteen_nine_nine_seventh_projection)
open _root_.Direct196Overflow.BTenNonFourteenThirdLate
  (actual_ten_nonfourteen_third_late)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example
    (t n : Nat) (d : Nat → Nat)
    (history : FiveNineTenFifteenNineNineSeventhProjectionAt t n d) :
    FiveNineTenFifteenNineNineSeventhLateAt t n d :=
  Direct196Overflow.BFiveNineTenFifteenNineNineSeventhLate.five_nine_ten_fifteen_nine_nine_seventh_late_of_history t n d history

example
    (t n : Nat) (d : Nat → Nat) (room : 6≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 6=[5,9,10,15,9,9]) :
    FiveNineTenFifteenNineNineSeventhLateAt t n d :=
  Direct196Overflow.BFiveNineTenFifteenNineNineSeventhLate.actual_five_nine_ten_fifteen_nine_nine_seventh_late t n d room can head

example
    (t n : Nat) (d parentDigits currentDigits : Nat → Nat) :
    Direct196Overflow.BFiveNineTenFifteenNineNineSeventhLate.NeutralSeventhLateAt t n d parentDigits currentDigits = (
  1≤12 ∧ 12≤12 ∧ 7≤n ∧ 2≤t ∧ ∃ e K p a r s z k,
      Canonical (orbit 196 (t-1)) e K ∧ Admissible K (columnSum e K) ∧
      K+1=n ∧ 6≤K ∧ nextWidth (columnSum e K) K=n ∧
      (∀ i,i<n → nextColumns (columnSum e K) K i=columnSum d n i) ∧
      carry (columnSum e K) K=1 ∧
      p<2 ∧ a<2 ∧ r<2 ∧ s<2 ∧ z<2 ∧ k<2 ∧
      wordPrefix (columnSum e K) 5=[10,6+9*p,1+9*a,7+9*r,2+9*s] ∧
      SevenColumn.OverflowTail [7,7,8,9,12] (segment (columnSum e K) 1 5) 10 1 1 ∧
      carry (columnSum e K) 1=1 ∧ carry (columnSum e K) 2=p ∧
      carry (columnSum e K) 3=a ∧ carry (columnSum e K) 4=r ∧
      carry (columnSum e K) 5=s ∧
      carry (columnSum e K) (K-1)=p ∧ carry (columnSum e K) (K-2)=a ∧
      carry (columnSum e K) (K-3)=r ∧ carry (columnSum e K) (K-4)=s ∧
      carry (columnSum e K) (K-5)=z ∧ carry (columnSum e K) (K-6)=k ∧
      12=(columnSum e K 5+s)%10+(2+9*s+z)%10 ∧
      z=(columnSum e K 5+k)/10 ∧
      actualState K (columnSum e K) 6=
        ⟨1,carry (columnSum e K) 6,k,Int.ofNat ((columnSum e K 5+k)%10),true⟩ ∧
      (12=12 → s=0 ∧ z=1 ∧ k=1 ∧
        wordPrefix (columnSum e K) 6=[10,6+9*p,1+9*a,7+9*r,2,9] ∧
        carry (columnSum e K) 6=0)
      ∧ (12=12 → 14≤n ∧ 13≤K ∧
        9≤columnSum e K 6 ∧ columnSum e K 6≤18 ∧
        columnSum d n 6=columnSum e K 6%10 ∧ columnSum d n 6≤9 ∧
        wordPrefix (columnSum e K) 7=
          [10,6+9*p,1+9*a,7+9*r,2,9,columnSum e K 6] ∧
        wordPrefix (columnSum d n) 7=[1,7,7,8,9,12,columnSum e K 6%10] ∧
        carry (columnSum e K) 7=columnSum e K 6/10 ∧
        SevenColumn.OverflowTail [7,7,8,9,12,columnSum e K 6%10]
          (segment (columnSum e K) 1 6) 10 1 1 ∧
        ∃ b, b<2 ∧ carry (columnSum e K) (K-7)=b ∧
          1=(columnSum e K 6+b)/10 ∧
          actualState K (columnSum e K) 7=
            ⟨1,columnSum e K 6/10,b,Int.ofNat ((columnSum e K 6+b)%10),true⟩ ∧
          (columnSum e K 6=9 → b=1 ∧ carry (columnSum e K) 7=0 ∧
            columnSum d n 6=9) ∧
          (10≤columnSum e K 6 → carry (columnSum e K) 7=1 ∧
            columnSum d n 6=columnSum e K 6-10 ∧ columnSum d n 6≤8) ∧
          (K=13 → b=0 ∧ carry (columnSum e K) 7=1 ∧ columnSum d n 6≤8 ∧
            (columnSum e K 6=10 ∨ columnSum e K 6=12 ∨ columnSum e K 6=14 ∨
             columnSum e K 6=16 ∨ columnSum e K 6=18)))
      ∧ (12=12 → carry (columnSum d n) n=0 →
        carry (columnSum d n) 6=1 → carry (columnSum d n) (n-6)=0 →
        carry (nextColumns (columnSum d n) n) (n-6)=0 →
        (columnSum d n 6≤4 ∨ columnSum d n 6=9) ∧
        columnSum e K 6≤14 ∧
        (K=13 → columnSum e K 6=10 ∨ columnSum e K 6=12 ∨ columnSum e K 6=14))
      ∧ (columnSum d n 6≤4 ∨ columnSum d n 6=9)
      ∧ columnSum e K 6≤14
      ∧ (K=13 → columnSum e K 6=10 ∨ columnSum e K 6=12 ∨ columnSum e K 6=14)
      ∧ 2≤columnSum currentDigits n 6
      ∧ columnSum currentDigits n 6≤18
      ∧ (columnSum currentDigits n 6=9 →
        columnSum e K 6=11 ∧ columnSum d n 6=1 ∧
        columnSum parentDigits n 6=4 ∧
        carry (columnSum d n) (n-7)=1 ∧
        carry (columnSum parentDigits n) (n-7)=1)
      ∧ p+a≤1
      ∧ (columnSum currentDigits n 6=9 → 17≤K ∧ 18≤n)
      ∧ 100≤t-1 ∧ 28≤K ∧ 29≤n) := rfl

example
    (t n c : Nat) (d currentDigits : Nat → Nat) :
    Direct196Overflow.BFiveNineTenFifteenNineNineSeventhLate.TwoFourteenFourteenSeventeenNineSeventhLateAt t n c d currentDigits = (
  c<2 ∧ Canonical (orbit 196 t) d n ∧
  wordPrefix (columnSum d n) 6=[2,14,14,17,9,4+5*c] ∧
  10≤n ∧ 2≤t ∧ ∃ e a b,
    Canonical (orbit 196 (t-1)) e n ∧
    Admissible n (columnSum e n) ∧ a<2 ∧ b<2 ∧
    nextWidth (columnSum e n) n=n ∧
    (∀ i,i<n → nextColumns (columnSum e n) n i=columnSum d n i) ∧
    carry (columnSum e n) n=0 ∧
    SevenColumn.NoOverflow [2,14,14,17,9,4+5*c]
      (wordPrefix (columnSum e n) 6) 0 0 ∧
    wordPrefix (columnSum e n) 5=[1,7,7,8,9+5*a] ∧
    carry (columnSum e n) 1=0 ∧ carry (columnSum e n) 2=0 ∧
    carry (columnSum e n) 3=0 ∧ carry (columnSum e n) 4=0 ∧
    carry (columnSum e n) 5=a ∧ carry (columnSum e n) 6=b ∧
    carry (columnSum e n) (n-1)=0 ∧ carry (columnSum e n) (n-2)=0 ∧
    carry (columnSum e n) (n-3)=0 ∧ carry (columnSum e n) (n-4)=1 ∧
    carry (columnSum e n) (n-5)=1 ∧
    actualState n (columnSum e n) 1=⟨0,0,0,-1,true⟩ ∧
    actualState n (columnSum e n) 2=⟨0,0,0,-1,true⟩ ∧
    actualState n (columnSum e n) 3=⟨0,0,0,-1,true⟩ ∧
    actualState n (columnSum e n) 4=⟨0,0,1,-1,true⟩ ∧
    actualState n (columnSum e n) 5=⟨0,a,1,-1,true⟩ ∧
    ((c=0 ∧ wordPrefix (columnSum e n) 6=[1,7,7,8,9+5*a,12-a] ∧
        b=1 ∧ carry (columnSum e n) (n-6)=a ∧
        actualState n (columnSum e n) 6=⟨0,1,a,-1,true⟩) ∨
     (c=1 ∧ wordPrefix (columnSum e n) 6=[1,7,7,8,9+5*a,9+5*b] ∧
        a≤b ∧ carry (columnSum e n) (n-6)=1-a ∧
        actualState n (columnSum e n) 6=⟨0,b,1-a,-1,true⟩))
    ∧ (c=0 → a=0 → NeutralSeventhLateAt (t-1) n e d currentDigits)) := rfl

example
    (t n : Nat) (d : Nat → Nat) :
    Direct196Overflow.BFiveNineTenFifteenNineNineSeventhLate.FiveNineTenFifteenNineNineSeventhLateAt t n d = (
  12≤n ∧ ∃ e c, Canonical (orbit 196 (t-1)) e n ∧
      Admissible n (columnSum e n) ∧ c<2 ∧
      nextWidth (columnSum e n) n=n ∧
      (∀ i,i<n → nextColumns (columnSum e n) n i=columnSum d n i) ∧
      carry (columnSum e n) n=0 ∧
      wordPrefix (columnSum e n) 6=[2,14,14,17,9,4+5*c] ∧
      carry (columnSum e n) 1=0 ∧ carry (columnSum e n) 2=1 ∧
      carry (columnSum e n) 3=1 ∧ carry (columnSum e n) 4=1 ∧
      carry (columnSum e n) 5=1 ∧ carry (columnSum e n) 6=c ∧
      carry (columnSum e n) (n-1)=1 ∧ carry (columnSum e n) (n-2)=1 ∧
      carry (columnSum e n) (n-3)=1 ∧ carry (columnSum e n) (n-4)=0 ∧
      carry (columnSum e n) (n-5)=0 ∧ carry (columnSum e n) (n-6)=0
      ∧ TwoFourteenFourteenSeventeenNineSeventhLateAt (t-1) n c e d) := rfl

#print axioms Direct196Overflow.BFiveNineTenFifteenNineNineSeventhLate.five_nine_ten_fifteen_nine_nine_seventh_late_of_history
#print axioms Direct196Overflow.BFiveNineTenFifteenNineNineSeventhLate.actual_five_nine_ten_fifteen_nine_nine_seventh_late

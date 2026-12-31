import P196.Direct196Overflow.BSixFourteenFifteenBoundary

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge CarryHistory
open SevenColumnProjection Direct196Overflow
open Direct196Overflow.BSixFourteenFifteenBoundary
open SevenColumn (NoOverflow OverflowTail)
open Agent107.FoldedTransducer
open BSixFourteenFifteenReturn (FifteenEightSevenFamilyEarlierAt)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

example : ∀ (t n : Nat) (d : Nat → Nat)
    (_history : BSixFourteenFourteenReturn.ThreeSevenSevenEarlierAt t n d)
    (_room : 7≤n) (_low : carry (columnSum d n) 3=0)
    (_far : carry (columnSum d n) (n-3)=1),
    8≤n :=
  Direct196Overflow.BSixFourteenFifteenBoundary.three_seven_seven_zero_one_width

example : ∀ (t n : Nat) (d : Nat → Nat)
    (_history : BFifteenEightFamilyReturn.SevenFourteenSevenEarlierAt t n d)
    (_room : 7≤n) (_low : carry (columnSum d n) 3=0)
    (_far : carry (columnSum d n) (n-3)=1),
    9≤n :=
  Direct196Overflow.BSixFourteenFifteenBoundary.seven_fourteen_seven_zero_one_width

example : ∀ (t n a j : Nat) (d : Nat → Nat)
    (_history : BSixFourteenFifteenReturn.FifteenEightSevenFamilyEarlierAt t n a j d),
    FifteenEightSevenBoundaryAt t n a j d :=
  Direct196Overflow.BSixFourteenFifteenBoundary.refine_fifteen_eight_seven_history

example : ∀ (t n : Nat) (d : Nat → Nat)
    (_history : BSixFourteenFifteenReturn.SixFourteenFifteenEarlierAt t n d),
    SixFourteenFifteenBoundaryAt t n d :=
  Direct196Overflow.BSixFourteenFifteenBoundary.refine_six_fourteen_fifteen_history

example : ∀ (t n : Nat) (d : Nat → Nat) (_room : 4≤n)
    (_can : Canonical (orbit 196 t) d n)
    (_head : wordPrefix (columnSum d n) 3=[6,14,15]),
    SixFourteenFifteenBoundaryAt t n d :=
  Direct196Overflow.BSixFourteenFifteenBoundary.previous_six_fourteen_fifteen_boundary

#check (Direct196Overflow.BSixFourteenFifteenBoundary.FifteenEightSevenBoundaryAt : Nat → Nat → Nat → Nat → (Nat → Nat) → Prop)
example (t n a j : Nat) (d : Nat → Nat) :
    Direct196Overflow.BSixFourteenFifteenBoundary.FifteenEightSevenBoundaryAt t n a j d = (
BSixFourteenFifteenReturn.FifteenEightSevenFamilyEarlierAt t n a j d ∧
  9≤n ∧ 12≤t ∧ 2*n≤t+6
    ) := rfl

#check (Direct196Overflow.BSixFourteenFifteenBoundary.SixFourteenFifteenBoundaryAt : Nat → Nat → (Nat → Nat) → Prop)
example (t n : Nat) (d : Nat → Nat) :
    Direct196Overflow.BSixFourteenFifteenBoundary.SixFourteenFifteenBoundaryAt t n d = (
Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 3=[6,14,15] ∧
  7≤n ∧ 5≤t ∧ 8≤n ∧ 10≤t ∧ ∃ (r : Nat → Nat) (R : Nat),
    (
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    7≤R ∧ 4≤t-1 ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    ((carry (columnSum r R) R=0 ∧ R=n ∧
      wordPrefix (columnSum r R) 3=[3,7,7] ∧
      ∃ l c : Nat,l<2 ∧ c<2 ∧
        carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=0 ∧
        carry (columnSum r R) 2=0 ∧ carry (columnSum r R) (R-2)=0 ∧
        carry (columnSum r R) 3=0 ∧ carry (columnSum r R) (R-3)=1 ∧
        carry (columnSum r R) 4=l ∧ carry (columnSum r R) (R-4)=c ∧
        l=SevenColumn.carry (columnSum r R 3) 0 ∧
        SevenColumn.carry (columnSum r R 3) c=1 ∧
        columnSum d n 3=(columnSum r R 3)%10+(columnSum r R 3+c)%10 ∧
        actualState R (columnSum r R) 1=⟨0,0,0,-1,true⟩ ∧
        actualState R (columnSum r R) 2=⟨0,0,0,-1,true⟩ ∧
        actualState R (columnSum r R) 3=⟨0,0,1,-1,true⟩ ∧
        actualState R (columnSum r R) 4=⟨0,l,c,-1,true⟩ ∧
        NoOverflow [6,14,15,columnSum d n 3] (wordPrefix (columnSum r R) 4) 0 0 ∧
        BSixFourteenFourteenReturn.ThreeSevenSevenEarlierAt (t-1) R r) ∨
     (carry (columnSum r R) R=1 ∧ R+1=n ∧
      wordPrefix (columnSum r R) 3=[15,8,16] ∧ 5≤t-1 ∧
      ∃ f l c : Nat,f<2 ∧ l<2 ∧ c<2 ∧
        carry (columnSum r R) 1=1 ∧ carry (columnSum r R) (R-1)=0 ∧
        carry (columnSum r R) 2=0 ∧ carry (columnSum r R) (R-2)=1 ∧
        carry (columnSum r R) 3=1 ∧ carry (columnSum r R) (R-3)=f ∧
        carry (columnSum r R) 4=l ∧ carry (columnSum r R) (R-4)=c ∧
        SevenColumn.carry 16 f=1 ∧
        l=SevenColumn.carry (columnSum r R 3) 1 ∧
        SevenColumn.carry (columnSum r R 3) c=f ∧
        columnSum d n 3=(columnSum r R 3+1)%10+(16+f)%10 ∧
        actualState R (columnSum r R) 1=⟨1,1,0,5,true⟩ ∧
        actualState R (columnSum r R) 2=⟨1,0,1,9,true⟩ ∧
        actualState R (columnSum r R) 3=⟨1,1,f,Int.ofNat ((16+f)%10),true⟩ ∧
        actualState R (columnSum r R) 4=
          ⟨1,l,c,Int.ofNat ((columnSum r R 3+c)%10),true⟩ ∧
        OverflowTail [14,15,columnSum d n 3] (segment (columnSum r R) 1 3) 15 1 1 ∧
        FifteenEightSevenFamilyEarlierAt (t-1) R 0 1 r))
    ) ∧ 8≤R ∧
    (carry (columnSum r R) R=1 → 9≤R ∧ 10≤n ∧ 13≤t)
    ) := rfl

#print axioms Direct196Overflow.BSixFourteenFifteenBoundary.three_seven_seven_zero_one_width
#print axioms Direct196Overflow.BSixFourteenFifteenBoundary.seven_fourteen_seven_zero_one_width
#print axioms Direct196Overflow.BSixFourteenFifteenBoundary.refine_fifteen_eight_seven_history
#print axioms Direct196Overflow.BSixFourteenFifteenBoundary.refine_six_fourteen_fifteen_history
#print axioms Direct196Overflow.BSixFourteenFifteenBoundary.previous_six_fourteen_fifteen_boundary
#print axioms Direct196Overflow.BSixFourteenFifteenBoundary.FifteenEightSevenBoundaryAt
#print axioms Direct196Overflow.BSixFourteenFifteenBoundary.SixFourteenFifteenBoundaryAt

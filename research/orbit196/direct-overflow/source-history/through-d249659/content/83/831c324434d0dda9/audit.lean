import P196.Direct196Overflow.BSixFourteenFourteenReturn

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail)
open Agent107.FoldedTransducer
open Direct196Overflow.BSixFourteenFourteenReturn
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

example
    (t n : Nat) (d : Nat → Nat) (_room : 5≤n)
    (_can : Canonical (orbit 196 t) d n)
    (_head : wordPrefix (columnSum d n) 3=[3,7,7]) :
    ThreeSevenSevenEarlierAt t n d :=
  previous_three_seven_seven t n d _room _can _head

example
    (t n : Nat) (d : Nat → Nat) (_room : 5≤n)
    (_can : Canonical (orbit 196 t) d n)
    (_head : wordPrefix (columnSum d n) 3=[6,14,14]) :
    SixFourteenFourteenEarlierAt t n d :=
  previous_six_fourteen_fourteen t n d _room _can _head

#check (ThreeSevenSevenEarlierAt : Nat → Nat → (Nat → Nat) → Prop)

example (t n : Nat) (d : Nat → Nat) :
    ThreeSevenSevenEarlierAt t n d =
  (Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 3=[3,7,7] ∧
  6≤n ∧ 4≤t ∧ ∃ (r : Nat → Nat) (R a j f l c : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    5≤R ∧ 3≤t-1 ∧ R+1=n ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=1 ∧ a<2 ∧ j<2 ∧ f<2 ∧ l<2 ∧ c<2 ∧
    wordPrefix (columnSum r R) 3=[12,4+9*a,3+9*j] ∧
    carry (columnSum r R) 1=1 ∧ carry (columnSum r R) (R-1)=a ∧
    carry (columnSum r R) 2=a ∧ carry (columnSum r R) (R-2)=j ∧
    carry (columnSum r R) 3=j ∧ carry (columnSum r R) (R-3)=f ∧
    carry (columnSum r R) 4=l ∧ carry (columnSum r R) (R-4)=c ∧
    SevenColumn.carry (3+9*j) f=j ∧
    l=SevenColumn.carry (columnSum r R 3) j ∧
    SevenColumn.carry (columnSum r R 3) c=f ∧
    columnSum d n 3=(columnSum r R 3+j)%10+(3+9*j+f)%10 ∧
    actualState R (columnSum r R) 1=⟨1,1,a,Int.ofNat (2+a),true⟩ ∧
    actualState R (columnSum r R) 2=⟨1,a,j,Int.ofNat ((4+9*a+j)%10),true⟩ ∧
    actualState R (columnSum r R) 3=⟨1,j,f,Int.ofNat ((3+9*j+f)%10),true⟩ ∧
    actualState R (columnSum r R) 4=
      ⟨1,l,c,Int.ofNat ((columnSum r R 3+c)%10),true⟩ ∧
    OverflowTail [7,7,columnSum d n 3] (segment (columnSum r R) 1 3) 12 1 1 ∧
    (R=5 → j=1 ∧ f=a) ∧ (R=6 → f=j)) := rfl

#check (SixFourteenFourteenEarlierAt : Nat → Nat → (Nat → Nat) → Prop)

example (t n : Nat) (d : Nat → Nat) :
    SixFourteenFourteenEarlierAt t n d =
  (Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 3=[6,14,14] ∧
  6≤n ∧ 4≤t ∧ ∃ (r : Nat → Nat) (R : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    5≤R ∧ 3≤t-1 ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    ((R=n ∧ carry (columnSum r R) R=0 ∧
      wordPrefix (columnSum r R) 3=[3,7,7] ∧
      carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=0 ∧
      carry (columnSum r R) 2=0 ∧ carry (columnSum r R) (R-2)=0 ∧
      carry (columnSum r R) 3=0 ∧ carry (columnSum r R) (R-3)=0 ∧
      ∃ l c : Nat,l<2 ∧ c<2 ∧
        carry (columnSum r R) 4=l ∧ carry (columnSum r R) (R-4)=c ∧
        l=SevenColumn.carry (columnSum r R 3) 0 ∧
        SevenColumn.carry (columnSum r R 3) c=0 ∧
        columnSum d n 3=(columnSum r R 3)%10+(columnSum r R 3+c)%10 ∧
        actualState R (columnSum r R) 1=⟨0,0,0,-1,true⟩ ∧
        actualState R (columnSum r R) 2=⟨0,0,0,-1,true⟩ ∧
        actualState R (columnSum r R) 3=⟨0,0,0,-1,true⟩ ∧
        actualState R (columnSum r R) 4=⟨0,l,c,-1,true⟩ ∧
        NoOverflow [6,14,14,columnSum d n 3] (wordPrefix (columnSum r R) 4) 0 0 ∧
        ThreeSevenSevenEarlierAt (t-1) R r) ∨
     (R+1=n ∧ carry (columnSum r R) R=1 ∧
      ∃ a j f l c : Nat,a<2 ∧ j<2 ∧ f<2 ∧ l<2 ∧ c<2 ∧
        wordPrefix (columnSum r R) 3=[15,8+9*a,6+9*j] ∧
        carry (columnSum r R) 1=1 ∧ carry (columnSum r R) (R-1)=a ∧
        carry (columnSum r R) 2=a ∧ carry (columnSum r R) (R-2)=j ∧
        carry (columnSum r R) 3=j ∧ carry (columnSum r R) (R-3)=f ∧
        carry (columnSum r R) 4=l ∧ carry (columnSum r R) (R-4)=c ∧
        SevenColumn.carry (6+9*j) f=j ∧
        l=SevenColumn.carry (columnSum r R 3) j ∧
        SevenColumn.carry (columnSum r R 3) c=f ∧
        columnSum d n 3=(columnSum r R 3+j)%10+(6+9*j+f)%10 ∧
        actualState R (columnSum r R) 1=⟨1,1,a,Int.ofNat (5+a),true⟩ ∧
        actualState R (columnSum r R) 2=⟨1,a,j,Int.ofNat ((8+9*a+j)%10),true⟩ ∧
        actualState R (columnSum r R) 3=⟨1,j,f,Int.ofNat ((6+9*j+f)%10),true⟩ ∧
        actualState R (columnSum r R) 4=
          ⟨1,l,c,Int.ofNat ((columnSum r R 3+c)%10),true⟩ ∧
        OverflowTail [14,14,columnSum d n 3] (segment (columnSum r R) 1 3) 15 1 1 ∧
        (R=5 → j=0 ∧ f=a) ∧ (R=6 → f=j)))) := rfl

#print axioms Direct196Overflow.BSixFourteenFourteenReturn.previous_three_seven_seven
#print axioms Direct196Overflow.BSixFourteenFourteenReturn.previous_six_fourteen_fourteen
#print axioms Direct196Overflow.BSixFourteenFourteenReturn.ThreeSevenSevenEarlierAt
#print axioms Direct196Overflow.BSixFourteenFourteenReturn.SixFourteenFourteenEarlierAt

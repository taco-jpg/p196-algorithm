import P196.Direct196Overflow.BFifteenEightFamilyReturn

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail)
open Agent107.FoldedTransducer
open Direct196Overflow.BFifteenEightFamilyReturn
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

example
    (t n : Nat) (d : Nat → Nat) (_room : 5≤n)
    (_can : Canonical (orbit 196 t) d n)
    (_head : wordPrefix (columnSum d n) 2=[7,18]) : False :=
  actual_seven_eighteen_impossible t n d _room _can _head

example
    (t n : Nat) (d : Nat → Nat) (_room : 5≤n)
    (_can : Canonical (orbit 196 t) d n)
    (_head : wordPrefix (columnSum d n) 3=[7,14,2]) : False :=
  actual_seven_fourteen_two_impossible t n d _room _can _head

example
    (t n : Nat) (d : Nat → Nat) (_room : 5≤n)
    (_can : Canonical (orbit 196 t) d n)
    (_head : wordPrefix (columnSum d n) 3=[7,14,7]) :
    SevenFourteenSevenEarlierAt t n d :=
  previous_seven_fourteen_seven t n d _room _can _head

example
    (t n a j : Nat) (d : Nat → Nat) (_abit : a<2) (_jbit : j<2)
    (_room : 5≤n) (_can : Canonical (orbit 196 t) d n)
    (_head : wordPrefix (columnSum d n) 3=[15,8+9*a,6+9*j]) :
    FifteenEightFamilyEarlierAt t n a j d :=
  previous_fifteen_eight_family t n a j d _abit _jbit _room _can _head

#check (SevenFourteenSevenEarlierAt : Nat → Nat → (Nat → Nat) → Prop)

example (t n : Nat) (d : Nat → Nat) :
    SevenFourteenSevenEarlierAt t n d =
  (Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 3=[7,14,7] ∧
  6≤n ∧ 4≤t ∧ ∃ (r : Nat → Nat) (R u v w l c : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    5≤R ∧ 3≤t-1 ∧ R+1=n ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=1 ∧
    u<2 ∧ v<2 ∧ w<2 ∧ l<2 ∧ c<2 ∧ v≤u ∧ v≤w ∧
    wordPrefix (columnSum r R) 3=[16,7+9*u,9*v] ∧
    carry (columnSum r R) 1=1 ∧ carry (columnSum r R) (R-1)=u ∧
    carry (columnSum r R) 2=u ∧ carry (columnSum r R) (R-2)=v ∧
    carry (columnSum r R) 3=v ∧ carry (columnSum r R) (R-3)=w ∧
    carry (columnSum r R) 4=l ∧ carry (columnSum r R) (R-4)=c ∧
    SevenColumn.carry (9*v) w=v ∧
    l=SevenColumn.carry (columnSum r R 3) v ∧
    SevenColumn.carry (columnSum r R 3) c=w ∧
    columnSum d n 3=(columnSum r R 3+v)%10+(9*v+w)%10 ∧
    actualState R (columnSum r R) 1=⟨1,1,u,Int.ofNat (6+u),true⟩ ∧
    actualState R (columnSum r R) 2=⟨1,u,v,Int.ofNat ((7+9*u+v)%10),true⟩ ∧
    actualState R (columnSum r R) 3=⟨1,v,w,Int.ofNat ((9*v+w)%10),true⟩ ∧
    actualState R (columnSum r R) 4=
      ⟨1,l,c,Int.ofNat ((columnSum r R 3+c)%10),true⟩ ∧
    OverflowTail [14,7,columnSum d n 3] (segment (columnSum r R) 1 3) 16 1 1 ∧
    (R=5 → v=0 ∧ w=u ∧ columnSum r R 3=7+9*u) ∧
    (R=6 → w=v ∧ columnSum r R 3=9*v)) := rfl

#check (FifteenEightFamilyEarlierAt : Nat → Nat → Nat → Nat → (Nat → Nat) → Prop)

example (t n a j : Nat) (d : Nat → Nat) :
    FifteenEightFamilyEarlierAt t n a j d =
  (a<2 ∧ j<2 ∧ Canonical (orbit 196 t) d n ∧
  wordPrefix (columnSum d n) 3=[15,8+9*a,6+9*j] ∧
  a=0 ∧ j=1 ∧ 6≤n ∧ 5≤t ∧ ∃ (r : Nat → Nat) (R l c : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    6≤R ∧ 4≤t-1 ∧ R=n ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=0 ∧
    wordPrefix (columnSum r R) 3=[7,14,7] ∧ l<2 ∧ c<2 ∧
    carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=1 ∧
    carry (columnSum r R) 2=1 ∧ carry (columnSum r R) (R-2)=0 ∧
    carry (columnSum r R) 3=0 ∧ carry (columnSum r R) (R-3)=0 ∧
    carry (columnSum r R) 4=l ∧ carry (columnSum r R) (R-4)=c ∧
    l=SevenColumn.carry (columnSum r R 3) 0 ∧
    SevenColumn.carry (columnSum r R 3) c=0 ∧
    columnSum d n 3=(columnSum r R 3)%10+(columnSum r R 3+c)%10 ∧
    actualState R (columnSum r R) 1=⟨0,0,1,-1,true⟩ ∧
    actualState R (columnSum r R) 2=⟨0,1,0,-1,true⟩ ∧
    actualState R (columnSum r R) 3=⟨0,0,0,-1,true⟩ ∧
    actualState R (columnSum r R) 4=⟨0,l,c,-1,true⟩ ∧
    NoOverflow [15,8,15,columnSum d n 3] (wordPrefix (columnSum r R) 4) 0 0 ∧
    SevenFourteenSevenEarlierAt (t-1) R r) := rfl

#print axioms Direct196Overflow.BFifteenEightFamilyReturn.actual_seven_eighteen_impossible
#print axioms Direct196Overflow.BFifteenEightFamilyReturn.actual_seven_fourteen_two_impossible
#print axioms Direct196Overflow.BFifteenEightFamilyReturn.previous_seven_fourteen_seven
#print axioms Direct196Overflow.BFifteenEightFamilyReturn.previous_fifteen_eight_family
#print axioms Direct196Overflow.BFifteenEightFamilyReturn.SevenFourteenSevenEarlierAt
#print axioms Direct196Overflow.BFifteenEightFamilyReturn.FifteenEightFamilyEarlierAt

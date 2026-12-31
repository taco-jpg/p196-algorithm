import P196.Direct196Overflow.BSixFourteenFifteenFourth

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail lowDigit)
open Agent107.FoldedTransducer
open Actual196FourteenSourceNineReturnSlice (prefix_three prefix_four)
open _root_.Direct196Overflow.BSixteenSixteenReturn (SixteenSixteenEarlierAt)
open _root_.Direct196Overflow.BFifteenEightFamilyReturn (SevenFourteenSevenEarlierAt)
open _root_.Direct196Overflow.BFifteenEightSixteenSixteenReturn
  (SevenFourteenSevenSixteenAt)
open _root_.Direct196Overflow.BSixFourteenFifteenReturn
  (FifteenEightSevenFamilyEarlierAt SixFourteenFifteenEarlierAt)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

open Direct196Overflow.BSixFourteenFifteenFourth

example (t n : Nat) (d : Nat → Nat)
    (h : SixteenSixteenEarlierAt t n 1 d) :
    columnSum d n 3≠18 :=
  Direct196Overflow.BSixFourteenFifteenFourth.sixteen_sixteen_nine_fourth_ne_eighteen_of_history t n d h

example (t n : Nat) (d : Nat → Nat) (room : 4≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[16,16,9,18]) : False :=
  Direct196Overflow.BSixFourteenFifteenFourth.actual_sixteen_sixteen_nine_eighteen_impossible t n d room can head

example (t n : Nat) (d : Nat → Nat)
    (h : SevenFourteenSevenEarlierAt t n d)
    (lowZero : carry (columnSum d n) 3=0)
    (farOne : carry (columnSum d n) (n-3)=1) :
    SevenFourteenSevenFourthAt t n d :=
  Direct196Overflow.BSixFourteenFifteenFourth.refine_seven_fourteen_seven_far_one t n d h lowZero farOne

example (t n a j : Nat) (d : Nat → Nat)
    (h : FifteenEightSevenFamilyEarlierAt t n a j d) :
    FifteenEightSevenFourthAt t n a j d :=
  Direct196Overflow.BSixFourteenFifteenFourth.refine_fifteen_eight_seven_fourth t n a j d h

example (t n : Nat) (d : Nat → Nat)
    (h : SixFourteenFifteenEarlierAt t n d) :
    columnSum d n 3≤9 :=
  Direct196Overflow.BSixFourteenFifteenFourth.six_fourteen_fifteen_fourth_le_nine_of_history t n d h

example (t n : Nat) (d : Nat → Nat) (room : 4≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[6,14,15]) :
    SixFourteenFifteenEarlierAt t n d ∧ columnSum d n 3≤9 :=
  Direct196Overflow.BSixFourteenFifteenFourth.previous_six_fourteen_fifteen_fourth t n d room can head

example (t n : Nat) (d : Nat → Nat) :
    Direct196Overflow.BSixFourteenFifteenFourth.SevenFourteenSevenFourthAt t n d =
    (SevenFourteenSevenSixteenAt t n d ∧
  carry (columnSum d n) 3=0 ∧ carry (columnSum d n) (n-3)=1 ∧
  (columnSum d n 3=9 ∨ columnSum d n 3=10) ∧
  ∃ (r : Nat → Nat) (R u v w l c : Nat),
    (
    (Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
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
    (R=6 → w=v ∧ columnSum r R 3=9*v)) ∧
    u=1 ∧ SixteenSixteenEarlierAt (t-1) R v r ∧ (v=1 → 7≤n)
    ) ∧ v=0 ∧ (columnSum r R 3=9 ∨ columnSum r R 3=18) ∧
    ((columnSum d n 3=9 ∧ columnSum r R 3=9 ∧ w=0 ∧ l=0 ∧ c=0) ∨
     (columnSum d n 3=9 ∧ columnSum r R 3=18 ∧ w=1 ∧ l=1) ∨
     (columnSum d n 3=10 ∧ columnSum r R 3=9 ∧ w=1 ∧ l=0 ∧ c=1))) := rfl

#check (Direct196Overflow.BSixFourteenFifteenFourth.SevenFourteenSevenFourthAt : Nat → Nat → (Nat → Nat) → Prop)

example (t n a j : Nat) (d : Nat → Nat) :
    Direct196Overflow.BSixFourteenFifteenFourth.FifteenEightSevenFourthAt t n a j d =
    (FifteenEightSevenFamilyEarlierAt t n a j d ∧
  (columnSum d n 3=0 ∨ columnSum d n 3=1 ∨ columnSum d n 3=9) ∧
  ∃ (r : Nat → Nat) (R l c : Nat),
    (
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    7≤R ∧ 4≤t-1 ∧ R=n ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=0 ∧
    wordPrefix (columnSum r R) 3=[7,14,7] ∧ l<2 ∧ c<2 ∧
    carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=1 ∧
    carry (columnSum r R) 2=1 ∧ carry (columnSum r R) (R-2)=0 ∧
    carry (columnSum r R) 3=0 ∧ carry (columnSum r R) (R-3)=1 ∧
    carry (columnSum r R) 4=l ∧ carry (columnSum r R) (R-4)=c ∧
    l=SevenColumn.carry (columnSum r R 3) 0 ∧
    SevenColumn.carry (columnSum r R 3) c=1 ∧
    columnSum d n 3=(columnSum r R 3)%10+(columnSum r R 3+c)%10 ∧
    actualState R (columnSum r R) 1=⟨0,0,1,-1,true⟩ ∧
    actualState R (columnSum r R) 2=⟨0,1,0,-1,true⟩ ∧
    actualState R (columnSum r R) 3=⟨0,0,1,-1,true⟩ ∧
    actualState R (columnSum r R) 4=⟨0,l,c,-1,true⟩ ∧
    NoOverflow [15,8,16,columnSum d n 3] (wordPrefix (columnSum r R) 4) 0 0 ∧
    BFifteenEightFamilyReturn.SevenFourteenSevenEarlierAt (t-1) R r
    ) ∧ SevenFourteenSevenFourthAt (t-1) R r) := rfl

#check (Direct196Overflow.BSixFourteenFifteenFourth.FifteenEightSevenFourthAt : Nat → Nat → Nat → Nat → (Nat → Nat) → Prop)

#print axioms Direct196Overflow.BSixFourteenFifteenFourth.sixteen_sixteen_nine_fourth_ne_eighteen_of_history
#print axioms Direct196Overflow.BSixFourteenFifteenFourth.actual_sixteen_sixteen_nine_eighteen_impossible
#print axioms Direct196Overflow.BSixFourteenFifteenFourth.refine_seven_fourteen_seven_far_one
#print axioms Direct196Overflow.BSixFourteenFifteenFourth.refine_fifteen_eight_seven_fourth
#print axioms Direct196Overflow.BSixFourteenFifteenFourth.six_fourteen_fifteen_fourth_le_nine_of_history
#print axioms Direct196Overflow.BSixFourteenFifteenFourth.previous_six_fourteen_fifteen_fourth
#print axioms Direct196Overflow.BSixFourteenFifteenFourth.SevenFourteenSevenFourthAt
#print axioms Direct196Overflow.BSixFourteenFifteenFourth.FifteenEightSevenFourthAt

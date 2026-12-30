import P196.Direct196Overflow.BTenNineZeroFourHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Agent107.FoldedTransducer
open SevenColumn (NoOverflow OverflowTail)

#check (@Direct196Overflow.BTenNineZeroFourHistory.actual_ten_nine_zero_fourth_bound :
  ∀ (t n v : Nat) (d : Nat → Nat),
    Canonical (orbit 196 t) d n →
    wordPrefix (columnSum d n) 4=[10,9,0,v] → v≤10)

#check (@Direct196Overflow.BTenNineZeroFourHistory.previous_ten_nine_zero_four :
  ∀ (t n : Nat) (d : Nat → Nat),
    Canonical (orbit 196 t) d n →
    wordPrefix (columnSum d n) 4=[10,9,0,4] →
    Direct196Overflow.BTenNineZeroFourHistory.TenNineZeroFourEarlierAt t n d)

#check (@Direct196Overflow.BTenNineZeroFourHistory.previous_one_zero_ten_four :
  ∀ (t n : Nat) (d : Nat → Nat),
    Canonical (orbit 196 t) d n →
    wordPrefix (columnSum d n) 4=[1,0,10,4] →
    Direct196Overflow.BTenNineZeroFourHistory.OneZeroTenFourEarlierAt t n d)

#check (@Direct196Overflow.BTenNineZeroFourHistory.previous_sixteen_eight_four_zero :
  ∀ (t n : Nat) (d : Nat → Nat),
    Canonical (orbit 196 t) d n →
    wordPrefix (columnSum d n) 4=[16,8,4,0] →
    Direct196Overflow.BTenNineZeroFourHistory.SixteenEightFourZeroEarlierAt t n d)

#check (@Direct196Overflow.BTenNineZeroFourHistory.TenNineZeroFourEarlierAt : Nat → Nat → (Nat → Nat) → Prop)
example (t n : Nat) (d : Nat → Nat) :
    Direct196Overflow.BTenNineZeroFourHistory.TenNineZeroFourEarlierAt t n d =
  (  Canonical (orbit 196 t) d n ∧
  wordPrefix (columnSum d n) 4=[10,9,0,4] ∧ 8≤n ∧ 4≤t ∧
  ∃ (r : Nat → Nat) (R b f : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    7≤R ∧ 3≤t-1 ∧ R+1=n ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=1 ∧ b<2 ∧ f<2 ∧
    OverflowTail [9,0,4] (segment (columnSum r R) 1 3) 9 0 1 ∧
    wordPrefix (columnSum r R) 4=[9,9,10,3+9*b] ∧
    carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=1 ∧
    carry (columnSum r R) 2=0 ∧ carry (columnSum r R) (R-2)=1 ∧
    carry (columnSum r R) 3=1 ∧ carry (columnSum r R) (R-3)=b ∧
    carry (columnSum r R) 4=b ∧ carry (columnSum r R) (R-4)=f ∧
    actualState R (columnSum r R) 1=⟨1,0,1,0,true⟩ ∧
    actualState R (columnSum r R) 2=⟨1,0,1,0,true⟩ ∧
    actualState R (columnSum r R) 3=⟨1,1,b,Int.ofNat b,true⟩ ∧
    actualState R (columnSum r R) 4=⟨1,b,f,Int.ofNat ((3+9*b+f)%10),true⟩ ∧
    (R=7 → b=1 ∧ f=1) ∧ (R=8 → f=b)) := rfl

#check (@Direct196Overflow.BTenNineZeroFourHistory.OneZeroTenFourEarlierAt : Nat → Nat → (Nat → Nat) → Prop)
example (t n : Nat) (d : Nat → Nat) :
    Direct196Overflow.BTenNineZeroFourHistory.OneZeroTenFourEarlierAt t n d =
  (  Canonical (orbit 196 t) d n ∧
  wordPrefix (columnSum d n) 4=[1,0,10,4] ∧ 9≤n ∧ 5≤t ∧
  ∃ (r : Nat → Nat) (R f : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    8≤R ∧ R+1=n ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=1 ∧ f<2 ∧
    OverflowTail [0,10,4] (segment (columnSum r R) 1 3) 10 1 1 ∧
    wordPrefix (columnSum r R) 4=[10,9,0,4] ∧
    carry (columnSum r R) 1=1 ∧ carry (columnSum r R) (R-1)=0 ∧
    carry (columnSum r R) 2=1 ∧ carry (columnSum r R) (R-2)=0 ∧
    carry (columnSum r R) 3=0 ∧ carry (columnSum r R) (R-3)=0 ∧
    carry (columnSum r R) 4=0 ∧ carry (columnSum r R) (R-4)=f ∧
    actualState R (columnSum r R) 1=⟨1,1,0,0,true⟩ ∧
    actualState R (columnSum r R) 2=⟨1,1,0,9,true⟩ ∧
    actualState R (columnSum r R) 3=⟨1,0,0,0,true⟩ ∧
    actualState R (columnSum r R) 4=⟨1,0,f,Int.ofNat ((4+f)%10),true⟩ ∧
    Direct196Overflow.BTenNineZeroFourHistory.TenNineZeroFourEarlierAt (t-1) R r) := rfl

#check (@Direct196Overflow.BTenNineZeroFourHistory.NongrowingLinkAt : Nat → Nat → (Nat → Nat) → (Nat → Nat) → List Nat → List Nat → List Nat → List Nat → Prop)
example (t n : Nat) (d r : Nat → Nat) (target source lows fars : List Nat) :
    Direct196Overflow.BTenNineZeroFourHistory.NongrowingLinkAt t n d r target source lows fars =
  (  Canonical (orbit 196 (t-1)) r n ∧ Admissible n (columnSum r n) ∧
  nextWidth (columnSum r n) n=n ∧
  (∀ i,i<n → nextColumns (columnSum r n) n i=columnSum d n i) ∧
  carry (columnSum r n) n=0 ∧
  NoOverflow target (wordPrefix (columnSum r n) 4) 0 0 ∧
  wordPrefix (columnSum r n) 4=source ∧
  wordPrefix (fun i => carry (columnSum r n) (i+1)) 4=lows ∧
  wordPrefix (fun i => carry (columnSum r n) (n-(i+1))) 4=fars ∧
  ∀ i,i<4 → actualState n (columnSum r n) (i+1)=
    ⟨0,lows.getD i 0,fars.getD i 0,-1,true⟩) := rfl

#check (@Direct196Overflow.BTenNineZeroFourHistory.SixteenEightFourZeroEarlierAt : Nat → Nat → (Nat → Nat) → Prop)
example (t n : Nat) (d : Nat → Nat) :
    Direct196Overflow.BTenNineZeroFourHistory.SixteenEightFourZeroEarlierAt t n d =
  (  Canonical (orbit 196 t) d n ∧
  wordPrefix (columnSum d n) 4=[16,8,4,0] ∧ 9≤n ∧ 9≤t ∧
  ∃ r1 r2 r3 r4 : Nat → Nat,
    Direct196Overflow.BTenNineZeroFourHistory.NongrowingLinkAt t n d r1
      [16,8,4,0] [8,4,2,0] [0,0,0,0] [0,0,0,0] ∧
    Direct196Overflow.BTenNineZeroFourHistory.NongrowingLinkAt (t-1) n r1 r2
      [8,4,2,0] [4,2,1,0] [0,0,0,0] [0,0,0,0] ∧
    Direct196Overflow.BTenNineZeroFourHistory.NongrowingLinkAt (t-2) n r2 r3
      [4,2,1,0] [2,1,0,10] [0,0,0,1] [0,0,1,0] ∧
    Direct196Overflow.BTenNineZeroFourHistory.NongrowingLinkAt (t-3) n r3 r4
      [2,1,0,10] [1,0,10,4] [0,0,1,0] [0,1,0,1] ∧
    Direct196Overflow.BTenNineZeroFourHistory.OneZeroTenFourEarlierAt (t-4) n r4) := rfl

#print axioms Direct196Overflow.BTenNineZeroFourHistory.actual_ten_nine_zero_fourth_bound
#print axioms Direct196Overflow.BTenNineZeroFourHistory.previous_ten_nine_zero_four
#print axioms Direct196Overflow.BTenNineZeroFourHistory.previous_one_zero_ten_four
#print axioms Direct196Overflow.BTenNineZeroFourHistory.previous_sixteen_eight_four_zero
#print axioms Direct196Overflow.BTenNineZeroFourHistory.TenNineZeroFourEarlierAt
#print axioms Direct196Overflow.BTenNineZeroFourHistory.OneZeroTenFourEarlierAt
#print axioms Direct196Overflow.BTenNineZeroFourHistory.NongrowingLinkAt
#print axioms Direct196Overflow.BTenNineZeroFourHistory.SixteenEightFourZeroEarlierAt

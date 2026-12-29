import P196.Direct196Overflow.BSixteenSixteenReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail)
open Agent107.FoldedTransducer
open Direct196Overflow.BSixteenSixteenReturn
set_option autoImplicit false

#check (_root_.Direct196Overflow.BSixteenSixteenReturn.actual_seventeen_zero_zero_impossible :
  (t n : Nat) → (d : Nat → Nat) → 4≤n →
    Canonical (orbit 196 t) d n →
    wordPrefix (columnSum d n) 3=[17,0,0] → False)

#check (_root_.Direct196Overflow.BSixteenSixteenReturn.previous_eight_eight_zero_or_four :
  (t n v : Nat) → (d : Nat → Nat) → v<2 → 5≤n →
    Canonical (orbit 196 t) d n →
    wordPrefix (columnSum d n) 3=[8,8,4*v] →
    EightEightEarlierAt t n v d)

#check (_root_.Direct196Overflow.BSixteenSixteenReturn.previous_sixteen_sixteen_zero_or_nine :
  (t n v : Nat) → (d : Nat → Nat) → v<2 → 5≤n →
    Canonical (orbit 196 t) d n →
    wordPrefix (columnSum d n) 3=[16,16,9*v] →
    SixteenSixteenEarlierAt t n v d)

#check (_root_.Direct196Overflow.BSixteenSixteenReturn.EightEightEarlierAt : Nat → Nat → Nat → (Nat → Nat) → Prop)

example (t n v : Nat) (d : Nat → Nat) :
    _root_.Direct196Overflow.BSixteenSixteenReturn.EightEightEarlierAt t n v d =
  (v<2 ∧ Canonical (orbit 196 t) d n ∧
  wordPrefix (columnSum d n) 3=[8,8,4*v] ∧ 5≤n ∧ 3≤t ∧
  ∃ (r : Nat → Nat) (R : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    4≤R ∧ 2≤t-1 ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    ((carry (columnSum r R) R=0 ∧ R=n ∧
      wordPrefix (columnSum r R) 3=[4,4,2*v] ∧
      ∃ l c : Nat,l<2 ∧ c<2 ∧
        carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=0 ∧
        carry (columnSum r R) 2=0 ∧ carry (columnSum r R) (R-2)=0 ∧
        carry (columnSum r R) 3=0 ∧ carry (columnSum r R) (R-3)=0 ∧
        carry (columnSum r R) 4=l ∧ carry (columnSum r R) (R-4)=c ∧
        l=SevenColumn.carry (columnSum r R 3) 0 ∧
        SevenColumn.carry (columnSum r R 3) c=0 ∧
        columnSum d n 3=(columnSum r R 3)%10+(columnSum r R 3+c)%10 ∧
        actualState R (columnSum r R) 1=⟨0,0,0,-1,true⟩ ∧
        actualState R (columnSum r R) 2=⟨0,0,0,-1,true⟩ ∧
        actualState R (columnSum r R) 3=⟨0,0,0,-1,true⟩ ∧
        actualState R (columnSum r R) 4=⟨0,l,c,-1,true⟩ ∧
        NoOverflow [8,8,4*v,columnSum d n 3] (wordPrefix (columnSum r R) 4) 0 0) ∨
     (carry (columnSum r R) R=1 ∧ R+1=n ∧
      ∃ a b f l c : Nat,a<2 ∧ b<2 ∧ f<2 ∧ l<2 ∧ c<2 ∧
        wordPrefix (columnSum r R) 3=[17,9*a,4*v+9*b] ∧
        carry (columnSum r R) 1=1 ∧ carry (columnSum r R) (R-1)=a ∧
        carry (columnSum r R) 2=a ∧ carry (columnSum r R) (R-2)=b ∧
        carry (columnSum r R) 3=b ∧ carry (columnSum r R) (R-3)=f ∧
        carry (columnSum r R) 4=l ∧ carry (columnSum r R) (R-4)=c ∧
        SevenColumn.carry (9*a) b=a ∧
        SevenColumn.carry (4*v+9*b) f=b ∧
        (v=0 → a=1 ∧ b=1 ∧ f=1) ∧ (v=1 → a≤b) ∧
        l=SevenColumn.carry (columnSum r R 3) b ∧
        SevenColumn.carry (columnSum r R 3) c=f ∧
        columnSum d n 3=(columnSum r R 3+b)%10+(4*v+9*b+f)%10 ∧
        actualState R (columnSum r R) 1=⟨1,1,a,Int.ofNat (7+a),true⟩ ∧
        actualState R (columnSum r R) 2=⟨1,a,b,Int.ofNat ((9*a+b)%10),true⟩ ∧
        actualState R (columnSum r R) 3=⟨1,b,f,Int.ofNat ((4*v+9*b+f)%10),true⟩ ∧
        actualState R (columnSum r R) 4=
          ⟨1,l,c,Int.ofNat ((columnSum r R 3+c)%10),true⟩ ∧
        OverflowTail [8,4*v,columnSum d n 3]
          (segment (columnSum r R) 1 3) 17 1 1 ∧
        (v=1 → 5≤R) ∧
        (R=4 → v=0 ∧ a=1 ∧ b=1 ∧ f=1 ∧ columnSum r R 3=17) ∧
        (R=5 → v=1 ∧ a=0 ∧ b=0 ∧ f=0 ∧ columnSum r R 3=0)))) := rfl

#check (_root_.Direct196Overflow.BSixteenSixteenReturn.SixteenSixteenEarlierAt : Nat → Nat → Nat → (Nat → Nat) → Prop)

example (t n v : Nat) (d : Nat → Nat) :
    _root_.Direct196Overflow.BSixteenSixteenReturn.SixteenSixteenEarlierAt t n v d =
  (v<2 ∧ Canonical (orbit 196 t) d n ∧
  wordPrefix (columnSum d n) 3=[16,16,9*v] ∧ 5≤n ∧ 4≤t ∧
  (v=1 → 6≤n) ∧ ∃ (r : Nat → Nat) (R l c : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    5≤R ∧ 3≤t-1 ∧ R=n ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=0 ∧
    wordPrefix (columnSum r R) 3=[8,8,4*v] ∧ l<2 ∧ c<2 ∧
    carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=0 ∧
    carry (columnSum r R) 2=0 ∧ carry (columnSum r R) (R-2)=0 ∧
    carry (columnSum r R) 3=0 ∧ carry (columnSum r R) (R-3)=v ∧
    carry (columnSum r R) 4=l ∧ carry (columnSum r R) (R-4)=c ∧
    l=SevenColumn.carry (columnSum r R 3) 0 ∧
    SevenColumn.carry (columnSum r R 3) c=v ∧
    columnSum d n 3=(columnSum r R 3)%10+(columnSum r R 3+c)%10 ∧
    actualState R (columnSum r R) 1=⟨0,0,0,-1,true⟩ ∧
    actualState R (columnSum r R) 2=⟨0,0,0,-1,true⟩ ∧
    actualState R (columnSum r R) 3=⟨0,0,v,-1,true⟩ ∧
    actualState R (columnSum r R) 4=⟨0,l,c,-1,true⟩ ∧
    NoOverflow [16,16,9*v,columnSum d n 3] (wordPrefix (columnSum r R) 4) 0 0 ∧
    EightEightEarlierAt (t-1) R v r) := rfl

#print axioms Direct196Overflow.BSixteenSixteenReturn.actual_seventeen_zero_zero_impossible
#print axioms Direct196Overflow.BSixteenSixteenReturn.previous_eight_eight_zero_or_four
#print axioms Direct196Overflow.BSixteenSixteenReturn.previous_sixteen_sixteen_zero_or_nine
#print axioms Direct196Overflow.BSixteenSixteenReturn.EightEightEarlierAt
#print axioms Direct196Overflow.BSixteenSixteenReturn.SixteenSixteenEarlierAt

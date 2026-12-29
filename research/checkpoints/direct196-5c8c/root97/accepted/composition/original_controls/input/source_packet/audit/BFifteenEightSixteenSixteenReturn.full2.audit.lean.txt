import P196.Direct196Overflow.BFifteenEightSixteenSixteenReturn

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail)
open Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

#check (_root_.Direct196Overflow.BFifteenEightSixteenSixteenReturn.strengthen_same_fifteen_eight_family :
  (t n a j : Nat) → (d : Nat → Nat) →
  _root_.Direct196Overflow.BFifteenEightFamilyReturn.FifteenEightFamilyEarlierAt t n a j d →
  _root_.Direct196Overflow.BFifteenEightSixteenSixteenReturn.FifteenEightSixteenSixteenAt t n a j d)

#check (_root_.Direct196Overflow.BFifteenEightSixteenSixteenReturn.previous_fifteen_eight_sixteen_sixteen :
  (t n a j : Nat) → (d : Nat → Nat) → a<2 → j<2 → 5≤n →
  Canonical (orbit 196 t) d n →
  wordPrefix (columnSum d n) 3=[15,8+9*a,6+9*j] →
  _root_.Direct196Overflow.BFifteenEightSixteenSixteenReturn.FifteenEightSixteenSixteenAt t n a j d)

#check (_root_.Direct196Overflow.BFifteenEightSixteenSixteenReturn.SevenFourteenSevenSixteenAt :
  Nat → Nat → (Nat → Nat) → Prop)

example (t n : Nat) (d : Nat → Nat) :
    _root_.Direct196Overflow.BFifteenEightSixteenSixteenReturn.SevenFourteenSevenSixteenAt t n d =
  ((Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 3=[7,14,7] ∧
  6≤n ∧ 4≤t ∧ ∃ (r__2 : Nat → Nat) (R__2 u__2 v__2 w__2 l__2 c__2 : Nat),
    Canonical (orbit 196 (t-1)) r__2 R__2 ∧ Admissible R__2 (columnSum r__2 R__2) ∧
    5≤R__2 ∧ 3≤t-1 ∧ R__2+1=n ∧ nextWidth (columnSum r__2 R__2) R__2=n ∧
    (∀ i,i<n → nextColumns (columnSum r__2 R__2) R__2 i=columnSum d n i) ∧
    carry (columnSum r__2 R__2) R__2=1 ∧
    u__2<2 ∧ v__2<2 ∧ w__2<2 ∧ l__2<2 ∧ c__2<2 ∧ v__2≤u__2 ∧ v__2≤w__2 ∧
    wordPrefix (columnSum r__2 R__2) 3=[16,7+9*u__2,9*v__2] ∧
    carry (columnSum r__2 R__2) 1=1 ∧ carry (columnSum r__2 R__2) (R__2-1)=u__2 ∧
    carry (columnSum r__2 R__2) 2=u__2 ∧ carry (columnSum r__2 R__2) (R__2-2)=v__2 ∧
    carry (columnSum r__2 R__2) 3=v__2 ∧ carry (columnSum r__2 R__2) (R__2-3)=w__2 ∧
    carry (columnSum r__2 R__2) 4=l__2 ∧ carry (columnSum r__2 R__2) (R__2-4)=c__2 ∧
    SevenColumn.carry (9*v__2) w__2=v__2 ∧
    l__2=SevenColumn.carry (columnSum r__2 R__2 3) v__2 ∧
    SevenColumn.carry (columnSum r__2 R__2 3) c__2=w__2 ∧
    columnSum d n 3=(columnSum r__2 R__2 3+v__2)%10+(9*v__2+w__2)%10 ∧
    actualState R__2 (columnSum r__2 R__2) 1=⟨1,1,u__2,Int.ofNat (6+u__2),true⟩ ∧
    actualState R__2 (columnSum r__2 R__2) 2=⟨1,u__2,v__2,Int.ofNat ((7+9*u__2+v__2)%10),true⟩ ∧
    actualState R__2 (columnSum r__2 R__2) 3=⟨1,v__2,w__2,Int.ofNat ((9*v__2+w__2)%10),true⟩ ∧
    actualState R__2 (columnSum r__2 R__2) 4=
      ⟨1,l__2,c__2,Int.ofNat ((columnSum r__2 R__2 3+c__2)%10),true⟩ ∧
    OverflowTail [14,7,columnSum d n 3] (segment (columnSum r__2 R__2) 1 3) 16 1 1 ∧
    (R__2=5 → v__2=0 ∧ w__2=u__2 ∧ columnSum r__2 R__2 3=7+9*u__2) ∧
    (R__2=6 → w__2=v__2 ∧ columnSum r__2 R__2 3=9*v__2)) ∧ 5≤t ∧
  ∃ (r__1 : Nat → Nat) (R__1 u__1 v__1 w__1 l__1 c__1 : Nat),
    (Canonical (orbit 196 (t-1)) r__1 R__1 ∧ Admissible R__1 (columnSum r__1 R__1) ∧
    5≤R__1 ∧ 3≤t-1 ∧ R__1+1=n ∧ nextWidth (columnSum r__1 R__1) R__1=n ∧
    (∀ i,i<n → nextColumns (columnSum r__1 R__1) R__1 i=columnSum d n i) ∧
    carry (columnSum r__1 R__1) R__1=1 ∧
    u__1<2 ∧ v__1<2 ∧ w__1<2 ∧ l__1<2 ∧ c__1<2 ∧ v__1≤u__1 ∧ v__1≤w__1 ∧
    wordPrefix (columnSum r__1 R__1) 3=[16,7+9*u__1,9*v__1] ∧
    carry (columnSum r__1 R__1) 1=1 ∧ carry (columnSum r__1 R__1) (R__1-1)=u__1 ∧
    carry (columnSum r__1 R__1) 2=u__1 ∧ carry (columnSum r__1 R__1) (R__1-2)=v__1 ∧
    carry (columnSum r__1 R__1) 3=v__1 ∧ carry (columnSum r__1 R__1) (R__1-3)=w__1 ∧
    carry (columnSum r__1 R__1) 4=l__1 ∧ carry (columnSum r__1 R__1) (R__1-4)=c__1 ∧
    SevenColumn.carry (9*v__1) w__1=v__1 ∧
    l__1=SevenColumn.carry (columnSum r__1 R__1 3) v__1 ∧
    SevenColumn.carry (columnSum r__1 R__1 3) c__1=w__1 ∧
    columnSum d n 3=(columnSum r__1 R__1 3+v__1)%10+(9*v__1+w__1)%10 ∧
    actualState R__1 (columnSum r__1 R__1) 1=⟨1,1,u__1,Int.ofNat (6+u__1),true⟩ ∧
    actualState R__1 (columnSum r__1 R__1) 2=⟨1,u__1,v__1,Int.ofNat ((7+9*u__1+v__1)%10),true⟩ ∧
    actualState R__1 (columnSum r__1 R__1) 3=⟨1,v__1,w__1,Int.ofNat ((9*v__1+w__1)%10),true⟩ ∧
    actualState R__1 (columnSum r__1 R__1) 4=
      ⟨1,l__1,c__1,Int.ofNat ((columnSum r__1 R__1 3+c__1)%10),true⟩ ∧
    OverflowTail [14,7,columnSum d n 3] (segment (columnSum r__1 R__1) 1 3) 16 1 1 ∧
    (R__1=5 → v__1=0 ∧ w__1=u__1 ∧ columnSum r__1 R__1 3=7+9*u__1) ∧
    (R__1=6 → w__1=v__1 ∧ columnSum r__1 R__1 3=9*v__1)) ∧
    u__1=1 ∧ (v__1<2 ∧ Canonical (orbit 196 (t-1)) r__1 R__1 ∧
  wordPrefix (columnSum r__1 R__1) 3=[16,16,9*v__1] ∧ 5≤R__1 ∧ 4≤(t-1) ∧
  (v__1=1 → 6≤R__1) ∧ ∃ (r__3 : Nat → Nat) (R__3 l__3 c__3 : Nat),
    Canonical (orbit 196 ((t-1)-1)) r__3 R__3 ∧ Admissible R__3 (columnSum r__3 R__3) ∧
    5≤R__3 ∧ 3≤(t-1)-1 ∧ R__3=R__1 ∧ nextWidth (columnSum r__3 R__3) R__3=R__1 ∧
    (∀ i,i<R__1 → nextColumns (columnSum r__3 R__3) R__3 i=columnSum r__1 R__1 i) ∧
    carry (columnSum r__3 R__3) R__3=0 ∧
    wordPrefix (columnSum r__3 R__3) 3=[8,8,4*v__1] ∧ l__3<2 ∧ c__3<2 ∧
    carry (columnSum r__3 R__3) 1=0 ∧ carry (columnSum r__3 R__3) (R__3-1)=0 ∧
    carry (columnSum r__3 R__3) 2=0 ∧ carry (columnSum r__3 R__3) (R__3-2)=0 ∧
    carry (columnSum r__3 R__3) 3=0 ∧ carry (columnSum r__3 R__3) (R__3-3)=v__1 ∧
    carry (columnSum r__3 R__3) 4=l__3 ∧ carry (columnSum r__3 R__3) (R__3-4)=c__3 ∧
    l__3=SevenColumn.carry (columnSum r__3 R__3 3) 0 ∧
    SevenColumn.carry (columnSum r__3 R__3 3) c__3=v__1 ∧
    columnSum r__1 R__1 3=(columnSum r__3 R__3 3)%10+(columnSum r__3 R__3 3+c__3)%10 ∧
    actualState R__3 (columnSum r__3 R__3) 1=⟨0,0,0,-1,true⟩ ∧
    actualState R__3 (columnSum r__3 R__3) 2=⟨0,0,0,-1,true⟩ ∧
    actualState R__3 (columnSum r__3 R__3) 3=⟨0,0,v__1,-1,true⟩ ∧
    actualState R__3 (columnSum r__3 R__3) 4=⟨0,l__3,c__3,-1,true⟩ ∧
    NoOverflow [16,16,9*v__1,columnSum r__1 R__1 3] (wordPrefix (columnSum r__3 R__3) 4) 0 0 ∧
    (v__1<2 ∧ Canonical (orbit 196 ((t-1)-1)) r__3 R__3 ∧
  wordPrefix (columnSum r__3 R__3) 3=[8,8,4*v__1] ∧ 5≤R__3 ∧ 3≤((t-1)-1) ∧
  ∃ (r__4 : Nat → Nat) (R__4 : Nat),
    Canonical (orbit 196 (((t-1)-1)-1)) r__4 R__4 ∧ Admissible R__4 (columnSum r__4 R__4) ∧
    4≤R__4 ∧ 2≤((t-1)-1)-1 ∧ nextWidth (columnSum r__4 R__4) R__4=R__3 ∧
    (∀ i,i<R__3 → nextColumns (columnSum r__4 R__4) R__4 i=columnSum r__3 R__3 i) ∧
    ((carry (columnSum r__4 R__4) R__4=0 ∧ R__4=R__3 ∧
      wordPrefix (columnSum r__4 R__4) 3=[4,4,2*v__1] ∧
      ∃ l__4 c__4 : Nat,l__4<2 ∧ c__4<2 ∧
        carry (columnSum r__4 R__4) 1=0 ∧ carry (columnSum r__4 R__4) (R__4-1)=0 ∧
        carry (columnSum r__4 R__4) 2=0 ∧ carry (columnSum r__4 R__4) (R__4-2)=0 ∧
        carry (columnSum r__4 R__4) 3=0 ∧ carry (columnSum r__4 R__4) (R__4-3)=0 ∧
        carry (columnSum r__4 R__4) 4=l__4 ∧ carry (columnSum r__4 R__4) (R__4-4)=c__4 ∧
        l__4=SevenColumn.carry (columnSum r__4 R__4 3) 0 ∧
        SevenColumn.carry (columnSum r__4 R__4 3) c__4=0 ∧
        columnSum r__3 R__3 3=(columnSum r__4 R__4 3)%10+(columnSum r__4 R__4 3+c__4)%10 ∧
        actualState R__4 (columnSum r__4 R__4) 1=⟨0,0,0,-1,true⟩ ∧
        actualState R__4 (columnSum r__4 R__4) 2=⟨0,0,0,-1,true⟩ ∧
        actualState R__4 (columnSum r__4 R__4) 3=⟨0,0,0,-1,true⟩ ∧
        actualState R__4 (columnSum r__4 R__4) 4=⟨0,l__4,c__4,-1,true⟩ ∧
        NoOverflow [8,8,4*v__1,columnSum r__3 R__3 3] (wordPrefix (columnSum r__4 R__4) 4) 0 0) ∨
     (carry (columnSum r__4 R__4) R__4=1 ∧ R__4+1=R__3 ∧
      ∃ a__4 b__4 f__4 l__4 c__4 : Nat,a__4<2 ∧ b__4<2 ∧ f__4<2 ∧ l__4<2 ∧ c__4<2 ∧
        wordPrefix (columnSum r__4 R__4) 3=[17,9*a__4,4*v__1+9*b__4] ∧
        carry (columnSum r__4 R__4) 1=1 ∧ carry (columnSum r__4 R__4) (R__4-1)=a__4 ∧
        carry (columnSum r__4 R__4) 2=a__4 ∧ carry (columnSum r__4 R__4) (R__4-2)=b__4 ∧
        carry (columnSum r__4 R__4) 3=b__4 ∧ carry (columnSum r__4 R__4) (R__4-3)=f__4 ∧
        carry (columnSum r__4 R__4) 4=l__4 ∧ carry (columnSum r__4 R__4) (R__4-4)=c__4 ∧
        SevenColumn.carry (9*a__4) b__4=a__4 ∧
        SevenColumn.carry (4*v__1+9*b__4) f__4=b__4 ∧
        (v__1=0 → a__4=1 ∧ b__4=1 ∧ f__4=1) ∧ (v__1=1 → a__4≤b__4) ∧
        l__4=SevenColumn.carry (columnSum r__4 R__4 3) b__4 ∧
        SevenColumn.carry (columnSum r__4 R__4 3) c__4=f__4 ∧
        columnSum r__3 R__3 3=(columnSum r__4 R__4 3+b__4)%10+(4*v__1+9*b__4+f__4)%10 ∧
        actualState R__4 (columnSum r__4 R__4) 1=⟨1,1,a__4,Int.ofNat (7+a__4),true⟩ ∧
        actualState R__4 (columnSum r__4 R__4) 2=⟨1,a__4,b__4,Int.ofNat ((9*a__4+b__4)%10),true⟩ ∧
        actualState R__4 (columnSum r__4 R__4) 3=⟨1,b__4,f__4,Int.ofNat ((4*v__1+9*b__4+f__4)%10),true⟩ ∧
        actualState R__4 (columnSum r__4 R__4) 4=
          ⟨1,l__4,c__4,Int.ofNat ((columnSum r__4 R__4 3+c__4)%10),true⟩ ∧
        OverflowTail [8,4*v__1,columnSum r__3 R__3 3]
          (segment (columnSum r__4 R__4) 1 3) 17 1 1 ∧
        (v__1=1 → 5≤R__4) ∧
        (R__4=4 → v__1=0 ∧ a__4=1 ∧ b__4=1 ∧ f__4=1 ∧ columnSum r__4 R__4 3=17) ∧
        (R__4=5 → v__1=1 ∧ a__4=0 ∧ b__4=0 ∧ f__4=0 ∧ columnSum r__4 R__4 3=0))))) ∧ (v__1=1 → 7≤n)) := rfl

#check (_root_.Direct196Overflow.BFifteenEightSixteenSixteenReturn.FifteenEightSixteenSixteenAt :
  Nat → Nat → Nat → Nat → (Nat → Nat) → Prop)

example (t n a j : Nat) (d : Nat → Nat) :
    _root_.Direct196Overflow.BFifteenEightSixteenSixteenReturn.FifteenEightSixteenSixteenAt t n a j d =
  ((a<2 ∧ j<2 ∧ Canonical (orbit 196 t) d n ∧
  wordPrefix (columnSum d n) 3=[15,8+9*a,6+9*j] ∧
  a=0 ∧ j=1 ∧ 6≤n ∧ 5≤t ∧ ∃ (r__2 : Nat → Nat) (R__2 l__2 c__2 : Nat),
    Canonical (orbit 196 (t-1)) r__2 R__2 ∧ Admissible R__2 (columnSum r__2 R__2) ∧
    6≤R__2 ∧ 4≤t-1 ∧ R__2=n ∧ nextWidth (columnSum r__2 R__2) R__2=n ∧
    (∀ i,i<n → nextColumns (columnSum r__2 R__2) R__2 i=columnSum d n i) ∧
    carry (columnSum r__2 R__2) R__2=0 ∧
    wordPrefix (columnSum r__2 R__2) 3=[7,14,7] ∧ l__2<2 ∧ c__2<2 ∧
    carry (columnSum r__2 R__2) 1=0 ∧ carry (columnSum r__2 R__2) (R__2-1)=1 ∧
    carry (columnSum r__2 R__2) 2=1 ∧ carry (columnSum r__2 R__2) (R__2-2)=0 ∧
    carry (columnSum r__2 R__2) 3=0 ∧ carry (columnSum r__2 R__2) (R__2-3)=0 ∧
    carry (columnSum r__2 R__2) 4=l__2 ∧ carry (columnSum r__2 R__2) (R__2-4)=c__2 ∧
    l__2=SevenColumn.carry (columnSum r__2 R__2 3) 0 ∧
    SevenColumn.carry (columnSum r__2 R__2 3) c__2=0 ∧
    columnSum d n 3=(columnSum r__2 R__2 3)%10+(columnSum r__2 R__2 3+c__2)%10 ∧
    actualState R__2 (columnSum r__2 R__2) 1=⟨0,0,1,-1,true⟩ ∧
    actualState R__2 (columnSum r__2 R__2) 2=⟨0,1,0,-1,true⟩ ∧
    actualState R__2 (columnSum r__2 R__2) 3=⟨0,0,0,-1,true⟩ ∧
    actualState R__2 (columnSum r__2 R__2) 4=⟨0,l__2,c__2,-1,true⟩ ∧
    NoOverflow [15,8,15,columnSum d n 3] (wordPrefix (columnSum r__2 R__2) 4) 0 0 ∧
    (Canonical (orbit 196 (t-1)) r__2 R__2 ∧ wordPrefix (columnSum r__2 R__2) 3=[7,14,7] ∧
  6≤R__2 ∧ 4≤(t-1) ∧ ∃ (r__3 : Nat → Nat) (R__3 u__3 v__3 w__3 l__3 c__3 : Nat),
    Canonical (orbit 196 ((t-1)-1)) r__3 R__3 ∧ Admissible R__3 (columnSum r__3 R__3) ∧
    5≤R__3 ∧ 3≤(t-1)-1 ∧ R__3+1=R__2 ∧ nextWidth (columnSum r__3 R__3) R__3=R__2 ∧
    (∀ i,i<R__2 → nextColumns (columnSum r__3 R__3) R__3 i=columnSum r__2 R__2 i) ∧
    carry (columnSum r__3 R__3) R__3=1 ∧
    u__3<2 ∧ v__3<2 ∧ w__3<2 ∧ l__3<2 ∧ c__3<2 ∧ v__3≤u__3 ∧ v__3≤w__3 ∧
    wordPrefix (columnSum r__3 R__3) 3=[16,7+9*u__3,9*v__3] ∧
    carry (columnSum r__3 R__3) 1=1 ∧ carry (columnSum r__3 R__3) (R__3-1)=u__3 ∧
    carry (columnSum r__3 R__3) 2=u__3 ∧ carry (columnSum r__3 R__3) (R__3-2)=v__3 ∧
    carry (columnSum r__3 R__3) 3=v__3 ∧ carry (columnSum r__3 R__3) (R__3-3)=w__3 ∧
    carry (columnSum r__3 R__3) 4=l__3 ∧ carry (columnSum r__3 R__3) (R__3-4)=c__3 ∧
    SevenColumn.carry (9*v__3) w__3=v__3 ∧
    l__3=SevenColumn.carry (columnSum r__3 R__3 3) v__3 ∧
    SevenColumn.carry (columnSum r__3 R__3 3) c__3=w__3 ∧
    columnSum r__2 R__2 3=(columnSum r__3 R__3 3+v__3)%10+(9*v__3+w__3)%10 ∧
    actualState R__3 (columnSum r__3 R__3) 1=⟨1,1,u__3,Int.ofNat (6+u__3),true⟩ ∧
    actualState R__3 (columnSum r__3 R__3) 2=⟨1,u__3,v__3,Int.ofNat ((7+9*u__3+v__3)%10),true⟩ ∧
    actualState R__3 (columnSum r__3 R__3) 3=⟨1,v__3,w__3,Int.ofNat ((9*v__3+w__3)%10),true⟩ ∧
    actualState R__3 (columnSum r__3 R__3) 4=
      ⟨1,l__3,c__3,Int.ofNat ((columnSum r__3 R__3 3+c__3)%10),true⟩ ∧
    OverflowTail [14,7,columnSum r__2 R__2 3] (segment (columnSum r__3 R__3) 1 3) 16 1 1 ∧
    (R__3=5 → v__3=0 ∧ w__3=u__3 ∧ columnSum r__3 R__3 3=7+9*u__3) ∧
    (R__3=6 → w__3=v__3 ∧ columnSum r__3 R__3 3=9*v__3))) ∧ 6≤t ∧
  ∃ (r__1 : Nat → Nat) (R__1 l__1 c__1 : Nat),
    (Canonical (orbit 196 (t-1)) r__1 R__1 ∧ Admissible R__1 (columnSum r__1 R__1) ∧
    6≤R__1 ∧ 4≤t-1 ∧ R__1=n ∧ nextWidth (columnSum r__1 R__1) R__1=n ∧
    (∀ i,i<n → nextColumns (columnSum r__1 R__1) R__1 i=columnSum d n i) ∧
    carry (columnSum r__1 R__1) R__1=0 ∧
    wordPrefix (columnSum r__1 R__1) 3=[7,14,7] ∧ l__1<2 ∧ c__1<2 ∧
    carry (columnSum r__1 R__1) 1=0 ∧ carry (columnSum r__1 R__1) (R__1-1)=1 ∧
    carry (columnSum r__1 R__1) 2=1 ∧ carry (columnSum r__1 R__1) (R__1-2)=0 ∧
    carry (columnSum r__1 R__1) 3=0 ∧ carry (columnSum r__1 R__1) (R__1-3)=0 ∧
    carry (columnSum r__1 R__1) 4=l__1 ∧ carry (columnSum r__1 R__1) (R__1-4)=c__1 ∧
    l__1=SevenColumn.carry (columnSum r__1 R__1 3) 0 ∧
    SevenColumn.carry (columnSum r__1 R__1 3) c__1=0 ∧
    columnSum d n 3=(columnSum r__1 R__1 3)%10+(columnSum r__1 R__1 3+c__1)%10 ∧
    actualState R__1 (columnSum r__1 R__1) 1=⟨0,0,1,-1,true⟩ ∧
    actualState R__1 (columnSum r__1 R__1) 2=⟨0,1,0,-1,true⟩ ∧
    actualState R__1 (columnSum r__1 R__1) 3=⟨0,0,0,-1,true⟩ ∧
    actualState R__1 (columnSum r__1 R__1) 4=⟨0,l__1,c__1,-1,true⟩ ∧
    NoOverflow [15,8,15,columnSum d n 3] (wordPrefix (columnSum r__1 R__1) 4) 0 0 ∧
    (Canonical (orbit 196 (t-1)) r__1 R__1 ∧ wordPrefix (columnSum r__1 R__1) 3=[7,14,7] ∧
  6≤R__1 ∧ 4≤(t-1) ∧ ∃ (r__4 : Nat → Nat) (R__4 u__4 v__4 w__4 l__4 c__4 : Nat),
    Canonical (orbit 196 ((t-1)-1)) r__4 R__4 ∧ Admissible R__4 (columnSum r__4 R__4) ∧
    5≤R__4 ∧ 3≤(t-1)-1 ∧ R__4+1=R__1 ∧ nextWidth (columnSum r__4 R__4) R__4=R__1 ∧
    (∀ i,i<R__1 → nextColumns (columnSum r__4 R__4) R__4 i=columnSum r__1 R__1 i) ∧
    carry (columnSum r__4 R__4) R__4=1 ∧
    u__4<2 ∧ v__4<2 ∧ w__4<2 ∧ l__4<2 ∧ c__4<2 ∧ v__4≤u__4 ∧ v__4≤w__4 ∧
    wordPrefix (columnSum r__4 R__4) 3=[16,7+9*u__4,9*v__4] ∧
    carry (columnSum r__4 R__4) 1=1 ∧ carry (columnSum r__4 R__4) (R__4-1)=u__4 ∧
    carry (columnSum r__4 R__4) 2=u__4 ∧ carry (columnSum r__4 R__4) (R__4-2)=v__4 ∧
    carry (columnSum r__4 R__4) 3=v__4 ∧ carry (columnSum r__4 R__4) (R__4-3)=w__4 ∧
    carry (columnSum r__4 R__4) 4=l__4 ∧ carry (columnSum r__4 R__4) (R__4-4)=c__4 ∧
    SevenColumn.carry (9*v__4) w__4=v__4 ∧
    l__4=SevenColumn.carry (columnSum r__4 R__4 3) v__4 ∧
    SevenColumn.carry (columnSum r__4 R__4 3) c__4=w__4 ∧
    columnSum r__1 R__1 3=(columnSum r__4 R__4 3+v__4)%10+(9*v__4+w__4)%10 ∧
    actualState R__4 (columnSum r__4 R__4) 1=⟨1,1,u__4,Int.ofNat (6+u__4),true⟩ ∧
    actualState R__4 (columnSum r__4 R__4) 2=⟨1,u__4,v__4,Int.ofNat ((7+9*u__4+v__4)%10),true⟩ ∧
    actualState R__4 (columnSum r__4 R__4) 3=⟨1,v__4,w__4,Int.ofNat ((9*v__4+w__4)%10),true⟩ ∧
    actualState R__4 (columnSum r__4 R__4) 4=
      ⟨1,l__4,c__4,Int.ofNat ((columnSum r__4 R__4 3+c__4)%10),true⟩ ∧
    OverflowTail [14,7,columnSum r__1 R__1 3] (segment (columnSum r__4 R__4) 1 3) 16 1 1 ∧
    (R__4=5 → v__4=0 ∧ w__4=u__4 ∧ columnSum r__4 R__4 3=7+9*u__4) ∧
    (R__4=6 → w__4=v__4 ∧ columnSum r__4 R__4 3=9*v__4))) ∧
    ((Canonical (orbit 196 (t-1)) r__1 R__1 ∧ wordPrefix (columnSum r__1 R__1) 3=[7,14,7] ∧
  6≤R__1 ∧ 4≤(t-1) ∧ ∃ (r__6 : Nat → Nat) (R__6 u__6 v__6 w__6 l__6 c__6 : Nat),
    Canonical (orbit 196 ((t-1)-1)) r__6 R__6 ∧ Admissible R__6 (columnSum r__6 R__6) ∧
    5≤R__6 ∧ 3≤(t-1)-1 ∧ R__6+1=R__1 ∧ nextWidth (columnSum r__6 R__6) R__6=R__1 ∧
    (∀ i,i<R__1 → nextColumns (columnSum r__6 R__6) R__6 i=columnSum r__1 R__1 i) ∧
    carry (columnSum r__6 R__6) R__6=1 ∧
    u__6<2 ∧ v__6<2 ∧ w__6<2 ∧ l__6<2 ∧ c__6<2 ∧ v__6≤u__6 ∧ v__6≤w__6 ∧
    wordPrefix (columnSum r__6 R__6) 3=[16,7+9*u__6,9*v__6] ∧
    carry (columnSum r__6 R__6) 1=1 ∧ carry (columnSum r__6 R__6) (R__6-1)=u__6 ∧
    carry (columnSum r__6 R__6) 2=u__6 ∧ carry (columnSum r__6 R__6) (R__6-2)=v__6 ∧
    carry (columnSum r__6 R__6) 3=v__6 ∧ carry (columnSum r__6 R__6) (R__6-3)=w__6 ∧
    carry (columnSum r__6 R__6) 4=l__6 ∧ carry (columnSum r__6 R__6) (R__6-4)=c__6 ∧
    SevenColumn.carry (9*v__6) w__6=v__6 ∧
    l__6=SevenColumn.carry (columnSum r__6 R__6 3) v__6 ∧
    SevenColumn.carry (columnSum r__6 R__6 3) c__6=w__6 ∧
    columnSum r__1 R__1 3=(columnSum r__6 R__6 3+v__6)%10+(9*v__6+w__6)%10 ∧
    actualState R__6 (columnSum r__6 R__6) 1=⟨1,1,u__6,Int.ofNat (6+u__6),true⟩ ∧
    actualState R__6 (columnSum r__6 R__6) 2=⟨1,u__6,v__6,Int.ofNat ((7+9*u__6+v__6)%10),true⟩ ∧
    actualState R__6 (columnSum r__6 R__6) 3=⟨1,v__6,w__6,Int.ofNat ((9*v__6+w__6)%10),true⟩ ∧
    actualState R__6 (columnSum r__6 R__6) 4=
      ⟨1,l__6,c__6,Int.ofNat ((columnSum r__6 R__6 3+c__6)%10),true⟩ ∧
    OverflowTail [14,7,columnSum r__1 R__1 3] (segment (columnSum r__6 R__6) 1 3) 16 1 1 ∧
    (R__6=5 → v__6=0 ∧ w__6=u__6 ∧ columnSum r__6 R__6 3=7+9*u__6) ∧
    (R__6=6 → w__6=v__6 ∧ columnSum r__6 R__6 3=9*v__6)) ∧ 5≤(t-1) ∧
  ∃ (r__5 : Nat → Nat) (R__5 u__5 v__5 w__5 l__5 c__5 : Nat),
    (Canonical (orbit 196 ((t-1)-1)) r__5 R__5 ∧ Admissible R__5 (columnSum r__5 R__5) ∧
    5≤R__5 ∧ 3≤(t-1)-1 ∧ R__5+1=R__1 ∧ nextWidth (columnSum r__5 R__5) R__5=R__1 ∧
    (∀ i,i<R__1 → nextColumns (columnSum r__5 R__5) R__5 i=columnSum r__1 R__1 i) ∧
    carry (columnSum r__5 R__5) R__5=1 ∧
    u__5<2 ∧ v__5<2 ∧ w__5<2 ∧ l__5<2 ∧ c__5<2 ∧ v__5≤u__5 ∧ v__5≤w__5 ∧
    wordPrefix (columnSum r__5 R__5) 3=[16,7+9*u__5,9*v__5] ∧
    carry (columnSum r__5 R__5) 1=1 ∧ carry (columnSum r__5 R__5) (R__5-1)=u__5 ∧
    carry (columnSum r__5 R__5) 2=u__5 ∧ carry (columnSum r__5 R__5) (R__5-2)=v__5 ∧
    carry (columnSum r__5 R__5) 3=v__5 ∧ carry (columnSum r__5 R__5) (R__5-3)=w__5 ∧
    carry (columnSum r__5 R__5) 4=l__5 ∧ carry (columnSum r__5 R__5) (R__5-4)=c__5 ∧
    SevenColumn.carry (9*v__5) w__5=v__5 ∧
    l__5=SevenColumn.carry (columnSum r__5 R__5 3) v__5 ∧
    SevenColumn.carry (columnSum r__5 R__5 3) c__5=w__5 ∧
    columnSum r__1 R__1 3=(columnSum r__5 R__5 3+v__5)%10+(9*v__5+w__5)%10 ∧
    actualState R__5 (columnSum r__5 R__5) 1=⟨1,1,u__5,Int.ofNat (6+u__5),true⟩ ∧
    actualState R__5 (columnSum r__5 R__5) 2=⟨1,u__5,v__5,Int.ofNat ((7+9*u__5+v__5)%10),true⟩ ∧
    actualState R__5 (columnSum r__5 R__5) 3=⟨1,v__5,w__5,Int.ofNat ((9*v__5+w__5)%10),true⟩ ∧
    actualState R__5 (columnSum r__5 R__5) 4=
      ⟨1,l__5,c__5,Int.ofNat ((columnSum r__5 R__5 3+c__5)%10),true⟩ ∧
    OverflowTail [14,7,columnSum r__1 R__1 3] (segment (columnSum r__5 R__5) 1 3) 16 1 1 ∧
    (R__5=5 → v__5=0 ∧ w__5=u__5 ∧ columnSum r__5 R__5 3=7+9*u__5) ∧
    (R__5=6 → w__5=v__5 ∧ columnSum r__5 R__5 3=9*v__5)) ∧
    u__5=1 ∧ (v__5<2 ∧ Canonical (orbit 196 ((t-1)-1)) r__5 R__5 ∧
  wordPrefix (columnSum r__5 R__5) 3=[16,16,9*v__5] ∧ 5≤R__5 ∧ 4≤((t-1)-1) ∧
  (v__5=1 → 6≤R__5) ∧ ∃ (r__7 : Nat → Nat) (R__7 l__7 c__7 : Nat),
    Canonical (orbit 196 (((t-1)-1)-1)) r__7 R__7 ∧ Admissible R__7 (columnSum r__7 R__7) ∧
    5≤R__7 ∧ 3≤((t-1)-1)-1 ∧ R__7=R__5 ∧ nextWidth (columnSum r__7 R__7) R__7=R__5 ∧
    (∀ i,i<R__5 → nextColumns (columnSum r__7 R__7) R__7 i=columnSum r__5 R__5 i) ∧
    carry (columnSum r__7 R__7) R__7=0 ∧
    wordPrefix (columnSum r__7 R__7) 3=[8,8,4*v__5] ∧ l__7<2 ∧ c__7<2 ∧
    carry (columnSum r__7 R__7) 1=0 ∧ carry (columnSum r__7 R__7) (R__7-1)=0 ∧
    carry (columnSum r__7 R__7) 2=0 ∧ carry (columnSum r__7 R__7) (R__7-2)=0 ∧
    carry (columnSum r__7 R__7) 3=0 ∧ carry (columnSum r__7 R__7) (R__7-3)=v__5 ∧
    carry (columnSum r__7 R__7) 4=l__7 ∧ carry (columnSum r__7 R__7) (R__7-4)=c__7 ∧
    l__7=SevenColumn.carry (columnSum r__7 R__7 3) 0 ∧
    SevenColumn.carry (columnSum r__7 R__7 3) c__7=v__5 ∧
    columnSum r__5 R__5 3=(columnSum r__7 R__7 3)%10+(columnSum r__7 R__7 3+c__7)%10 ∧
    actualState R__7 (columnSum r__7 R__7) 1=⟨0,0,0,-1,true⟩ ∧
    actualState R__7 (columnSum r__7 R__7) 2=⟨0,0,0,-1,true⟩ ∧
    actualState R__7 (columnSum r__7 R__7) 3=⟨0,0,v__5,-1,true⟩ ∧
    actualState R__7 (columnSum r__7 R__7) 4=⟨0,l__7,c__7,-1,true⟩ ∧
    NoOverflow [16,16,9*v__5,columnSum r__5 R__5 3] (wordPrefix (columnSum r__7 R__7) 4) 0 0 ∧
    (v__5<2 ∧ Canonical (orbit 196 (((t-1)-1)-1)) r__7 R__7 ∧
  wordPrefix (columnSum r__7 R__7) 3=[8,8,4*v__5] ∧ 5≤R__7 ∧ 3≤(((t-1)-1)-1) ∧
  ∃ (r__8 : Nat → Nat) (R__8 : Nat),
    Canonical (orbit 196 ((((t-1)-1)-1)-1)) r__8 R__8 ∧ Admissible R__8 (columnSum r__8 R__8) ∧
    4≤R__8 ∧ 2≤(((t-1)-1)-1)-1 ∧ nextWidth (columnSum r__8 R__8) R__8=R__7 ∧
    (∀ i,i<R__7 → nextColumns (columnSum r__8 R__8) R__8 i=columnSum r__7 R__7 i) ∧
    ((carry (columnSum r__8 R__8) R__8=0 ∧ R__8=R__7 ∧
      wordPrefix (columnSum r__8 R__8) 3=[4,4,2*v__5] ∧
      ∃ l__8 c__8 : Nat,l__8<2 ∧ c__8<2 ∧
        carry (columnSum r__8 R__8) 1=0 ∧ carry (columnSum r__8 R__8) (R__8-1)=0 ∧
        carry (columnSum r__8 R__8) 2=0 ∧ carry (columnSum r__8 R__8) (R__8-2)=0 ∧
        carry (columnSum r__8 R__8) 3=0 ∧ carry (columnSum r__8 R__8) (R__8-3)=0 ∧
        carry (columnSum r__8 R__8) 4=l__8 ∧ carry (columnSum r__8 R__8) (R__8-4)=c__8 ∧
        l__8=SevenColumn.carry (columnSum r__8 R__8 3) 0 ∧
        SevenColumn.carry (columnSum r__8 R__8 3) c__8=0 ∧
        columnSum r__7 R__7 3=(columnSum r__8 R__8 3)%10+(columnSum r__8 R__8 3+c__8)%10 ∧
        actualState R__8 (columnSum r__8 R__8) 1=⟨0,0,0,-1,true⟩ ∧
        actualState R__8 (columnSum r__8 R__8) 2=⟨0,0,0,-1,true⟩ ∧
        actualState R__8 (columnSum r__8 R__8) 3=⟨0,0,0,-1,true⟩ ∧
        actualState R__8 (columnSum r__8 R__8) 4=⟨0,l__8,c__8,-1,true⟩ ∧
        NoOverflow [8,8,4*v__5,columnSum r__7 R__7 3] (wordPrefix (columnSum r__8 R__8) 4) 0 0) ∨
     (carry (columnSum r__8 R__8) R__8=1 ∧ R__8+1=R__7 ∧
      ∃ a__8 b__8 f__8 l__8 c__8 : Nat,a__8<2 ∧ b__8<2 ∧ f__8<2 ∧ l__8<2 ∧ c__8<2 ∧
        wordPrefix (columnSum r__8 R__8) 3=[17,9*a__8,4*v__5+9*b__8] ∧
        carry (columnSum r__8 R__8) 1=1 ∧ carry (columnSum r__8 R__8) (R__8-1)=a__8 ∧
        carry (columnSum r__8 R__8) 2=a__8 ∧ carry (columnSum r__8 R__8) (R__8-2)=b__8 ∧
        carry (columnSum r__8 R__8) 3=b__8 ∧ carry (columnSum r__8 R__8) (R__8-3)=f__8 ∧
        carry (columnSum r__8 R__8) 4=l__8 ∧ carry (columnSum r__8 R__8) (R__8-4)=c__8 ∧
        SevenColumn.carry (9*a__8) b__8=a__8 ∧
        SevenColumn.carry (4*v__5+9*b__8) f__8=b__8 ∧
        (v__5=0 → a__8=1 ∧ b__8=1 ∧ f__8=1) ∧ (v__5=1 → a__8≤b__8) ∧
        l__8=SevenColumn.carry (columnSum r__8 R__8 3) b__8 ∧
        SevenColumn.carry (columnSum r__8 R__8 3) c__8=f__8 ∧
        columnSum r__7 R__7 3=(columnSum r__8 R__8 3+b__8)%10+(4*v__5+9*b__8+f__8)%10 ∧
        actualState R__8 (columnSum r__8 R__8) 1=⟨1,1,a__8,Int.ofNat (7+a__8),true⟩ ∧
        actualState R__8 (columnSum r__8 R__8) 2=⟨1,a__8,b__8,Int.ofNat ((9*a__8+b__8)%10),true⟩ ∧
        actualState R__8 (columnSum r__8 R__8) 3=⟨1,b__8,f__8,Int.ofNat ((4*v__5+9*b__8+f__8)%10),true⟩ ∧
        actualState R__8 (columnSum r__8 R__8) 4=
          ⟨1,l__8,c__8,Int.ofNat ((columnSum r__8 R__8 3+c__8)%10),true⟩ ∧
        OverflowTail [8,4*v__5,columnSum r__7 R__7 3]
          (segment (columnSum r__8 R__8) 1 3) 17 1 1 ∧
        (v__5=1 → 5≤R__8) ∧
        (R__8=4 → v__5=0 ∧ a__8=1 ∧ b__8=1 ∧ f__8=1 ∧ columnSum r__8 R__8 3=17) ∧
        (R__8=5 → v__5=1 ∧ a__8=0 ∧ b__8=0 ∧ f__8=0 ∧ columnSum r__8 R__8 3=0))))) ∧ (v__5=1 → 7≤R__1))) := rfl

#print axioms Direct196Overflow.BFifteenEightSixteenSixteenReturn.strengthen_same_fifteen_eight_family
#print axioms Direct196Overflow.BFifteenEightSixteenSixteenReturn.previous_fifteen_eight_sixteen_sixteen
#print axioms Direct196Overflow.BFifteenEightSixteenSixteenReturn.SevenFourteenSevenSixteenAt
#print axioms Direct196Overflow.BFifteenEightSixteenSixteenReturn.FifteenEightSixteenSixteenAt

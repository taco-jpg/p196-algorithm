import P196.Direct196Overflow.BSixNineEdgeFourthReturn

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent107.FoldedTransducer
open Direct196Overflow.BSixNineEdgeFourthReturn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

example :
    ∀ (t n v : Nat) (d : Nat → Nat)
      (_old : BSixNineEdgeReturn.SixNineEdgeAt t n v d),
      BSixNineEdgeReturn.SixNineEdgeAt t n v d ∧
        SixNineEdgeFourthAt t n v d :=
  Direct196Overflow.BSixNineEdgeFourthReturn.same_six_nine_edge_fourth

example :
    ∀ (t n v : Nat) (d : Nat → Nat) (_vbit : v<2) (_room : 5≤n)
      (_can : Canonical (orbit 196 t) d n)
      (_head : wordPrefix (columnSum d n) 3=[6,9,11+v]),
      BSixNineEdgeReturn.SixNineEdgeAt t n v d ∧
        SixNineEdgeFourthAt t n v d :=
  Direct196Overflow.BSixNineEdgeFourthReturn.previous_six_nine_eleven_or_twelve_fourth

#check (SixteenEighteenFourthAt : Nat → Nat → Nat → (Nat → Nat) → Prop)

example (t n z : Nat) (d : Nat → Nat) :
    SixteenEighteenFourthAt t n z d =
    (Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 3=[16,18,9*z] ∧
  z<2 ∧ 5≤n ∧ 4≤t ∧ ∃ (r : Nat → Nat) (R : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    R=n ∧ 5≤R ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=0 ∧ wordPrefix (columnSum r R) 3=[8,9,4*z] ∧
    carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=0 ∧
    carry (columnSum r R) 2=0 ∧ carry (columnSum r R) (R-2)=0 ∧
    carry (columnSum r R) 3=0 ∧ carry (columnSum r R) (R-3)=z ∧
    actualState R (columnSum r R) 1=⟨0,0,0,-1,true⟩ ∧
    actualState R (columnSum r R) 2=⟨0,0,0,-1,true⟩ ∧
    actualState R (columnSum r R) 3=⟨0,0,z,-1,true⟩ ∧
    (z=1 → columnSum d n 3=9 →
      wordPrefix (columnSum r R) 4=[8,9,4,9] ∧
      carry (columnSum r R) 4=0 ∧ carry (columnSum r R) (R-4)=1 ∧
      actualState R (columnSum r R) 4=⟨0,0,1,-1,true⟩)) := by rfl

#check (SevenSixteenEightFourthAt : Nat → Nat → (Nat → Nat) → Prop)

example (t n : Nat) (d : Nat → Nat) :
    SevenSixteenEightFourthAt t n d =
    (Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 3=[7,16,8] ∧
  8≤n ∧ 5≤t ∧ 9≤columnSum d n 3 ∧ columnSum d n 3≤18 ∧
  (columnSum d n 3=9 → 9≤n) ∧ ∃ (r : Nat → Nat) (R : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    7≤R ∧ R+1=n ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=1 ∧ wordPrefix (columnSum r R) 3=[16,18,9] ∧
    carry (columnSum r R) 1=1 ∧ carry (columnSum r R) (R-1)=1 ∧
    carry (columnSum r R) 2=1 ∧ carry (columnSum r R) (R-2)=0 ∧
    carry (columnSum r R) 3=1 ∧ carry (columnSum r R) (R-3)=0 ∧
    columnSum r R 3≤9 ∧
    (columnSum r R 3=9 ↔ columnSum d n 3=9) ∧
    columnSum d n 3=(columnSum r R 3+1)%10+9 ∧
    actualState R (columnSum r R) 1=⟨1,1,1,7,true⟩ ∧
    actualState R (columnSum r R) 2=⟨1,1,0,8,true⟩ ∧
    actualState R (columnSum r R) 3=⟨1,1,0,9,true⟩ ∧
    SixteenEighteenFourthAt (t-1) R 1 r) := by rfl

#check (FifteenTwelveEdgeFourthAt : Nat → Nat → Nat → (Nat → Nat) → Prop)

example (t n v : Nat) (d : Nat → Nat) :
    FifteenTwelveEdgeFourthAt t n v d =
    (Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 3=[15,12,17+v] ∧
  v<2 ∧ 8≤n ∧ 6≤t ∧ (v=0 → 9≤n ∧ columnSum d n 3=18) ∧
  ∃ (r : Nat → Nat) (R : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    R=n ∧ 8≤R ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=0 ∧ wordPrefix (columnSum r R) 3=[7,16,8] ∧
    carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=1 ∧
    carry (columnSum r R) 2=1 ∧ carry (columnSum r R) (R-2)=0 ∧
    carry (columnSum r R) 3=0 ∧ carry (columnSum r R) (R-3)=v ∧
    (v=0 → columnSum r R 3=9 ∧ carry (columnSum r R) (R-4)=0) ∧
    actualState R (columnSum r R) 1=⟨0,0,1,-1,true⟩ ∧
    actualState R (columnSum r R) 2=⟨0,1,0,-1,true⟩ ∧
    actualState R (columnSum r R) 3=⟨0,0,v,-1,true⟩ ∧
    SevenSixteenEightFourthAt (t-1) R r) := by rfl

#check (SixNineEdgeFourthAt : Nat → Nat → Nat → (Nat → Nat) → Prop)

example (t n v : Nat) (d : Nat → Nat) :
    SixNineEdgeFourthAt t n v d =
    (Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 3=[6,9,11+v] ∧
  v<2 ∧ 9≤n ∧ 7≤t ∧ (v=0 → 10≤n ∧ columnSum d n 3=17) ∧
  (v=1 → 8≤columnSum d n 3) ∧ ∃ (r : Nat → Nat) (R : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    8≤R ∧ R+1=n ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=1 ∧ ∃ f : Nat,f<2 ∧
    wordPrefix (columnSum r R) 3=[15,12,17+v] ∧
    carry (columnSum r R) 1=1 ∧ carry (columnSum r R) (R-1)=1 ∧
    carry (columnSum r R) 2=1 ∧ carry (columnSum r R) (R-2)=1 ∧
    carry (columnSum r R) 3=1 ∧ carry (columnSum r R) (R-3)=f ∧
    SevenColumn.carry (17+v) f=1 ∧
    (v=0 → columnSum r R 3=18 ∧ f=1) ∧
    actualState R (columnSum r R) 1=⟨1,1,1,6,true⟩ ∧
    actualState R (columnSum r R) 2=⟨1,1,1,3,true⟩ ∧
    actualState R (columnSum r R) 3=⟨1,1,f,Int.ofNat ((17+v+f)%10),true⟩ ∧
    FifteenTwelveEdgeFourthAt (t-1) R v r) := by rfl

#print axioms Direct196Overflow.BSixNineEdgeFourthReturn.same_six_nine_edge_fourth
#print axioms Direct196Overflow.BSixNineEdgeFourthReturn.previous_six_nine_eleven_or_twelve_fourth
#print axioms Direct196Overflow.BSixNineEdgeFourthReturn.SixteenEighteenFourthAt
#print axioms Direct196Overflow.BSixNineEdgeFourthReturn.SevenSixteenEightFourthAt
#print axioms Direct196Overflow.BSixNineEdgeFourthReturn.FifteenTwelveEdgeFourthAt
#print axioms Direct196Overflow.BSixNineEdgeFourthReturn.SixNineEdgeFourthAt

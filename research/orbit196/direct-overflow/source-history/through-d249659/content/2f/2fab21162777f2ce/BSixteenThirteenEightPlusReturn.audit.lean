import P196.Direct196Overflow.BSixteenThirteenEightPlusReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization
open Agent107.FoldedTransducer
open _root_.Direct196Overflow.BSixteenThirteenTripleReturn (TwoOneThirteenEarlierAt)
open Direct196Overflow.BSixteenThirteenEightPlusReturn
set_option autoImplicit false
set_option Elab.async false

example : ∀ (t n u : Nat) (d : Nat → Nat), u<2 →
    Canonical (orbit 196 t) d n →
    wordPrefix (columnSum d n) 3=[4,3,7+2*u] →
    FourThreeSevenPlusEarlierAt t n u d :=
  previous_four_three_seven_plus

example : ∀ (t n u : Nat) (d : Nat → Nat), u<2 →
    Canonical (orbit 196 t) d n →
    wordPrefix (columnSum d n) 3=[16,13,8+9*u] →
    SixteenThirteenEightPlusEarlierAt t n u d :=
  previous_sixteen_thirteen_eight_plus

#check (FourThreeSevenPlusEarlierAt : Nat → Nat → Nat → (Nat → Nat) → Prop)
#check (SixteenThirteenEightPlusEarlierAt : Nat → Nat → Nat → (Nat → Nat) → Prop)

example (t n u : Nat) (d : Nat → Nat) :
    FourThreeSevenPlusEarlierAt t n u d =
  (Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 3=[4,3,7+2*u] ∧
  u<2 ∧ 6≤n ∧ 4≤t ∧ ∃ (v : Nat → Nat) (V : Nat),
    Canonical (orbit 196 (t-1)) v V ∧ Admissible V (columnSum v V) ∧
    6≤V ∧ nextWidth (columnSum v V) V=n ∧
    (∀ i,i<n → nextColumns (columnSum v V) V i=columnSum d n i) ∧
    ((V=n ∧ carry (columnSum v V) V=0 ∧
      carry (columnSum v V) 1=0 ∧ carry (columnSum v V) (V-1)=0 ∧
      carry (columnSum v V) 2=0 ∧ carry (columnSum v V) (V-2)=1 ∧
      carry (columnSum v V) (V-3)=1 ∧
      actualState V (columnSum v V) 1=⟨0,0,0,-1,true⟩ ∧
      actualState V (columnSum v V) 2=⟨0,0,1,-1,true⟩ ∧
      ((u=0 ∧ wordPrefix (columnSum v V) 3=[2,1,13] ∧
        carry (columnSum v V) 3=1 ∧
        actualState V (columnSum v V) 3=⟨0,1,1,-1,true⟩ ∧
        TwoOneThirteenEarlierAt (t-1) V 0 v) ∨
       (u=1 ∧ wordPrefix (columnSum v V) 3=[2,1,9] ∧
        carry (columnSum v V) 3=0 ∧
        actualState V (columnSum v V) 3=⟨0,0,1,-1,true⟩) ∨
       (u=1 ∧ wordPrefix (columnSum v V) 3=[2,1,14] ∧
        carry (columnSum v V) 3=1 ∧
        actualState V (columnSum v V) 3=⟨0,1,1,-1,true⟩ ∧
        TwoOneThirteenEarlierAt (t-1) V 1 v))) ∨
     (V+1=n ∧ carry (columnSum v V) V=1 ∧ u=1 ∧
      wordPrefix (columnSum v V) 3=[13,9,9] ∧
      carry (columnSum v V) 1=1 ∧ carry (columnSum v V) (V-1)=0 ∧
      carry (columnSum v V) 2=1 ∧ carry (columnSum v V) (V-2)=0 ∧
      carry (columnSum v V) 3=1 ∧ carry (columnSum v V) (V-3)=0 ∧
      actualState V (columnSum v V) 1=⟨1,1,0,3,true⟩ ∧
      actualState V (columnSum v V) 2=⟨1,1,0,9,true⟩ ∧
      actualState V (columnSum v V) 3=⟨1,1,0,9,true⟩))) := rfl

example (t n u : Nat) (d : Nat → Nat) :
    SixteenThirteenEightPlusEarlierAt t n u d =
  (Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 3=[16,13,8+9*u] ∧
  u<2 ∧ 6≤n ∧ 6≤t ∧ ∃ (r : Nat → Nat) (R : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    R=n ∧ 6≤R ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=0 ∧ wordPrefix (columnSum r R) 3=[8,6,14+4*u] ∧
    carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=0 ∧
    carry (columnSum r R) 2=0 ∧ carry (columnSum r R) (R-2)=1 ∧
    carry (columnSum r R) 3=1 ∧ carry (columnSum r R) (R-3)=u ∧
    actualState R (columnSum r R) 1=⟨0,0,0,-1,true⟩ ∧
    actualState R (columnSum r R) 2=⟨0,0,1,-1,true⟩ ∧
    actualState R (columnSum r R) 3=⟨0,1,u,-1,true⟩ ∧
    ∃ (s : Nat → Nat) (S : Nat),
    Canonical (orbit 196 (t-2)) s S ∧ Admissible S (columnSum s S) ∧
    S=R ∧ 6≤S ∧ nextWidth (columnSum s S) S=R ∧
    (∀ i,i<R → nextColumns (columnSum s S) S i=columnSum r R i) ∧
    carry (columnSum s S) S=0 ∧ wordPrefix (columnSum s S) 3=[4,3,7+2*u] ∧
    carry (columnSum s S) 1=0 ∧ carry (columnSum s S) (S-1)=0 ∧
    carry (columnSum s S) 2=0 ∧ carry (columnSum s S) (S-2)=0 ∧
    carry (columnSum s S) 3=0 ∧ carry (columnSum s S) (S-3)=0 ∧
    actualState S (columnSum s S) 1=⟨0,0,0,-1,true⟩ ∧
    actualState S (columnSum s S) 2=⟨0,0,0,-1,true⟩ ∧
    actualState S (columnSum s S) 3=⟨0,0,0,-1,true⟩ ∧
    FourThreeSevenPlusEarlierAt (t-2) S u s) := rfl

#print axioms Direct196Overflow.BSixteenThirteenEightPlusReturn.previous_four_three_seven_plus
#print axioms Direct196Overflow.BSixteenThirteenEightPlusReturn.previous_sixteen_thirteen_eight_plus
#print axioms Direct196Overflow.BSixteenThirteenEightPlusReturn.FourThreeSevenPlusEarlierAt
#print axioms Direct196Overflow.BSixteenThirteenEightPlusReturn.SixteenThirteenEightPlusEarlierAt

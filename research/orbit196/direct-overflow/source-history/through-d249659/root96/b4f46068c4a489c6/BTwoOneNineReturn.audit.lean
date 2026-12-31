import P196.Direct196Overflow.BTwoOneNineReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open Agent107.FoldedTransducer
open Direct196Overflow.BTwoOneNineReturn
set_option autoImplicit false
set_option Elab.async false

example (t n u : Nat) (d : Nat → Nat) (_ubit : u<2)
    (_can : Canonical (orbit 196 t) d n)
    (_head : wordPrefix (columnSum d n) 3=[1,0,9+5*u]) :
    OneZeroNineOrFourteenEarlierAt t n u d :=
  previous_one_zero_nine_or_fourteen t n u d _ubit _can _head

example (t n : Nat) (d : Nat → Nat)
    (_can : Canonical (orbit 196 t) d n)
    (_head : wordPrefix (columnSum d n) 3=[2,1,9]) :
    TwoOneNineEarlierAt t n d :=
  previous_two_one_nine t n d _can _head

#check (OneZeroNineOrFourteenEarlierAt : Nat → Nat → Nat → (Nat → Nat) → Prop)
#check (TwoOneNineEarlierAt : Nat → Nat → (Nat → Nat) → Prop)

example (t n u : Nat) (d : Nat → Nat) :
    OneZeroNineOrFourteenEarlierAt t n u d = (
  Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 3=[1,0,9+5*u] ∧
  u<2 ∧ 6≤n ∧ 4≤t ∧ ∃ (r : Nat → Nat) (R : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    5≤R ∧ (u=0 → 6≤R) ∧ R+1=n ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=1 ∧ ∃ c : Nat,c<2 ∧
    wordPrefix (columnSum r R) 3=[10,9,9-5*u] ∧
    carry (columnSum r R) 1=1 ∧ carry (columnSum r R) (R-1)=0 ∧
    carry (columnSum r R) 2=1 ∧ carry (columnSum r R) (R-2)=0 ∧
    carry (columnSum r R) 3=1-u ∧ carry (columnSum r R) (R-3)=c ∧
    SevenColumn.carry (9-5*u) c=0 ∧ (u=0 → c=0) ∧
    actualState R (columnSum r R) 1=⟨1,1,0,0,true⟩ ∧
    actualState R (columnSum r R) 2=⟨1,1,0,9,true⟩ ∧
    actualState R (columnSum r R) 3=
      ⟨1,1-u,c,Int.ofNat ((9-5*u+c)%10),true⟩
    ) := rfl

example (t n : Nat) (d : Nat → Nat) :
    TwoOneNineEarlierAt t n d = (
  Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 3=[2,1,9] ∧
  6≤n ∧ 4≤t ∧ ∃ (r : Nat → Nat) (R : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    6≤R ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    ((R+1=n ∧ carry (columnSum r R) R=1 ∧
      wordPrefix (columnSum r R) 3=[11,9,9] ∧
      carry (columnSum r R) 1=1 ∧ carry (columnSum r R) (R-1)=0 ∧
      carry (columnSum r R) 2=1 ∧ carry (columnSum r R) (R-2)=0 ∧
      carry (columnSum r R) 3=1 ∧ carry (columnSum r R) (R-3)=0 ∧
      actualState R (columnSum r R) 1=⟨1,1,0,1,true⟩ ∧
      actualState R (columnSum r R) 2=⟨1,1,0,9,true⟩ ∧
      actualState R (columnSum r R) 3=⟨1,1,0,9,true⟩) ∨
     (R=n ∧ carry (columnSum r R) R=0 ∧
      carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=0 ∧
      carry (columnSum r R) 2=0 ∧ carry (columnSum r R) (R-2)=1 ∧
      carry (columnSum r R) (R-3)=1 ∧
      actualState R (columnSum r R) 1=⟨0,0,0,-1,true⟩ ∧
      actualState R (columnSum r R) 2=⟨0,0,1,-1,true⟩ ∧
      ((wordPrefix (columnSum r R) 3=[1,0,9] ∧
        carry (columnSum r R) 3=0 ∧
        actualState R (columnSum r R) 3=⟨0,0,1,-1,true⟩ ∧
        OneZeroNineOrFourteenEarlierAt (t-1) R 0 r) ∨
       (wordPrefix (columnSum r R) 3=[1,0,14] ∧
        carry (columnSum r R) 3=1 ∧
        actualState R (columnSum r R) 3=⟨0,1,1,-1,true⟩ ∧
        OneZeroNineOrFourteenEarlierAt (t-1) R 1 r))))
    ) := rfl

#print axioms Direct196Overflow.BTwoOneNineReturn.previous_one_zero_nine_or_fourteen
#print axioms Direct196Overflow.BTwoOneNineReturn.previous_two_one_nine
#print axioms Direct196Overflow.BTwoOneNineReturn.OneZeroNineOrFourteenEarlierAt
#print axioms Direct196Overflow.BTwoOneNineReturn.TwoOneNineEarlierAt

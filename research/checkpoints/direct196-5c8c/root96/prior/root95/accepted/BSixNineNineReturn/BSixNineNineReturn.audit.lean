import P196.Direct196Overflow.BSixNineNineReturn

/-! Complete uncompiled full1 theorem type, predicate signature and literal
predicate-body audit. Existing accepted suppliers are reused without replay. -/
namespace Direct196Overflow.BSixNineNineReturnAudit
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail)
open Agent107.FoldedTransducer
open Direct196Overflow.BSixNineNineReturn
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

example
    (t n : Nat) (d : Nat → Nat) (room : 5≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[6,9,9]) :
    SixNineNineEarlierAt t n d :=
  previous_six_nine_nine t n d room can head

#check (SixNineNineEarlierAt : Nat → Nat → (Nat → Nat) → Prop)

example (t n : Nat) (d : Nat → Nat) :
  SixNineNineEarlierAt t n d =
  (Canonical (orbit 196 t) d n ∧
  wordPrefix (columnSum d n) 3=[6,9,9] ∧ 7≤n ∧ 7≤t ∧
  ∃ (e : Nat → Nat) (K l c : Nat),
    Canonical (orbit 196 (t-1)) e K ∧ Admissible K (columnSum e K) ∧
    6≤K ∧ 6≤t-1 ∧ nextWidth (columnSum e K) K=n ∧
    (∀ i,i<n → nextColumns (columnSum e K) K i=columnSum d n i) ∧
    l<2 ∧ c<2 ∧
    carry (columnSum e K) 3=0 ∧
    carry (columnSum e K) 4=l ∧ carry (columnSum e K) (K-4)=c ∧
    l=SevenColumn.carry (columnSum e K 3) 0 ∧
    ((K=n ∧ 8≤K ∧ carry (columnSum e K) K=0 ∧
      wordPrefix (columnSum e K) 3=[3,4,9] ∧
      carry (columnSum e K) 1=0 ∧ carry (columnSum e K) (K-1)=0 ∧
      carry (columnSum e K) 2=0 ∧ carry (columnSum e K) (K-2)=1 ∧
      carry (columnSum e K) (K-3)=1 ∧
      actualState K (columnSum e K) 1=⟨0,0,0,-1,true⟩ ∧
      actualState K (columnSum e K) 2=⟨0,0,1,-1,true⟩ ∧
      actualState K (columnSum e K) 3=⟨0,0,1,-1,true⟩ ∧
      actualState K (columnSum e K) 4=⟨0,l,c,-1,true⟩ ∧
      NoOverflow [6,9,9,columnSum d n 3] (wordPrefix (columnSum e K) 4) 0 0 ∧
      SevenColumn.carry (columnSum e K 3) c=1 ∧
      columnSum d n 3=SevenColumn.lowDigit (columnSum e K 3) 0+
        SevenColumn.lowDigit (columnSum e K 3) c ∧
      BThreeFourNineReturn.ReturnAt (t-1) K e) ∨
     (K+1=n ∧ carry (columnSum e K) K=1 ∧
      wordPrefix (columnSum e K) 3=[15,3,6] ∧
      ∃ f : Nat,f<2 ∧
      carry (columnSum e K) 1=1 ∧ carry (columnSum e K) (K-1)=0 ∧
      carry (columnSum e K) 2=0 ∧ carry (columnSum e K) (K-2)=0 ∧
      carry (columnSum e K) (K-3)=f ∧ SevenColumn.carry 6 f=0 ∧
      actualState K (columnSum e K) 1=⟨1,1,0,5,true⟩ ∧
      actualState K (columnSum e K) 2=⟨1,0,0,3,true⟩ ∧
      actualState K (columnSum e K) 3=⟨1,0,f,Int.ofNat (6+f),true⟩ ∧
      actualState K (columnSum e K) 4=
        ⟨1,l,c,Int.ofNat ((columnSum e K 3+c)%10),true⟩ ∧
      OverflowTail [9,9,columnSum d n 3] (segment (columnSum e K) 1 3) 15 1 1 ∧
      SevenColumn.carry (columnSum e K 3) c=f ∧
      columnSum d n 3=(columnSum e K 3)%10+(6+f) ∧
      BFifteenThreeFivePlusReturn.FifteenThreeFivePlusEarlierAt (t-1) K 1 0 e))) := rfl

#print axioms Direct196Overflow.BSixNineNineReturn.previous_six_nine_nine
#print axioms Direct196Overflow.BSixNineNineReturn.SixNineNineEarlierAt

end Direct196Overflow.BSixNineNineReturnAudit

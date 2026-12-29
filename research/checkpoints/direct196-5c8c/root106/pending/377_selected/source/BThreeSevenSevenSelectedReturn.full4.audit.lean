import P196.Direct196Overflow.BThreeSevenSevenSelectedReturn
namespace Direct196Overflow.BThreeSevenSevenSelectedReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail)
open Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

example
    (t n : Nat) (d : Nat → Nat)
    (history : BSixFourteenFourteenReturn.ThreeSevenSevenEarlierAt t n d) :
    ThreeSevenSevenSelectedAt t n d :=
  refine_three_seven_seven_selected t n d history

example
    (t n : Nat) (d : Nat → Nat) (room : 5≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[3,7,7]) :
    ThreeSevenSevenSelectedAt t n d :=
  previous_three_seven_seven_selected t n d room can head

example
    (t n : Nat) (d : Nat → Nat)
    (history : BThreeSevenSevenNineReturn.ThreeSevenSevenNineEarlierAt t n d) :
    ThreeSevenSevenNineSelectedAt t n d :=
  refine_three_seven_seven_nine_selected t n d history

example
    (t n : Nat) (d : Nat → Nat) (room : 5≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[3,7,7,9]) :
    ThreeSevenSevenNineSelectedAt t n d :=
  previous_three_seven_seven_nine_selected t n d room can head

#check (ThreeSevenSevenSelectedAt : Nat → Nat → (Nat → Nat) → Prop)

example (t n : Nat) (d : Nat → Nat) :
    ThreeSevenSevenSelectedAt t n d = (
  Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 3=[3,7,7] ∧
  6≤n ∧ 4≤t ∧ ∃ (r : Nat → Nat) (R a j f l c : Nat),
    (Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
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
    (R=5 → j=1 ∧ f=a) ∧ (R=6 → f=j)) ∧ j=1) := rfl

#check (ThreeSevenSevenNineSelectedAt : Nat → Nat → (Nat → Nat) → Prop)

example (t n : Nat) (d : Nat → Nat) :
    ThreeSevenSevenNineSelectedAt t n d = (
  Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 3=[3,7,7] ∧
  6≤n ∧ 4≤t ∧ ∃ (r : Nat → Nat) (R a j f l c : Nat),
    ((Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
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
    (R=5 → j=1 ∧ f=a) ∧ (R=6 → f=j)) ∧
    columnSum r R 3=6+9*f ∧ l=f ∧ 7≤R ∧ 8≤n ∧
    (R=7 → f=0 ∧ c=j) ∧ (R=8 → c=f)) ∧ j=1) := rfl


#print axioms Direct196Overflow.BThreeSevenSevenSelectedReturn.refine_three_seven_seven_selected
#print axioms Direct196Overflow.BThreeSevenSevenSelectedReturn.previous_three_seven_seven_selected
#print axioms Direct196Overflow.BThreeSevenSevenSelectedReturn.refine_three_seven_seven_nine_selected
#print axioms Direct196Overflow.BThreeSevenSevenSelectedReturn.previous_three_seven_seven_nine_selected
#print axioms Direct196Overflow.BThreeSevenSevenSelectedReturn.ThreeSevenSevenSelectedAt
#print axioms Direct196Overflow.BThreeSevenSevenSelectedReturn.ThreeSevenSevenNineSelectedAt
end Direct196Overflow.BThreeSevenSevenSelectedReturn

import P196.Direct196Overflow.BTenFifteenNineTwelveReturn

namespace Direct196Overflow.BTenFifteenNineTwelveReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Agent107.FoldedTransducer
open SevenColumn (NoOverflow OverflowTail)
open Actual196FourteenSourceNineReturnSlice
  (prefix_three prefix_four growing_four_frame growing_actual_interior_balance
   actual_width_four_positive)
open Actual196FourteenSourceEighteenZeroReturn
  (forward_head_gt_ten_nongrowing actual_nongrowing_four_relation nongrowing_prefix)
open Actual196TwoFourteenOuterAncestry
  (five_seven_nine_nongrowing_source actual_two_thirteen_even_large_impossible
   actual_five_seven_fourteen_impossible ten_fifteen_growing_impossible)

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000


example
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[14,2,7,18]) : False :=
  actual_fourteen_two_seven_eighteen_impossible t n d can head

example
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[5,7,9,16]) :
    FiveSevenNineSixteenEarlierAt t n d :=
  previous_five_seven_nine_sixteen t n d can head

example
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[10,15,9,12]) :
    TenFifteenNineTwelveEarlierAt t n d :=
  previous_ten_fifteen_nine_twelve t n d can head

#check (FiveSevenNineSixteenEarlierAt : Nat → Nat → (Nat → Nat) → Prop)
#check (TenFifteenNineTwelveEarlierAt : Nat → Nat → (Nat → Nat) → Prop)

example (t n : Nat) (d : Nat → Nat) :
    FiveSevenNineSixteenEarlierAt t n d = (
  wordPrefix (columnSum d n) 4=[5,7,9,16] ∧ 8≤n ∧ 5≤t ∧
    ∃ r R a b c f,
      Canonical (orbit 196 (t-1)) r R ∧ R+1=n ∧ 7≤R ∧
      a<2 ∧ b<2 ∧ c<2 ∧ f<2 ∧ b≤c ∧ (c=0 → f=0) ∧ c≤a+b ∧
      nextWidth (columnSum r R) R=n ∧
      (∀ i, i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
      carry (columnSum r R) R=1 ∧
      wordPrefix (columnSum r R) 4=[14,2+9*a,7+9*b,9+9*c] ∧
      carry (columnSum r R) 1=1 ∧ carry (columnSum r R) 2=a ∧
      carry (columnSum r R) 3=b ∧ carry (columnSum r R) 4=c ∧
      carry (columnSum r R) (R-1)=a ∧ carry (columnSum r R) (R-2)=b ∧
      carry (columnSum r R) (R-3)=c ∧ carry (columnSum r R) (R-4)=f ∧
      SevenColumn.carry (columnSum r R 2) c=b ∧
      SevenColumn.carry (columnSum r R 3) f=c ∧
      actualState R (columnSum r R) 1=⟨1,1,a,Int.ofNat (4+a),true⟩ ∧
      actualState R (columnSum r R) 2=⟨1,a,b,Int.ofNat (2+b-a),true⟩ ∧
      actualState R (columnSum r R) 3=⟨1,b,c,Int.ofNat (7+c-b),true⟩ ∧
      actualState R (columnSum r R) 4=⟨1,c,f,Int.ofNat (9+f-c),true⟩ ∧
      OverflowTail [7,9,16] (segment (columnSum r R) 1 3) 14 1 1 ∧
      (R=7 → c=1 ∧ f=b) ∧ (R=8 → f=c)) := rfl

example (t n : Nat) (d : Nat → Nat) :
    TenFifteenNineTwelveEarlierAt t n d = (
  wordPrefix (columnSum d n) 4=[10,15,9,12] ∧ 9≤n ∧ 7≤t ∧
    ∃ r R,
      Canonical (orbit 196 (t-1)) r R ∧ R=n ∧ 9≤R ∧
      nextWidth (columnSum r R) R=n ∧
      (∀ i, i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
      carry (columnSum r R) R=0 ∧ wordPrefix (columnSum r R) 4=[5,7,9,16] ∧
      carry (columnSum r R) 1=0 ∧ carry (columnSum r R) 2=0 ∧
      carry (columnSum r R) 3=0 ∧ carry (columnSum r R) 4=1 ∧
      carry (columnSum r R) (R-1)=0 ∧ carry (columnSum r R) (R-2)=1 ∧
      carry (columnSum r R) (R-3)=1 ∧ carry (columnSum r R) (R-4)=0 ∧
      actualState R (columnSum r R) 1=⟨0,0,0,-1,true⟩ ∧
      actualState R (columnSum r R) 2=⟨0,0,1,-1,true⟩ ∧
      actualState R (columnSum r R) 3=⟨0,0,1,-1,true⟩ ∧
      actualState R (columnSum r R) 4=⟨0,1,0,-1,true⟩ ∧
      NoOverflow [10,15,9,12] (wordPrefix (columnSum r R) 4) 0 0 ∧
      (
  wordPrefix (columnSum r R) 4=[5,7,9,16] ∧ 8≤R ∧ 5≤(t-1) ∧
    ∃ s K a b c f,
      Canonical (orbit 196 ((t-1)-1)) s K ∧ K+1=R ∧ 7≤K ∧
      a<2 ∧ b<2 ∧ c<2 ∧ f<2 ∧ b≤c ∧ (c=0 → f=0) ∧ c≤a+b ∧
      nextWidth (columnSum s K) K=R ∧
      (∀ i, i<R → nextColumns (columnSum s K) K i=columnSum r R i) ∧
      carry (columnSum s K) K=1 ∧
      wordPrefix (columnSum s K) 4=[14,2+9*a,7+9*b,9+9*c] ∧
      carry (columnSum s K) 1=1 ∧ carry (columnSum s K) 2=a ∧
      carry (columnSum s K) 3=b ∧ carry (columnSum s K) 4=c ∧
      carry (columnSum s K) (K-1)=a ∧ carry (columnSum s K) (K-2)=b ∧
      carry (columnSum s K) (K-3)=c ∧ carry (columnSum s K) (K-4)=f ∧
      SevenColumn.carry (columnSum s K 2) c=b ∧
      SevenColumn.carry (columnSum s K 3) f=c ∧
      actualState K (columnSum s K) 1=⟨1,1,a,Int.ofNat (4+a),true⟩ ∧
      actualState K (columnSum s K) 2=⟨1,a,b,Int.ofNat (2+b-a),true⟩ ∧
      actualState K (columnSum s K) 3=⟨1,b,c,Int.ofNat (7+c-b),true⟩ ∧
      actualState K (columnSum s K) 4=⟨1,c,f,Int.ofNat (9+f-c),true⟩ ∧
      OverflowTail [7,9,16] (segment (columnSum s K) 1 3) 14 1 1 ∧
      (K=7 → c=1 ∧ f=b) ∧ (K=8 → f=c))) := rfl

#print axioms Direct196Overflow.BTenFifteenNineTwelveReturn.actual_fourteen_two_seven_eighteen_impossible
#print axioms Direct196Overflow.BTenFifteenNineTwelveReturn.previous_five_seven_nine_sixteen
#print axioms Direct196Overflow.BTenFifteenNineTwelveReturn.previous_ten_fifteen_nine_twelve
#print axioms Direct196Overflow.BTenFifteenNineTwelveReturn.FiveSevenNineSixteenEarlierAt
#print axioms Direct196Overflow.BTenFifteenNineTwelveReturn.TenFifteenNineTwelveEarlierAt

end Direct196Overflow.BTenFifteenNineTwelveReturn

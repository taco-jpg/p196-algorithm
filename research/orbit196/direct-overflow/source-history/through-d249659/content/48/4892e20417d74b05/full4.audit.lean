import P196.Direct196Overflow.BNineNineTenGrowingExclusion

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow)
open Direct196Overflow.BNineNineTenGrowingExclusion

#check (@Direct196Overflow.BNineNineTenGrowingExclusion.actual_four_ten_one_eighteen_impossible :
  ∀ (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[4,10,1,18]),
    False)

#check (@Direct196Overflow.BNineNineTenGrowingExclusion.actual_nine_zero_four_sixteen_impossible :
  ∀ (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[9,0,4,16]),
    False)

#check (@Direct196Overflow.BNineNineTenGrowingExclusion.actual_eighteen_zero_nine_thirteen_impossible :
  ∀ (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[18,0,9,13]),
    False)

#check (@Direct196Overflow.BNineNineTenGrowingExclusion.actual_nine_nine_ten_three_twelve_nongrowing_history :
  ∀ (t n b : Nat) (d : Nat → Nat) (bbit : b<2)
    (can : Canonical (orbit 196 t) d n)
    (head,
    wordPrefix (columnSum d n) 4=[9,9,10,3+9*b]) :
    NineNineTenEarlierAt t n b d)

#check (@Direct196Overflow.BNineNineTenGrowingExclusion.NineNineTenEarlierAt : Nat → Nat → Nat → (Nat → Nat) → Prop)

example (t n b : Nat) (d : Nat → Nat) :
    NineNineTenEarlierAt t n b d =
  (  b<2 ∧ Canonical (orbit 196 t) d n ∧
  wordPrefix (columnSum d n) 4=[9,9,10,3+9*b] ∧ 5≤n ∧ 3≤t ∧
  ∃ (r : Nat → Nat) (e : Nat),
    Canonical (orbit 196 (t-1)) r n ∧ Admissible n (columnSum r n) ∧
    nextWidth (columnSum r n) n=n ∧
    (∀ i,i<n → nextColumns (columnSum r n) n i=columnSum d n i) ∧
    carry (columnSum r n) n=0 ∧
    NoOverflow [9,9,10,3+9*b] (wordPrefix (columnSum r n) 4) 0 0 ∧
    e<2 ∧ wordPrefix (columnSum r n) 4=[4,9+5*e,15-e,1+4*b+10*e] ∧
    wordPrefix (fun i => carry (columnSum r n) (i+1)) 4=[0,e,1,e] ∧
    wordPrefix (fun i => carry (columnSum r n) (n-(i+1))) 4=[1,1,e,b]) := rfl

#print axioms Direct196Overflow.BNineNineTenGrowingExclusion.actual_four_ten_one_eighteen_impossible
#print axioms Direct196Overflow.BNineNineTenGrowingExclusion.actual_nine_zero_four_sixteen_impossible
#print axioms Direct196Overflow.BNineNineTenGrowingExclusion.actual_eighteen_zero_nine_thirteen_impossible
#print axioms Direct196Overflow.BNineNineTenGrowingExclusion.actual_nine_nine_ten_three_twelve_nongrowing_history
#print axioms Direct196Overflow.BNineNineTenGrowingExclusion.NineNineTenEarlierAt

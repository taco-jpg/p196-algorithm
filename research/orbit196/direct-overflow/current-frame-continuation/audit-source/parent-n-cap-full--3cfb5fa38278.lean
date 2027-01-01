import P196.Direct196Overflow.COneAOneG42NPredecessor
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Direct196Overflow.COneAOneG42NPredecessor
set_option autoImplicit false

example (K L : Nat) (q r : Nat → Nat)
    (room : 7≤K) (ad : Admissible K q)
    (width : nextWidth q K=L)
    (maps : ∀ i,i<L → nextColumns q K i=r i)
    (head : wordPrefix r 7=[6,3,12,4,5,9,9]) :
    carry q K=0 ∧ K=L ∧
    ((wordPrefix q 7=[3,1,16,1,12,14,4] ∧ carry q 7=0) ∨
     (wordPrefix q 7=[3,1,16,1,12,14,9] ∧ carry q 7=1)) ∧
    carry q (K-7)=0 :=
  Direct196Overflow.COneAOneG42NPredecessor.six_three_twelve_predecessor K L q r room ad width maps head

example (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 7=[6,3,12,4,5,9,9]) :
    12≤n ∧ 17≤t ∧
    ∃ (e : Nat → Nat) (K : Nat),
      Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K=n ∧
      (∀ i,i<n → nextColumns (columnSum e K) K i=columnSum d n i) ∧
      K=n ∧ carry (columnSum e K) K=0 ∧
      ((wordPrefix (columnSum e K) 7=[3,1,16,1,12,14,4] ∧
        carry (columnSum e K) 7=0) ∨
       (wordPrefix (columnSum e K) 7=[3,1,16,1,12,14,9] ∧
        carry (columnSum e K) 7=1)) ∧
      carry (columnSum e K) (K-7)=0 :=
  Direct196Overflow.COneAOneG42NPredecessor.actual_six_three_twelve_previous t n d can head

example (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 7=[6,3,12,4,5,9,9]) : False :=
  Direct196Overflow.COneAOneG42NPredecessor.actual_six_three_twelve_impossible t n d can head

#print axioms Direct196Overflow.COneAOneG42NPredecessor.six_three_twelve_predecessor
#print axioms Direct196Overflow.COneAOneG42NPredecessor.actual_six_three_twelve_previous
#print axioms Direct196Overflow.COneAOneG42NPredecessor.actual_six_three_twelve_impossible

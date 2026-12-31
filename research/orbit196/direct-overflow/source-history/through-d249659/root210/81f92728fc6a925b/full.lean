import P196.Direct196Overflow.BFiveNineTenFifteenNineNineForwardCollar
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Direct196Overflow.BFiveNineTenFifteenNineNineForwardCollar
set_option autoImplicit false
set_option maxRecDepth 100000

example (n : Nat) (q : Nat → Nat) : Direct196Overflow.BFiveNineTenFifteenNineNineForwardCollar.CurrentForwardCollarAt n q = (carry q n=0 ∧ nextWidth q n=n ∧ carry q 6=1 ∧
  carry q (n-6)<2 ∧
  carry q (n-1)=1 ∧ carry q (n-2)=1 ∧ carry q (n-3)=1 ∧
  carry q (n-4)=carry q (n-6) ∧ carry q (n-5)=carry q (n-6) ∧
  wordPrefix (nextColumns q n) 6=
    [11,9,1,11+carry q (n-6),9*(1-carry q (n-6)),9*(1-carry q (n-6))] ∧
  (q 6=9 →
    carry q 7=1 ∧ carry q (n-7)=carry q (n-6) ∧
    nextColumns q n 6=9*(1-carry q (n-6)))) := rfl

example (q : Nat → Nat) (n : Nat) (room : 6≤n)
    (ad : Admissible n q)
    (head : wordPrefix q 6=[5,9,10,15,9,9]) :
    CurrentForwardCollarAt n q := Direct196Overflow.BFiveNineTenFifteenNineNineForwardCollar.current_forward_collar q n room ad head

example (t n : Nat) (d : Nat → Nat) (room : 6≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 6=[5,9,10,15,9,9]) :
    let q := columnSum d n
    let e := output q
    let beta := carry q (n-6)
    CurrentForwardCollarAt n q ∧ Canonical (orbit 196 (t+1)) e n ∧
    (∀ i,i<n → nextColumns q n i=columnSum e n i) ∧
    wordPrefix (columnSum e n) 6=[11,9,1,11+beta,9*(1-beta),9*(1-beta)] ∧
    (q 6=9 →
      wordPrefix (columnSum e n) 7=
        [11,9,1,11+beta,9*(1-beta),9*(1-beta),9*(1-beta)]) := Direct196Overflow.BFiveNineTenFifteenNineNineForwardCollar.actual_current_forward_collar t n d room can head

#print axioms Direct196Overflow.BFiveNineTenFifteenNineNineForwardCollar.current_forward_collar
#print axioms Direct196Overflow.BFiveNineTenFifteenNineNineForwardCollar.actual_current_forward_collar
#print axioms Direct196Overflow.BFiveNineTenFifteenNineNineForwardCollar.CurrentForwardCollarAt

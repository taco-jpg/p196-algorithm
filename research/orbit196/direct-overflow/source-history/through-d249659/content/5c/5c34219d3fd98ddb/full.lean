import P196.Direct196Overflow.BFiveNineTenFifteenNineNineForwardNext
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Direct196Overflow.BFiveNineTenFifteenNineNineForwardCollar
open Direct196Overflow.BFiveNineTenFifteenNineNineForwardNext
set_option autoImplicit false
set_option maxRecDepth 100000

example (beta gamma : Nat) :
  Direct196Overflow.BFiveNineTenFifteenNineNineForwardNext.SecondHead beta gamma = (if beta=0 then [2,1,11,3,1+gamma,9*(1-gamma)]
  else [2,1,11,4,3,0]) := by rfl

example (n : Nat) (r : Nat → Nat) (beta : Nat) :
  Direct196Overflow.BFiveNineTenFifteenNineNineForwardNext.NextForwardCollarAt n r beta = (let gamma := carry r (n-6)
  carry r n=1 ∧ nextWidth r n=n+1 ∧ gamma<2 ∧
  carry r 6=1-beta ∧
  wordPrefix (nextColumns r n) 6=SecondHead beta gamma ∧
  (r 6=9*(1-beta) →
    carry r 7=1-beta ∧
    (beta=0 → carry r (n-7)=gamma) ∧
    (beta=1 → gamma=0) ∧
    nextColumns r n 6=9*(1-beta)*(1-gamma))) := by rfl

example (r : Nat → Nat) (n beta : Nat) (room : 6≤n)
    (ad : Admissible n r) (betaBit : beta<2)
    (head : wordPrefix r 6=[11,9,1,11+beta,9*(1-beta),9*(1-beta)]) :
    NextForwardCollarAt n r beta := by
  exact Direct196Overflow.BFiveNineTenFifteenNineNineForwardNext.successor_forward_collar r n beta room ad betaBit head

example (t n : Nat) (d : Nat → Nat) (room : 6≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 6=[5,9,10,15,9,9]) :
    let q := columnSum d n
    let e := output q
    let r := columnSum e n
    let f := extended r n
    let beta := carry q (n-6)
    let gamma := carry r (n-6)
    CurrentForwardCollarAt n q ∧
    Canonical (orbit 196 (t+1)) e n ∧
    (∀ i,i<n → nextColumns q n i=r i) ∧
    NextForwardCollarAt n r beta ∧
    Canonical (orbit 196 (t+2)) f (n+1) ∧
    (∀ i,i<n+1 → nextColumns r n i=columnSum f (n+1) i) ∧
    wordPrefix (columnSum f (n+1)) 6=SecondHead beta gamma ∧
    (q 6=9 →
      (beta=1 → gamma=0) ∧
      wordPrefix (columnSum f (n+1)) 7=
        SecondHead beta gamma ++ [9*(1-beta)*(1-gamma)]) := by
  exact Direct196Overflow.BFiveNineTenFifteenNineNineForwardNext.actual_current_forward_two t n d room can head

#print axioms Direct196Overflow.BFiveNineTenFifteenNineNineForwardNext.successor_forward_collar
#print axioms Direct196Overflow.BFiveNineTenFifteenNineNineForwardNext.actual_current_forward_two
#print axioms Direct196Overflow.BFiveNineTenFifteenNineNineForwardNext.SecondHead
#print axioms Direct196Overflow.BFiveNineTenFifteenNineNineForwardNext.NextForwardCollarAt

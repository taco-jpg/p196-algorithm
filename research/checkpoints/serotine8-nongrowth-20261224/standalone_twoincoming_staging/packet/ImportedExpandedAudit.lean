import P196.Direct196Nongrowth.TwoIncoming1110Prefix
import P196.Direct196Nongrowth.Actual196TwoIncomingPrefix

namespace Direct196Nongrowth

open DecimalDigits FoldedDecimal Lychrel196

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

example (p : Nat → Nat) (U : Nat) (hp : Admissible U p)
    (hwidth : 5 ≤ nextWidth (nextColumns p U) (nextWidth p U)) :
    (nextColumns (nextColumns p U) (nextWidth p U) 0 = 18 ∧
     nextColumns (nextColumns p U) (nextWidth p U) 1 = 1 ∧
     nextColumns (nextColumns p U) (nextWidth p U) 2 = 1 ∧
     nextColumns (nextColumns p U) (nextWidth p U) 3 = 1) →
      3 ≤ nextColumns (nextColumns p U) (nextWidth p U) 4 :=
  Direct196Nongrowth.two_actual_edges_18_1_1_1_fifth_ge_three p U hp hwidth

example :
    let m : Nat := 807301
    let n : Nat := 911009
    let e : Nat → Nat := fun i => m / 10 ^ i % 10
    let d : Nat → Nat := fun i => n / 10 ^ i % 10
    let src : Nat → Nat := fun i =>
      if i = 0 ∨ i = 5 then 9 else if i = 2 ∨ i = 3 then 10 else 0
    let r : Nat → Nat := fun i => if i = 0 ∨ i = 5 then 18 else 1
    Canonical m e 6 ∧ Canonical n d 6 ∧
    (∀ i, i < 6 → columnSum e 6 i = src i) ∧
    (∀ i, i < 6 → columnSum d 6 i = r i) ∧
    step m = n ∧ carry src 6 = 0 ∧ nextWidth src 6 = 6 ∧
    (∀ i, i < 6 → nextColumns src 6 i = r i) ∧
    m % 11 = 0 ∧ m % 9 = 1 ∧ m % 3 ≠ 0 ∧
    n % 11 = 0 ∧ n % 9 = 2 ∧ n % 3 ≠ 0 ∧
    (carry r 6 = 1 ∧
      carry (nextColumns r 6) 7 = 1 ∧
      carry (nextColumns (nextColumns r 6) 7) 8 = 1 ∧
      carry (nextColumns (nextColumns (nextColumns r 6) 7) 8) 9 = 0) ∧
    Original1110Grammar r 6 ∧
    (List.range 5).map (orbit n) =
      [n,1811128,10022309,100344310,113787311] ∧
    (∀ t : Fin 4, ¬ Palindrome (orbit n t.val)) ∧
    Palindrome (orbit n 4) ∧
    ¬ (∃ (p : Nat → Nat) (U : Nat),
      Admissible U p ∧
      nextWidth (nextColumns p U) (nextWidth p U) = 6 ∧
      ∀ i, i < 6 →
        nextColumns (nextColumns p U) (nextWidth p U) i = r i) :=
  Direct196Nongrowth.original1110_one_edge_but_no_two_edge_witness

#print axioms Direct196Nongrowth.two_actual_edges_18_1_1_1_fifth_ge_three
#print axioms Direct196Nongrowth.original1110_one_edge_but_no_two_edge_witness

end Direct196Nongrowth

namespace Direct196Nongrowth

open DecimalDigits FoldedDecimal Lychrel196

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

example
    (t L : Nat) (d r : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hrep : ∀ i, i < L → columnSum d L i = r i)
    (hL : 5 ≤ L)
    (h0 : r 0 = 18) (h1 : r 1 = 1)
    (h2 : r 2 = 1) (h3 : r 3 = 1) :
    3 ≤ r 4 :=
  Direct196Nongrowth.actual196_18_1_1_1_fifth_ge_three t L d r hcan hrep hL h0 h1 h2 h3

#print axioms Direct196Nongrowth.actual196_18_1_1_1_fifth_ge_three

end Direct196Nongrowth

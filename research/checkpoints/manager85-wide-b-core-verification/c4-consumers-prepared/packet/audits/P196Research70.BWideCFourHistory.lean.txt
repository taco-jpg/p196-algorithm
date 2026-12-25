import P196Research70.BWideCFourHistory

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection Direct196Overflow
open P196Research13.BMiddleActual

set_option autoImplicit false
set_option Elab.async false
set_option pp.all true
set_option pp.fullNames true

example
    (t L m : Nat) (d : Nat → Nat)
    (ht : 110 ≤ t) (hm : 4 ≤ m)
    (hcan : Canonical (orbit 196 t) d L)
    (hgrowth : carry (columnSum d L) L = 1)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t+1)))
    (hp : wordPrefix (columnSum d L) (m+4) = ZeroGapB.target m 11)
    (hL : L = 2*(m+4)+4) :
    ∃ h : MiddleHistory t m 4 d,
      wordPrefix (fun i => columnSum h.source L (m+4+i)) 4 = [0,0,0,0] ∧
      (∀ i, i < 4 → h.source (m+4+i) = 0) ∧
      orbit 196 t % 9 = 8 ∧ t % 6 = 5 ∧ 113 ≤ t :=
  P196Research70.BWideCFourHistory.actual196_cfour_zero_history
    t L m d ht hm hcan hgrowth hfirst hpal hp hL

#print axioms P196Research70.BWideCFourHistory.actual196_cfour_zero_history


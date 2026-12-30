import P196.Direct196Overflow.AZeroThirteenthIncomingCore

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example
    (q : Nat → Nat) (K : Nat)
    (hb : ∀ i, i < K → q i ≤ 18)
    (hs : ∀ i, i < K → q i = q (K - 1 - i))
    (hK : 3 ≤ K)
    (h0 : nextColumns q K 0 = 2) (h1 : nextColumns q K 1 = 4)
    (h2 : nextColumns q K 2 = 17) :
    carry q K = 0 ∧ q 0 = 1 ∧ q 1 = 2 ∧ q 2 = 8 ∧
      carry q 1 = 0 ∧ carry q 2 = 0 ∧ carry q 3 = 0 ∧
      carry q (K - 1) = 0 ∧ carry q (K - 2) = 0 ∧
      carry q (K - 3) = 1 := by
  exact Direct196Overflow.AZeroThirteenthIncomingCore.incoming_two_four_seventeen
    q K hb hs hK h0 h1 h2

example
    (q : Nat → Nat) (K : Nat)
    (hb : ∀ i, i < K → q i ≤ 18)
    (hs : ∀ i, i < K → q i = q (K - 1 - i))
    (hK : 3 ≤ K)
    (h0 : nextColumns q K 0 = 2) (h1 : nextColumns q K 1 = 7)
    (h2 : nextColumns q K 2 = 7) :
    (carry q K = 0 ∧ q 0 = 1 ∧ q 1 = 3 ∧ q 2 = 13 ∧
      carry q 1 = 0 ∧ carry q 2 = 0 ∧ carry q 3 = 1 ∧
      carry q (K - 1) = 0 ∧ carry q (K - 2) = 1 ∧
      carry q (K - 3) = 1) ∨
    (carry q K = 1 ∧ q 0 = 11 ∧ carry q 1 = 1 ∧
      ((q 1 = 5 ∧ carry q 2 = 0 ∧ carry q (K - 1) = 0) ∨
        (q 1 = 14 ∧ carry q 2 = 1 ∧ carry q (K - 1) = 1)) ∧
      ((q 2 = 2 ∧ carry q 3 = 0 ∧ carry q (K - 2) = 0) ∨
        (q 2 = 11 ∧ carry q 3 = 1 ∧ carry q (K - 2) = 1))) := by
  exact Direct196Overflow.AZeroThirteenthIncomingCore.incoming_two_seven_seven
    q K hb hs hK h0 h1 h2

#print axioms Direct196Overflow.AZeroThirteenthIncomingCore.incoming_two_four_seventeen
#print axioms Direct196Overflow.AZeroThirteenthIncomingCore.incoming_two_seven_seven

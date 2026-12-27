import P196.Direct196Nongrowth.OlderBranchSixthEighteen
open DecimalDigits FoldedDecimal DecimalZeroGap
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example
    (m k j : Nat → Nat) (N : Nat)
    (hm : Admissible N m)
    (hk : Admissible (N+1) k)
    (hj : Admissible (N+1) j)
    (hN : 6 ≤ N)
    (hmG : carry m N = 1)
    (hkNG : carry k (N+1) = 0)
    (hjNG : carry j (N+1) = 0)
    (hmk : ∀ i, i < N+1 → nextColumns m N i = k i)
    (hkj : ∀ i, i < N+1 → nextColumns k (N+1) i = j i)
    (hm4 : m 4 = 6 ∨ m 4 = 15)
    (hk4 : k 4 = 11)
    (hj4 : j 4 = 3)
    (hck4 : carry k 4 = 1)
    (hcj4 : carry j 4 = 0)
    (hH4 : nextColumns j (N+1) 4 = 6) :
    nextColumns j (N+1) 5 = 18 := by
  exact P196.Direct196Nongrowth.OlderBranchSixthEighteen.two_nongrowing_after_growth_sixth_eighteen
    m k j N hm hk hj hN hmG hkNG hjNG hmk hkj hm4 hk4 hj4 hck4 hcj4 hH4

#print axioms P196.Direct196Nongrowth.OlderBranchSixthEighteen.two_nongrowing_after_growth_sixth_eighteen

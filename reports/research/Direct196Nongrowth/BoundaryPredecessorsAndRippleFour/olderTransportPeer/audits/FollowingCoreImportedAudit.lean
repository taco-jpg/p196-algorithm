import P196.Direct196Nongrowth.ThreeGrowingSevenEightFollowing

open DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Direct196Nongrowth.ThreeGrowingSevenEightFollowing
set_option autoImplicit false

example (f a e u : Nat → Nat) (N r : Nat)
    (hf : Admissible N f) (ha : Admissible (N + 1) a)
    (he : Admissible (N + 2) e) (hu : Admissible (N + 3) u)
    (hRoom : 6 ≤ N)
    (hFGrow : carry f N = 1)
    (hAGrow : carry a (N + 1) = 1)
    (hEGrow : carry e (N + 2) = 1)
    (hFA4 : a 4 = nextColumns f N 4)
    (hFA5 : a 5 = nextColumns f N 5)
    (hAE5 : e 5 = nextColumns a (N + 1) 5)
    (hEU5 : u 5 = nextColumns e (N + 2) 5)
    (hF3 : f 3 = 5)
    (hPhase : (r = 7 ∧ f 4 = 9) ∨ (r = 8 ∧ f 4 = 9) ∨
      (r = 7 ∧ f 4 = 18))
    (hA4 : a 4 = r + 7) (hE4 : e 4 = r - 2) :
    FollowingTransport f a e u N r := by
  exact P196.Direct196Nongrowth.ThreeGrowingSevenEightFollowing.three_growing_seven_eight_following_transport f a e u N r hf ha he hu hRoom hFGrow hAGrow hEGrow hFA4 hFA5 hAE5 hEU5 hF3 hPhase hA4 hE4

#print axioms P196.Direct196Nongrowth.ThreeGrowingSevenEightFollowing.three_growing_seven_eight_following_transport

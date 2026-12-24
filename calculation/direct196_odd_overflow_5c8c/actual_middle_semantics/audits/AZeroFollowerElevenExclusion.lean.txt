import P196.Direct196Overflow.AZeroFollowerElevenExclusion
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Overflow Direct196Overflow.AZeroFollowerElevenExclusion
set_option autoImplicit false
set_option Elab.async false

example : ∀ (L m : Nat) (f e d : Nat → Nat)
    (_hL : 2*m+13 ≤ L)
    (_hf : Admissible (L-1) f) (_he : Admissible L e)
    (_hfg : carry f (L-1) = 1) (_heg : carry e L = 0)
    (_hpf : wordPrefix f (m+5) =
      ZeroGapASecond.join [14,14,0] m 0 [5,9])
    (_hpe : wordPrefix e (m+5) = ZeroGapA.source m 15)
    (_hpd : wordPrefix d (m+5) = ZeroGapA.target m 11)
    (_hfe : ∀ j, j < L → nextColumns f (L-1) j = e j)
    (_hed : ∀ j, j < L → nextColumns e L j = d j),
    False :=
  @Direct196Overflow.AZeroFollowerElevenExclusion.physical_eleven_follower_impossible

example : ∀ (t L : Nat) (d : Nat → Nat) (_ht : 2 ≤ t)
    (_hcan : Canonical (orbit 196 t) d L)
    (_hfront : FirstHitTwoTailFrontier.TwoTailFrontier t L d),
    ZeroFollowerFrontier t L d :=
  @Direct196Overflow.AZeroFollowerElevenExclusion.two_tail_frontier_zero_follower

example : ∀ (t L : Nat) (d : Nat → Nat)
    (_hcan : Canonical (orbit 196 t) d L)
    (_hc : carry (columnSum d L) L = 1)
    (_hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (_hpal : Palindrome (orbit 196 (t+1))),
    ZeroFollowerFrontier t L d :=
  @Direct196Overflow.AZeroFollowerElevenExclusion.actual_first_hit_overflow_zero_follower_frontier

#print axioms Direct196Overflow.AZeroFollowerElevenExclusion.physical_eleven_follower_impossible
#print axioms Direct196Overflow.AZeroFollowerElevenExclusion.two_tail_frontier_zero_follower
#print axioms Direct196Overflow.AZeroFollowerElevenExclusion.actual_first_hit_overflow_zero_follower_frontier

import P196.Direct196Nongrowth.NOPQMixedSixthProfiles
open DecimalDigits FoldedDecimal
open P196.Direct196Nongrowth.NOPQMixedSixthProfiles
set_option autoImplicit false

example
(p o n : Nat → Nat) (W i : Nat)
    (hp : Admissible W p) (ho : Admissible W o)
    (hn : Admissible (W + 1) n)
    (hi0 : 0 < i) (hi : i < W)
    (hPZero : carry p W = 0) (hOGrow : carry o W = 1)
    (hPO : nextColumns p W i = o i)
    (hON : nextColumns o W i = n i)
    (hPorts : carry p i = 0 ∧ carry p (W - i) = 1 ∧
      carry o i = 0 ∧ o (i - 1) = 5 ∧
      carry o (W - i + 1) = 0 ∧ carry n (W + 1 - i) = 0) :
    carry p (i + 1) = 1 ∧
    carry o (W - i) = carry o (i + 1) ∧
    NineProfiles (p i) (o i) (n i)
      (carry p (W - 1 - i)) (carry o (i + 1)) :=
  nongrowing_growing_five_small_profiles
    p o n W i hp ho hn hi0 hi hPZero hOGrow hPO hON hPorts

#print axioms P196.Direct196Nongrowth.NOPQMixedSixthProfiles.nongrowing_growing_five_small_profiles

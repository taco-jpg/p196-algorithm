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

example
(p o n : Nat → Nat) (W : Nat)
    (hp : Admissible W p) (ho : Admissible W o)
    (hn : Admissible (W + 1) n) (hW : 6 < W)
    (hPZero : carry p W = 0) (hOGrow : carry o W = 1)
    (hNZero : carry n (W + 1) = 0)
    (hPO5 : nextColumns p W 5 = o 5)
    (hPO6 : nextColumns p W 6 = o 6)
    (hON6 : nextColumns o W 6 = n 6)
    (hNM5 : nextColumns n (W + 1) 5 = 9)
    (hValues : p 4 = 4 ∧ p 5 = 2 ∧ o 5 = 5 ∧ n 4 = 18 ∧ n 5 = 14) :
    carry p 7 = 1 ∧ carry o (W - 6) = carry o 7 ∧
    NineProfiles (p 6) (o 6) (n 6) (carry p (W - 7)) (carry o 7) :=
  sixth_profiles_from_retained_B
    p o n W hp ho hn hW hPZero hOGrow hNZero hPO5 hPO6 hON6 hNM5 hValues

#print axioms P196.Direct196Nongrowth.NOPQMixedSixthProfiles.sixth_profiles_from_retained_B

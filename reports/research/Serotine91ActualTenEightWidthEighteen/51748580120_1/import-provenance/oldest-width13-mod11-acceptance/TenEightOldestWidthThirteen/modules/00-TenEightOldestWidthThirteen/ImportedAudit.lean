import P196.Direct196Nongrowth.TenEightOldestWidthThirteen

open DecimalDigits Lychrel196
set_option autoImplicit false
set_option Elab.async false

example
    (n : Nat) (d : Nat → Nat) (hd : Canonical n d 13)
    (p : List Nat) (hp : p ∈ ([[10,2,8,5,5,8],[10,2,8,5,5,17],[10,11,8,5,5,8],[10,11,8,5,5,17],[10,11,8,5,14,8],[10,11,8,5,14,17]] : List (List Nat)))
    (hprefix : [columnSum d 13 0,columnSum d 13 1,columnSum d 13 2,columnSum d 13 3,columnSum d 13 4,columnSum d 13 5] = p)
    (hcenter : columnSum d 13 6 = 10) :
    step n % 11 ≠ 0 :=
  P196.Direct196Nongrowth.TenEightOldestWidthThirteen.canonical_step_mod_eleven_ne_zero
    n d hd p hp hprefix hcenter

example
    (n t : Nat) (hn : 0 < n) (ht : 5 ≤ t)
    (d : Nat → Nat) (hd : Canonical (orbit n t) d 13)
    (p : List Nat) (hp : p ∈ ([[10,2,8,5,5,8],[10,2,8,5,5,17],[10,11,8,5,5,8],[10,11,8,5,5,17],[10,11,8,5,14,8],[10,11,8,5,14,17]] : List (List Nat)))
    (hprefix : [columnSum d 13 0,columnSum d 13 1,columnSum d 13 2,columnSum d 13 3,columnSum d 13 4,columnSum d 13 5] = p)
    (hcenter : columnSum d 13 6 = 10) :
    False :=
  P196.Direct196Nongrowth.TenEightOldestWidthThirteen.numeric_after_five_no_oldest_thirteen
    n t hn ht d hd p hp hprefix hcenter

#print axioms P196.Direct196Nongrowth.TenEightOldestWidthThirteen.canonical_step_mod_eleven_ne_zero
#print axioms P196.Direct196Nongrowth.TenEightOldestWidthThirteen.numeric_after_five_no_oldest_thirteen

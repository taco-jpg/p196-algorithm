import P196.Direct196Nongrowth.PrePalindromeWidth

set_option autoImplicit false
set_option Elab.async false
open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.PrePalindromeWidth

example
    (s r T L : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 s) d L)
    (hpal : Palindrome (orbit 196 T))
    (hclock : T ≤ s + r) : 122 ≤ 4 * L + r := by
  exact width_lower_before_palindrome s r T L d hcan hpal hclock

example
    (s r T L i : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 s) d L)
    (hpal : Palindrome (orbit 196 T))
    (hclock : T ≤ s + r)
    (hmargin : 4 * (i + 3) + r < 122) : i + 3 < L := by
  exact room_before_palindrome s r T L i d hcan hpal hclock hmargin

example
    (t N : Nat) (m : Nat → Nat)
    (hm : Canonical (orbit 196 (t - 8)) m N)
    (hpal : Palindrome (orbit 196 (t + 7))) : 27 ≤ N := by
  exact eight_earlier_width_twentyseven t N m hm hpal

#print axioms Direct196Nongrowth.PrePalindromeWidth.width_lower_before_palindrome
#print axioms Direct196Nongrowth.PrePalindromeWidth.room_before_palindrome
#print axioms Direct196Nongrowth.PrePalindromeWidth.eight_earlier_width_twentyseven

import P196.Direct196Overflow.Finite110

/-!
SOURCE_ONLY_UNCOMPILED.
Reuse the accepted width bound and finite no-palindrome theorem through110.
Every statement retains the SAME numeric orbit and canonical source.
The actual24 corollary adds no time, width, residue, guard or first-hit premise.
-/
namespace Direct196Nongrowth.PrePalindromeWidth
open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
set_option autoImplicit false
set_option Elab.async false

private theorem palindrome_time_lower (T : Nat)
    (hpal : Palindrome (orbit 196 T)) : 111 ≤ T := by
  by_cases hearly : T ≤ 110
  · exact False.elim
      (Direct196Overflow.Finite110.no_palindrome_through_110 T hearly hpal)
  · omega

theorem width_lower_before_palindrome
    (s r T L : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 s) d L)
    (hpal : Palindrome (orbit 196 T))
    (hclock : T ≤ s + r) : 122 ≤ 4 * L + r := by
  obtain ⟨e, W, he, hwidth, _⟩ := numeric196_width_bounds s
  have hW : W = L :=
    (DecimalQuantitativeMass.decimalLength_of_canonical
      (orbit 196 s) e W he).symm.trans
    (DecimalQuantitativeMass.decimalLength_of_canonical
      (orbit 196 s) d L hcan)
  have hlower : s + 11 ≤ 4 * L := by
    simpa only [hW] using hwidth
  have hlate := palindrome_time_lower T hpal
  omega

/-- A concrete index/delay must discharge the displayed numeric margin. -/
theorem room_before_palindrome
    (s r T L i : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 s) d L)
    (hpal : Palindrome (orbit 196 T))
    (hclock : T ≤ s + r)
    (hmargin : 4 * (i + 3) + r < 122) : i + 3 < L := by
  have hwidth := width_lower_before_palindrome s r T L d hcan hpal hclock
  omega

/-- Exact actual24 clock. Finite110 derives enough time for subtraction;
no separate t>=8, lower-width or first-hit premise is introduced. -/
theorem eight_earlier_width_twentyseven
    (t N : Nat) (m : Nat → Nat)
    (hm : Canonical (orbit 196 (t - 8)) m N)
    (hpal : Palindrome (orbit 196 (t + 7))) : 27 ≤ N := by
  have hlate := palindrome_time_lower (t + 7) hpal
  have hclock : t + 7 ≤ (t - 8) + 15 := by omega
  have hwidth := width_lower_before_palindrome
    (t - 8) 15 (t + 7) N m hm hpal hclock
  omega

#print axioms width_lower_before_palindrome
#print axioms room_before_palindrome
#print axioms eight_earlier_width_twentyseven
end Direct196Nongrowth.PrePalindromeWidth

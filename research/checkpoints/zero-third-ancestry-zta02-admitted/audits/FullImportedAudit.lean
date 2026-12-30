import P196.Direct196Nongrowth.KFourUnitFourZeroThirdAncestryCore

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.KFourUnitFourZeroThirdAncestryCore

set_option autoImplicit false
set_option Elab.async false

example (q v : Nat → Nat) (H : Nat) : Prop :=
  SixNineZeroPorts q v H

example (q v : Nat → Nat) (H : Nat)
    (outer : q 0 = 3) (second : q 1 = 4) (third : q 2 = 10)
    (low1 : carry q 1 = 0) (low2 : carry q 2 = 0) (low3 : carry q 3 = 1)
    (back1 : carry q (H - 1) = 0) (back2 : carry q (H - 2) = 1)
    (back3 : carry q (H - 3) = 0)
    (digit0 : v 0 = 3) (digit_last : v (H - 1) = 3)
    (digit1 : v 1 = 4) (digit_penultimate : v (H - 2) = 5)
    (digit2 : v 2 = 0) (digit_third_high : v (H - 3) = 0) :
    SixNineZeroPorts q v H :=
  @SixNineZeroPorts.mk q v H outer second third low1 low2 low3 back1 back2 back3
    digit0 digit_last digit1 digit_penultimate digit2 digit_third_high

example
    (q p : Nat → Nat) (H i : Nat)
    (ha : Admissible H q) (hng : carry q H = 0) (hi : i < H)
    (hmap : nextColumns q H i = p i)
    (hlow : carry q i = 1) (hback : carry q (H - i) = 0)
    (hsmall : p i ≤ 9) :
    (q i = 9 ∧ p i = 9 ∧ carry q (i + 1) = 1 ∧
      carry q (H - 1 - i) = 0) ∨
    (q i ≤ 4 ∧ carry q (i + 1) = 0 ∧
      p i = 2 * q i + 1 + carry q (H - 1 - i) ∧
      (q i = 4 → carry q (H - 1 - i) = 0)) :=
  one_zero_preimage_low_step q p H i ha hng hi hmap hlow hback hsmall

example
    (n N H J : Nat) (u v : Nat → Nat)
    (hu : Canonical n u H) (hv : Canonical N v J)
    (hstep : step n = N) (hJ : 5 ≤ J)
    (h0 : columnSum v J 0 = 6) (h1 : columnSum v J 1 = 9)
    (h2 : columnSum v J 2 = 0) :
    SameIncomingDigits u v H J ∧ H = J ∧
      carry (columnSum u H) H = 0 ∧
      SixNineZeroPorts (columnSum u H) v H :=
  canonical_six_nine_zero_preimage n N H J u v hu hv hstep hJ h0 h1 h2

example
    (t J : Nat) (v : Nat → Nat)
    (hv : Canonical (orbit 196 (t - 10)) v J)
    (hJ : 5 ≤ J)
    (h0 : columnSum v J 0 = 6) (h1 : columnSum v J 1 = 9)
    (h2 : columnSum v J 2 = 0) :
    12 ≤ t ∧
      ∃ u : Nat → Nat,
        Canonical (orbit 196 (t - 11)) u J ∧
        step (orbit 196 (t - 11)) = orbit 196 (t - 10) ∧
        SameIncomingDigits u v J J ∧ carry (columnSum u J) J = 0 ∧
        SixNineZeroPorts (columnSum u J) v J :=
  actual_six_nine_zero_predecessor t J v hv hJ h0 h1 h2

#print axioms SixNineZeroPorts
#print axioms SixNineZeroPorts.mk
#print axioms one_zero_preimage_low_step
#print axioms canonical_six_nine_zero_preimage
#print axioms actual_six_nine_zero_predecessor

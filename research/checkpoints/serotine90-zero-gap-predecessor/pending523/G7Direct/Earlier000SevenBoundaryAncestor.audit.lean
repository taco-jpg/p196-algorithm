import P196.Direct196Nongrowth.Earlier000SevenBoundaryAncestor
open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000SevenBoundaryAncestor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

example
    (a previous low x y : Nat) (ha : a ≤ 18) (hx : x ≤ 1)
    (hCases : (previous = 9 ∧ low = 0 ∧ x = 0) ∨
      (previous = 18 ∧ low = 1))
    (hBack : x = (a + y) / 10)
    (hEmit : 9 = (a + low) % 10 + (previous + x) % 10) :
    a = 9 * x ∧ (a + low) / 10 = x := by
  exact nine_boundary_source a previous low x y ha hx hCases hBack hEmit

example
    (b : Nat → Nat) (H : Nat) (hb : Admissible H b) (hH : 6 ≤ H)
    (hPrior : (carry b H = 1 ∧ nextWidth b H = H + 1 ∧
      b 0 = 14 ∧ carry b 1 = 1 ∧
      ((b 1 = 2 ∧ carry b 2 = 0 ∧ carry b (H - 1) = 0) ∨
       (b 1 = 11 ∧ carry b 2 = 1 ∧ carry b (H - 1) = 1)) ∧
      ((b 2 = 2 ∧ carry b 3 = 0 ∧ carry b (H - 2) = 0) ∨
       (b 2 = 11 ∧ carry b 3 = 1 ∧ carry b (H - 2) = 1)) ∧
      carry b (H - 3) ≤ 1))
    (hS3 : nextColumns b H 3 = 11)
    (hS4 : nextColumns b H 4 = 9) :
    (carry b H = 1 ∧ nextWidth b H = H + 1 ∧
      b 0 = 14 ∧ carry b 1 = 1 ∧
      ((b 1 = 2 ∧ carry b 2 = 0 ∧ carry b (H - 1) = 0) ∨
       (b 1 = 11 ∧ carry b 2 = 1 ∧ carry b (H - 1) = 1)) ∧
      ((b 2 = 2 ∧ carry b 3 = 0 ∧ carry b (H - 2) = 0) ∨
       (b 2 = 11 ∧ carry b 3 = 1 ∧ carry b (H - 2) = 1)) ∧
      carry b (H - 3) ≤ 1) ∧
    b 4 = 9 * carry b (H - 4) ∧
    carry b 5 = carry b (H - 4) ∧ nextColumns b H 5 ≤ 10 := by
  exact growing_eleven_nine_next_le_ten b H hb hH hPrior hS3 hS4

example
    (a b c x y z : Nat) (ha : a ≤ 10) (hx : x ≤ 1) (hz : z ≤ 1)
    (hSBack : 1 = (a + x) / 10)
    (hSQ : b = (a + 1) % 10 + (a + x) % 10)
    (hQBack : y = (b + z) / 10)
    (hQU : c = b % 10 + y % 10) :
    b ≤ 2 ∧ y = 0 ∧ c ≤ 2 := by
  exact flat_nine_zero_growing_next_upper a b c x y z ha hx hz hSBack hSQ hQBack hQU

example
    (s q u : Nat → Nat) (J K L : Nat)
    (hs : Admissible J s) (hq : Admissible K q) (hJ : 6 ≤ J)
    (hKJ : K = J) (hLK : L = K + 1)
    (hcS : carry s J = 0) (hcQ : carry q K = 1)
    (hMapS : ∀ i, i < K → nextColumns s J i = q i)
    (hMapQ : ∀ i, i < L → nextColumns q K i = u i)
    (hS5 : s 5 ≤ 10) (hSLow5 : carry s 5 = 1)
    (hSBack5 : carry s (J - 5) = 1)
    (hQ4 : q 4 = 0) (hQLow5 : carry q 5 = 0) :
    q 5 ≤ 2 ∧ carry q (K - 5) = 0 ∧ u 5 ≤ 2 := by
  exact physical_flat_nine_zero_growing_next_upper s q u J K L hs hq hJ hKJ hLK hcS hcQ hMapS hMapQ hS5 hSLow5 hSBack5 hQ4 hQLow5

#print axioms P196.Direct196Nongrowth.Earlier000SevenBoundaryAncestor.nine_boundary_source
#print axioms P196.Direct196Nongrowth.Earlier000SevenBoundaryAncestor.growing_eleven_nine_next_le_ten
#print axioms P196.Direct196Nongrowth.Earlier000SevenBoundaryAncestor.flat_nine_zero_growing_next_upper
#print axioms P196.Direct196Nongrowth.Earlier000SevenBoundaryAncestor.physical_flat_nine_zero_growing_next_upper

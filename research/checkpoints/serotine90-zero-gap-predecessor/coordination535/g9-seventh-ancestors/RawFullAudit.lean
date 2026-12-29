import P196.Direct196Nongrowth.Earlier000NineThirteenFourSeventhAncestors
open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000NineThirteenFourSeventhAncestors
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

example
    (u q s z e : Nat)
    (hz : z ≤ 1) (he : e ≤ 1) (hs : s ≤ 18)
    (hu : u = 5 ∨ u = 6 ∨ u = 7)
    (hQ : q = (u - 4) + 9 * z)
    (hReverse : 1 = (s + e) / 10)
    (hEmit : q = (s + 1) % 10 + (s + e) % 10) :
    10 ≤ s ∧ s ≤ 15 ∧ NineThirteenFourSeventhAncestorRows u q s z e := by
  exact seventh_ancestor_rows u q s z e hz he hs hu hQ hReverse hEmit

example
    (s q u : Nat → Nat) (J K : Nat)
    (hs : Admissible J s) (hq : Admissible K q)
    (hJ : 7 ≤ J) (hK : 7 ≤ K)
    (hFlat : carry s J = 0) (hGrow : carry q K = 1)
    (hMapS6 : nextColumns s J 6 = q 6)
    (hMapQ6 : nextColumns q K 6 = u 6)
    (hS5 : s 5 = 11) (hQ5 : q 5 = 4)
    (hSBack6 : carry s (J - 6) = 1)
    (hU6 : u 6 = 5 ∨ u 6 = 6 ∨ u 6 = 7) :
    NineThirteenFourSeventhAncestorResult s q u J K := by
  exact physical_nine_thirteen_four_seventh_ancestors s q u J K hs hq hJ hK hFlat hGrow hMapS6 hMapQ6 hS5 hQ5 hSBack6 hU6

example
    (u q s z e : Nat)
    (hz : z ≤ 1) (he : e ≤ 1) (hs : s ≤ 18)
    (hu : u = 5 ∨ u = 6 ∨ u = 7)
    (hQ : q = (u - 4) + 9 * z)
    (hReverse : 1 = (s + e) / 10)
    (hEmit : q = (s + 1) % 10 + (s + e) % 10) :
    10 ≤ s ∧ s ≤ 15 ∧ ((u = 5 ∧ q = 1 ∧ s = 10 ∧ z = 0 ∧ e = 0) ∨
  (u = 5 ∧ q = 10 ∧ s = 14 ∧ z = 1 ∧ e = 1) ∨
  (u = 6 ∧ q = 2 ∧ s = 10 ∧ z = 0 ∧ e = 1) ∨
  (u = 6 ∧ q = 11 ∧ s = 15 ∧ z = 1 ∧ e = 0) ∨
  (u = 7 ∧ q = 3 ∧ s = 11 ∧ z = 0 ∧ e = 0) ∨
  (u = 7 ∧ q = 12 ∧ s = 15 ∧ z = 1 ∧ e = 1)) := by
  exact seventh_ancestor_rows u q s z e hz he hs hu hQ hReverse hEmit

example
    (s q u : Nat → Nat) (J K : Nat)
    (hs : Admissible J s) (hq : Admissible K q)
    (hJ : 7 ≤ J) (hK : 7 ≤ K)
    (hFlat : carry s J = 0) (hGrow : carry q K = 1)
    (hMapS6 : nextColumns s J 6 = q 6)
    (hMapQ6 : nextColumns q K 6 = u 6)
    (hS5 : s 5 = 11) (hQ5 : q 5 = 4)
    (hSBack6 : carry s (J - 6) = 1)
    (hU6 : u 6 = 5 ∨ u 6 = 6 ∨ u 6 = 7) :
    (carry q 7 = carry q (K - 6) ∧ carry s 7 = 1 ∧
  ((fun (u q s z e : Nat) =>
  (u = 5 ∧ q = 1 ∧ s = 10 ∧ z = 0 ∧ e = 0) ∨
  (u = 5 ∧ q = 10 ∧ s = 14 ∧ z = 1 ∧ e = 1) ∨
  (u = 6 ∧ q = 2 ∧ s = 10 ∧ z = 0 ∧ e = 1) ∨
  (u = 6 ∧ q = 11 ∧ s = 15 ∧ z = 1 ∧ e = 0) ∨
  (u = 7 ∧ q = 3 ∧ s = 11 ∧ z = 0 ∧ e = 0) ∨
  (u = 7 ∧ q = 12 ∧ s = 15 ∧ z = 1 ∧ e = 1)) (u 6) (q 6) (s 6) (carry q (K - 6)) (carry s (J - 7)))) := by
  exact physical_nine_thirteen_four_seventh_ancestors s q u J K hs hq hJ hK hFlat hGrow hMapS6 hMapQ6 hS5 hQ5 hSBack6 hU6

#print axioms seventh_ancestor_rows
#print axioms physical_nine_thirteen_four_seventh_ancestors

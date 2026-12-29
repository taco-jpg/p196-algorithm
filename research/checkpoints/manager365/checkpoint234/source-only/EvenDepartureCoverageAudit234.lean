import P196.Direct196Nongrowth.KFourUnitFourEvenDepartureCoverageCore

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourGenuinePrefixCore
open Direct196Nongrowth.KFourUnitFourOddDepartureCoverageCore
open Direct196Nongrowth.KFourUnitFourEvenDepartureCoverageCore

set_option autoImplicit false
set_option Elab.async false

example (s : PrefixCut) : Prop := SelectedEvenCut s

example
    (s t : PrefixCut) (p q z y a : Nat)
    (hI : PrefixInvariant s) (hEdge : DepartureEdge s t p q z y a)
    (hEven : s.previousQ % 2 = 0) :
    SelectedEvenCut s := by
  exact even_departure_profiles s t p q z y a hI hEdge hEven

example
    (P Q Z Y A : Nat → Nat) (K m j : Nat)
    (hR : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hInvariant : PrefixInvariant (samePrefixCut P Q Z Y K j))
    (hj : 3 ≤ j) (hBad : j < m)
    (hLower : 4 ≤ A j) (hUpper : A j ≤ 8)
    (hEven : Q (j - 1) % 2 = 0) :
    SelectedEvenCut (samePrefixCut P Q Z Y K j) := by
  exact bad_order_even_departure_profiles P Q Z Y A K m j hR hFirst hInvariant hj hBad hLower hUpper hEven

example
    (P Q Z Y A : Nat → Nat) (K m j : Nat)
    (hR : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hInvariant : PrefixInvariant (samePrefixCut P Q Z Y K j))
    (hj : 3 ≤ j) (hBad : j < m)
    (hLower : 4 ≤ A j) (hUpper : A j ≤ 8) :
    SelectedOddCut (samePrefixCut P Q Z Y K j) ∨
    SelectedEvenCut (samePrefixCut P Q Z Y K j) := by
  exact bad_order_departure_coverage P Q Z Y A K m j hR hFirst hInvariant hj hBad hLower hUpper

#check @SelectedEvenCut
#print axioms SelectedEvenCut
#check @even_departure_profiles
#print axioms even_departure_profiles
#check @bad_order_even_departure_profiles
#print axioms bad_order_even_departure_profiles
#check @bad_order_departure_coverage
#print axioms bad_order_departure_coverage

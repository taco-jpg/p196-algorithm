import P196.Direct196Nongrowth.KFourUnitFourOddDepartureCoverageCore

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourGenuinePrefixCore
open Direct196Nongrowth.KFourUnitFourOddDepartureCoverageCore

set_option autoImplicit false
set_option Elab.async false

example (s t : PrefixCut) (p q z y a : Nat) : Prop :=
  DepartureEdge s t p q z y a

example (s : PrefixCut) (c : PrefixCandidate) : Nat := candidateA s c

example (s : PrefixCut) : Prop := SelectedOddCut s

example
    (s t : PrefixCut) (p q z y a : Nat)
    (hI : PrefixInvariant s) (hEdge : DepartureEdge s t p q z y a)
    (hOdd : s.previousQ % 2 = 1) (hQ : q = 9) :
    SelectedOddCut s := by
  exact odd_departure_profiles s t p q z y a hI hEdge hOdd hQ

example
    (P Q Z Y A : Nat → Nat) (K m j : Nat)
    (hR : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hInvariant : PrefixInvariant (samePrefixCut P Q Z Y K j))
    (hj : 3 ≤ j) (hBad : j < m)
    (hLower : 4 ≤ A j) (hUpper : A j ≤ 8)
    (hOdd : Q (j - 1) % 2 = 1) :
    SelectedOddCut (samePrefixCut P Q Z Y K j) := by
  exact bad_order_odd_departure_profiles P Q Z Y A K m j hR hFirst hInvariant hj hBad hLower hUpper hOdd

#check @DepartureEdge
#print axioms DepartureEdge
#check @candidateA
#print axioms candidateA
#check @SelectedOddCut
#print axioms SelectedOddCut
#check @odd_departure_profiles
#print axioms odd_departure_profiles
#check @bad_order_odd_departure_profiles
#print axioms bad_order_odd_departure_profiles

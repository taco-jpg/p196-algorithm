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


example
    (s t : PrefixCut) (p q z y a : Nat)
    (h : DepartureEdge s t p q z y a) :
    (prefixCandidate s p t.pBack t.qBack t.zBack t.yBack).target = t ∧
    (prefixCandidate s p t.pBack t.qBack t.zBack t.yBack).q = q ∧
    (prefixCandidate s p t.pBack t.qBack t.zBack t.yBack).z = z ∧
    (prefixCandidate s p t.pBack t.qBack t.zBack t.yBack).y = y := by
  exact departure_candidate_equations s t p q z y a h

example
    (P Q Z Y A : Nat → Nat) (K i : Nat)
    (hR : FourStepRows P Q Z Y A K) (hi0 : 0 < i) (hi : i < K)
    (hPL : carry P i = 0) (hPLNext : carry P (i + 1) = 0)
    (hSmall : P i ≤ 9) (hLower : 4 ≤ A i) (hUpper : A i ≤ 8) :
    DepartureEdge (samePrefixCut P Q Z Y K i)
      (samePrefixCut P Q Z Y K (i + 1)) (P i) (Q i) (Z i) (Y i) (A i) := by
  exact same_departure_edge P Q Z Y A K i hR hi0 hi hPL hPLNext hSmall hLower hUpper

#check @departure_candidate_equations
#print axioms departure_candidate_equations
#check @same_departure_edge
#print axioms same_departure_edge

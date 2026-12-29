import P196.Direct196Nongrowth.KFourUnitFourGenuinePrefixCore

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourGenuinePrefixCore
set_option autoImplicit false

example
    (s t : PrefixCut) (p q z y : Nat)
    (hI : PrefixInvariant s) (hE : PrefixEdge s t p q z y) :
    PrefixInvariant t := by
  exact prefix_invariant_step s t p q z y hI hE

#print axioms prefix_invariant_step

example
    (s t : PrefixCut) (p q z y : Nat)
    (hI : PrefixInvariant s) (hE : PrefixEdge s t p q z y) :
    ¬ (s.previousQ = 9 ∧ q = 9) := by
  exact prefix_invariant_no_double_nine s t p q z y hI hE

#print axioms prefix_invariant_no_double_nine

example
    (P Q Z Y A : Nat → Nat) (K i : Nat)
    (hR : FourStepRows P Q Z Y A K) (hi0 : 0 < i) (hi : i < K)
    (hPL : carry P i = 0) (hPLNext : carry P (i + 1) = 0)
    (hSmall : P i ≤ 9) (hNine : A i = 9) :
    PrefixEdge (samePrefixCut P Q Z Y K i)
      (samePrefixCut P Q Z Y K (i + 1)) (P i) (Q i) (Z i) (Y i) := by
  exact same_prefix_edge P Q Z Y A K i hR hi0 hi hPL hPLNext hSmall hNine

#print axioms same_prefix_edge

example
    (P Q Z Y A : Nat → Nat) (K m : Nat)
    (hR : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hInitial : PrefixInitial P Q Z Y K 3)
    (hBand : ∀ i, 3 ≤ i → i < m → A i = 9) :
    ∀ i, 3 ≤ i → i ≤ m → PrefixInvariant (samePrefixCut P Q Z Y K i) := by
  exact first_high_prefix_invariant P Q Z Y A K m hR hFirst hInitial hBand

#print axioms first_high_prefix_invariant

example
    (P Q Z Y A : Nat → Nat) (K m : Nat)
    (hR : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hInitial : PrefixInitial P Q Z Y K 3)
    (hBand : ∀ i, 3 ≤ i → i < m → A i = 9) :
    ¬ (Q (m - 2) = 9 ∧ Q (m - 1) = 9) := by
  exact first_high_preceding_pair_impossible P Q Z Y A K m hR hFirst hInitial hBand

#print axioms first_high_preceding_pair_impossible

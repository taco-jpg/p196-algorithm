import P196.Direct196Nongrowth.KFourUnitFourZeroThirdOrderReductionCore

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourGenuinePrefixCore
open Direct196Nongrowth.KFourUnitFourZeroThirdOrderReductionCore

set_option autoImplicit false
set_option Elab.async false

example (P : Nat → Nat) (K a m j : Nat)
    (hFirst : FirstHighCut P K a m) :
    (m ≤ j ↔ ∃ i, i ≤ j ∧ carry P (i + 1) = 1) := by
  exact first_high_order_iff_prefix_overflow P K a m j hFirst

example (P Q Z Y A : Nat → Nat) (K m j : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hInitial : PrefixInitial P Q Z Y K 3)
    (hBand : ∀ i, 3 ≤ i → i < j → A i = 9)
    (hj : 3 ≤ j) (hBad : j < m) :
    BadOrderGenuineCut P Q Z Y K j := by
  exact bad_order_genuine_cut P Q Z Y A K m j
    hRows hFirst hInitial hBand hj hBad

example (P Q Z Y : Nat → Nat) (K j : Nat) : Prop :=
  BadOrderGenuineCut P Q Z Y K j

#print axioms first_high_order_iff_prefix_overflow
#print axioms bad_order_genuine_cut
#print axioms BadOrderGenuineCut

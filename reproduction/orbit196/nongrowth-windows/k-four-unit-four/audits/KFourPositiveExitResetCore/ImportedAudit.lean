import P196.Direct196Nongrowth.KFourPositiveExitResetCore

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap Direct196Nongrowth
open Direct196Nongrowth.KFourPositiveSecondCore
open Direct196Nongrowth.KFourPositiveContinuationCore
open Direct196Nongrowth.KFourPositiveResetCore
open Direct196Nongrowth.KFourPositiveQuartetCore
open Direct196Nongrowth.KFourPositiveExitResetCore
set_option autoImplicit false
set_option Elab.async false

example (q : Nat → Nat) (L a n : Nat)
    (hC : LowWordContext q L) (hs : TripleLowCut q L a)
    (hroom : a+n≤L) (hband : ∀ i, a≤i → i<a+n → q i=0) :
    TripleLowCut q L (a+n) ∧
      (∀ i, a≤i → i<a+n → row1 q L i≤1 ∧ row2 q L i≤3)  := by
  exact @Direct196Nongrowth.KFourPositiveExitResetCore.zero_band_low_cuts q L a n hC hs hroom hband

#print axioms Direct196Nongrowth.KFourPositiveExitResetCore.zero_band_low_cuts

example (q : Nat → Nat) (L j : Nat)
    (hC : LowWordContext q L) (hstart : TripleLowCut q L 2)
    (hj : 2≤j) (hroom : j+1<L) (hband : ∀ i, 2≤i → i<j → q i=0)
    (hlo : 1≤q j) (hhi : q j≤9) :
    TripleLowCut q L j ∧ FirstExitResetCases q L j  := by
  exact @Direct196Nongrowth.KFourPositiveExitResetCore.first_exit_reset_cases q L j hC hstart hj hroom hband hlo hhi

#print axioms Direct196Nongrowth.KFourPositiveExitResetCore.first_exit_reset_cases

example (q : Nat → Nat) (L : Nat) : Prop  := by
  exact @Direct196Nongrowth.KFourPositiveExitResetCore.LowWordContext q L

example (q : Nat → Nat) (L i : Nat) : Prop  := by
  exact @Direct196Nongrowth.KFourPositiveExitResetCore.TripleLowCut q L i

example (q : Nat → Nat) (L i : Nat) : Prop  := by
  exact @Direct196Nongrowth.KFourPositiveExitResetCore.FirstExitResetCases q L i


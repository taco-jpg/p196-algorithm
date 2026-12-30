import P196.Direct196Nongrowth.KFourUnitFourZeroThirdFirstResetCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourZeroThirdFirstResetCore

set_option autoImplicit false
set_option Elab.async false

example (S P Q Z Y A : Nat → Nat) (K i : Nat) : Prop :=
  EarlierBandEquation S P Q Z Y A K i

example
    (S P Q Z Y A : Nat → Nat) (K m i : Nat)
    (hS : Admissible K S) (hSng : carry S K = 0)
    (hSP : ∀ r, r < K → nextColumns S K r = P r)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hi3 : 3 ≤ i) (him : i < m) :
    EarlierBandEquation S P Q Z Y A K i :=
  earlier_band_equation S P Q Z Y A K m i hS hSng hSP hRows hFirst hi3 him

example
    (S P Q Z Y A : Nat → Nat) (K m j : Nat)
    (hS : Admissible K S) (hSng : carry S K = 0)
    (hSP : ∀ i, i < K → nextColumns S K i = P i)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hSlow : carry S 3 = 1) (hSback : backCarry S K 3 = 0)
    (hPback : backCarry P K 3 = 0)
    (hQprev : Q 2 = 0) (hQlow : carry Q 3 = 0)
    (hQback : backCarry Q K 2 = 0)
    (hZlow : carry Z 3 = 1) (hZback : backCarry Z (K + 1) 3 = 0)
    (hYlow : carry Y 3 = 0) (hYback : backCarry Y (K + 1) 3 = 1)
    (hj : 3 ≤ j) (hBand : ∀ i, 3 ≤ i → i < j → A i = 9)
    (hAj : A j ≤ 8) (hjm : j < m) :
    S 3 ≤ 4 ∧ carry S 4 = 0 ∧
      P 3 = 2 * S 3 + 1 + backCarry S K 4 ∧
      backCarry S K 4 ≤ 1 ∧
      (S 3 = 4 → backCarry S K 4 = 0) :=
  first_source_reset_at_three S P Q Z Y A K m j hS hSng hSP hRows hFirst
    hSlow hSback hPback hQprev hQlow hQback hZlow hZback hYlow hYback
    hj hBand hAj hjm

#print axioms EarlierBandEquation
#print axioms earlier_band_equation
#print axioms first_source_reset_at_three

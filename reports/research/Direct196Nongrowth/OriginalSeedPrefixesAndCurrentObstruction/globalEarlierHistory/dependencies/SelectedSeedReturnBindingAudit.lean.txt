import P196.Direct196Nongrowth.SelectedSeedReturnBinding

open Lychrel196 DecimalDigits FoldedDecimal
open Audit295.Original24GlobalInterface

set_option autoImplicit false

example
    (T ell W : Nat) (D E G : Digits)
    (q : Original24Inputs (T-6))
    (hCommon : CommonFrame T ell D)
    (hK3 : K3NotNine T ell W D E G)
    (hEntry : FutureGuardEntry q) :
    SameReturnMap T ell W (T-6) D E G q := by
  exact P196.Direct196Nongrowth.SelectedSeedReturnBinding.selected_seed_return_binding T ell W D E G q hCommon hK3 hEntry

example : ReturnBindingObligation := by
  intro T ell W D E G q hCommon hK3 hEntry
  exact P196.Direct196Nongrowth.SelectedSeedReturnBinding.selected_seed_return_binding T ell W D E G q hCommon hK3 hEntry

#print axioms P196.Direct196Nongrowth.SelectedSeedReturnBinding.selected_seed_return_binding

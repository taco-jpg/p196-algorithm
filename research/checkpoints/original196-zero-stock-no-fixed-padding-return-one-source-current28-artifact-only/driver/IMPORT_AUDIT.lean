import P196.OriginalCountObserver.QuietGapNoFixedPaddingReturn

namespace P196.OriginalCountObserver.QuietGapNoFixedPaddingReturnAudit
open Agent107.FoldedTransducer (Word)
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalCountObserver.QuietGapCompleteCaps
open P196.OriginalCountObserver.QuietGapNoFixedPaddingReturn
set_option autoImplicit false

example : Word → Nat → Prop :=
  P196.OriginalCountObserver.QuietGapNoFixedPaddingReturn.ZeroStock

example : Nat → Word → Word :=
  P196.OriginalCountObserver.QuietGapNoFixedPaddingReturn.forward

theorem zero_stock_step (w : Word) (n : Nat)
    (hr : Ready w) (hz : ZeroStock w (n+1)) :
    ZeroStock (stepWord w) n :=
  P196.OriginalCountObserver.QuietGapNoFixedPaddingReturn.zero_stock_step w n hr hz

theorem nine_caps_no_return_before_contact
    (d k j : Nat) (hk : d < k)
    (cap target : List Nat)
    (hc : cap ∈ overflowNineCaps) (htarget : target ∈ overflowNineCaps) :
    forward (d+1) ⟨cap ++ List.replicate k 9,none⟩ ≠
      ⟨target ++ List.replicate j 9,none⟩ :=
  P196.OriginalCountObserver.QuietGapNoFixedPaddingReturn.nine_caps_no_return_before_contact
    d k j hk cap target hc htarget

#print axioms P196.OriginalCountObserver.QuietGapNoFixedPaddingReturnAudit.zero_stock_step
#print axioms P196.OriginalCountObserver.QuietGapNoFixedPaddingReturnAudit.nine_caps_no_return_before_contact

end P196.OriginalCountObserver.QuietGapNoFixedPaddingReturnAudit

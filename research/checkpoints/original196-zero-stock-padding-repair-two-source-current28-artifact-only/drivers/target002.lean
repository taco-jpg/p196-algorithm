import P196.OriginalCountObserver.QuietGapPaddingCommutation

namespace P196.OriginalCountObserver.QuietGapPaddingCommutationAudit

open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalCountObserver.QuietGapNoFixedPaddingReturn
open P196.OriginalCountObserver.FirstHit89QuietGapFamily
open P196.OriginalCountObserver.QuietGapPaddingCommutation

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

example : Word → Nat → Word := padZero
example : Nat → Word := diagonal

theorem step_pad_zero (w : Word) (k : Nat)
    (hr : Ready w) (hz : ZeroStock w 1) :
    stepWord (padZero w k) = padZero (stepWord w) k :=
  P196.OriginalCountObserver.QuietGapPaddingCommutation.step_pad_zero w k hr hz

theorem forward_pad_zero (n k : Nat) (w : Word)
    (hr : Ready w) (hz : ZeroStock w n) :
    forward n (padZero w k) = padZero (forward n w) k :=
  P196.OriginalCountObserver.QuietGapPaddingCommutation.forward_pad_zero n k w hr hz

theorem family_diagonal_padding (d k : Nat) :
    forward d (family (d+k)) = padZero (forward d (family d)) k :=
  P196.OriginalCountObserver.QuietGapPaddingCommutation.family_diagonal_padding d k

theorem diagonal_zero : diagonal 0 = family 0 :=
  P196.OriginalCountObserver.QuietGapPaddingCommutation.diagonal_zero

theorem diagonal_succ (n : Nat) :
    diagonal (n+1) = stepWord (padZero (diagonal n) 1) :=
  P196.OriginalCountObserver.QuietGapPaddingCommutation.diagonal_succ n

theorem family_before_split (r k : Nat) (hrk : r ≤ k) :
    forward r (family k) = padZero (diagonal r) (k-r) :=
  P196.OriginalCountObserver.QuietGapPaddingCommutation.family_before_split r k hrk

theorem family_after_split (r k : Nat) (hkr : k ≤ r) :
    forward r (family k) = forward (r-k) (diagonal k) :=
  P196.OriginalCountObserver.QuietGapPaddingCommutation.family_after_split r k hkr

#print axioms P196.OriginalCountObserver.QuietGapPaddingCommutationAudit.step_pad_zero
#print axioms P196.OriginalCountObserver.QuietGapPaddingCommutationAudit.forward_pad_zero
#print axioms P196.OriginalCountObserver.QuietGapPaddingCommutationAudit.family_diagonal_padding
#print axioms P196.OriginalCountObserver.QuietGapPaddingCommutationAudit.diagonal_zero
#print axioms P196.OriginalCountObserver.QuietGapPaddingCommutationAudit.diagonal_succ
#print axioms P196.OriginalCountObserver.QuietGapPaddingCommutationAudit.family_before_split
#print axioms P196.OriginalCountObserver.QuietGapPaddingCommutationAudit.family_after_split

end P196.OriginalCountObserver.QuietGapPaddingCommutationAudit

import P196.N228RootPrefix818.Data

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source10_16 : List (List Nat) := [[10,8,12]]

def indices10_16 : List (Nat × Nat) := [(114,114)]

theorem checked10_16 : stepCheck (tableFrame 10) source10_16 prefixes11 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 10) prefixes11
    source10_16 indices10_16 (by decide +kernel)

#print axioms checked10_16

end N228RootPrefix818

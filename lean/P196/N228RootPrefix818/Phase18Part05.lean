import P196.N228RootPrefix818.Data

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source18_20 : List (List Nat) := [[16,9,11]]

def indices18_20 : List (Nat × Nat) := [(287,287)]

theorem checked18_20 : stepCheck (tableFrame 18) source18_20 prefixes19 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 18) prefixes19
    source18_20 indices18_20 (by decide +kernel)

#print axioms checked18_20

end N228RootPrefix818

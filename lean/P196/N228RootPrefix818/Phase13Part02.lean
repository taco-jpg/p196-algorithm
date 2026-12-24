import P196.N228RootPrefix818.Data

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source13_8 : List (List Nat) := [[12,9,9]]

def indices13_8 : List (Nat × Nat) := [(0,0)]

theorem checked13_8 : stepCheck (tableFrame 13) source13_8 prefixes14 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 13) prefixes14
    source13_8 indices13_8 (by decide +kernel)

#print axioms checked13_8

end N228RootPrefix818

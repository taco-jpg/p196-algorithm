import P196.N228RootPrefix818.Data

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source15_192 : List (List Nat) := N228RootPrefix1817.extendOne [[14,17,9]]

def indices15_192 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem checked15_192 : stepCheck (tableFrame 15) source15_192 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16
    source15_192 indices15_192 (by decide +kernel)

#print axioms checked15_192

end N228RootPrefix818

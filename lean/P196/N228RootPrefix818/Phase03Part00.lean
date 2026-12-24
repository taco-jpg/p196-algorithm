import P196.N228RootPrefix818.Data

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source3_0 : List (List Nat) := [[10,12,5],[10,12,6],[10,12,14],[10,12,15],[10,13,6],[10,13,7],[10,13,8],[10,13,9],[10,13,10],[10,13,11],[10,13,12],[10,13,13],[10,13,14],[10,13,15],[10,13,16]]

def indices3_0 : List (Nat × Nat) := [(0,1),(2,3),(4,5),(6,7),(9,10),(11,12),(13,14),(8,15),(16,17),(18,19),(20,21),(22,23),(24,25),(26,27),(28,29)]

theorem checked3_0 : stepCheck (tableFrame 3) source3_0 prefixes4 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 3) prefixes4
    source3_0 indices3_0 (by decide +kernel)

#print axioms checked3_0

end N228RootPrefix818

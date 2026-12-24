import P196.N228RootPrefix818.Data

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source1_0 : List (List Nat) := [[12,17,8],[12,17,9],[12,17,10],[12,17,11],[12,17,12],[12,17,13],[12,17,14],[12,17,15],[12,17,16],[12,17,17],[12,17,18]]

def indices1_0 : List (Nat × Nat) := [(1,2),(0,3),(4,5),(6,7),(8,9),(10,11),(12,13),(14,15),(16,17),(18,19),(20,21)]

theorem checked1_0 : stepCheck (tableFrame 1) source1_0 prefixes2 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 1) prefixes2
    source1_0 indices1_0 (by decide +kernel)

#print axioms checked1_0

end N228RootPrefix818

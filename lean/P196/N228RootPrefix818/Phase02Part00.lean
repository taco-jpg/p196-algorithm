import P196.N228RootPrefix818.Data

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source2_0 : List (List Nat) := [[6,15,9],[6,15,17],[6,15,18],[6,16,0],[6,16,1],[6,16,2],[6,16,3],[6,16,4],[6,16,5],[6,16,6],[6,16,7],[6,16,8],[6,16,9],[6,16,10],[6,16,11],[6,16,12],[6,16,13],[6,16,14],[6,16,15],[6,16,16],[6,16,17],[6,16,18]]

def indices2_0 : List (Nat × Nat) := [(0,1),(2,2),(3,3),(5,5),(6,6),(7,7),(8,8),(9,9),(10,10),(11,11),(12,12),(13,13),(4,5),(6,6),(7,7),(8,8),(9,9),(10,10),(11,11),(12,12),(13,13),(14,14)]

theorem checked2_0 : stepCheck (tableFrame 2) source2_0 prefixes3 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 2) prefixes3
    source2_0 indices2_0 (by decide +kernel)

#print axioms checked2_0

end N228RootPrefix818

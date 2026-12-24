import P196.N228RootPrefix818.Data

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source4_0 : List (List Nat) := [[2,5,11],[2,5,12],[2,5,13],[2,5,14],[2,6,9],[2,6,10],[2,6,11],[2,6,12],[2,7,9],[2,7,13],[2,7,14],[2,7,15],[2,7,16],[2,7,17],[2,7,18],[2,8,0],[2,8,1],[2,8,2],[2,8,3],[2,8,4],[2,8,5],[2,8,6],[2,8,7],[2,8,8],[2,8,9],[2,8,10],[2,8,11],[2,8,12],[2,8,13],[2,8,14]]

def indices4_0 : List (Nat × Nat) := [(0,0),(1,1),(2,2),(3,3),(7,8),(4,4),(5,5),(6,6),(14,15),(9,9),(10,10),(11,11),(12,12),(13,13),(14,14),(16,16),(17,17),(18,18),(19,19),(20,20),(21,21),(22,22),(23,23),(24,24),(25,26),(17,17),(18,18),(19,19),(20,20),(21,21)]

theorem checked4_0 : stepCheck (tableFrame 4) source4_0 prefixes5 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 4) prefixes5
    source4_0 indices4_0 (by decide +kernel)

#print axioms checked4_0

end N228RootPrefix818

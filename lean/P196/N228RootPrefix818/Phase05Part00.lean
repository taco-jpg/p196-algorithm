import P196.N228RootPrefix818.Data

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source5_0 : List (List Nat) := [[3,7,7],[3,7,8],[3,7,9],[3,7,10],[3,8,7],[3,8,8],[3,8,9],[3,8,15],[3,8,16],[3,9,11],[3,9,12],[3,9,13],[3,9,14],[3,9,15],[3,9,16],[3,9,17],[3,10,8],[3,10,9],[3,10,10],[3,10,11],[3,10,12],[3,10,13],[3,10,14],[3,10,15],[3,10,16],[3,10,17],[3,10,18]]

def indices5_0 : List (Nat × Nat) := [(0,1),(2,3),(4,7),(5,6),(8,9),(10,11),(12,13),(14,15),(16,17),(40,41),(42,43),(44,45),(46,47),(48,49),(50,51),(52,53),(19,20),(18,21),(22,23),(24,25),(26,27),(28,29),(30,31),(32,33),(34,35),(36,37),(38,39)]

theorem checked5_0 : stepCheck (tableFrame 5) source5_0 prefixes6 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 5) prefixes6
    source5_0 indices5_0 (by decide +kernel)

#print axioms checked5_0

end N228RootPrefix818

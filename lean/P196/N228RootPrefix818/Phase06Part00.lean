import P196.N228RootPrefix818.Data

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source6_0 : List (List Nat) := [[7,14,14],[7,14,15],[7,14,16],[7,14,17],[7,14,18],[7,15,0],[7,15,1],[7,15,9],[7,16,14],[7,16,15],[7,16,16],[7,16,17],[7,16,18],[7,17,9],[7,17,10],[7,17,11],[7,17,12],[7,17,13],[8,0,9],[8,0,17],[8,0,18],[8,1,0],[8,1,1],[8,1,2],[8,1,3],[8,1,4],[8,1,5],[8,1,6],[8,1,7],[8,1,8],[8,1,9],[8,1,10]]

def indices6_0 : List (Nat × Nat) := [(0,0),(1,1),(2,2),(3,3),(4,4),(6,6),(7,7),(5,6),(8,8),(9,9),(10,10),(11,11),(12,12),(13,14),(15,15),(16,16),(17,17),(18,18),(20,21),(19,19),(20,20),(22,22),(23,23),(24,24),(25,25),(26,26),(27,27),(28,28),(29,29),(30,30),(31,32),(23,23)]

theorem checked6_0 : stepCheck (tableFrame 6) source6_0 prefixes7 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 6) prefixes7
    source6_0 indices6_0 (by decide +kernel)

#print axioms checked6_0

def source6_1 : List (List Nat) := [[8,1,11],[8,1,12],[8,1,13],[8,1,14],[8,1,15],[8,1,16],[8,1,17],[8,1,18],[8,9,2],[8,9,3],[8,9,4],[8,9,5],[8,9,6],[8,9,7],[8,9,8],[8,9,9],[8,9,10],[8,9,11],[8,9,12],[8,9,13],[8,9,14],[8,9,15]]

def indices6_1 : List (Nat × Nat) := [(24,24),(25,25),(26,26),(27,27),(28,28),(29,29),(30,30),(31,31),(33,33),(34,34),(35,35),(36,36),(37,37),(38,38),(39,39),(40,47),(41,41),(42,42),(43,43),(44,44),(45,45),(46,46)]

theorem checked6_1 : stepCheck (tableFrame 6) source6_1 prefixes7 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 6) prefixes7
    source6_1 indices6_1 (by decide +kernel)

#print axioms checked6_1

end N228RootPrefix818

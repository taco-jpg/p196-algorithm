import P196.N228RootPrefix818.Data

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source8_8 : List (List Nat) := [[6,14,15],[6,14,16],[6,14,17],[6,15,0],[6,15,1],[6,15,2],[6,15,3],[6,15,4],[6,15,5],[6,15,6],[6,15,7],[6,15,8],[6,15,9],[6,15,10],[6,15,11],[6,15,12],[6,15,13],[6,15,14],[6,15,15],[6,15,16],[6,15,17],[6,15,18],[6,16,0],[6,16,1],[6,16,2],[6,16,3],[6,16,4],[6,16,5],[6,16,6],[6,16,7],[6,16,8],[6,16,9]]

def indices8_8 : List (Nat × Nat) := [(395,395),(396,396),(397,397),(399,399),(400,400),(401,401),(402,402),(403,403),(404,404),(405,405),(406,406),(407,407),(398,399),(400,400),(401,401),(402,402),(403,403),(404,404),(405,405),(406,406),(407,407),(408,408),(410,410),(411,411),(412,412),(413,413),(414,414),(415,415),(416,416),(417,417),(418,418),(409,410)]

theorem checked8_8 : stepCheck (tableFrame 8) source8_8 prefixes9 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 8) prefixes9
    source8_8 indices8_8 (by decide +kernel)

#print axioms checked8_8

def source8_9 : List (List Nat) := [[6,16,10],[6,16,11],[6,16,12],[6,16,13],[6,16,14],[6,16,15],[6,16,16],[6,16,17],[9,5,1],[9,5,2],[9,5,3],[9,5,4],[9,5,5],[9,5,6],[9,5,7],[9,5,8],[9,5,9],[9,5,10],[9,5,11],[9,5,12],[9,5,13],[9,5,14],[9,5,15],[9,5,16],[9,5,17],[9,5,18],[9,6,0],[9,6,1],[9,6,2],[9,6,3],[9,6,4],[9,6,5]]

def indices8_9 : List (Nat × Nat) := [(411,411),(412,412),(413,413),(414,414),(415,415),(416,416),(417,417),(418,418),(9,9),(10,10),(11,11),(12,12),(13,13),(14,14),(15,15),(16,16),(17,18),(9,9),(10,10),(11,11),(12,12),(13,13),(14,14),(15,15),(16,16),(17,17),(19,19),(20,20),(21,21),(22,22),(23,23),(24,24)]

theorem checked8_9 : stepCheck (tableFrame 8) source8_9 prefixes9 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 8) prefixes9
    source8_9 indices8_9 (by decide +kernel)

#print axioms checked8_9

def source8_10 : List (List Nat) := [[9,6,6],[9,6,7],[9,6,8],[9,6,9],[9,6,10],[9,6,11],[9,6,12],[9,6,13],[9,6,14],[9,6,15],[9,6,16],[9,6,17],[9,6,18],[9,7,1],[9,7,2],[9,7,3],[9,7,4],[9,7,5],[9,7,6],[9,7,7],[9,7,8],[9,7,9],[9,7,10],[9,7,11],[9,7,12],[9,7,13],[9,7,14],[9,7,15],[9,7,16],[9,7,17],[9,7,18],[9,8,0]]

def indices8_10 : List (Nat × Nat) := [(25,25),(26,26),(27,27),(28,29),(20,20),(21,21),(22,22),(23,23),(24,24),(25,25),(26,26),(27,27),(28,28),(30,30),(31,31),(32,32),(33,33),(34,34),(35,35),(36,36),(37,37),(38,39),(30,30),(31,31),(32,32),(33,33),(34,34),(35,35),(36,36),(37,37),(38,38),(40,40)]

theorem checked8_10 : stepCheck (tableFrame 8) source8_10 prefixes9 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 8) prefixes9
    source8_10 indices8_10 (by decide +kernel)

#print axioms checked8_10

def source8_11 : List (List Nat) := [[9,8,1],[9,8,2],[9,8,3],[9,8,4],[9,8,5],[9,8,6],[9,8,7],[9,8,8],[9,8,9],[9,8,10],[9,8,11],[9,8,12],[9,8,13],[9,8,14],[9,8,15],[9,8,16],[9,8,17],[9,8,18],[9,9,1],[9,9,2],[9,9,3],[9,9,4],[9,9,5],[9,9,6],[9,9,7],[9,9,8],[9,9,9],[9,9,10],[9,9,11],[9,9,12],[9,9,13],[9,9,14]]

def indices8_11 : List (Nat × Nat) := [(41,41),(42,42),(43,43),(44,44),(45,45),(46,46),(47,47),(48,48),(49,50),(41,41),(42,42),(43,43),(44,44),(45,45),(46,46),(47,47),(48,48),(49,49),(1,1),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(0,51),(52,52),(53,53),(54,54),(55,55),(56,56)]

theorem checked8_11 : stepCheck (tableFrame 8) source8_11 prefixes9 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 8) prefixes9
    source8_11 indices8_11 (by decide +kernel)

#print axioms checked8_11

end N228RootPrefix818

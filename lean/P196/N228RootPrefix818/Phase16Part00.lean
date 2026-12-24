import P196.N228RootPrefix818.Data

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source16_0 : List (List Nat) := [[0,0,0],[0,0,1],[0,0,2],[0,0,3],[0,0,4],[0,0,5],[0,0,6],[0,0,7],[0,0,8],[0,0,9],[0,0,10],[0,0,11],[0,0,12],[0,0,13],[0,0,14],[0,0,15],[0,0,16],[0,0,17],[0,0,18],[0,1,1],[0,1,2],[0,1,3],[0,1,4],[0,1,5],[0,1,6],[0,1,7],[0,1,8],[0,1,9],[0,1,10],[0,1,11],[0,1,12],[0,1,13]]

def indices16_0 : List (Nat × Nat) := [(0,0),(1,1),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(9,10),(1,1),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(9,9),(11,11),(12,12),(13,13),(14,14),(15,15),(16,16),(17,17),(18,18),(19,20),(11,11),(12,12),(13,13),(14,14)]

theorem checked16_0 : stepCheck (tableFrame 16) source16_0 prefixes17 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 16) prefixes17
    source16_0 indices16_0 (by decide +kernel)

#print axioms checked16_0

def source16_1 : List (List Nat) := [[0,1,14],[0,1,15],[0,1,16],[0,1,17],[0,1,18],[0,2,0],[0,2,1],[0,2,2],[0,2,3],[0,2,4],[0,2,5],[0,2,6],[0,2,7],[0,2,8],[0,2,9],[0,2,10],[0,2,11],[0,2,12],[0,2,13],[0,2,14],[0,2,15],[0,2,16],[0,2,17],[0,2,18],[0,3,1],[0,3,2],[0,3,3],[0,3,4],[0,3,5],[0,3,6],[0,3,7],[0,3,8]]

def indices16_1 : List (Nat × Nat) := [(15,15),(16,16),(17,17),(18,18),(19,19),(21,21),(22,22),(23,23),(24,24),(25,25),(26,26),(27,27),(28,28),(29,29),(30,31),(22,22),(23,23),(24,24),(25,25),(26,26),(27,27),(28,28),(29,29),(30,30),(32,32),(33,33),(34,34),(35,35),(36,36),(37,37),(38,38),(39,39)]

theorem checked16_1 : stepCheck (tableFrame 16) source16_1 prefixes17 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 16) prefixes17
    source16_1 indices16_1 (by decide +kernel)

#print axioms checked16_1

def source16_2 : List (List Nat) := [[0,3,9],[0,3,10],[0,3,11],[0,3,12],[0,3,13],[0,3,14],[0,3,15],[0,3,16],[0,3,17],[0,3,18],[0,4,0],[0,4,1],[0,4,2],[0,4,3],[0,4,4],[0,4,5],[0,4,6],[0,4,7],[0,4,8],[0,4,9],[0,4,10],[0,4,11],[0,4,12],[0,4,13],[0,4,14],[0,4,15],[0,4,16],[0,4,17],[0,4,18],[0,5,1],[0,5,2],[0,5,3]]

def indices16_2 : List (Nat × Nat) := [(40,41),(32,32),(33,33),(34,34),(35,35),(36,36),(37,37),(38,38),(39,39),(40,40),(42,42),(43,43),(44,44),(45,45),(46,46),(47,47),(48,48),(49,49),(50,50),(51,52),(43,43),(44,44),(45,45),(46,46),(47,47),(48,48),(49,49),(50,50),(51,51),(53,53),(54,54),(55,55)]

theorem checked16_2 : stepCheck (tableFrame 16) source16_2 prefixes17 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 16) prefixes17
    source16_2 indices16_2 (by decide +kernel)

#print axioms checked16_2

def source16_3 : List (List Nat) := [[0,5,4],[0,5,5],[0,5,6],[0,5,7],[0,5,8],[0,5,9],[0,5,10],[0,5,11],[0,5,12],[0,5,13],[0,5,14],[0,5,15],[0,5,16],[0,5,17],[0,5,18],[0,6,0],[0,6,1],[0,6,2],[0,6,3],[0,6,4],[0,6,5],[0,6,6],[0,6,7],[0,6,8],[0,6,9],[0,6,10],[0,6,11],[0,6,12],[0,6,13],[0,6,14],[0,6,15],[0,6,16]]

def indices16_3 : List (Nat × Nat) := [(56,56),(57,57),(58,58),(59,59),(60,60),(61,62),(53,53),(54,54),(55,55),(56,56),(57,57),(58,58),(59,59),(60,60),(61,61),(63,63),(64,64),(65,65),(66,66),(67,67),(68,68),(69,69),(70,70),(71,71),(72,73),(64,64),(65,65),(66,66),(67,67),(68,68),(69,69),(70,70)]

theorem checked16_3 : stepCheck (tableFrame 16) source16_3 prefixes17 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 16) prefixes17
    source16_3 indices16_3 (by decide +kernel)

#print axioms checked16_3

end N228RootPrefix818

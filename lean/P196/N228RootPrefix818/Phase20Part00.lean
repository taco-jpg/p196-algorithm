import P196.N228RootPrefix818.Data

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source20_0 : List (List Nat) := [[0,0,0],[0,0,1],[0,0,2],[0,0,3],[0,0,4],[0,0,5],[0,0,6],[0,1,7],[0,1,8],[0,1,9],[0,1,10],[0,1,11],[0,1,12],[0,1,13],[0,1,14],[0,1,15],[0,1,16],[0,1,17],[0,1,18],[0,2,0],[0,3,9],[0,3,10],[0,3,11],[0,3,12],[0,3,13],[0,3,14],[0,3,15],[0,3,16],[0,3,17],[0,3,18],[0,4,0],[0,4,1]]

def indices20_0 : List (Nat × Nat) := [(0,0),(1,1),(2,2),(3,3),(4,4),(5,5),(6,6),(15,15),(16,16),(17,18),(9,9),(10,10),(11,11),(12,12),(13,13),(14,14),(15,15),(16,16),(17,17),(20,20),(33,34),(25,25),(26,26),(27,27),(28,28),(29,29),(30,30),(31,31),(32,32),(33,33),(35,35),(36,36)]

theorem checked20_0 : stepCheck (tableFrame 20) source20_0 prefixes21 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 20) prefixes21
    source20_0 indices20_0 (by decide +kernel)

#print axioms checked20_0

def source20_1 : List (List Nat) := [[0,4,2],[0,4,3],[0,4,4],[0,4,5],[0,4,6],[0,4,7],[0,4,8],[0,4,9],[0,4,10],[0,5,9],[0,5,11],[0,5,12],[0,5,13],[0,5,14],[0,5,15],[0,5,16],[0,5,17],[0,5,18],[0,6,0],[0,6,1],[0,6,2],[0,6,3],[0,6,4],[0,6,5],[0,6,6],[0,6,7],[0,6,8],[0,7,9],[0,7,13],[0,7,14],[0,7,15],[0,7,16]]

def indices20_1 : List (Nat × Nat) := [(37,37),(38,38),(39,39),(40,40),(41,41),(42,42),(43,43),(44,45),(36,36),(53,54),(46,46),(47,47),(48,48),(49,49),(50,50),(51,51),(52,52),(53,53),(55,55),(56,56),(57,57),(58,58),(59,59),(60,60),(61,61),(62,62),(63,63),(69,70),(64,64),(65,65),(66,66),(67,67)]

theorem checked20_1 : stepCheck (tableFrame 20) source20_1 prefixes21 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 20) prefixes21
    source20_1 indices20_1 (by decide +kernel)

#print axioms checked20_1

def source20_2 : List (List Nat) := [[0,7,17],[0,7,18],[0,8,0],[0,8,1],[0,8,2],[0,8,3],[0,8,4],[0,8,5],[0,8,6],[0,8,7],[0,8,8],[0,8,9],[0,8,10],[0,8,11],[0,8,12],[0,8,13],[0,8,14],[0,9,9],[0,9,15],[0,9,16],[0,9,17],[0,9,18],[0,10,0],[0,10,1],[0,10,2],[0,10,3],[0,10,4],[0,10,5],[0,10,6],[0,10,7],[0,10,8],[0,10,9]]

def indices20_2 : List (Nat × Nat) := [(68,68),(69,69),(71,71),(72,72),(73,73),(74,74),(75,75),(76,76),(77,77),(78,78),(79,79),(80,81),(72,72),(73,73),(74,74),(75,75),(76,76),(82,87),(83,83),(84,84),(85,85),(86,86),(8,8),(9,9),(10,10),(11,11),(12,12),(13,13),(14,14),(15,15),(16,16),(7,8)]

theorem checked20_2 : stepCheck (tableFrame 20) source20_2 prefixes21 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 20) prefixes21
    source20_2 indices20_2 (by decide +kernel)

#print axioms checked20_2

def source20_3 : List (List Nat) := [[0,10,10],[0,10,11],[0,10,12],[0,10,13],[0,10,14],[0,10,15],[0,10,16],[0,10,17],[0,10,18],[0,11,9],[0,11,17],[0,11,18],[0,12,0],[0,12,1],[0,12,2],[0,12,3],[0,12,4],[0,12,5],[0,12,6],[0,12,7],[0,12,8],[0,12,9],[0,12,10],[0,12,11],[0,12,12],[0,12,13],[0,12,14],[0,12,15],[0,12,16],[0,12,17],[0,12,18],[1,9,3]]

def indices20_3 : List (Nat × Nat) := [(9,9),(10,10),(11,11),(12,12),(13,13),(14,14),(15,15),(16,16),(17,17),(19,20),(21,21),(22,22),(24,24),(25,25),(26,26),(27,27),(28,28),(29,29),(30,30),(31,31),(32,32),(23,24),(25,25),(26,26),(27,27),(28,28),(29,29),(30,30),(31,31),(32,32),(33,33),(128,128)]

theorem checked20_3 : stepCheck (tableFrame 20) source20_3 prefixes21 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 20) prefixes21
    source20_3 indices20_3 (by decide +kernel)

#print axioms checked20_3

end N228RootPrefix818

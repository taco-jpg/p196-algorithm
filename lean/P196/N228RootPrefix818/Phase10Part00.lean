import P196.N228RootPrefix818.Data

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source10_0 : List (List Nat) := [[0,0,0],[0,0,1],[0,0,2],[0,0,3],[0,0,4],[0,0,5],[0,0,6],[0,0,7],[0,0,8],[0,0,9],[0,0,10],[0,0,11],[0,0,12],[0,0,13],[0,0,14],[0,0,15],[0,0,16],[0,1,9],[0,1,17],[0,1,18],[0,2,0],[0,2,1],[0,2,2],[0,2,3],[0,2,4],[0,2,5],[0,2,6],[0,2,7],[0,2,8],[0,2,9],[0,2,10],[0,2,11]]

def indices10_0 : List (Nat × Nat) := [(0,0),(1,1),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(9,10),(1,1),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(12,13),(11,11),(12,12),(14,14),(15,15),(16,16),(17,17),(18,18),(19,19),(20,20),(21,21),(22,22),(23,24),(15,15),(16,16)]

theorem checked10_0 : stepCheck (tableFrame 10) source10_0 prefixes11 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 10) prefixes11
    source10_0 indices10_0 (by decide +kernel)

#print axioms checked10_0

def source10_1 : List (List Nat) := [[0,2,12],[0,2,13],[0,2,14],[0,2,15],[0,2,16],[1,5,0],[1,5,1],[1,5,2],[1,5,3],[1,5,4],[1,5,5],[1,5,6],[1,5,7],[1,5,8],[1,5,9],[1,5,10],[1,5,11],[1,5,12],[1,5,13],[1,5,14],[1,5,15],[1,5,16],[1,5,17],[1,5,18],[1,6,0],[1,6,1],[1,6,9],[1,7,4],[1,7,5],[1,7,6],[1,7,7],[1,7,8]]

def indices10_1 : List (Nat × Nat) := [(17,17),(18,18),(19,19),(20,20),(21,21),(77,77),(78,78),(79,79),(80,80),(81,81),(82,82),(83,83),(84,84),(85,85),(86,87),(78,78),(79,79),(80,80),(81,81),(82,82),(83,83),(84,84),(85,85),(86,86),(88,88),(89,89),(97,98),(104,104),(105,105),(106,106),(107,107),(108,108)]

theorem checked10_1 : stepCheck (tableFrame 10) source10_1 prefixes11 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 10) prefixes11
    source10_1 indices10_1 (by decide +kernel)

#print axioms checked10_1

def source10_2 : List (List Nat) := [[1,7,9],[1,7,10],[1,7,11],[1,7,12],[1,7,13],[1,7,14],[1,7,15],[1,7,16],[1,7,17],[1,7,18],[1,8,0],[1,8,1],[1,8,2],[1,8,3],[1,8,9],[1,9,4],[1,9,5],[1,9,6],[1,9,7],[1,9,8],[1,9,9],[1,9,10],[1,9,11],[1,9,12],[1,9,13],[1,9,14],[1,9,15],[1,9,16],[1,9,17],[1,9,18],[1,10,0],[1,10,1]]

def indices10_2 : List (Nat × Nat) := [(109,110),(101,101),(102,102),(103,103),(104,104),(105,105),(106,106),(107,107),(108,108),(109,109),(111,111),(112,112),(113,113),(114,114),(120,121),(127,127),(128,128),(129,129),(130,130),(131,131),(132,142),(133,133),(134,134),(135,135),(136,136),(137,137),(138,138),(139,139),(140,140),(141,141),(31,31),(32,32)]

theorem checked10_2 : stepCheck (tableFrame 10) source10_2 prefixes11 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 10) prefixes11
    source10_2 indices10_2 (by decide +kernel)

#print axioms checked10_2

def source10_3 : List (List Nat) := [[1,10,2],[1,10,3],[1,10,4],[1,10,5],[1,10,9],[1,11,8],[1,11,9],[1,11,10],[1,11,11],[1,11,12],[1,11,13],[1,11,14],[1,11,15],[1,11,16],[1,11,17],[1,11,18],[1,12,0],[1,12,1],[1,12,2],[1,12,3],[1,12,4],[1,12,5],[1,12,6],[1,12,7],[1,12,9],[1,13,8],[1,13,9],[1,13,10],[1,13,11],[1,13,12],[1,13,13],[1,13,14]]

def indices10_3 : List (Nat × Nat) := [(33,33),(34,34),(35,35),(36,36),(30,31),(51,51),(42,43),(44,44),(45,45),(46,46),(47,47),(48,48),(49,49),(50,50),(51,51),(52,52),(54,54),(55,55),(56,56),(57,57),(58,58),(59,59),(60,60),(61,61),(53,54),(74,74),(65,66),(67,67),(68,68),(69,69),(70,70),(71,71)]

theorem checked10_3 : stepCheck (tableFrame 10) source10_3 prefixes11 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 10) prefixes11
    source10_3 indices10_3 (by decide +kernel)

#print axioms checked10_3

end N228RootPrefix818

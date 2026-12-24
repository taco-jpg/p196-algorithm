import P196.N228RootPrefix818.Data

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source12_8 : List (List Nat) := [[10,10,10],[10,10,11],[10,10,12],[10,10,13],[10,10,14],[10,12,11],[10,12,12],[10,12,13],[10,12,14],[10,12,15],[10,12,16],[10,13,9],[10,13,17],[10,13,18],[10,14,0],[10,14,1],[10,14,2],[10,14,3],[10,14,4],[10,14,5],[10,14,6],[10,14,7],[10,14,8],[10,14,9],[10,14,10],[10,14,11],[10,14,12],[10,14,13],[10,14,14],[10,14,15],[10,14,16],[10,14,17]]

def indices12_8 : List (Nat × Nat) := [(13,13),(14,14),(15,15),(16,16),(17,17),(30,30),(31,31),(32,32),(33,33),(34,34),(35,35),(39,40),(48,48),(49,49),(51,51),(52,52),(53,53),(54,54),(55,55),(56,56),(57,57),(58,58),(59,59),(50,51),(52,52),(53,53),(54,54),(55,55),(56,56),(57,57),(58,58),(59,59)]

theorem checked12_8 : stepCheck (tableFrame 12) source12_8 prefixes13 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 12) prefixes13
    source12_8 indices12_8 (by decide +kernel)

#print axioms checked12_8

def source12_9 : List (List Nat) := [[10,14,18],[12,18,9],[12,18,10],[12,18,11],[12,18,12],[12,18,13],[12,18,14],[12,18,15],[12,18,16],[12,18,17],[12,18,18],[13,9,1],[13,9,2],[13,9,3],[13,9,4],[13,9,5],[13,9,6],[13,9,7],[13,9,8],[13,9,9],[13,9,10],[13,9,11],[13,9,12],[13,9,13],[13,9,14],[13,9,15],[13,9,16],[13,9,17],[13,9,18],[13,15,14],[13,15,15],[13,15,16]]

def indices12_9 : List (Nat × Nat) := [(60,60),(80,81),(82,82),(83,83),(84,84),(85,85),(86,86),(87,87),(88,88),(89,89),(90,90),(92,92),(93,93),(94,94),(95,95),(96,96),(97,97),(98,98),(99,99),(91,100),(101,101),(102,102),(103,103),(104,104),(105,105),(106,106),(107,107),(108,108),(109,109),(110,110),(111,111),(112,112)]

theorem checked12_9 : stepCheck (tableFrame 12) source12_9 prefixes13 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 12) prefixes13
    source12_9 indices12_9 (by decide +kernel)

#print axioms checked12_9

def source12_10 : List (List Nat) := [[13,15,17],[13,15,18],[13,16,0],[13,16,1],[13,16,2],[13,16,3],[13,16,4],[13,16,5],[13,16,6],[13,16,7],[13,16,8],[13,16,9],[13,16,10],[13,16,11],[13,16,12],[13,16,13],[13,16,14],[13,16,15],[13,17,16],[13,17,17],[13,17,18],[13,18,0],[13,18,1],[13,18,2],[13,18,3],[13,18,4],[13,18,5],[13,18,9],[14,0,0]]

def indices12_10 : List (Nat × Nat) := [(113,113),(114,114),(116,116),(117,117),(118,118),(119,119),(120,120),(121,121),(122,122),(123,123),(124,124),(115,116),(117,117),(118,118),(119,119),(120,120),(121,121),(122,122),(125,125),(126,126),(127,127),(129,129),(130,130),(131,131),(132,132),(133,133),(134,134),(128,129),(135,135)]

theorem checked12_10 : stepCheck (tableFrame 12) source12_10 prefixes13 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 12) prefixes13
    source12_10 indices12_10 (by decide +kernel)

#print axioms checked12_10

end N228RootPrefix818

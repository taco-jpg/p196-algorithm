import P196.N228RootPrefix173Third.Data

namespace N228RootPrefix173Third
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source2_0 : List (List Nat) := [[6,3,9,0],[6,3,9,1],[6,3,9,2],[6,3,9,3],[6,3,9,4],[6,3,9,5],[6,3,9,6],[6,3,9,7],[6,3,9,8],[6,3,9,9],[6,3,10,0],[6,3,10,1],[6,3,10,2],[6,3,10,3],[6,3,11,2],[6,3,11,3],[6,3,11,4],[6,3,11,5],[6,3,11,6],[6,3,11,7],[6,3,11,8],[6,3,11,9],[6,3,11,10],[6,3,11,11],[6,3,11,12],[6,3,11,13],[6,3,11,14],[6,3,11,15],[6,3,11,16],[6,3,11,17],[6,3,11,18],[6,3,12,0]]

def indices2_0 : List (Nat × Nat) := [(65,65),(66,66),(67,67),(68,68),(69,69),(70,70),(71,71),(72,72),(73,73),(74,75),(0,0),(1,1),(2,2),(3,3),(7,7),(8,8),(9,9),(10,10),(11,11),(12,12),(13,13),(4,5),(6,6),(7,7),(8,8),(9,9),(10,10),(11,11),(12,12),(13,13),(14,14),(16,16)]

theorem indexed2_0 : N228IndexedPrefixCertificate.check
    (tableFrame 2) prefixes3 source2_0 indices2_0 = true := by
  decide +kernel

theorem checked2_0 : stepCheck (tableFrame 2) source2_0 prefixes3 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 2) prefixes3 source2_0
    indices2_0 indexed2_0

def source2_1 : List (List Nat) := [[6,3,12,1],[6,3,12,2],[6,3,12,3],[6,3,12,4],[6,3,12,5],[6,3,12,9],[6,3,13,4],[6,3,13,5],[6,3,13,6],[6,3,13,7],[6,3,13,8],[6,3,13,9],[6,3,13,10],[6,3,13,11],[6,3,13,12],[6,3,13,13],[6,3,13,14],[6,3,13,15],[6,3,13,16],[6,3,13,17],[6,3,13,18],[6,3,14,0],[6,3,14,1],[6,3,14,2],[6,3,14,3],[6,3,14,4],[6,3,14,5],[6,3,14,6],[6,3,14,7],[6,3,14,9],[6,3,15,6],[6,3,15,7]]

def indices2_1 : List (Nat × Nat) := [(17,17),(18,18),(19,19),(20,20),(21,21),(15,16),(27,27),(28,28),(29,29),(30,30),(31,31),(22,23),(24,24),(25,25),(26,26),(27,27),(28,28),(29,29),(30,30),(31,31),(32,32),(34,34),(35,35),(36,36),(37,37),(38,38),(39,39),(40,40),(41,41),(33,34),(49,49),(50,50)]

theorem indexed2_1 : N228IndexedPrefixCertificate.check
    (tableFrame 2) prefixes3 source2_1 indices2_1 = true := by
  decide +kernel

theorem checked2_1 : stepCheck (tableFrame 2) source2_1 prefixes3 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 2) prefixes3 source2_1
    indices2_1 indexed2_1

def source2_2 : List (List Nat) := [[6,3,15,8],[6,3,15,9],[6,3,15,10],[6,3,15,11],[6,3,15,12],[6,3,15,13],[6,3,15,14],[6,3,15,15],[6,3,15,16],[6,3,15,17],[6,3,15,18],[6,3,16,0],[6,3,16,1],[6,3,16,2],[6,3,16,3],[6,3,16,4],[6,3,16,5],[6,3,16,6],[6,3,16,7],[6,3,16,8],[6,3,16,9],[6,3,17,18],[6,3,18,0],[6,3,18,1],[6,3,18,2],[6,3,18,3],[6,3,18,4],[6,3,18,5],[6,3,18,6],[6,3,18,7],[6,3,18,8],[6,3,18,9]]

def indices2_2 : List (Nat × Nat) := [(51,51),(42,43),(44,44),(45,45),(46,46),(47,47),(48,48),(49,49),(50,50),(51,51),(52,52),(54,54),(55,55),(56,56),(57,57),(58,58),(59,59),(60,60),(61,61),(62,62),(53,54),(63,63),(65,65),(66,66),(67,67),(68,68),(69,69),(70,70),(71,71),(72,72),(73,73),(64,65)]

theorem indexed2_2 : N228IndexedPrefixCertificate.check
    (tableFrame 2) prefixes3 source2_2 indices2_2 = true := by
  decide +kernel

theorem checked2_2 : stepCheck (tableFrame 2) source2_2 prefixes3 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 2) prefixes3 source2_2
    indices2_2 indexed2_2

def source2_3 : List (List Nat) := [[6,3,18,10],[6,3,18,11],[6,4,0,0],[6,4,0,1],[6,4,0,2],[6,4,0,3],[6,4,0,4],[6,4,0,5],[6,4,0,6],[6,4,0,7],[6,4,0,8],[6,4,0,9],[6,4,0,10],[6,4,0,11],[6,4,0,12],[6,4,0,13],[6,4,0,14],[6,4,1,9],[6,4,1,17],[6,4,1,18],[6,4,2,0],[6,4,2,1],[6,4,2,2],[6,4,2,3],[6,4,2,4],[6,4,2,5],[6,4,2,6],[6,4,2,7],[6,4,2,8],[6,4,2,9],[6,4,2,10],[6,4,2,11]]

def indices2_3 : List (Nat × Nat) := [(66,66),(67,67),(76,76),(77,77),(78,78),(79,79),(80,80),(81,81),(82,82),(83,83),(84,84),(85,86),(77,77),(78,78),(79,79),(80,80),(81,81),(88,89),(87,87),(88,88),(90,90),(91,91),(92,92),(93,93),(94,94),(95,95),(96,96),(97,97),(98,98),(99,100),(91,91),(92,92)]

theorem indexed2_3 : N228IndexedPrefixCertificate.check
    (tableFrame 2) prefixes3 source2_3 indices2_3 = true := by
  decide +kernel

theorem checked2_3 : stepCheck (tableFrame 2) source2_3 prefixes3 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 2) prefixes3 source2_3
    indices2_3 indexed2_3

def source2_4 : List (List Nat) := [[6,4,2,12],[6,4,2,13],[6,4,2,14],[6,4,2,15],[6,4,2,16],[6,4,3,9],[6,4,3,15],[6,4,3,16],[6,4,3,17],[6,4,3,18],[6,4,4,0],[6,4,4,1],[6,4,4,2],[6,4,4,3],[6,4,4,4],[6,4,4,5],[6,4,4,6],[6,4,4,7],[6,4,4,8],[6,4,4,9],[6,4,4,10],[6,4,4,11],[6,4,4,12],[6,4,4,13],[6,4,4,14],[6,4,4,15],[6,4,4,16],[6,4,4,17],[6,4,4,18],[6,4,5,9],[6,4,5,17],[6,4,5,18]]

def indices2_4 : List (Nat × Nat) := [(93,93),(94,94),(95,95),(96,96),(97,97),(104,105),(101,101),(102,102),(103,103),(104,104),(106,106),(107,107),(108,108),(109,109),(110,110),(111,111),(112,112),(113,113),(114,114),(115,116),(107,107),(108,108),(109,109),(110,110),(111,111),(112,112),(113,113),(114,114),(115,115),(118,119),(117,117),(118,118)]

theorem indexed2_4 : N228IndexedPrefixCertificate.check
    (tableFrame 2) prefixes3 source2_4 indices2_4 = true := by
  decide +kernel

theorem checked2_4 : stepCheck (tableFrame 2) source2_4 prefixes3 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 2) prefixes3 source2_4
    indices2_4 indexed2_4

def source2_5 : List (List Nat) := [[6,4,6,0],[6,4,6,1],[6,4,6,2],[6,4,6,3],[6,4,6,4],[6,4,6,5],[6,4,6,6],[6,4,6,7],[6,4,6,8],[6,4,6,9],[6,4,6,10],[6,4,6,11],[6,4,6,12],[6,4,6,13],[6,4,6,14],[6,4,6,15],[6,4,6,16],[6,4,6,17],[6,4,6,18],[6,4,7,1],[6,4,7,2],[6,4,7,3],[6,4,7,4],[6,4,7,5],[6,4,7,6],[6,4,7,7],[6,4,7,8],[6,4,7,9],[6,4,7,10],[6,4,7,11],[6,4,7,12],[6,4,7,13]]

def indices2_5 : List (Nat × Nat) := [(120,120),(121,121),(122,122),(123,123),(124,124),(125,125),(126,126),(127,127),(128,128),(129,130),(121,121),(122,122),(123,123),(124,124),(125,125),(126,126),(127,127),(128,128),(129,129),(131,131),(132,132),(133,133),(134,134),(135,135),(136,136),(137,137),(138,138),(139,140),(131,131),(132,132),(133,133),(134,134)]

theorem indexed2_5 : N228IndexedPrefixCertificate.check
    (tableFrame 2) prefixes3 source2_5 indices2_5 = true := by
  decide +kernel

theorem checked2_5 : stepCheck (tableFrame 2) source2_5 prefixes3 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 2) prefixes3 source2_5
    indices2_5 indexed2_5

def source2_6 : List (List Nat) := [[6,4,7,14],[6,4,7,15],[6,4,7,16],[6,4,7,17],[6,4,7,18],[6,4,8,0]]

def indices2_6 : List (Nat × Nat) := [(135,135),(136,136),(137,137),(138,138),(139,139),(141,141)]

theorem indexed2_6 : N228IndexedPrefixCertificate.check
    (tableFrame 2) prefixes3 source2_6 indices2_6 = true := by
  decide +kernel

theorem checked2_6 : stepCheck (tableFrame 2) source2_6 prefixes3 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 2) prefixes3 source2_6
    indices2_6 indexed2_6

theorem check2 : stepCheck (tableFrame 2) prefixes2 prefixes3 = true := by
  have hs : prefixes2 = source2_0 ++ source2_1 ++ source2_2 ++ source2_3 ++ source2_4 ++ source2_5 ++ source2_6 := rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (checked2_0) checked2_1) checked2_2) checked2_3) checked2_4) checked2_5) checked2_6

theorem step2 (Q Z : List Nat) (hE : Accept (tableFrame 2) Q Z)
    (hp : HasPrefix prefixes2 Q) : HasPrefix prefixes3 Z :=
  transfer (tableFrame 2) prefixes2 prefixes3 Q Z (by decide)
    (by decide) (by decide) check2 hp hE

#print axioms step2
end N228RootPrefix173Third

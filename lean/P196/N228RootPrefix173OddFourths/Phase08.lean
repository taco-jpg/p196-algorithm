import P196.N228RootPrefix173OddFourths.Data

namespace N228RootPrefix173OddFourths
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def source8_0 : List (List Nat) := [[3,0,5,9],[3,0,5,13],[3,0,5,14],[3,0,5,15],[3,0,5,16],[3,0,5,17],[3,0,5,18],[3,0,6,0],[3,0,6,1],[3,0,6,2],[3,0,6,3],[3,0,6,4],[3,0,6,5],[3,0,6,6],[3,0,6,7],[3,0,6,8],[3,0,6,9],[3,0,6,10],[3,0,6,11],[3,0,6,12],[3,0,6,13],[3,0,6,14],[3,0,7,9],[3,0,7,15]]

def indices8_0 : List (Nat × Nat) := [(16,17),(11,11),(12,12),(13,13),(14,14),(15,15),(16,16),(18,18),(19,19),(20,20),(21,21),(22,22),(23,23),(24,24),(25,25),(26,26),(27,28),(19,19),(20,20),(21,21),(22,22),(23,23),(32,33),(29,29)]

theorem indexed8_0 : N228IndexedPrefixCertificate.check
    (tableFrame 8) prefixes9 source8_0 indices8_0 = true := by
  decide +kernel

theorem checked8_0 : stepCheck (tableFrame 8) source8_0 prefixes9 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 8) prefixes9 source8_0
    indices8_0 indexed8_0

def source8_1 : List (List Nat) := [[3,0,7,16],[3,0,7,17],[3,0,7,18],[3,0,8,0],[3,0,8,1],[3,0,8,2],[3,0,8,3],[3,0,8,4],[3,0,9,9],[3,0,9,17],[3,0,9,18],[3,0,10,0],[3,0,10,1],[3,0,10,2],[3,0,10,3],[3,0,10,4],[3,0,10,5],[3,0,10,6],[3,0,10,7],[3,0,10,8],[3,0,10,9],[3,0,10,10],[3,0,10,11],[3,0,10,12]]

def indices8_1 : List (Nat × Nat) := [(30,30),(31,31),(32,32),(34,34),(35,35),(36,36),(37,37),(38,38),(39,42),(40,40),(41,41),(1,1),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(9,9),(0,1),(2,2),(3,3),(4,4)]

theorem indexed8_1 : N228IndexedPrefixCertificate.check
    (tableFrame 8) prefixes9 source8_1 indices8_1 = true := by
  decide +kernel

theorem checked8_1 : stepCheck (tableFrame 8) source8_1 prefixes9 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 8) prefixes9 source8_1
    indices8_1 indexed8_1

def source8_2 : List (List Nat) := [[3,0,10,13],[3,0,10,14],[3,0,10,15],[3,0,10,16],[3,0,10,17],[3,0,10,18],[3,1,11,18],[3,1,12,0],[3,1,12,1],[3,1,12,2],[3,1,12,3],[3,1,12,4],[3,1,12,5],[3,1,12,6],[3,1,12,7],[3,1,12,8],[3,1,12,9],[3,1,12,10],[3,1,12,11],[3,1,13,0],[3,1,13,1],[3,2,3,9],[3,2,3,10],[3,2,3,11]]

def indices8_2 : List (Nat × Nat) := [(5,5),(6,6),(7,7),(8,8),(9,9),(10,10),(43,43),(45,45),(46,46),(47,47),(48,48),(49,49),(50,50),(51,51),(52,52),(53,53),(44,45),(46,46),(47,47),(54,54),(55,55),(64,65),(56,56),(57,57)]

theorem indexed8_2 : N228IndexedPrefixCertificate.check
    (tableFrame 8) prefixes9 source8_2 indices8_2 = true := by
  decide +kernel

theorem checked8_2 : stepCheck (tableFrame 8) source8_2 prefixes9 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 8) prefixes9 source8_2
    indices8_2 indexed8_2

def source8_3 : List (List Nat) := [[3,2,3,12],[3,2,3,13],[3,2,3,14],[3,2,3,15],[3,2,3,16],[3,2,3,17],[3,2,3,18],[3,2,4,0],[3,2,4,1],[3,2,4,2],[3,2,4,3],[3,2,4,4],[3,2,4,5],[3,2,4,6],[3,2,4,7],[3,2,4,8],[3,2,4,9],[3,2,4,10]]

def indices8_3 : List (Nat × Nat) := [(58,58),(59,59),(60,60),(61,61),(62,62),(63,63),(64,64),(66,66),(67,67),(68,68),(69,69),(70,70),(71,71),(72,72),(73,73),(74,74),(75,76),(67,67)]

theorem indexed8_3 : N228IndexedPrefixCertificate.check
    (tableFrame 8) prefixes9 source8_3 indices8_3 = true := by
  decide +kernel

theorem checked8_3 : stepCheck (tableFrame 8) source8_3 prefixes9 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 8) prefixes9 source8_3
    indices8_3 indexed8_3

theorem check8 : stepCheck (tableFrame 8) prefixes8 prefixes9 = true := by
  have hs : prefixes8 = source8_0 ++ (source8_1 ++ (source8_2 ++ (source8_3))) := rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    And.intro checked8_0 (And.intro checked8_1 (And.intro checked8_2 (checked8_3)))

theorem step8 (Q Z : List Nat) (he : Accept (tableFrame 8) Q Z)
    (hp : HasPrefix prefixes8 Q) : HasPrefix prefixes9 Z :=
  transfer (tableFrame 8) prefixes8 prefixes9 Q Z (by decide)
    (by decide) (by decide) check8 hp he

def source9_0 : List (List Nat) := [[11,3,1,0],[11,3,1,1],[11,3,1,2],[11,3,1,3],[11,3,1,4],[11,3,1,5],[11,3,1,6],[11,3,1,7],[11,3,1,8],[11,3,1,9],[11,3,1,10],[11,3,5,9],[11,3,5,10],[11,3,5,11],[11,3,5,12],[11,3,5,13],[11,3,5,14],[11,3,5,15],[11,3,6,6],[11,3,6,7],[11,3,6,8],[11,3,6,9],[11,3,6,10],[11,3,6,11]]

def indices9_0 : List (Nat × Nat) := [(0,1),(2,3),(4,5),(6,7),(8,9),(10,11),(12,13),(14,15),(16,17),(18,21),(19,20),(22,32),(23,24),(25,26),(27,28),(29,30),(31,32),(33,34),(35,36),(37,38),(39,40),(41,51),(42,43),(44,45)]

theorem indexed9_0 : N228IndexedPrefixCertificate.check
    (tableFrame 9) prefixes10 source9_0 indices9_0 = true := by
  decide +kernel

theorem checked9_0 : stepCheck (tableFrame 9) source9_0 prefixes10 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 9) prefixes10 source9_0
    indices9_0 indexed9_0

def source9_1 : List (List Nat) := [[11,3,6,12],[11,3,6,13],[11,3,6,14],[11,3,6,15],[11,3,6,16],[11,3,7,13],[11,3,7,14],[11,3,7,15],[11,3,7,16],[11,3,7,17],[11,3,8,8],[11,3,8,9],[11,3,8,10],[11,3,8,11],[11,3,8,12],[11,3,9,18],[11,3,10,7],[11,3,10,8],[11,3,10,9],[11,4,3,11],[11,4,4,2],[11,4,4,3],[11,4,4,4],[11,4,4,5]]

def indices9_1 : List (Nat × Nat) := [(46,47),(48,49),(50,51),(52,53),(54,55),(56,57),(58,59),(60,61),(62,63),(64,65),(66,67),(68,75),(69,70),(71,72),(73,74),(82,83),(77,78),(79,80),(76,81),(84,85),(86,87),(88,89),(90,91),(92,93)]

theorem indexed9_1 : N228IndexedPrefixCertificate.check
    (tableFrame 9) prefixes10 source9_1 indices9_1 = true := by
  decide +kernel

theorem checked9_1 : stepCheck (tableFrame 9) source9_1 prefixes10 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 9) prefixes10 source9_1
    indices9_1 indexed9_1

def source9_2 : List (List Nat) := [[11,4,4,6],[11,4,4,7],[11,4,4,8],[11,4,4,9],[11,4,4,10],[11,4,4,11],[11,4,5,4],[11,4,5,5],[11,5,5,4],[11,5,5,5],[11,5,5,6],[11,5,5,7],[11,5,5,8],[11,5,5,9],[11,5,5,10],[11,5,5,11],[11,5,5,12],[11,5,5,13],[11,5,6,4],[11,5,6,5],[11,5,6,6],[11,5,6,7],[11,5,6,8],[11,5,6,9]]

def indices9_2 : List (Nat × Nat) := [(94,95),(96,97),(98,99),(100,105),(101,102),(103,104),(106,107),(108,109),(110,111),(112,113),(114,115),(116,117),(118,119),(120,129),(121,122),(123,124),(125,126),(127,128),(130,131),(132,133),(134,135),(136,137),(138,139),(140,150)]

theorem indexed9_2 : N228IndexedPrefixCertificate.check
    (tableFrame 9) prefixes10 source9_2 indices9_2 = true := by
  decide +kernel

theorem checked9_2 : stepCheck (tableFrame 9) source9_2 prefixes10 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 9) prefixes10 source9_2
    indices9_2 indexed9_2

def source9_3 : List (List Nat) := [[11,5,6,10],[11,5,6,11],[11,5,6,12],[11,5,6,13],[11,5,6,14]]

def indices9_3 : List (Nat × Nat) := [(141,142),(143,144),(145,146),(147,148),(149,150)]

theorem indexed9_3 : N228IndexedPrefixCertificate.check
    (tableFrame 9) prefixes10 source9_3 indices9_3 = true := by
  decide +kernel

theorem checked9_3 : stepCheck (tableFrame 9) source9_3 prefixes10 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 9) prefixes10 source9_3
    indices9_3 indexed9_3

theorem check9 : stepCheck (tableFrame 9) prefixes9 prefixes10 = true := by
  have hs : prefixes9 = source9_0 ++ (source9_1 ++ (source9_2 ++ (source9_3))) := rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    And.intro checked9_0 (And.intro checked9_1 (And.intro checked9_2 (checked9_3)))

theorem step9 (Q Z : List Nat) (he : Accept (tableFrame 9) Q Z)
    (hp : HasPrefix prefixes9 Q) : HasPrefix prefixes10 Z :=
  transfer (tableFrame 9) prefixes9 prefixes10 Q Z (by decide)
    (by decide) (by decide) check9 hp he

def source10_0 : List (List Nat) := [[3,7,2,0],[3,7,2,1],[3,7,2,2],[3,7,2,3],[3,7,2,4],[3,7,2,5],[3,7,2,6],[3,7,2,7],[3,7,2,8],[3,7,2,9],[3,7,2,10],[3,7,2,11],[3,7,2,12],[3,7,2,13],[3,7,2,14],[3,7,2,15],[3,7,2,16],[3,7,2,17],[3,7,2,18],[3,7,3,0],[3,7,3,1],[3,7,3,9],[3,7,10,18],[3,7,11,0]]

def indices10_0 : List (Nat × Nat) := [(43,43),(44,44),(45,45),(46,46),(47,47),(48,48),(49,49),(50,50),(51,51),(52,53),(44,44),(45,45),(46,46),(47,47),(48,48),(49,49),(50,50),(51,51),(52,52),(54,54),(55,55),(62,63),(41,41),(43,43)]

theorem indexed10_0 : N228IndexedPrefixCertificate.check
    (tableFrame 10) prefixes11 source10_0 indices10_0 = true := by
  decide +kernel

theorem checked10_0 : stepCheck (tableFrame 10) source10_0 prefixes11 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 10) prefixes11 source10_0
    indices10_0 indexed10_0

def source10_1 : List (List Nat) := [[3,7,11,1],[3,7,11,2],[3,7,11,3],[3,7,11,4],[3,7,11,5],[3,7,11,6],[3,7,11,7],[3,7,11,8],[3,7,11,9],[3,7,11,10],[3,7,11,11],[3,7,12,12],[3,7,12,13],[3,7,12,14],[3,7,12,15],[3,7,12,16],[3,7,12,17],[3,7,12,18],[3,7,13,0],[3,7,13,1],[3,7,13,2],[3,7,13,3],[3,7,13,4],[3,7,13,5]]

def indices10_1 : List (Nat × Nat) := [(44,44),(45,45),(46,46),(47,47),(48,48),(49,49),(50,50),(51,51),(42,43),(44,44),(45,45),(56,56),(57,57),(58,58),(59,59),(60,60),(61,61),(62,62),(65,65),(66,66),(67,67),(68,68),(69,69),(70,70)]

theorem indexed10_1 : N228IndexedPrefixCertificate.check
    (tableFrame 10) prefixes11 source10_1 indices10_1 = true := by
  decide +kernel

theorem checked10_1 : stepCheck (tableFrame 10) source10_1 prefixes11 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 10) prefixes11 source10_1
    indices10_1 indexed10_1

def source10_2 : List (List Nat) := [[3,7,13,6],[3,7,13,7],[3,7,13,8],[3,7,13,9],[3,7,13,10],[3,7,13,11],[3,7,13,12],[3,7,13,13],[3,7,15,6],[3,7,15,7],[3,7,15,8],[3,7,15,9],[3,7,15,10],[3,7,15,11],[3,7,15,12],[3,7,15,13],[3,7,15,14],[3,7,15,15],[3,7,16,16],[3,7,16,17],[3,7,16,18],[3,7,17,0],[3,7,17,1],[3,7,17,2]]

def indices10_2 : List (Nat × Nat) := [(71,71),(72,72),(73,73),(64,65),(66,66),(67,67),(68,68),(69,69),(81,81),(82,82),(83,83),(74,75),(76,76),(77,77),(78,78),(79,79),(80,80),(81,81),(84,84),(85,85),(86,86),(88,88),(89,89),(90,90)]

theorem indexed10_2 : N228IndexedPrefixCertificate.check
    (tableFrame 10) prefixes11 source10_2 indices10_2 = true := by
  decide +kernel

theorem checked10_2 : stepCheck (tableFrame 10) source10_2 prefixes11 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 10) prefixes11 source10_2
    indices10_2 indexed10_2

def source10_3 : List (List Nat) := [[3,7,17,3],[3,7,17,4],[3,7,17,5],[3,7,17,9],[3,8,0,9],[3,8,0,15],[3,8,0,16],[3,8,0,17],[3,8,0,18],[3,8,1,0],[3,8,9,16],[3,8,9,17],[3,9,7,2],[3,9,7,3],[3,9,8,4],[3,9,8,5],[3,9,8,6],[3,9,8,7],[3,9,8,8],[3,9,8,9],[3,9,8,10],[3,9,8,11],[3,9,8,12],[3,9,8,13]]

def indices10_3 : List (Nat × Nat) := [(91,91),(92,92),(93,93),(87,88),(97,98),(94,94),(95,95),(96,96),(97,97),(99,99),(100,100),(101,101),(102,102),(103,103),(107,107),(108,108),(109,109),(110,110),(111,111),(112,113),(104,104),(105,105),(106,106),(107,107)]

theorem indexed10_3 : N228IndexedPrefixCertificate.check
    (tableFrame 10) prefixes11 source10_3 indices10_3 = true := by
  decide +kernel

theorem checked10_3 : stepCheck (tableFrame 10) source10_3 prefixes11 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 10) prefixes11 source10_3
    indices10_3 indexed10_3

def source10_4 : List (List Nat) := [[3,9,8,14],[3,9,8,15],[3,9,8,16],[3,9,8,17],[3,9,8,18],[3,9,9,0],[3,9,9,1],[3,9,9,2],[3,9,9,3],[3,9,9,9],[3,9,10,8],[3,9,10,9],[3,9,10,10],[3,9,10,11],[3,11,10,8],[3,11,10,9],[3,11,10,10],[3,11,10,11],[3,11,10,12],[3,11,10,13],[3,11,10,14],[3,11,10,15],[3,11,10,16],[3,11,10,17]]

def indices10_4 : List (Nat × Nat) := [(108,108),(109,109),(110,110),(111,111),(112,112),(114,114),(115,115),(116,116),(117,117),(118,124),(123,123),(119,120),(121,121),(122,122),(9,9),(0,1),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(9,9)]

theorem indexed10_4 : N228IndexedPrefixCertificate.check
    (tableFrame 10) prefixes11 source10_4 indices10_4 = true := by
  decide +kernel

theorem checked10_4 : stepCheck (tableFrame 10) source10_4 prefixes11 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 10) prefixes11 source10_4
    indices10_4 indexed10_4

def source10_5 : List (List Nat) := [[3,11,10,18],[3,11,11,0],[3,11,11,1],[3,11,11,2],[3,11,11,3],[3,11,11,4],[3,11,11,5],[3,11,11,6],[3,11,11,7],[3,11,11,9],[3,11,12,8],[3,11,12,9],[3,11,12,10],[3,11,12,11],[3,11,12,12],[3,11,12,13],[3,11,12,14],[3,11,12,15],[3,11,12,16],[3,11,12,17],[3,11,12,18],[3,11,13,0],[3,11,13,1],[3,11,13,2]]

def indices10_5 : List (Nat × Nat) := [(10,10),(12,12),(13,13),(14,14),(15,15),(16,16),(17,17),(18,18),(19,19),(11,12),(29,29),(20,21),(22,22),(23,23),(24,24),(25,25),(26,26),(27,27),(28,28),(29,29),(30,30),(32,32),(33,33),(34,34)]

theorem indexed10_5 : N228IndexedPrefixCertificate.check
    (tableFrame 10) prefixes11 source10_5 indices10_5 = true := by
  decide +kernel

theorem checked10_5 : stepCheck (tableFrame 10) source10_5 prefixes11 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 10) prefixes11 source10_5
    indices10_5 indexed10_5

def source10_6 : List (List Nat) := [[3,11,13,3],[3,11,13,4],[3,11,13,5],[3,11,13,6],[3,11,13,7],[3,11,13,8],[3,11,13,9]]

def indices10_6 : List (Nat × Nat) := [(35,35),(36,36),(37,37),(38,38),(39,39),(40,40),(31,32)]

theorem indexed10_6 : N228IndexedPrefixCertificate.check
    (tableFrame 10) prefixes11 source10_6 indices10_6 = true := by
  decide +kernel

theorem checked10_6 : stepCheck (tableFrame 10) source10_6 prefixes11 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 10) prefixes11 source10_6
    indices10_6 indexed10_6

theorem check10 : stepCheck (tableFrame 10) prefixes10 prefixes11 = true := by
  have hs : prefixes10 = source10_0 ++ (source10_1 ++ (source10_2 ++ (source10_3 ++ (source10_4 ++ (source10_5 ++ (source10_6)))))) := rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    And.intro checked10_0 (And.intro checked10_1 (And.intro checked10_2 (And.intro checked10_3 (And.intro checked10_4 (And.intro checked10_5 (checked10_6))))))

theorem step10 (Q Z : List Nat) (he : Accept (tableFrame 10) Q Z)
    (hp : HasPrefix prefixes10 Q) : HasPrefix prefixes11 Z :=
  transfer (tableFrame 10) prefixes10 prefixes11 Q Z (by decide)
    (by decide) (by decide) check10 hp he

def source11_0 : List (List Nat) := [[9,5,3,0],[9,5,3,1],[9,5,3,2],[9,5,3,3],[9,5,3,4],[9,5,3,5],[9,5,3,6],[9,5,3,7],[9,5,3,8],[9,5,3,9],[9,5,3,10],[9,5,4,1],[9,5,4,2],[9,5,4,3],[9,5,4,4],[9,5,4,5],[9,5,4,6],[9,5,4,7],[9,5,4,8],[9,5,4,9],[9,5,5,2],[9,5,5,3],[9,5,5,4],[9,5,5,5]]

def indices11_0 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem indexed11_0 : N228IndexedPrefixCertificate.check
    (tableFrame 11) prefixes12 source11_0 indices11_0 = true := by
  decide +kernel

theorem checked11_0 : stepCheck (tableFrame 11) source11_0 prefixes12 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 11) prefixes12 source11_0
    indices11_0 indexed11_0

def source11_1 : List (List Nat) := [[9,5,5,6],[9,5,5,7],[9,5,5,8],[9,5,5,9],[9,5,5,10],[9,5,5,11],[9,5,5,12],[9,5,6,3],[9,5,6,4],[9,5,6,5],[9,5,6,6],[9,5,6,7],[9,5,6,8],[9,5,6,9],[9,5,6,10],[9,5,6,11],[9,5,6,12],[9,10,8,10],[9,10,9,1],[9,10,9,2],[9,10,9,3],[9,10,9,4],[9,10,9,5],[9,10,9,6]]

def indices11_1 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(16,17),(0,1),(2,3),(4,5),(6,7),(8,9),(10,11)]

theorem indexed11_1 : N228IndexedPrefixCertificate.check
    (tableFrame 11) prefixes12 source11_1 indices11_1 = true := by
  decide +kernel

theorem checked11_1 : stepCheck (tableFrame 11) source11_1 prefixes12 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 11) prefixes12 source11_1
    indices11_1 indexed11_1

def source11_2 : List (List Nat) := [[9,10,9,7],[9,10,9,8],[9,10,9,9],[9,10,9,10],[9,10,9,11],[9,10,9,12],[9,10,10,3],[9,10,10,4],[9,10,10,6],[9,10,10,7],[9,10,10,8],[9,10,10,9],[9,10,10,10],[9,10,10,11],[9,10,10,12],[9,10,10,13],[9,10,11,3],[9,10,11,4],[9,10,11,5],[9,10,11,6],[9,10,11,7],[9,10,11,8],[9,10,11,9],[9,10,11,10]]

def indices11_2 : List (Nat × Nat) := [(12,13),(14,15),(6,18),(19,20),(21,22),(23,24),(25,26),(27,28),(29,30),(31,32),(33,34),(27,35),(36,37),(38,39),(40,41),(42,43),(44,45),(46,47),(48,49),(50,51),(52,53),(54,55),(46,56),(57,58)]

theorem indexed11_2 : N228IndexedPrefixCertificate.check
    (tableFrame 11) prefixes12 source11_2 indices11_2 = true := by
  decide +kernel

theorem checked11_2 : stepCheck (tableFrame 11) source11_2 prefixes12 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 11) prefixes12 source11_2
    indices11_2 indexed11_2

def source11_3 : List (List Nat) := [[9,10,11,11],[9,10,11,12],[9,10,13,5],[9,10,13,6],[9,10,13,7],[9,10,13,8],[9,10,13,9],[9,10,13,10],[9,10,13,11],[9,10,13,12],[9,10,13,13],[9,10,13,14],[9,10,14,14],[9,10,14,15],[9,10,14,16],[9,10,15,7],[9,10,15,8],[9,10,15,9],[9,10,15,10],[9,10,15,11],[9,10,15,12],[9,10,15,13],[9,11,8,6],[9,11,8,7]]

def indices11_3 : List (Nat × Nat) := [(59,60),(61,62),(64,65),(66,67),(68,69),(70,71),(63,72),(73,74),(75,76),(77,78),(79,80),(81,82),(83,84),(85,86),(87,88),(90,91),(92,93),(89,94),(95,96),(97,98),(99,100),(101,102),(105,106),(107,108)]

theorem indexed11_3 : N228IndexedPrefixCertificate.check
    (tableFrame 11) prefixes12 source11_3 indices11_3 = true := by
  decide +kernel

theorem checked11_3 : stepCheck (tableFrame 11) source11_3 prefixes12 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 11) prefixes12 source11_3
    indices11_3 indexed11_3

def source11_4 : List (List Nat) := [[9,11,8,8],[9,11,8,9],[9,11,8,10],[9,11,9,1],[9,11,18,6],[9,11,18,7],[9,12,16,9],[9,12,16,10],[9,12,17,9],[9,12,17,10],[9,12,17,11],[9,12,17,12],[9,12,17,13],[9,12,17,14],[9,12,17,15],[9,12,17,16],[9,12,17,17],[9,12,17,18],[9,12,18,9],[9,12,18,10],[9,12,18,11],[9,12,18,12],[9,12,18,18],[9,13,0,0]]

def indices11_4 : List (Nat × Nat) := [(109,110),(111,114),(112,113),(103,104),(115,116),(117,118),(119,120),(121,122),(123,124),(125,126),(127,128),(129,130),(131,132),(133,134),(135,136),(137,138),(139,140),(141,142),(143,144),(145,146),(147,148),(149,150),(151,152),(153,154)]

theorem indexed11_4 : N228IndexedPrefixCertificate.check
    (tableFrame 11) prefixes12 source11_4 indices11_4 = true := by
  decide +kernel

theorem checked11_4 : stepCheck (tableFrame 11) source11_4 prefixes12 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 11) prefixes12 source11_4
    indices11_4 indexed11_4

def source11_5 : List (List Nat) := [[9,13,0,1],[9,13,0,2],[9,13,0,3],[9,13,0,9],[9,13,9,9]]

def indices11_5 : List (Nat × Nat) := [(155,156),(157,158),(159,160),(161,162),(163,164)]

theorem indexed11_5 : N228IndexedPrefixCertificate.check
    (tableFrame 11) prefixes12 source11_5 indices11_5 = true := by
  decide +kernel

theorem checked11_5 : stepCheck (tableFrame 11) source11_5 prefixes12 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 11) prefixes12 source11_5
    indices11_5 indexed11_5

theorem check11 : stepCheck (tableFrame 11) prefixes11 prefixes12 = true := by
  have hs : prefixes11 = source11_0 ++ (source11_1 ++ (source11_2 ++ (source11_3 ++ (source11_4 ++ (source11_5))))) := rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    And.intro checked11_0 (And.intro checked11_1 (And.intro checked11_2 (And.intro checked11_3 (And.intro checked11_4 (checked11_5)))))

theorem step11 (Q Z : List Nat) (he : Accept (tableFrame 11) Q Z)
    (hp : HasPrefix prefixes11 Q) : HasPrefix prefixes12 Z :=
  transfer (tableFrame 11) prefixes11 prefixes12 Q Z (by decide)
    (by decide) (by decide) check11 hp he

#print axioms step11
end N228RootPrefix173OddFourths

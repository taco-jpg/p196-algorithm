import P196.N228RootPrefix173EvenFourths.Data

namespace N228RootPrefix173EvenFourths
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def source8_0 : List (List Nat) := [[3,2,1,9],[3,2,1,11],[3,2,1,12],[3,2,1,13],[3,2,1,14],[3,2,1,15],[3,2,1,16],[3,2,1,17],[3,2,1,18],[3,2,2,0],[3,2,2,1],[3,2,2,2],[3,2,2,3],[3,2,2,4],[3,2,2,5],[3,2,2,6],[3,2,2,7],[3,2,2,8],[3,2,2,9],[3,2,2,10],[3,2,3,9],[3,2,3,11],[3,2,3,12],[3,2,3,13]]

def indices8_0 : List (Nat × Nat) := [(10,11),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(9,9),(10,10),(12,12),(13,13),(14,14),(15,15),(16,16),(17,17),(18,18),(19,19),(20,20),(21,22),(13,13),(30,31),(23,23),(24,24),(25,25)]

theorem indexed8_0 : N228IndexedPrefixCertificate.check
    (tableFrame 8) prefixes9 source8_0 indices8_0 = true := by
  decide +kernel

theorem checked8_0 : stepCheck (tableFrame 8) source8_0 prefixes9 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 8) prefixes9 source8_0
    indices8_0 indexed8_0

def source8_1 : List (List Nat) := [[3,2,3,14],[3,2,3,15],[3,2,3,16],[3,2,3,17],[3,2,3,18],[3,2,4,0],[3,2,4,1],[3,2,4,2],[3,2,4,3],[3,2,4,4],[3,2,4,5],[3,2,4,6],[3,2,4,7],[3,2,4,8],[3,2,4,9],[3,2,4,10],[3,2,4,11],[3,2,4,12],[3,2,6,9],[3,2,6,10],[3,2,6,11],[3,2,6,12],[3,2,6,13],[3,2,6,14]]

def indices8_1 : List (Nat × Nat) := [(26,26),(27,27),(28,28),(29,29),(30,30),(32,32),(33,33),(34,34),(35,35),(36,36),(37,37),(38,38),(39,39),(40,40),(41,42),(33,33),(34,34),(35,35),(48,49),(43,43),(44,44),(45,45),(46,46),(47,47)]

theorem indexed8_1 : N228IndexedPrefixCertificate.check
    (tableFrame 8) prefixes9 source8_1 indices8_1 = true := by
  decide +kernel

theorem checked8_1 : stepCheck (tableFrame 8) source8_1 prefixes9 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 8) prefixes9 source8_1
    indices8_1 indexed8_1

def source8_2 : List (List Nat) := [[3,2,7,9],[3,2,7,15],[3,2,7,16],[3,2,7,17],[3,2,7,18],[3,2,8,0],[3,2,8,1],[3,2,8,2],[3,2,8,3],[3,2,8,4],[3,2,8,5],[3,2,8,6],[3,2,8,7],[3,2,8,8],[3,2,8,9],[3,2,8,10],[3,2,8,11],[3,2,8,12],[3,2,8,13],[3,2,8,14],[3,2,8,15],[3,2,8,16],[3,2,10,5],[3,2,10,6]]

def indices8_2 : List (Nat × Nat) := [(53,54),(50,50),(51,51),(52,52),(53,53),(55,55),(56,56),(57,57),(58,58),(59,59),(60,60),(61,61),(62,62),(63,63),(64,65),(56,56),(57,57),(58,58),(59,59),(60,60),(61,61),(62,62),(6,6),(7,7)]

theorem indexed8_2 : N228IndexedPrefixCertificate.check
    (tableFrame 8) prefixes9 source8_2 indices8_2 = true := by
  decide +kernel

theorem checked8_2 : stepCheck (tableFrame 8) source8_2 prefixes9 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 8) prefixes9 source8_2
    indices8_2 indexed8_2

def source8_3 : List (List Nat) := [[3,2,10,7],[3,2,10,8],[3,2,10,9],[3,2,10,10],[3,2,10,11],[3,2,10,12]]

def indices8_3 : List (Nat × Nat) := [(8,8),(9,9),(0,1),(2,2),(3,3),(4,4)]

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

def source9_0 : List (List Nat) := [[11,5,3,0],[11,5,3,1],[11,5,3,2],[11,5,3,3],[11,5,3,4],[11,5,3,5],[11,5,3,6],[11,5,3,7],[11,5,3,8],[11,5,3,9],[11,5,3,10],[11,5,3,11],[11,5,4,2],[11,5,4,3],[11,5,4,4],[11,5,4,5],[11,5,4,6],[11,5,4,7],[11,5,4,8],[11,5,4,9],[11,5,4,10],[11,5,4,11],[11,5,4,12],[11,5,5,5]]

def indices9_0 : List (Nat × Nat) := [(0,1),(2,3),(4,5),(6,7),(8,9),(10,11),(12,13),(14,15),(16,17),(18,23),(19,20),(21,22),(24,25),(26,27),(28,29),(30,31),(32,33),(34,35),(36,37),(38,45),(39,40),(41,42),(43,44),(46,47)]

theorem indexed9_0 : N228IndexedPrefixCertificate.check
    (tableFrame 9) prefixes10 source9_0 indices9_0 = true := by
  decide +kernel

theorem checked9_0 : stepCheck (tableFrame 9) source9_0 prefixes10 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 9) prefixes10 source9_0
    indices9_0 indexed9_0

def source9_1 : List (List Nat) := [[11,5,5,6],[11,5,5,7],[11,5,5,8],[11,5,5,9],[11,5,5,10],[11,5,5,11],[11,5,5,12],[11,5,5,13],[11,5,6,4],[11,5,6,5],[11,5,6,6],[11,5,6,7],[11,5,6,8],[11,5,6,9],[11,5,6,10],[11,5,6,11],[11,5,6,12],[11,5,6,13],[11,5,6,14],[11,5,8,7],[11,5,8,8],[11,5,8,9],[11,5,8,10],[11,5,8,11]]

def indices9_1 : List (Nat × Nat) := [(48,49),(50,51),(52,53),(54,63),(55,56),(57,58),(59,60),(61,62),(64,65),(66,67),(68,69),(70,71),(72,73),(74,84),(75,76),(77,78),(79,80),(81,82),(83,84),(85,86),(87,88),(89,94),(90,91),(92,93)]

theorem indexed9_1 : N228IndexedPrefixCertificate.check
    (tableFrame 9) prefixes10 source9_1 indices9_1 = true := by
  decide +kernel

theorem checked9_1 : stepCheck (tableFrame 9) source9_1 prefixes10 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 9) prefixes10 source9_1
    indices9_1 indexed9_1

def source9_2 : List (List Nat) := [[11,5,8,15],[11,5,8,16],[11,5,9,13],[11,5,9,14],[11,5,9,15],[11,5,9,16],[11,5,9,17],[11,5,10,8],[11,5,10,9],[11,5,10,10],[11,5,10,11],[11,5,10,12],[11,5,10,13],[11,5,10,14],[11,5,10,15],[11,5,10,16],[11,5,10,17],[11,5,10,18]]

def indices9_2 : List (Nat × Nat) := [(95,96),(97,98),(121,122),(123,124),(125,126),(127,128),(129,130),(100,101),(99,102),(103,104),(105,106),(107,108),(109,110),(111,112),(113,114),(115,116),(117,118),(119,120)]

theorem indexed9_2 : N228IndexedPrefixCertificate.check
    (tableFrame 9) prefixes10 source9_2 indices9_2 = true := by
  decide +kernel

theorem checked9_2 : stepCheck (tableFrame 9) source9_2 prefixes10 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 9) prefixes10 source9_2
    indices9_2 indexed9_2

theorem check9 : stepCheck (tableFrame 9) prefixes9 prefixes10 = true := by
  have hs : prefixes9 = source9_0 ++ (source9_1 ++ (source9_2)) := rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    And.intro checked9_0 (And.intro checked9_1 (checked9_2))

theorem step9 (Q Z : List Nat) (he : Accept (tableFrame 9) Q Z)
    (hp : HasPrefix prefixes9 Q) : HasPrefix prefixes10 Z :=
  transfer (tableFrame 9) prefixes9 prefixes10 Q Z (by decide)
    (by decide) (by decide) check9 hp he

def source10_0 : List (List Nat) := [[3,11,6,0],[3,11,6,1],[3,11,6,2],[3,11,6,3],[3,11,6,4],[3,11,6,5],[3,11,6,6],[3,11,6,7],[3,11,6,8],[3,11,6,9],[3,11,6,10],[3,11,6,11],[3,11,6,12],[3,11,6,13],[3,11,6,14],[3,11,6,15],[3,11,6,16],[3,11,6,17],[3,11,6,18],[3,11,7,0],[3,11,7,1],[3,11,7,2],[3,11,7,3],[3,11,7,9]]

def indices10_0 : List (Nat × Nat) := [(47,47),(48,48),(49,49),(50,50),(51,51),(52,52),(53,53),(54,54),(55,55),(56,57),(48,48),(49,49),(50,50),(51,51),(52,52),(53,53),(54,54),(55,55),(56,56),(58,58),(59,59),(60,60),(61,61),(66,67)]

theorem indexed10_0 : N228IndexedPrefixCertificate.check
    (tableFrame 10) prefixes11 source10_0 indices10_0 = true := by
  decide +kernel

theorem checked10_0 : stepCheck (tableFrame 10) source10_0 prefixes11 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 10) prefixes11 source10_0
    indices10_0 indexed10_0

def source10_1 : List (List Nat) := [[3,11,8,4],[3,11,8,5],[3,11,8,6],[3,11,8,7],[3,11,8,8],[3,11,8,9],[3,11,8,10],[3,11,8,11],[3,11,8,12],[3,11,8,13],[3,11,8,14],[3,11,8,15],[3,11,8,16],[3,11,8,17],[3,11,8,18],[3,11,9,0],[3,11,9,1],[3,11,9,2],[3,11,9,3],[3,11,9,4],[3,11,9,5],[3,11,9,9],[3,11,10,10],[3,11,10,11]]

def indices10_1 : List (Nat × Nat) := [(73,73),(74,74),(75,75),(76,76),(77,77),(78,79),(70,70),(71,71),(72,72),(73,73),(74,74),(75,75),(76,76),(77,77),(78,78),(1,1),(2,2),(3,3),(4,4),(5,5),(6,6),(0,7),(8,8),(9,9)]

theorem indexed10_1 : N228IndexedPrefixCertificate.check
    (tableFrame 10) prefixes11 source10_1 indices10_1 = true := by
  decide +kernel

theorem checked10_1 : stepCheck (tableFrame 10) source10_1 prefixes11 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 10) prefixes11 source10_1
    indices10_1 indexed10_1

def source10_2 : List (List Nat) := [[3,11,10,12],[3,11,10,13],[3,11,10,14],[3,11,10,15],[3,11,10,16],[3,11,10,17],[3,11,10,18],[3,11,11,0],[3,11,11,1],[3,11,11,2],[3,11,11,3],[3,11,11,4],[3,11,11,5],[3,11,11,6],[3,11,11,7],[3,11,11,9],[3,11,12,8],[3,11,12,9],[3,11,12,10],[3,11,12,11],[3,11,12,12],[3,11,12,13],[3,11,12,14],[3,11,12,15]]

def indices10_2 : List (Nat × Nat) := [(10,10),(11,11),(12,12),(13,13),(14,14),(15,15),(16,16),(18,18),(19,19),(20,20),(21,21),(22,22),(23,23),(24,24),(25,25),(17,18),(35,35),(26,27),(28,28),(29,29),(30,30),(31,31),(32,32),(33,33)]

theorem indexed10_2 : N228IndexedPrefixCertificate.check
    (tableFrame 10) prefixes11 source10_2 indices10_2 = true := by
  decide +kernel

theorem checked10_2 : stepCheck (tableFrame 10) source10_2 prefixes11 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 10) prefixes11 source10_2
    indices10_2 indexed10_2

def source10_3 : List (List Nat) := [[3,11,12,16],[3,11,12,17],[3,11,12,18],[3,11,13,0],[3,11,13,1],[3,11,13,2],[3,11,13,3],[3,11,13,4],[3,11,13,5],[3,11,13,6],[3,11,13,7],[3,11,13,8],[3,11,13,9],[3,11,16,14],[3,11,16,15],[3,11,16,16],[3,11,16,17],[3,11,16,18],[3,11,17,0],[3,11,17,1],[3,11,17,2],[3,11,17,3],[3,11,17,9],[3,11,17,10]]

def indices10_3 : List (Nat × Nat) := [(34,34),(35,35),(36,36),(38,38),(39,39),(40,40),(41,41),(42,42),(43,43),(44,44),(45,45),(46,46),(37,38),(62,62),(63,63),(64,64),(65,65),(66,66),(69,69),(70,70),(71,71),(72,72),(68,69),(70,70)]

theorem indexed10_3 : N228IndexedPrefixCertificate.check
    (tableFrame 10) prefixes11 source10_3 indices10_3 = true := by
  decide +kernel

theorem checked10_3 : stepCheck (tableFrame 10) source10_3 prefixes11 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 10) prefixes11 source10_3
    indices10_3 indexed10_3

def source10_4 : List (List Nat) := [[3,11,17,11],[3,11,17,12],[3,11,17,13],[3,12,0,9],[3,12,0,17],[3,12,0,18],[3,12,1,0],[3,12,1,1],[3,12,1,2],[3,12,1,3],[3,12,1,4],[3,12,1,5],[3,12,1,6],[3,12,1,7],[3,12,1,8],[3,12,1,9],[3,12,1,10],[3,12,1,11],[3,12,1,12],[3,12,1,13],[3,12,1,14],[3,12,1,15],[3,12,1,16],[3,12,1,17]]

def indices10_4 : List (Nat × Nat) := [(71,71),(72,72),(73,73),(92,93),(91,91),(92,92),(94,94),(95,95),(96,96),(97,97),(98,98),(99,99),(100,100),(101,101),(102,102),(103,104),(95,95),(96,96),(97,97),(98,98),(99,99),(100,100),(101,101),(102,102)]

theorem indexed10_4 : N228IndexedPrefixCertificate.check
    (tableFrame 10) prefixes11 source10_4 indices10_4 = true := by
  decide +kernel

theorem checked10_4 : stepCheck (tableFrame 10) source10_4 prefixes11 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 10) prefixes11 source10_4
    indices10_4 indexed10_4

def source10_5 : List (List Nat) := [[3,12,1,18],[3,12,9,6],[3,12,9,7],[3,12,9,8],[3,12,9,9],[3,12,9,10],[3,12,9,11],[3,12,9,12],[3,12,9,13],[3,12,9,14],[3,12,9,15]]

def indices10_5 : List (Nat × Nat) := [(103,103),(81,81),(82,82),(83,83),(80,84),(85,85),(86,86),(87,87),(88,88),(89,89),(90,90)]

theorem indexed10_5 : N228IndexedPrefixCertificate.check
    (tableFrame 10) prefixes11 source10_5 indices10_5 = true := by
  decide +kernel

theorem checked10_5 : stepCheck (tableFrame 10) source10_5 prefixes11 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 10) prefixes11 source10_5
    indices10_5 indexed10_5

theorem check10 : stepCheck (tableFrame 10) prefixes10 prefixes11 = true := by
  have hs : prefixes10 = source10_0 ++ (source10_1 ++ (source10_2 ++ (source10_3 ++ (source10_4 ++ (source10_5))))) := rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    And.intro checked10_0 (And.intro checked10_1 (And.intro checked10_2 (And.intro checked10_3 (And.intro checked10_4 (checked10_5)))))

theorem step10 (Q Z : List Nat) (he : Accept (tableFrame 10) Q Z)
    (hp : HasPrefix prefixes10 Q) : HasPrefix prefixes11 Z :=
  transfer (tableFrame 10) prefixes10 prefixes11 Q Z (by decide)
    (by decide) (by decide) check10 hp he

def source11_0 : List (List Nat) := [[9,5,1,9],[9,5,1,10],[9,5,1,11],[9,5,1,12],[9,5,1,13],[9,5,1,14],[9,5,1,15],[9,5,2,0],[9,5,3,2],[9,5,3,3],[9,5,3,4],[9,5,3,5],[9,5,3,6],[9,5,3,7],[9,5,3,8],[9,5,3,9],[9,5,3,10],[9,5,4,1],[9,5,4,2],[9,5,4,3],[9,5,4,4],[9,5,4,5],[9,5,4,6],[9,5,4,7]]

def indices11_0 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem indexed11_0 : N228IndexedPrefixCertificate.check
    (tableFrame 11) prefixes12 source11_0 indices11_0 = true := by
  decide +kernel

theorem checked11_0 : stepCheck (tableFrame 11) source11_0 prefixes12 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 11) prefixes12 source11_0
    indices11_0 indexed11_0

def source11_1 : List (List Nat) := [[9,5,4,8],[9,5,4,9],[9,5,5,2],[9,5,5,3],[9,5,5,4],[9,5,5,5],[9,5,5,6],[9,5,5,7],[9,5,5,8],[9,5,5,9],[9,5,5,10],[9,5,5,11],[9,5,5,12],[9,5,6,3],[9,5,6,4],[9,5,6,5],[9,5,6,6],[9,5,6,7],[9,5,6,8],[9,5,6,9],[9,5,6,10],[9,5,6,11],[9,5,6,12],[9,5,8,6]]

def indices11_1 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem indexed11_1 : N228IndexedPrefixCertificate.check
    (tableFrame 11) prefixes12 source11_1 indices11_1 = true := by
  decide +kernel

theorem checked11_1 : stepCheck (tableFrame 11) source11_1 prefixes12 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 11) prefixes12 source11_1
    indices11_1 indexed11_1

def source11_2 : List (List Nat) := [[9,5,8,7],[9,5,8,8],[9,5,8,9],[9,5,8,10],[9,5,8,11],[9,5,8,12],[9,5,8,13],[9,5,8,14],[9,5,8,15],[9,5,8,16],[9,5,9,7],[9,5,9,8],[9,5,9,9],[9,5,9,10],[9,5,9,12],[9,5,9,13],[9,5,9,14],[9,5,9,15],[9,5,9,16],[9,5,9,17],[9,5,10,7],[9,5,10,8],[9,5,10,9],[9,5,10,10]]

def indices11_2 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem indexed11_2 : N228IndexedPrefixCertificate.check
    (tableFrame 11) prefixes12 source11_2 indices11_2 = true := by
  decide +kernel

theorem checked11_2 : stepCheck (tableFrame 11) source11_2 prefixes12 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 11) prefixes12 source11_2
    indices11_2 indexed11_2

def source11_3 : List (List Nat) := [[9,5,10,11],[9,5,10,12],[9,5,10,13],[9,5,10,14],[9,5,10,15],[9,5,10,16],[9,5,10,17],[9,5,10,18],[9,6,2,9],[9,6,2,16],[9,6,2,17],[9,6,2,18],[9,6,3,0],[9,6,3,1],[9,6,3,2],[9,6,3,3],[9,6,3,4],[9,6,3,5],[9,6,3,6],[9,6,3,8],[9,6,3,9],[9,6,3,10],[9,6,4,1],[9,6,4,2]]

def indices11_3 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem indexed11_3 : N228IndexedPrefixCertificate.check
    (tableFrame 11) prefixes12 source11_3 indices11_3 = true := by
  decide +kernel

theorem checked11_3 : stepCheck (tableFrame 11) source11_3 prefixes12 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 11) prefixes12 source11_3
    indices11_3 indexed11_3

def source11_4 : List (List Nat) := [[9,6,4,3],[9,6,4,4],[9,6,4,5],[9,6,4,6],[9,6,4,7],[9,6,4,8],[9,6,4,9],[9,6,4,10],[9,6,4,11]]

def indices11_4 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem indexed11_4 : N228IndexedPrefixCertificate.check
    (tableFrame 11) prefixes12 source11_4 indices11_4 = true := by
  decide +kernel

theorem checked11_4 : stepCheck (tableFrame 11) source11_4 prefixes12 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 11) prefixes12 source11_4
    indices11_4 indexed11_4

theorem check11 : stepCheck (tableFrame 11) prefixes11 prefixes12 = true := by
  have hs : prefixes11 = source11_0 ++ (source11_1 ++ (source11_2 ++ (source11_3 ++ (source11_4)))) := rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    And.intro checked11_0 (And.intro checked11_1 (And.intro checked11_2 (And.intro checked11_3 (checked11_4))))

theorem step11 (Q Z : List Nat) (he : Accept (tableFrame 11) Q Z)
    (hp : HasPrefix prefixes11 Q) : HasPrefix prefixes12 Z :=
  transfer (tableFrame 11) prefixes11 prefixes12 Q Z (by decide)
    (by decide) (by decide) check11 hp he

#print axioms step11
end N228RootPrefix173EvenFourths

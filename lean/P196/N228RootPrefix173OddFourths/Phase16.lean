import P196.N228RootPrefix173OddFourths.Data

namespace N228RootPrefix173OddFourths
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def source16_0 : List (List Nat) := [[0,5,9],[0,5,13],[0,5,14],[0,5,15],[0,5,16],[0,5,17],[0,5,18],[0,6,0],[0,6,1],[0,6,2],[0,6,3],[0,6,4],[0,6,5],[0,6,6],[0,6,7],[0,6,8],[0,6,9],[0,6,10],[0,6,11],[0,6,12],[0,7,9],[0,7,17],[0,7,18],[0,8,0]]

def indices16_0 : List (Nat × Nat) := [(27,28),(22,22),(23,23),(24,24),(25,25),(26,26),(27,27),(29,29),(30,30),(31,31),(32,32),(33,33),(34,34),(35,35),(36,36),(37,37),(38,39),(30,30),(31,31),(32,32),(41,42),(40,40),(41,41),(43,43)]

theorem indexed16_0 : N228IndexedPrefixCertificate.check
    (tableFrame 16) prefixes17 source16_0 indices16_0 = true := by
  decide +kernel

theorem checked16_0 : stepCheck (tableFrame 16) source16_0 prefixes17 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 16) prefixes17 source16_0
    indices16_0 indexed16_0

def source16_1 : List (List Nat) := [[0,9,9],[0,10,0],[0,10,1],[0,10,2],[0,10,3],[0,10,4],[0,10,5],[0,10,6],[0,10,7],[0,10,8],[0,10,9],[0,10,10],[0,10,11],[0,10,12],[0,10,13],[0,10,14],[0,10,15],[0,10,16],[0,10,17],[0,10,18],[0,11,1],[0,11,2],[0,11,3],[0,11,4]]

def indices16_1 : List (Nat × Nat) := [(44,45),(1,1),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(9,9),(0,1),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(9,9),(10,10),(13,13),(14,14),(15,15),(16,16)]

theorem indexed16_1 : N228IndexedPrefixCertificate.check
    (tableFrame 16) prefixes17 source16_1 indices16_1 = true := by
  decide +kernel

theorem checked16_1 : stepCheck (tableFrame 16) source16_1 prefixes17 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 16) prefixes17 source16_1
    indices16_1 indexed16_1

def source16_2 : List (List Nat) := [[0,11,5],[0,11,6],[0,11,7],[0,11,8],[0,11,9],[0,11,10],[0,11,11],[0,11,12],[0,12,0],[1,12,4],[1,12,5],[1,12,6],[1,12,7],[1,12,8],[1,12,9],[1,12,10],[1,12,11],[2,2,5],[2,2,6],[2,2,7],[2,2,8],[2,3,9],[2,3,10],[2,3,11]]

def indices16_2 : List (Nat × Nat) := [(17,17),(18,18),(19,19),(20,20),(11,12),(13,13),(14,14),(15,15),(21,21),(50,50),(51,51),(52,52),(53,53),(54,54),(46,47),(48,48),(49,49),(55,55),(56,56),(57,57),(58,58),(62,63),(59,59),(60,60)]

theorem indexed16_2 : N228IndexedPrefixCertificate.check
    (tableFrame 16) prefixes17 source16_2 indices16_2 = true := by
  decide +kernel

theorem checked16_2 : stepCheck (tableFrame 16) source16_2 prefixes17 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 16) prefixes17 source16_2
    indices16_2 indexed16_2

def source16_3 : List (List Nat) := [[2,3,12],[2,5,13],[2,5,14],[4,1,9],[4,1,10],[4,1,11],[4,1,12],[4,1,13],[4,1,14],[4,1,15],[4,1,16],[4,1,17],[4,1,18],[4,2,0],[4,2,1],[4,2,2],[4,2,3],[4,2,4],[4,2,5],[4,2,6],[4,2,7],[4,2,8],[4,4,5],[4,4,6]]

def indices16_3 : List (Nat × Nat) := [(61,61),(64,64),(65,65),(74,75),(66,66),(67,67),(68,68),(69,69),(70,70),(71,71),(72,72),(73,73),(74,74),(76,76),(77,77),(78,78),(79,79),(80,80),(81,81),(82,82),(83,83),(84,84),(86,86),(87,87)]

theorem indexed16_3 : N228IndexedPrefixCertificate.check
    (tableFrame 16) prefixes17 source16_3 indices16_3 = true := by
  decide +kernel

theorem checked16_3 : stepCheck (tableFrame 16) source16_3 prefixes17 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 16) prefixes17 source16_3
    indices16_3 indexed16_3

def source16_4 : List (List Nat) := [[4,4,7],[4,4,8],[4,4,9],[4,4,10],[4,5,11],[4,5,12],[4,5,13],[4,5,14],[4,5,15],[4,5,16],[4,6,1],[4,6,2],[4,6,3],[4,6,4],[4,6,5],[4,6,6],[4,6,7],[4,6,8],[4,9,15],[4,9,16],[4,9,17],[4,9,18],[8,9,13],[8,9,14]]

def indices16_4 : List (Nat × Nat) := [(88,88),(89,89),(90,91),(85,85),(92,92),(93,93),(94,94),(95,95),(96,96),(97,97),(98,98),(99,99),(100,100),(101,101),(102,102),(103,103),(104,104),(105,105),(106,106),(107,107),(108,108),(109,109),(120,120),(121,121)]

theorem indexed16_4 : N228IndexedPrefixCertificate.check
    (tableFrame 16) prefixes17 source16_4 indices16_4 = true := by
  decide +kernel

theorem checked16_4 : stepCheck (tableFrame 16) source16_4 prefixes17 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 16) prefixes17 source16_4
    indices16_4 indexed16_4

def source16_5 : List (List Nat) := [[8,9,15],[8,9,16],[8,9,17],[8,9,18],[8,10,1],[8,10,2],[8,10,3],[8,10,4],[8,10,5],[8,10,6],[8,10,7],[8,10,8],[8,10,9],[8,10,10],[8,10,11],[8,10,12]]

def indices16_5 : List (Nat × Nat) := [(122,122),(123,123),(124,124),(125,125),(112,112),(113,113),(114,114),(115,115),(116,116),(117,117),(118,118),(119,119),(110,111),(112,112),(113,113),(114,114)]

theorem indexed16_5 : N228IndexedPrefixCertificate.check
    (tableFrame 16) prefixes17 source16_5 indices16_5 = true := by
  decide +kernel

theorem checked16_5 : stepCheck (tableFrame 16) source16_5 prefixes17 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 16) prefixes17 source16_5
    indices16_5 indexed16_5

theorem check16 : stepCheck (tableFrame 16) prefixes16 prefixes17 = true := by
  have hs : prefixes16 = source16_0 ++ (source16_1 ++ (source16_2 ++ (source16_3 ++ (source16_4 ++ (source16_5))))) := rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    And.intro checked16_0 (And.intro checked16_1 (And.intro checked16_2 (And.intro checked16_3 (And.intro checked16_4 (checked16_5)))))

theorem step16 (Q Z : List Nat) (he : Accept (tableFrame 16) Q Z)
    (hp : HasPrefix prefixes16 Q) : HasPrefix prefixes17 Z :=
  transfer (tableFrame 16) prefixes16 prefixes17 Q Z (by decide)
    (by decide) (by decide) check16 hp he

def source17_0 : List (List Nat) := [[3,1,0],[3,1,1],[3,1,2],[3,1,3],[3,1,4],[3,1,5],[3,1,6],[3,1,7],[3,1,8],[3,1,9],[3,1,10],[3,2,1],[3,2,2],[3,2,3],[3,2,4],[3,2,5],[3,2,6],[3,2,7],[3,2,8],[3,2,9],[3,2,10],[3,3,3],[3,5,9],[3,5,10]]

def indices17_0 : List (Nat × Nat) := [(0,1),(2,3),(4,5),(6,7),(8,9),(10,11),(12,13),(14,15),(16,17),(18,21),(19,20),(22,23),(24,25),(26,27),(28,29),(30,31),(32,33),(34,35),(36,37),(38,41),(39,40),(42,43),(44,54),(45,46)]

theorem indexed17_0 : N228IndexedPrefixCertificate.check
    (tableFrame 17) prefixes18 source17_0 indices17_0 = true := by
  decide +kernel

theorem checked17_0 : stepCheck (tableFrame 17) source17_0 prefixes18 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 17) prefixes18 source17_0
    indices17_0 indexed17_0

def source17_1 : List (List Nat) := [[3,5,11],[3,5,12],[3,5,13],[3,5,14],[3,5,15],[3,6,6],[3,6,7],[3,6,8],[3,6,9],[3,6,10],[3,6,11],[3,6,12],[3,6,13],[3,6,14],[3,6,15],[3,6,16],[3,7,15],[3,7,16],[3,7,17],[3,8,8],[3,9,18],[3,10,9],[4,4,2],[4,4,3]]

def indices17_1 : List (Nat × Nat) := [(47,48),(49,50),(51,52),(53,54),(55,56),(57,58),(59,60),(61,62),(63,73),(64,65),(66,67),(68,69),(70,71),(72,73),(74,75),(76,77),(78,79),(80,81),(82,83),(84,85),(88,89),(86,87),(90,91),(92,93)]

theorem indexed17_1 : N228IndexedPrefixCertificate.check
    (tableFrame 17) prefixes18 source17_1 indices17_1 = true := by
  decide +kernel

theorem checked17_1 : stepCheck (tableFrame 17) source17_1 prefixes18 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 17) prefixes18 source17_1
    indices17_1 indexed17_1

def source17_2 : List (List Nat) := [[4,4,4],[4,4,5],[4,4,7],[4,4,8],[4,4,9],[4,4,10],[4,4,11],[5,4,7],[5,4,8],[5,4,9],[5,4,10],[5,5,4],[5,5,5],[5,5,6],[5,5,12],[5,5,13],[5,7,9],[5,7,10],[7,5,2],[7,5,3],[7,5,4],[7,5,5],[7,5,6],[7,5,7]]

def indices17_2 : List (Nat × Nat) := [(94,95),(96,97),(98,99),(100,101),(102,107),(103,104),(105,106),(108,109),(110,111),(112,115),(113,114),(116,117),(118,119),(120,121),(122,123),(124,125),(126,129),(127,128),(130,131),(132,133),(134,135),(136,137),(138,139),(140,141)]

theorem indexed17_2 : N228IndexedPrefixCertificate.check
    (tableFrame 17) prefixes18 source17_2 indices17_2 = true := by
  decide +kernel

theorem checked17_2 : stepCheck (tableFrame 17) source17_2 prefixes18 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 17) prefixes18 source17_2
    indices17_2 indexed17_2

def source17_3 : List (List Nat) := [[7,5,8],[7,5,9],[7,5,10],[7,5,11],[7,6,2],[7,6,3],[7,6,4],[7,6,5],[7,6,6],[7,6,7],[7,6,8],[7,6,9],[7,6,10],[7,8,5],[7,8,9],[7,8,10],[7,8,11],[7,8,12],[7,8,13],[7,8,14],[7,9,7],[7,9,8],[7,9,9],[7,9,10]]

def indices17_3 : List (Nat × Nat) := [(142,143),(144,149),(145,146),(147,148),(150,151),(152,153),(154,155),(156,157),(158,159),(160,161),(162,163),(164,167),(165,166),(168,169),(170,180),(171,172),(173,174),(175,176),(177,178),(179,180),(181,182),(183,184),(185,216),(210,211)]

theorem indexed17_3 : N228IndexedPrefixCertificate.check
    (tableFrame 17) prefixes18 source17_3 indices17_3 = true := by
  decide +kernel

theorem checked17_3 : stepCheck (tableFrame 17) source17_3 prefixes18 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 17) prefixes18 source17_3
    indices17_3 indexed17_3

def source17_4 : List (List Nat) := [[7,9,11],[7,9,12],[7,10,7],[7,10,8],[7,10,9],[7,10,10],[7,10,11],[7,10,12],[7,10,13],[7,10,14],[7,14,5],[7,14,6],[7,14,7],[7,14,8],[11,9,0],[11,9,1],[11,9,2],[11,9,3],[11,9,4],[11,9,5],[11,9,6],[11,9,7],[11,9,8],[11,9,9]]

def indices17_4 : List (Nat × Nat) := [(212,213),(214,215),(187,188),(189,190),(186,191),(192,193),(194,195),(196,197),(198,199),(200,201),(202,203),(204,205),(206,207),(208,209),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem indexed17_4 : N228IndexedPrefixCertificate.check
    (tableFrame 17) prefixes18 source17_4 indices17_4 = true := by
  decide +kernel

theorem checked17_4 : stepCheck (tableFrame 17) source17_4 prefixes18 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 17) prefixes18 source17_4
    indices17_4 indexed17_4

def source17_5 : List (List Nat) := [[11,18,3],[11,18,4],[11,18,5],[11,18,6],[11,18,7],[11,18,8]]

def indices17_5 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem indexed17_5 : N228IndexedPrefixCertificate.check
    (tableFrame 17) prefixes18 source17_5 indices17_5 = true := by
  decide +kernel

theorem checked17_5 : stepCheck (tableFrame 17) source17_5 prefixes18 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 17) prefixes18 source17_5
    indices17_5 indexed17_5

theorem check17 : stepCheck (tableFrame 17) prefixes17 prefixes18 = true := by
  have hs : prefixes17 = source17_0 ++ (source17_1 ++ (source17_2 ++ (source17_3 ++ (source17_4 ++ (source17_5))))) := rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    And.intro checked17_0 (And.intro checked17_1 (And.intro checked17_2 (And.intro checked17_3 (And.intro checked17_4 (checked17_5)))))

theorem step17 (Q Z : List Nat) (he : Accept (tableFrame 17) Q Z)
    (hp : HasPrefix prefixes17 Q) : HasPrefix prefixes18 Z :=
  transfer (tableFrame 17) prefixes17 prefixes18 Q Z (by decide)
    (by decide) (by decide) check17 hp he

def source18_0 : List (List Nat) := [[7,2,0],[7,2,1],[7,2,2],[7,2,3],[7,2,4],[7,2,5],[7,2,6],[7,2,7],[7,2,8],[7,2,9],[7,2,10],[7,2,11],[7,2,12],[7,2,13],[7,2,14],[7,2,15],[7,2,16],[7,2,17],[7,2,18],[7,3,0],[7,3,1],[7,3,9],[7,4,2],[7,4,3]]

def indices18_0 : List (Nat × Nat) := [(97,97),(98,98),(99,99),(100,100),(101,101),(102,102),(103,103),(104,104),(105,105),(106,107),(98,98),(99,99),(100,100),(101,101),(102,102),(103,103),(104,104),(105,105),(106,106),(108,108),(109,109),(116,117),(121,121),(122,122)]

theorem indexed18_0 : N228IndexedPrefixCertificate.check
    (tableFrame 18) prefixes19 source18_0 indices18_0 = true := by
  decide +kernel

theorem checked18_0 : stepCheck (tableFrame 18) source18_0 prefixes19 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 18) prefixes19 source18_0
    indices18_0 indexed18_0

def source18_1 : List (List Nat) := [[7,4,4],[7,4,5],[7,4,6],[7,4,7],[7,4,8],[7,4,9],[7,4,10],[7,4,11],[7,4,12],[7,4,13],[7,4,14],[7,4,15],[7,4,16],[7,4,17],[7,4,18],[7,5,0],[7,5,1],[7,5,9],[7,6,6],[7,6,7],[7,10,18],[7,11,0],[7,11,1],[7,11,2]]

def indices18_1 : List (Nat × Nat) := [(123,123),(124,124),(125,125),(126,126),(127,127),(128,129),(120,120),(121,121),(122,122),(123,123),(124,124),(125,125),(126,126),(127,127),(128,128),(130,130),(131,131),(132,133),(139,139),(140,140),(94,94),(97,97),(98,98),(99,99)]

theorem indexed18_1 : N228IndexedPrefixCertificate.check
    (tableFrame 18) prefixes19 source18_1 indices18_1 = true := by
  decide +kernel

theorem checked18_1 : stepCheck (tableFrame 18) source18_1 prefixes19 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 18) prefixes19 source18_1
    indices18_1 indexed18_1

def source18_2 : List (List Nat) := [[7,11,3],[7,11,4],[7,11,5],[7,11,6],[7,11,7],[7,11,8],[7,11,9],[7,11,10],[7,11,11],[7,12,12],[7,12,13],[7,12,14],[7,12,15],[7,12,16],[7,12,17],[7,12,18],[7,13,0],[7,13,1],[7,13,2],[7,13,3],[7,13,4],[7,13,5],[7,13,6],[7,13,7]]

def indices18_2 : List (Nat × Nat) := [(100,100),(101,101),(102,102),(103,103),(104,104),(105,105),(96,97),(98,98),(99,99),(110,110),(111,111),(112,112),(113,113),(114,114),(115,115),(116,116),(119,119),(120,120),(121,121),(122,122),(123,123),(124,124),(125,125),(126,126)]

theorem indexed18_2 : N228IndexedPrefixCertificate.check
    (tableFrame 18) prefixes19 source18_2 indices18_2 = true := by
  decide +kernel

theorem checked18_2 : stepCheck (tableFrame 18) source18_2 prefixes19 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 18) prefixes19 source18_2
    indices18_2 indexed18_2

def source18_3 : List (List Nat) := [[7,13,8],[7,13,9],[7,13,10],[7,13,11],[7,13,12],[7,13,13],[7,15,10],[7,15,11],[7,15,12],[7,15,13],[7,15,14],[7,15,15],[7,16,16],[7,16,17],[8,0,9],[8,1,0],[8,9,16],[8,9,17],[9,8,4],[9,8,5],[9,8,6],[9,8,7],[9,8,8],[9,8,9]]

def indices18_3 : List (Nat × Nat) := [(127,127),(118,119),(120,120),(121,121),(122,122),(123,123),(134,134),(135,135),(136,136),(137,137),(138,138),(139,139),(141,141),(142,142),(151,152),(153,153),(154,154),(155,155),(158,158),(159,159),(160,160),(161,161),(162,162),(163,164)]

theorem indexed18_3 : N228IndexedPrefixCertificate.check
    (tableFrame 18) prefixes19 source18_3 indices18_3 = true := by
  decide +kernel

theorem checked18_3 : stepCheck (tableFrame 18) source18_3 prefixes19 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 18) prefixes19 source18_3
    indices18_3 indexed18_3

def source18_4 : List (List Nat) := [[9,8,10],[9,8,11],[9,8,14],[9,8,15],[9,8,16],[9,8,17],[9,8,18],[9,9,0],[9,9,1],[9,9,2],[9,9,3],[9,9,9],[11,8,14],[11,8,15],[11,8,16],[11,8,17],[11,8,18],[11,9,0],[11,9,1],[11,9,9],[11,10,8],[11,10,9],[11,10,10],[11,10,11]]

def indices18_4 : List (Nat × Nat) := [(156,156),(157,157),(159,159),(160,160),(161,161),(162,162),(163,163),(165,165),(166,166),(167,167),(168,168),(169,170),(19,19),(20,20),(21,21),(22,22),(23,23),(1,1),(2,2),(0,3),(10,10),(4,5),(6,6),(7,7)]

theorem indexed18_4 : N228IndexedPrefixCertificate.check
    (tableFrame 18) prefixes19 source18_4 indices18_4 = true := by
  decide +kernel

theorem checked18_4 : stepCheck (tableFrame 18) source18_4 prefixes19 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 18) prefixes19 source18_4
    indices18_4 indexed18_4

def source18_5 : List (List Nat) := [[11,10,12],[11,10,13],[11,11,4],[11,11,5],[11,11,6],[11,11,7],[11,14,18],[11,15,0],[11,15,1],[11,15,9],[15,10,4],[15,10,5],[15,10,6],[15,10,7],[15,10,8],[15,10,9],[15,10,10],[15,10,11],[15,10,12],[15,10,13],[15,10,14],[15,10,15],[15,10,16],[15,10,17]]

def indices18_5 : List (Nat × Nat) := [(8,8),(9,9),(11,11),(12,12),(13,13),(14,14),(15,15),(17,17),(18,18),(16,17),(29,29),(30,30),(31,31),(32,32),(33,33),(24,25),(26,26),(27,27),(28,28),(29,29),(30,30),(31,31),(32,32),(33,33)]

theorem indexed18_5 : N228IndexedPrefixCertificate.check
    (tableFrame 18) prefixes19 source18_5 indices18_5 = true := by
  decide +kernel

theorem checked18_5 : stepCheck (tableFrame 18) source18_5 prefixes19 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 18) prefixes19 source18_5
    indices18_5 indexed18_5

def source18_6 : List (List Nat) := [[15,10,18],[15,11,0],[15,11,1],[15,11,2],[15,11,3],[15,11,9],[15,12,4],[15,12,5],[15,12,6],[15,12,7],[15,12,8],[15,12,9],[15,12,10],[15,12,11],[15,12,12],[15,12,13],[15,12,14],[15,12,15],[15,12,16],[15,12,17],[15,12,18],[15,13,0],[15,13,1],[15,13,9]]

def indices18_6 : List (Nat × Nat) := [(34,34),(36,36),(37,37),(38,38),(39,39),(35,36),(45,45),(46,46),(47,47),(48,48),(49,49),(40,41),(42,42),(43,43),(44,44),(45,45),(46,46),(47,47),(48,48),(49,49),(50,50),(52,52),(53,53),(51,52)]

theorem indexed18_6 : N228IndexedPrefixCertificate.check
    (tableFrame 18) prefixes19 source18_6 indices18_6 = true := by
  decide +kernel

theorem checked18_6 : stepCheck (tableFrame 18) source18_6 prefixes19 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 18) prefixes19 source18_6
    indices18_6 indexed18_6

def source18_7 : List (List Nat) := [[15,16,10],[15,16,11],[15,16,18],[15,17,0],[15,17,1],[15,17,2],[15,17,3],[15,17,4],[15,17,5],[15,17,6],[15,17,7],[15,17,8],[15,17,9],[15,18,14],[15,18,15],[15,18,16],[15,18,17],[15,18,18],[16,0,9],[16,0,15],[16,0,16],[16,0,17],[16,0,18],[16,1,0]]

def indices18_7 : List (Nat × Nat) := [(54,54),(55,55),(56,56),(58,58),(59,59),(60,60),(61,61),(62,62),(63,63),(64,64),(65,65),(66,66),(57,58),(67,67),(68,68),(69,69),(70,70),(71,71),(83,84),(80,80),(81,81),(82,82),(83,83),(85,85)]

theorem indexed18_7 : N228IndexedPrefixCertificate.check
    (tableFrame 18) prefixes19 source18_7 indices18_7 = true := by
  decide +kernel

theorem checked18_7 : stepCheck (tableFrame 18) source18_7 prefixes19 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 18) prefixes19 source18_7
    indices18_7 indexed18_7

def source18_8 : List (List Nat) := [[16,1,1],[16,1,2],[16,1,3],[16,1,4],[16,1,5],[16,1,6],[16,1,7],[16,1,8],[16,1,9],[16,1,10],[16,8,11],[16,8,12],[16,8,13],[16,8,14],[16,8,15],[16,8,16],[16,8,17],[16,8,18],[16,9,0],[16,9,1],[16,9,2],[16,9,3],[16,9,4],[16,9,5]]

def indices18_8 : List (Nat × Nat) := [(86,86),(87,87),(88,88),(89,89),(90,90),(91,91),(92,92),(93,93),(94,95),(86,86),(143,143),(144,144),(145,145),(146,146),(147,147),(148,148),(149,149),(150,150),(73,73),(74,74),(75,75),(76,76),(77,77),(78,78)]

theorem indexed18_8 : N228IndexedPrefixCertificate.check
    (tableFrame 18) prefixes19 source18_8 indices18_8 = true := by
  decide +kernel

theorem checked18_8 : stepCheck (tableFrame 18) source18_8 prefixes19 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 18) prefixes19 source18_8
    indices18_8 indexed18_8

def source18_9 : List (List Nat) := [[16,9,9]]

def indices18_9 : List (Nat × Nat) := [(72,79)]

theorem indexed18_9 : N228IndexedPrefixCertificate.check
    (tableFrame 18) prefixes19 source18_9 indices18_9 = true := by
  decide +kernel

theorem checked18_9 : stepCheck (tableFrame 18) source18_9 prefixes19 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 18) prefixes19 source18_9
    indices18_9 indexed18_9

theorem check18 : stepCheck (tableFrame 18) prefixes18 prefixes19 = true := by
  have hs : prefixes18 = source18_0 ++ (source18_1 ++ (source18_2 ++ (source18_3 ++ (source18_4 ++ (source18_5 ++ (source18_6 ++ (source18_7 ++ (source18_8 ++ (source18_9))))))))) := rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    And.intro checked18_0 (And.intro checked18_1 (And.intro checked18_2 (And.intro checked18_3 (And.intro checked18_4 (And.intro checked18_5 (And.intro checked18_6 (And.intro checked18_7 (And.intro checked18_8 (checked18_9)))))))))

theorem step18 (Q Z : List Nat) (he : Accept (tableFrame 18) Q Z)
    (hp : HasPrefix prefixes18 Q) : HasPrefix prefixes19 Z :=
  transfer (tableFrame 18) prefixes18 prefixes19 Q Z (by decide)
    (by decide) (by decide) check18 hp he

def source19_0 : List (List Nat) := [[5,1,9],[5,1,10],[5,1,11],[5,2,0],[5,3,0],[5,3,1],[5,3,2],[5,3,3],[5,3,4],[5,3,5],[5,3,9],[5,4,6],[5,4,7],[5,4,8],[5,4,9],[5,7,14],[5,8,5],[5,8,6],[5,8,7],[5,10,13],[5,10,14],[5,10,15],[5,10,16],[5,10,17]]

def indices19_0 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem indexed19_0 : N228IndexedPrefixCertificate.check
    (tableFrame 19) prefixes20 source19_0 indices19_0 = true := by
  decide +kernel

theorem checked19_0 : stepCheck (tableFrame 19) source19_0 prefixes20 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 19) prefixes20 source19_0
    indices19_0 indexed19_0

def source19_1 : List (List Nat) := [[9,7,0],[9,7,1],[9,7,2],[9,7,3],[9,7,4],[9,7,5],[9,7,6],[9,7,7],[9,7,8],[9,7,9],[9,7,10],[9,8,1],[9,8,2],[9,8,3],[9,8,4],[9,8,5],[9,9,2],[9,9,3],[9,9,4],[9,9,5],[9,9,6],[9,9,7],[9,9,8],[9,9,9]]

def indices19_1 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem indexed19_1 : N228IndexedPrefixCertificate.check
    (tableFrame 19) prefixes20 source19_1 indices19_1 = true := by
  decide +kernel

theorem checked19_1 : stepCheck (tableFrame 19) source19_1 prefixes20 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 19) prefixes20 source19_1
    indices19_1 indexed19_1

def source19_2 : List (List Nat) := [[9,9,10],[9,9,11],[9,9,12],[9,10,3],[9,10,4],[9,10,5],[9,13,8],[9,13,9],[9,13,16],[9,14,7],[9,14,8],[9,14,9],[9,14,10],[9,14,11],[9,14,12],[9,14,13],[9,14,14],[9,14,15],[9,14,16],[9,15,14],[9,15,15],[9,15,16],[9,15,17],[9,15,18]]

def indices19_2 : List (Nat × Nat) := [(1,2),(3,4),(5,6),(7,8),(9,10),(11,12),(14,15),(13,16),(17,18),(20,21),(22,23),(19,24),(25,26),(27,28),(29,30),(31,32),(33,34),(35,36),(37,38),(39,40),(41,42),(43,44),(45,46),(47,48)]

theorem indexed19_2 : N228IndexedPrefixCertificate.check
    (tableFrame 19) prefixes20 source19_2 indices19_2 = true := by
  decide +kernel

theorem checked19_2 : stepCheck (tableFrame 19) source19_2 prefixes20 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 19) prefixes20 source19_2
    indices19_2 indexed19_2

def source19_3 : List (List Nat) := [[10,6,9],[10,6,10],[10,6,11],[10,6,12],[10,6,13],[10,6,14],[10,6,15],[10,7,0],[10,7,6],[10,7,7],[10,7,8],[10,7,9],[10,7,10],[10,8,1],[10,8,2],[10,8,3],[10,8,4],[10,8,5],[10,8,6],[10,8,7],[10,8,8],[10,8,9],[10,8,10],[10,8,11]]

def indices19_3 : List (Nat × Nat) := [(65,75),(66,67),(68,69),(70,71),(72,73),(74,75),(76,77),(78,79),(80,81),(82,83),(84,85),(86,89),(87,88),(90,91),(92,93),(94,95),(96,97),(98,99),(100,101),(102,103),(104,105),(106,111),(107,108),(109,110)]

theorem indexed19_3 : N228IndexedPrefixCertificate.check
    (tableFrame 19) prefixes20 source19_3 indices19_3 = true := by
  decide +kernel

theorem checked19_3 : stepCheck (tableFrame 19) source19_3 prefixes20 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 19) prefixes20 source19_3
    indices19_3 indexed19_3

def source19_4 : List (List Nat) := [[10,9,1],[10,9,2],[10,9,3],[10,9,4],[10,9,5],[10,9,6],[10,9,7],[10,9,8],[10,9,9],[10,9,10],[10,9,11],[10,9,12],[10,10,3],[10,10,4],[10,10,6],[10,10,7],[10,10,8],[10,10,9],[10,10,10],[10,10,11],[10,10,12],[10,10,13],[10,11,3],[10,11,4]]

def indices19_4 : List (Nat × Nat) := [(49,50),(51,52),(53,54),(55,56),(57,58),(59,60),(61,62),(63,64),(55,112),(113,114),(115,116),(117,118),(119,120),(121,122),(123,124),(125,126),(127,128),(121,129),(130,131),(132,133),(134,135),(136,137),(138,139),(140,141)]

theorem indexed19_4 : N228IndexedPrefixCertificate.check
    (tableFrame 19) prefixes20 source19_4 indices19_4 = true := by
  decide +kernel

theorem checked19_4 : stepCheck (tableFrame 19) source19_4 prefixes20 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 19) prefixes20 source19_4
    indices19_4 indexed19_4

def source19_5 : List (List Nat) := [[10,11,5],[10,11,6],[10,11,7],[10,11,8],[10,11,9],[10,11,10],[10,11,11],[10,11,12],[10,11,13],[10,11,14],[10,12,5],[10,12,6],[10,12,14],[10,12,15],[10,13,7],[10,13,8],[10,13,9],[10,13,10],[10,13,11],[10,13,12],[10,13,13],[10,14,14],[10,14,15],[10,15,10]]

def indices19_5 : List (Nat × Nat) := [(142,143),(144,145),(146,147),(148,149),(140,150),(151,152),(153,154),(155,156),(157,158),(159,160),(161,162),(163,164),(165,166),(167,168),(170,171),(172,173),(169,174),(175,176),(177,178),(179,180),(181,182),(183,184),(185,186),(187,188)]

theorem indexed19_5 : N228IndexedPrefixCertificate.check
    (tableFrame 19) prefixes20 source19_5 indices19_5 = true := by
  decide +kernel

theorem checked19_5 : stepCheck (tableFrame 19) source19_5 prefixes20 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 19) prefixes20 source19_5
    indices19_5 indexed19_5

def source19_6 : List (List Nat) := [[10,15,11],[10,15,12],[10,15,13],[10,15,14],[10,15,15],[10,15,16],[10,15,17],[11,8,9],[11,8,10],[11,9,1],[11,18,6],[11,18,7],[12,17,9],[12,17,10],[12,17,12],[12,17,13],[12,17,14],[12,17,15],[12,17,16],[12,17,17],[12,17,18],[12,18,9],[12,18,10],[12,18,11]]

def indices19_6 : List (Nat × Nat) := [(189,190),(191,192),(193,194),(195,196),(197,198),(199,200),(201,202),(205,208),(206,207),(203,204),(209,210),(211,212),(213,214),(215,216),(217,218),(219,220),(221,222),(223,224),(225,226),(227,228),(229,230),(231,232),(233,234),(235,236)]

theorem indexed19_6 : N228IndexedPrefixCertificate.check
    (tableFrame 19) prefixes20 source19_6 indices19_6 = true := by
  decide +kernel

theorem checked19_6 : stepCheck (tableFrame 19) source19_6 prefixes20 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 19) prefixes20 source19_6
    indices19_6 indexed19_6

def source19_7 : List (List Nat) := [[12,18,12],[12,18,18],[13,9,9]]

def indices19_7 : List (Nat × Nat) := [(237,238),(239,240),(241,242)]

theorem indexed19_7 : N228IndexedPrefixCertificate.check
    (tableFrame 19) prefixes20 source19_7 indices19_7 = true := by
  decide +kernel

theorem checked19_7 : stepCheck (tableFrame 19) source19_7 prefixes20 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 19) prefixes20 source19_7
    indices19_7 indexed19_7

theorem check19 : stepCheck (tableFrame 19) prefixes19 prefixes20 = true := by
  have hs : prefixes19 = source19_0 ++ (source19_1 ++ (source19_2 ++ (source19_3 ++ (source19_4 ++ (source19_5 ++ (source19_6 ++ (source19_7))))))) := rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    And.intro checked19_0 (And.intro checked19_1 (And.intro checked19_2 (And.intro checked19_3 (And.intro checked19_4 (And.intro checked19_5 (And.intro checked19_6 (checked19_7)))))))

theorem step19 (Q Z : List Nat) (he : Accept (tableFrame 19) Q Z)
    (hp : HasPrefix prefixes19 Q) : HasPrefix prefixes20 Z :=
  transfer (tableFrame 19) prefixes19 prefixes20 Q Z (by decide)
    (by decide) (by decide) check19 hp he

#print axioms step19
end N228RootPrefix173OddFourths

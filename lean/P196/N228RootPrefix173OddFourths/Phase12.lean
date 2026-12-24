import P196.N228RootPrefix173OddFourths.Data

namespace N228RootPrefix173OddFourths
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def source12_0 : List (List Nat) := [[0,1,9,3],[0,1,9,4],[0,1,9,5],[0,1,9,6],[0,1,9,7],[0,1,9,8],[0,1,9,9],[0,1,9,10],[0,1,9,11],[0,1,9,12],[0,1,9,13],[0,1,9,14],[0,1,9,15],[0,1,9,16],[0,1,9,17],[0,1,9,18],[0,1,18,0],[0,1,18,1],[0,2,0,0],[0,2,0,1],[0,2,0,2],[0,2,0,3],[0,2,0,4],[0,2,0,5]]

def indices12_0 : List (Nat × Nat) := [(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,18),(9,9),(10,10),(11,11),(12,12),(13,13),(14,14),(15,15),(16,16),(17,17),(0,0),(1,1),(19,19),(20,20),(21,21),(22,22),(23,23),(24,24)]

theorem indexed12_0 : N228IndexedPrefixCertificate.check
    (tableFrame 12) prefixes13 source12_0 indices12_0 = true := by
  decide +kernel

theorem checked12_0 : stepCheck (tableFrame 12) source12_0 prefixes13 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 12) prefixes13 source12_0
    indices12_0 indexed12_0

def source12_1 : List (List Nat) := [[0,2,0,6],[0,2,1,7],[0,2,1,8],[0,2,1,9],[0,2,1,10],[0,2,1,13],[0,2,1,14],[0,2,1,15],[0,2,1,16],[0,2,1,17],[0,2,1,18],[0,2,2,0],[0,2,2,1],[0,2,2,2],[0,2,2,3],[0,2,2,4],[0,2,2,5],[0,2,2,6],[0,2,2,7],[0,2,2,8],[0,2,3,7],[0,2,3,8],[0,2,3,9],[0,2,3,10]]

def indices12_1 : List (Nat × Nat) := [(25,25),(34,34),(35,35),(36,37),(28,28),(31,31),(32,32),(33,33),(34,34),(35,35),(36,36),(39,39),(40,40),(41,41),(42,42),(43,43),(44,44),(45,45),(46,46),(47,47),(56,56),(57,57),(58,59),(50,50)]

theorem indexed12_1 : N228IndexedPrefixCertificate.check
    (tableFrame 12) prefixes13 source12_1 indices12_1 = true := by
  decide +kernel

theorem checked12_1 : stepCheck (tableFrame 12) source12_1 prefixes13 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 12) prefixes13 source12_1
    indices12_1 indexed12_1

def source12_2 : List (List Nat) := [[0,2,3,11],[0,2,3,12],[0,2,3,13],[0,2,3,14],[0,2,3,15],[0,2,3,16],[0,2,3,17],[0,2,3,18],[0,2,4,0],[0,2,4,1],[0,2,4,2],[0,2,4,3],[0,2,4,4],[0,2,4,5],[0,2,4,6],[0,2,7,9],[0,2,7,11],[0,2,7,12],[0,2,7,13],[0,2,7,14],[0,2,7,15],[0,2,7,16],[0,2,7,17],[0,2,7,18]]

def indices12_2 : List (Nat × Nat) := [(51,51),(52,52),(53,53),(54,54),(55,55),(56,56),(57,57),(58,58),(60,60),(61,61),(62,62),(63,63),(64,64),(65,65),(66,66),(74,75),(67,67),(68,68),(69,69),(70,70),(71,71),(72,72),(73,73),(74,74)]

theorem indexed12_2 : N228IndexedPrefixCertificate.check
    (tableFrame 12) prefixes13 source12_2 indices12_2 = true := by
  decide +kernel

theorem checked12_2 : stepCheck (tableFrame 12) source12_2 prefixes13 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 12) prefixes13 source12_2
    indices12_2 indexed12_2

def source12_3 : List (List Nat) := [[0,2,8,0],[0,2,8,1],[0,2,8,2],[0,2,8,3],[0,2,8,4],[0,2,8,5],[0,2,8,6],[0,2,8,7],[0,2,8,8],[0,2,8,9],[0,2,8,10],[0,2,10,9],[0,2,10,10],[0,2,10,11],[0,2,10,12],[0,2,10,13],[0,2,10,14],[0,2,11,9],[0,2,11,15],[0,2,11,16],[0,2,11,17],[0,2,11,18],[0,2,12,0],[0,2,12,1]]

def indices12_3 : List (Nat × Nat) := [(76,76),(77,77),(78,78),(79,79),(80,80),(81,81),(82,82),(83,83),(84,84),(85,86),(77,77),(26,27),(28,28),(29,29),(30,30),(31,31),(32,32),(38,39),(45,45),(46,46),(47,47),(48,48),(49,49),(50,50)]

theorem indexed12_3 : N228IndexedPrefixCertificate.check
    (tableFrame 12) prefixes13 source12_3 indices12_3 = true := by
  decide +kernel

theorem checked12_3 : stepCheck (tableFrame 12) source12_3 prefixes13 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 12) prefixes13 source12_3
    indices12_3 indexed12_3

def source12_4 : List (List Nat) := [[0,2,12,2],[0,2,12,3],[0,2,12,4],[0,2,12,5],[0,2,12,6],[0,2,12,7],[0,2,12,8],[0,3,9,3],[0,3,9,4],[0,3,17,12],[0,3,17,13],[0,3,17,14],[0,3,17,15],[0,3,17,16],[0,3,17,17],[0,3,17,18],[0,3,18,0],[0,3,18,1],[0,3,18,9],[0,4,17,13],[0,4,17,14],[0,4,17,15],[0,4,17,16],[0,6,13,9]]

def indices12_4 : List (Nat × Nat) := [(51,51),(52,52),(53,53),(54,54),(55,55),(56,56),(57,57),(97,97),(98,98),(87,87),(88,88),(89,89),(90,90),(91,91),(92,92),(93,93),(95,95),(96,96),(94,95),(99,99),(100,100),(101,101),(102,102),(103,104)]

theorem indexed12_4 : N228IndexedPrefixCertificate.check
    (tableFrame 12) prefixes13 source12_4 indices12_4 = true := by
  decide +kernel

theorem checked12_4 : stepCheck (tableFrame 12) source12_4 prefixes13 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 12) prefixes13 source12_4
    indices12_4 indexed12_4

def source12_5 : List (List Nat) := [[0,6,14,0],[0,6,14,1],[0,6,14,2],[0,6,15,9],[0,6,16,0],[0,6,16,1],[0,6,16,2],[0,6,16,3],[0,6,16,4],[0,6,16,5],[0,6,16,6],[0,6,16,7],[0,6,16,8],[0,6,16,9],[0,6,16,10],[0,6,16,11],[0,6,16,12],[0,6,16,13],[0,6,16,14],[0,6,16,15],[0,6,16,16],[0,6,16,17],[0,6,16,18],[0,6,17,9]]

def indices12_5 : List (Nat × Nat) := [(105,105),(106,106),(107,107),(108,109),(111,111),(112,112),(113,113),(114,114),(115,115),(116,116),(117,117),(118,118),(119,119),(110,111),(112,112),(113,113),(114,114),(115,115),(116,116),(117,117),(118,118),(119,119),(120,120),(121,122)]

theorem indexed12_5 : N228IndexedPrefixCertificate.check
    (tableFrame 12) prefixes13 source12_5 indices12_5 = true := by
  decide +kernel

theorem checked12_5 : stepCheck (tableFrame 12) source12_5 prefixes13 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 12) prefixes13 source12_5
    indices12_5 indexed12_5

def source12_6 : List (List Nat) := [[0,6,18,0],[0,6,18,1],[0,6,18,2],[0,6,18,3],[0,6,18,4],[0,6,18,5],[0,6,18,6],[0,6,18,17],[0,6,18,18],[0,7,1,0],[0,7,1,1],[0,7,1,2],[0,7,1,3],[0,7,1,4],[0,7,1,5],[0,7,1,6],[0,7,1,7],[0,7,1,18],[0,7,2,9],[0,7,9,9],[0,8,0,0]]

def indices12_6 : List (Nat × Nat) := [(123,123),(124,124),(125,125),(126,126),(127,127),(128,128),(129,129),(130,130),(131,131),(132,132),(133,133),(134,134),(135,135),(136,136),(137,137),(138,138),(139,139),(140,140),(141,142),(143,144),(145,145)]

theorem indexed12_6 : N228IndexedPrefixCertificate.check
    (tableFrame 12) prefixes13 source12_6 indices12_6 = true := by
  decide +kernel

theorem checked12_6 : stepCheck (tableFrame 12) source12_6 prefixes13 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 12) prefixes13 source12_6
    indices12_6 indexed12_6

theorem check12 : stepCheck (tableFrame 12) prefixes12 prefixes13 = true := by
  have hs : prefixes12 = source12_0 ++ (source12_1 ++ (source12_2 ++ (source12_3 ++ (source12_4 ++ (source12_5 ++ (source12_6)))))) := rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    And.intro checked12_0 (And.intro checked12_1 (And.intro checked12_2 (And.intro checked12_3 (And.intro checked12_4 (And.intro checked12_5 (checked12_6))))))

theorem step12 (Q Z : List Nat) (he : Accept (tableFrame 12) Q Z)
    (hp : HasPrefix prefixes12 Q) : HasPrefix prefixes13 Z :=
  transfer (tableFrame 12) prefixes12 prefixes13 Q Z (by decide)
    (by decide) (by decide) check12 hp he

def source13_0 : List (List Nat) := [[2,1,10,9],[2,1,10,10],[2,1,10,12],[2,1,10,13],[2,1,10,14],[2,1,10,15],[2,1,10,16],[2,1,10,17],[2,1,10,18],[2,1,11,0],[2,1,11,1],[2,1,11,2],[2,1,11,3],[2,1,11,4],[2,1,11,5],[2,1,11,6],[2,1,11,7],[2,1,11,8],[2,1,11,9],[2,2,2,0],[2,2,2,1],[2,2,2,2],[2,2,2,3],[2,2,2,4]]

def indices13_0 : List (Nat × Nat) := [(0,1),(2,3),(4,5),(6,7),(8,9),(10,11),(12,13),(14,15),(16,17),(18,19),(20,21),(22,23),(24,25),(26,27),(28,29),(30,31),(32,33),(34,35),(26,36),(37,38),(39,40),(41,42),(43,44),(45,46)]

theorem indexed13_0 : N228IndexedPrefixCertificate.check
    (tableFrame 13) prefixes14 source13_0 indices13_0 = true := by
  decide +kernel

theorem checked13_0 : stepCheck (tableFrame 13) source13_0 prefixes14 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 13) prefixes14 source13_0
    indices13_0 indexed13_0

def source13_1 : List (List Nat) := [[2,2,2,5],[2,2,2,6],[2,2,3,0],[2,2,3,1],[2,2,3,2],[2,2,3,3],[2,2,3,4],[2,2,3,5],[2,2,3,6],[2,2,3,7],[2,2,3,8],[2,2,3,9],[2,2,3,10],[2,2,3,11],[2,2,4,1],[2,2,4,2],[2,2,4,3],[2,2,4,4],[2,2,4,5],[2,2,4,6],[2,2,4,7],[2,2,4,8],[2,2,4,9],[2,2,4,10]]

def indices13_1 : List (Nat × Nat) := [(47,48),(49,50),(51,52),(53,54),(55,56),(57,58),(59,60),(61,62),(63,64),(65,66),(67,68),(69,74),(70,71),(72,73),(75,76),(77,78),(79,80),(81,82),(83,84),(85,86),(87,88),(89,90),(91,96),(92,93)]

theorem indexed13_1 : N228IndexedPrefixCertificate.check
    (tableFrame 13) prefixes14 source13_1 indices13_1 = true := by
  decide +kernel

theorem checked13_1 : stepCheck (tableFrame 13) source13_1 prefixes14 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 13) prefixes14 source13_1
    indices13_1 indexed13_1

def source13_2 : List (List Nat) := [[2,2,4,11],[2,2,5,3],[2,2,5,4],[2,2,5,5],[2,2,5,6],[2,2,5,7],[2,2,5,8],[2,2,5,9],[2,2,5,10],[2,2,5,11],[2,2,5,12],[2,2,5,13],[2,2,6,4],[2,2,6,5],[2,2,6,6],[2,2,6,7],[2,2,6,8],[2,2,6,9],[2,2,6,10],[2,2,9,9],[2,2,9,10],[2,2,9,11],[2,2,9,12],[2,2,9,13]]

def indices13_2 : List (Nat × Nat) := [(94,95),(97,98),(99,100),(101,102),(103,104),(105,106),(107,108),(109,118),(110,111),(112,113),(114,115),(116,117),(119,120),(121,122),(123,124),(125,126),(127,128),(129,132),(130,131),(133,165),(156,157),(158,159),(160,161),(162,163)]

theorem indexed13_2 : N228IndexedPrefixCertificate.check
    (tableFrame 13) prefixes14 source13_2 indices13_2 = true := by
  decide +kernel

theorem checked13_2 : stepCheck (tableFrame 13) source13_2 prefixes14 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 13) prefixes14 source13_2
    indices13_2 indexed13_2

def source13_3 : List (List Nat) := [[2,2,9,14],[2,2,9,15],[2,2,9,16],[2,2,9,17],[2,2,10,8],[2,2,10,9],[2,2,10,10],[2,2,10,11],[2,2,10,12],[2,2,10,13],[2,2,10,14],[2,2,10,15],[2,2,10,16],[2,2,10,17],[2,2,10,18],[2,3,11,11],[2,3,11,12],[2,3,11,13],[2,3,11,14],[2,3,11,15],[2,3,11,16],[2,3,11,17],[2,3,12,8],[2,3,12,9]]

def indices13_3 : List (Nat × Nat) := [(164,165),(166,167),(168,169),(170,171),(135,136),(134,137),(138,139),(140,141),(142,143),(144,145),(146,147),(148,149),(150,151),(152,153),(154,155),(172,173),(174,175),(176,177),(178,179),(180,181),(182,183),(184,185),(187,188),(186,189)]

theorem indexed13_3 : N228IndexedPrefixCertificate.check
    (tableFrame 13) prefixes14 source13_3 indices13_3 = true := by
  decide +kernel

theorem checked13_3 : stepCheck (tableFrame 13) source13_3 prefixes14 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 13) prefixes14 source13_3
    indices13_3 indexed13_3

def source13_4 : List (List Nat) := [[2,3,12,10],[2,3,12,12],[2,3,12,13],[2,4,12,12],[2,4,12,13],[2,4,12,14],[2,4,12,15],[2,6,10,3],[2,6,10,4],[2,6,11,5],[2,6,11,6],[2,6,11,7],[2,6,12,5],[2,6,12,6],[2,6,13,6],[2,6,13,7],[2,6,13,8],[2,6,13,9],[2,6,13,10],[2,6,13,11],[2,6,13,12],[2,6,13,13],[2,6,13,14],[2,6,13,15]]

def indices13_4 : List (Nat × Nat) := [(190,191),(192,193),(194,195),(196,197),(198,199),(200,201),(202,203),(204,205),(206,207),(208,209),(210,211),(212,213),(214,215),(216,217),(219,220),(221,222),(223,224),(218,225),(226,227),(228,229),(230,231),(232,233),(234,235),(236,237)]

theorem indexed13_4 : N228IndexedPrefixCertificate.check
    (tableFrame 13) prefixes14 source13_4 indices13_4 = true := by
  decide +kernel

theorem checked13_4 : stepCheck (tableFrame 13) source13_4 prefixes14 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 13) prefixes14 source13_4
    indices13_4 indexed13_4

def source13_5 : List (List Nat) := [[2,6,13,16],[2,6,14,7],[2,6,14,8],[2,6,15,9],[2,6,15,10],[2,6,15,11],[2,6,15,12],[2,6,15,13],[2,6,15,14],[2,6,15,15],[2,6,15,17],[2,6,15,18],[2,7,8,1],[2,7,8,2],[2,7,8,3],[2,7,8,4],[2,7,8,5],[2,7,8,6],[2,7,8,7],[2,7,8,8],[2,7,8,10],[2,7,9,11],[2,7,9,12],[2,7,16,18]]

def indices13_5 : List (Nat × Nat) := [(238,239),(240,241),(242,243),(244,245),(246,247),(248,249),(250,251),(252,253),(254,255),(256,257),(258,259),(260,261),(262,263),(264,265),(266,267),(268,269),(270,271),(272,273),(274,275),(276,277),(278,279),(280,281),(282,283),(284,285)]

theorem indexed13_5 : N228IndexedPrefixCertificate.check
    (tableFrame 13) prefixes14 source13_5 indices13_5 = true := by
  decide +kernel

theorem checked13_5 : stepCheck (tableFrame 13) source13_5 prefixes14 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 13) prefixes14 source13_5
    indices13_5 indexed13_5

def source13_6 : List (List Nat) := [[2,7,17,9],[2,8,8,0]]

def indices13_6 : List (Nat × Nat) := [(286,287),(288,289)]

theorem indexed13_6 : N228IndexedPrefixCertificate.check
    (tableFrame 13) prefixes14 source13_6 indices13_6 = true := by
  decide +kernel

theorem checked13_6 : stepCheck (tableFrame 13) source13_6 prefixes14 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 13) prefixes14 source13_6
    indices13_6 indexed13_6

theorem check13 : stepCheck (tableFrame 13) prefixes13 prefixes14 = true := by
  have hs : prefixes13 = source13_0 ++ (source13_1 ++ (source13_2 ++ (source13_3 ++ (source13_4 ++ (source13_5 ++ (source13_6)))))) := rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    And.intro checked13_0 (And.intro checked13_1 (And.intro checked13_2 (And.intro checked13_3 (And.intro checked13_4 (And.intro checked13_5 (checked13_6))))))

theorem step13 (Q Z : List Nat) (he : Accept (tableFrame 13) Q Z)
    (hp : HasPrefix prefixes13 Q) : HasPrefix prefixes14 Z :=
  transfer (tableFrame 13) prefixes13 prefixes14 Q Z (by decide)
    (by decide) (by decide) check13 hp he

def source14_0 : List (List Nat) := [[4,3,0,9],[4,3,1,0],[4,3,1,1],[4,3,1,2],[4,3,1,5],[4,3,1,6],[4,3,1,7],[4,3,1,8],[4,3,1,9],[4,3,1,10],[4,3,1,11],[4,3,1,12],[4,3,1,13],[4,3,1,14],[4,3,1,15],[4,3,1,16],[4,3,1,17],[4,3,1,18],[4,3,2,1],[4,3,2,2],[4,3,2,3],[4,3,2,4],[4,3,2,5],[4,3,2,6]]

def indices14_0 : List (Nat × Nat) := [(0,1),(2,2),(3,3),(4,4),(7,7),(8,8),(9,9),(10,10),(11,12),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(9,9),(10,10),(11,11),(13,13),(14,14),(15,15),(16,16),(17,17),(18,18)]

theorem indexed14_0 : N228IndexedPrefixCertificate.check
    (tableFrame 14) prefixes15 source14_0 indices14_0 = true := by
  decide +kernel

theorem checked14_0 : stepCheck (tableFrame 14) source14_0 prefixes15 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 14) prefixes15 source14_0
    indices14_0 indexed14_0

def source14_1 : List (List Nat) := [[4,3,2,7],[4,3,2,8],[4,3,2,9],[4,3,2,10],[4,3,2,11],[4,3,2,12],[4,3,2,13],[4,3,2,14],[4,3,2,15],[4,3,2,16],[4,3,2,17],[4,3,2,18],[4,3,3,0],[4,4,4,0],[4,4,4,1],[4,4,4,2],[4,4,4,3],[4,4,4,4],[4,4,4,5],[4,4,4,6],[4,4,4,7],[4,4,4,8],[4,4,4,9],[4,4,4,10]]

def indices14_1 : List (Nat × Nat) := [(19,19),(20,20),(21,22),(13,13),(14,14),(15,15),(16,16),(17,17),(18,18),(19,19),(20,20),(21,21),(23,23),(63,63),(64,64),(65,65),(66,66),(67,67),(68,68),(69,69),(70,70),(71,71),(72,73),(64,64)]

theorem indexed14_1 : N228IndexedPrefixCertificate.check
    (tableFrame 14) prefixes15 source14_1 indices14_1 = true := by
  decide +kernel

theorem checked14_1 : stepCheck (tableFrame 14) source14_1 prefixes15 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 14) prefixes15 source14_1
    indices14_1 indexed14_1

def source14_2 : List (List Nat) := [[4,4,4,11],[4,4,4,12],[4,4,4,13],[4,4,6,0],[4,4,6,1],[4,4,6,2],[4,4,6,3],[4,4,6,4],[4,4,6,5],[4,4,6,6],[4,4,6,7],[4,4,6,8],[4,4,6,9],[4,4,6,10],[4,4,6,11],[4,4,6,12],[4,4,6,13],[4,4,6,14],[4,4,6,15],[4,4,6,16],[4,4,6,17],[4,4,6,18],[4,4,7,0],[4,4,7,1]]

def indices14_2 : List (Nat × Nat) := [(65,65),(66,66),(67,67),(74,74),(75,75),(76,76),(77,77),(78,78),(79,79),(80,80),(81,81),(82,82),(83,84),(75,75),(76,76),(77,77),(78,78),(79,79),(80,80),(81,81),(82,82),(83,83),(85,85),(86,86)]

theorem indexed14_2 : N228IndexedPrefixCertificate.check
    (tableFrame 14) prefixes15 source14_2 indices14_2 = true := by
  decide +kernel

theorem checked14_2 : stepCheck (tableFrame 14) source14_2 prefixes15 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 14) prefixes15 source14_2
    indices14_2 indexed14_2

def source14_3 : List (List Nat) := [[4,4,7,2],[4,4,7,3],[4,4,7,9],[4,4,8,2],[4,4,8,3],[4,4,8,4],[4,4,8,5],[4,4,8,6],[4,4,8,7],[4,4,8,8],[4,4,8,9],[4,4,8,10],[4,4,8,11],[4,4,8,12],[4,4,8,13],[4,4,8,14],[4,4,8,15],[4,4,8,16],[4,4,8,17],[4,4,8,18],[4,4,9,0],[4,4,9,1],[4,4,9,2],[4,4,9,3]]

def indices14_3 : List (Nat × Nat) := [(87,87),(88,88),(94,95),(97,97),(98,98),(99,99),(100,100),(101,101),(102,102),(103,103),(104,105),(96,96),(97,97),(98,98),(99,99),(100,100),(101,101),(102,102),(103,103),(104,104),(106,106),(107,107),(108,108),(109,109)]

theorem indexed14_3 : N228IndexedPrefixCertificate.check
    (tableFrame 14) prefixes15 source14_3 indices14_3 = true := by
  decide +kernel

theorem checked14_3 : stepCheck (tableFrame 14) source14_3 prefixes15 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 14) prefixes15 source14_3
    indices14_3 indexed14_3

def source14_4 : List (List Nat) := [[4,4,9,9],[4,4,10,6],[4,4,10,7],[4,4,10,8],[4,4,10,9],[4,4,10,10],[4,4,10,11],[4,4,10,12],[4,4,10,13],[4,4,10,14],[4,4,10,15],[4,4,10,16],[4,4,10,17],[4,4,10,18],[4,4,11,0],[4,4,11,1],[4,4,11,2],[4,4,11,3],[4,4,11,4],[4,4,11,5],[4,4,11,6],[4,4,11,7],[4,4,11,9],[4,4,12,8]]

def indices14_4 : List (Nat × Nat) := [(110,111),(36,36),(37,37),(38,38),(29,30),(31,31),(32,32),(33,33),(34,34),(35,35),(36,36),(37,37),(38,38),(39,39),(41,41),(42,42),(43,43),(44,44),(45,45),(46,46),(47,47),(48,48),(40,41),(60,60)]

theorem indexed14_4 : N228IndexedPrefixCertificate.check
    (tableFrame 14) prefixes15 source14_4 indices14_4 = true := by
  decide +kernel

theorem checked14_4 : stepCheck (tableFrame 14) source14_4 prefixes15 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 14) prefixes15 source14_4
    indices14_4 indexed14_4

def source14_5 : List (List Nat) := [[4,4,12,9],[4,4,12,10],[4,4,12,11],[4,4,12,12],[4,4,12,13],[4,4,12,14],[4,4,12,15],[4,4,12,16],[4,4,12,17],[4,4,12,18],[4,4,13,0],[4,4,13,1],[4,4,13,9],[4,4,18,18],[4,5,0,9],[4,5,0,17],[4,5,0,18],[4,5,1,0],[4,5,1,1],[4,5,1,2],[4,5,1,3],[4,5,1,4],[4,5,1,5],[4,5,1,6]]

def indices14_5 : List (Nat × Nat) := [(51,52),(53,53),(54,54),(55,55),(56,56),(57,57),(58,58),(59,59),(60,60),(61,61),(63,63),(64,64),(62,63),(110,110),(113,114),(112,112),(113,113),(115,115),(116,116),(117,117),(118,118),(119,119),(120,120),(121,121)]

theorem indexed14_5 : N228IndexedPrefixCertificate.check
    (tableFrame 14) prefixes15 source14_5 indices14_5 = true := by
  decide +kernel

theorem checked14_5 : stepCheck (tableFrame 14) source14_5 prefixes15 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 14) prefixes15 source14_5
    indices14_5 indexed14_5

def source14_6 : List (List Nat) := [[4,5,1,7],[4,5,1,8],[4,5,1,9],[4,5,1,10],[4,5,1,11],[4,5,1,12],[4,5,1,13],[4,5,1,14],[4,5,1,15],[4,5,1,16],[4,5,1,17],[4,5,1,18],[4,5,9,0],[4,5,9,1],[4,5,9,2],[4,5,9,3],[4,5,9,4],[4,5,9,5],[4,5,9,6],[4,5,9,7],[4,5,9,8],[4,5,9,9],[4,5,9,10],[4,5,9,11]]

def indices14_6 : List (Nat × Nat) := [(122,122),(123,123),(124,125),(116,116),(117,117),(118,118),(119,119),(120,120),(121,121),(122,122),(123,123),(124,124),(138,138),(139,139),(140,140),(141,141),(142,142),(143,143),(144,144),(145,145),(146,146),(147,154),(148,148),(149,149)]

theorem indexed14_6 : N228IndexedPrefixCertificate.check
    (tableFrame 14) prefixes15 source14_6 indices14_6 = true := by
  decide +kernel

theorem checked14_6 : stepCheck (tableFrame 14) source14_6 prefixes15 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 14) prefixes15 source14_6
    indices14_6 indexed14_6

def source14_7 : List (List Nat) := [[4,5,9,12],[4,5,9,13],[4,5,9,14],[4,5,9,15],[4,7,3,3],[4,7,3,4],[4,7,3,5],[4,7,3,6],[4,7,3,7],[4,7,3,8],[4,7,3,9],[4,7,3,10],[4,7,3,11],[4,7,3,12],[4,7,3,13],[4,7,3,14],[4,7,3,15],[4,7,3,16],[4,7,4,9],[4,7,4,17],[4,7,4,18],[4,7,5,0],[4,7,5,1],[4,7,5,2]]

def indices14_7 : List (Nat × Nat) := [(150,150),(151,151),(152,152),(153,153),(166,166),(167,167),(168,168),(169,169),(170,170),(171,171),(172,173),(164,164),(165,165),(166,166),(167,167),(168,168),(169,169),(170,170),(175,176),(174,174),(175,175),(177,177),(178,178),(179,179)]

theorem indexed14_7 : N228IndexedPrefixCertificate.check
    (tableFrame 14) prefixes15 source14_7 indices14_7 = true := by
  decide +kernel

theorem checked14_7 : stepCheck (tableFrame 14) source14_7 prefixes15 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 14) prefixes15 source14_7
    indices14_7 indexed14_7

def source14_8 : List (List Nat) := [[4,7,5,5],[4,7,5,6],[4,7,5,7],[4,7,5,8],[4,9,5,5],[4,9,5,6],[4,9,5,7],[4,9,5,8],[4,9,5,9],[4,9,5,10],[4,9,5,11],[4,9,5,12],[4,13,0,7],[4,13,0,8],[4,13,0,9],[4,13,0,10],[4,13,2,11],[4,13,2,12],[4,13,2,13],[4,13,2,14],[4,13,2,15],[4,13,2,16],[4,13,4,11],[4,13,4,12]]

def indices14_8 : List (Nat × Nat) := [(180,180),(181,181),(182,182),(183,183),(189,189),(190,190),(191,191),(192,192),(193,194),(186,186),(187,187),(188,188),(25,25),(26,26),(27,28),(24,24),(43,43),(44,44),(45,45),(46,46),(47,47),(48,48),(65,65),(66,66)]

theorem indexed14_8 : N228IndexedPrefixCertificate.check
    (tableFrame 14) prefixes15 source14_8 indices14_8 = true := by
  decide +kernel

theorem checked14_8 : stepCheck (tableFrame 14) source14_8 prefixes15 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 14) prefixes15 source14_8
    indices14_8 indexed14_8

def source14_9 : List (List Nat) := [[4,13,4,13],[4,13,4,14],[4,13,6,9],[4,13,6,13],[4,13,6,14],[4,13,6,15],[4,13,6,16],[4,13,6,17],[4,13,6,18],[4,13,7,0],[4,13,7,1],[4,13,7,2],[4,13,7,3],[4,13,7,4],[4,13,7,5],[4,13,7,6],[4,13,7,7],[4,13,7,8],[4,13,7,9],[4,13,7,10],[4,13,7,11],[4,13,7,12],[4,13,7,13],[4,13,7,14]]

def indices14_9 : List (Nat × Nat) := [(67,67),(68,68),(83,84),(78,78),(79,79),(80,80),(81,81),(82,82),(83,83),(85,85),(86,86),(87,87),(88,88),(89,89),(90,90),(91,91),(92,92),(93,93),(94,95),(86,86),(87,87),(88,88),(89,89),(90,90)]

theorem indexed14_9 : N228IndexedPrefixCertificate.check
    (tableFrame 14) prefixes15 source14_9 indices14_9 = true := by
  decide +kernel

theorem checked14_9 : stepCheck (tableFrame 14) source14_9 prefixes15 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 14) prefixes15 source14_9
    indices14_9 indexed14_9

def source14_10 : List (List Nat) := [[4,13,8,15],[4,13,8,16],[4,13,8,17],[4,13,8,18],[4,13,10,9],[4,13,11,0],[4,13,11,1],[4,13,11,2],[4,13,11,3],[4,13,11,4],[4,13,11,5],[4,13,11,6],[4,13,11,7],[4,13,11,8],[4,13,11,9],[4,13,11,10],[4,13,11,11],[4,13,11,12],[4,13,11,15],[4,13,11,16],[4,13,11,17],[4,13,11,18],[4,14,16,2],[4,14,16,3]]

def indices14_10 : List (Nat × Nat) := [(101,101),(102,102),(103,103),(104,104),(29,30),(41,41),(42,42),(43,43),(44,44),(45,45),(46,46),(47,47),(48,48),(49,49),(40,41),(42,42),(43,43),(44,44),(47,47),(48,48),(49,49),(50,50),(129,129),(130,130)]

theorem indexed14_10 : N228IndexedPrefixCertificate.check
    (tableFrame 14) prefixes15 source14_10 indices14_10 = true := by
  decide +kernel

theorem checked14_10 : stepCheck (tableFrame 14) source14_10 prefixes15 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 14) prefixes15 source14_10
    indices14_10 indexed14_10

def source14_11 : List (List Nat) := [[4,14,16,4],[4,14,16,5],[4,14,16,6],[4,14,16,7],[4,14,16,8],[4,14,16,9],[4,14,16,10],[4,14,16,11],[4,14,16,12],[4,14,16,13],[4,14,16,14],[4,14,16,15],[4,14,16,16],[4,14,16,17],[4,14,17,0],[4,14,17,1],[4,15,9,2],[4,15,9,3],[4,15,9,4],[4,15,9,5],[4,15,13,17],[4,15,13,18],[4,15,14,9],[4,15,15,0]]

def indices14_11 : List (Nat × Nat) := [(131,131),(132,132),(133,133),(134,134),(135,135),(126,127),(128,128),(129,129),(130,130),(131,131),(132,132),(133,133),(134,134),(135,135),(136,136),(137,137),(155,155),(156,156),(157,157),(158,158),(159,159),(160,160),(161,162),(163,163)]

theorem indexed14_11 : N228IndexedPrefixCertificate.check
    (tableFrame 14) prefixes15 source14_11 indices14_11 = true := by
  decide +kernel

theorem checked14_11 : stepCheck (tableFrame 14) source14_11 prefixes15 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 14) prefixes15 source14_11
    indices14_11 indexed14_11

def source14_12 : List (List Nat) := [[4,16,16,0],[4,16,16,1]]

def indices14_12 : List (Nat × Nat) := [(184,184),(185,185)]

theorem indexed14_12 : N228IndexedPrefixCertificate.check
    (tableFrame 14) prefixes15 source14_12 indices14_12 = true := by
  decide +kernel

theorem checked14_12 : stepCheck (tableFrame 14) source14_12 prefixes15 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 14) prefixes15 source14_12
    indices14_12 indexed14_12

theorem check14 : stepCheck (tableFrame 14) prefixes14 prefixes15 = true := by
  have hs : prefixes14 = source14_0 ++ (source14_1 ++ (source14_2 ++ (source14_3 ++ (source14_4 ++ (source14_5 ++ (source14_6 ++ (source14_7 ++ (source14_8 ++ (source14_9 ++ (source14_10 ++ (source14_11 ++ (source14_12)))))))))))) := rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    And.intro checked14_0 (And.intro checked14_1 (And.intro checked14_2 (And.intro checked14_3 (And.intro checked14_4 (And.intro checked14_5 (And.intro checked14_6 (And.intro checked14_7 (And.intro checked14_8 (And.intro checked14_9 (And.intro checked14_10 (And.intro checked14_11 (checked14_12))))))))))))

theorem step14 (Q Z : List Nat) (he : Accept (tableFrame 14) Q Z)
    (hp : HasPrefix prefixes14 Q) : HasPrefix prefixes15 Z :=
  transfer (tableFrame 14) prefixes14 prefixes15 Q Z (by decide)
    (by decide) (by decide) check14 hp he

def source15_0 : List (List Nat) := [[11,7,3,9],[11,7,3,10],[11,7,4,1],[11,7,4,2],[11,7,4,3],[11,7,4,4],[11,7,4,5],[11,7,4,6],[11,7,4,7],[11,7,4,8],[11,7,4,9],[11,7,4,10],[11,7,4,11],[11,7,5,3],[11,7,5,4],[11,7,5,5],[11,7,5,6],[11,7,5,7],[11,7,5,8],[11,7,5,9],[11,7,5,10],[11,7,5,11],[11,7,5,12],[11,7,6,3]]

def indices15_0 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem indexed15_0 : N228IndexedPrefixCertificate.check
    (tableFrame 15) prefixes16 source15_0 indices15_0 = true := by
  decide +kernel

theorem checked15_0 : stepCheck (tableFrame 15) source15_0 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16 source15_0
    indices15_0 indexed15_0

def source15_1 : List (List Nat) := [[11,8,4,1],[11,8,4,7],[11,8,4,8],[11,8,4,9],[11,8,4,10],[11,8,5,0],[11,8,5,1],[11,8,5,2],[11,8,5,3],[11,8,5,4],[11,8,5,5],[11,8,5,6],[11,8,5,7],[11,8,5,8],[11,8,5,9],[11,8,5,10],[11,8,6,1],[11,8,6,2],[11,8,6,3],[11,8,6,4],[11,8,6,5],[11,8,6,6],[11,8,6,7],[11,8,6,8]]

def indices15_1 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem indexed15_1 : N228IndexedPrefixCertificate.check
    (tableFrame 15) prefixes16 source15_1 indices15_1 = true := by
  decide +kernel

theorem checked15_1 : stepCheck (tableFrame 15) source15_1 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16 source15_1
    indices15_1 indexed15_1

def source15_2 : List (List Nat) := [[11,8,6,9],[11,8,6,10],[11,8,6,11],[11,8,7,2],[11,8,7,3],[11,8,7,4],[11,8,7,5],[11,8,7,6],[11,8,7,7],[11,8,7,8],[11,8,7,9],[11,8,7,10],[11,8,7,11],[11,8,7,12],[11,8,8,3],[11,8,8,4],[11,8,8,5],[11,8,8,6],[11,8,8,7],[11,8,8,8],[11,8,8,9],[11,8,8,10],[11,8,8,11],[11,8,8,12]]

def indices15_2 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem indexed15_2 : N228IndexedPrefixCertificate.check
    (tableFrame 15) prefixes16 source15_2 indices15_2 = true := by
  decide +kernel

theorem checked15_2 : stepCheck (tableFrame 15) source15_2 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16 source15_2
    indices15_2 indexed15_2

def source15_3 : List (List Nat) := [[11,8,8,13],[11,8,8,14],[11,8,10,6],[11,8,10,7],[11,8,10,8],[11,8,10,9],[11,8,10,10],[11,8,10,11],[11,8,10,12],[11,8,10,13],[11,8,10,14],[11,8,10,15],[11,8,10,16],[11,8,11,7],[11,8,11,8],[11,8,11,9],[11,8,11,10],[11,8,11,11],[11,8,11,12],[11,8,11,13],[11,8,11,14],[11,8,11,15],[11,8,11,16],[11,8,11,17]]

def indices15_3 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem indexed15_3 : N228IndexedPrefixCertificate.check
    (tableFrame 15) prefixes16 source15_3 indices15_3 = true := by
  decide +kernel

theorem checked15_3 : stepCheck (tableFrame 15) source15_3 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16 source15_3
    indices15_3 indexed15_3

def source15_4 : List (List Nat) := [[11,8,12,9],[11,8,12,10],[11,8,12,11],[11,8,12,12],[11,8,12,13],[11,8,12,14],[11,8,12,15],[11,8,12,16],[11,8,12,17],[11,8,12,18],[11,8,13,9],[11,8,13,10],[11,8,13,11],[11,8,13,12],[11,8,13,18],[11,8,14,9],[11,9,5,8],[11,9,5,9],[11,9,5,10],[11,9,6,1],[11,9,6,2],[11,9,6,3],[11,9,6,4],[11,9,6,5]]

def indices15_4 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem indexed15_4 : N228IndexedPrefixCertificate.check
    (tableFrame 15) prefixes16 source15_4 indices15_4 = true := by
  decide +kernel

theorem checked15_4 : stepCheck (tableFrame 15) source15_4 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16 source15_4
    indices15_4 indexed15_4

def source15_5 : List (List Nat) := [[11,9,6,6],[11,9,6,7],[11,9,6,8],[11,9,6,9],[11,9,6,10],[11,9,6,11],[11,9,12,6],[11,9,12,7],[11,9,12,8],[11,9,12,9],[11,9,12,10],[11,9,12,11],[11,9,12,12],[11,9,12,13],[11,9,12,14],[11,9,12,15],[11,9,13,8],[11,9,13,9],[11,9,14,9],[11,9,14,10],[11,9,14,11],[11,9,14,12],[11,9,14,13],[11,9,14,14]]

def indices15_5 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(1,2),(3,4),(5,6),(0,7),(8,9),(10,11),(12,13),(14,15),(16,17),(18,19),(21,22),(20,23),(24,25),(26,27),(28,29),(30,31),(32,33),(34,35)]

theorem indexed15_5 : N228IndexedPrefixCertificate.check
    (tableFrame 15) prefixes16 source15_5 indices15_5 = true := by
  decide +kernel

theorem checked15_5 : stepCheck (tableFrame 15) source15_5 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16 source15_5
    indices15_5 indexed15_5

def source15_6 : List (List Nat) := [[11,9,14,15],[11,9,14,16],[11,9,14,17],[11,9,14,18],[11,9,15,0],[11,9,15,1],[11,9,15,2],[11,9,15,3],[11,9,15,4],[11,9,15,5],[11,9,15,9],[11,10,5,12],[11,10,5,13],[11,10,5,14],[11,10,5,15],[11,10,10,12],[11,10,10,13],[11,10,11,4],[11,10,11,5],[11,10,12,6],[11,11,10,4],[11,11,10,5],[11,11,10,6],[11,11,10,7]]

def indices15_6 : List (Nat × Nat) := [(36,37),(38,39),(40,41),(42,43),(44,45),(46,47),(48,49),(50,51),(52,53),(54,55),(52,56),(57,58),(59,60),(61,62),(63,64),(65,66),(67,68),(69,70),(71,72),(73,74),(75,76),(77,78),(79,80),(81,82)]

theorem indexed15_6 : N228IndexedPrefixCertificate.check
    (tableFrame 15) prefixes16 source15_6 indices15_6 = true := by
  decide +kernel

theorem checked15_6 : stepCheck (tableFrame 15) source15_6 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16 source15_6
    indices15_6 indexed15_6

def source15_7 : List (List Nat) := [[11,11,10,8],[11,11,10,9],[11,11,10,10],[11,11,10,11],[11,11,10,12],[11,11,10,13],[11,11,11,12],[11,11,11,13],[11,11,11,14],[11,11,12,5],[11,11,12,6],[11,11,12,7],[11,11,12,10],[11,11,12,11],[11,11,12,12],[11,11,12,13],[11,11,14,7],[11,11,14,8],[11,13,14,6],[11,13,14,7],[11,13,14,8],[11,13,14,10],[11,13,14,11],[11,13,14,12]]

def indices15_7 : List (Nat × Nat) := [(83,84),(75,85),(86,87),(88,89),(90,91),(92,93),(94,95),(96,97),(98,99),(100,101),(102,103),(104,105),(106,107),(108,109),(110,111),(112,113),(114,115),(116,117),(118,119),(120,121),(122,123),(124,125),(126,127),(128,129)]

theorem indexed15_7 : N228IndexedPrefixCertificate.check
    (tableFrame 15) prefixes16 source15_7 indices15_7 = true := by
  decide +kernel

theorem checked15_7 : stepCheck (tableFrame 15) source15_7 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16 source15_7
    indices15_7 indexed15_7

def source15_8 : List (List Nat) := [[11,13,14,13],[11,13,14,14],[11,13,14,15]]

def indices15_8 : List (Nat × Nat) := [(130,131),(132,133),(134,135)]

theorem indexed15_8 : N228IndexedPrefixCertificate.check
    (tableFrame 15) prefixes16 source15_8 indices15_8 = true := by
  decide +kernel

theorem checked15_8 : stepCheck (tableFrame 15) source15_8 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16 source15_8
    indices15_8 indexed15_8

theorem check15 : stepCheck (tableFrame 15) prefixes15 prefixes16 = true := by
  have hs : prefixes15 = source15_0 ++ (source15_1 ++ (source15_2 ++ (source15_3 ++ (source15_4 ++ (source15_5 ++ (source15_6 ++ (source15_7 ++ (source15_8)))))))) := rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    And.intro checked15_0 (And.intro checked15_1 (And.intro checked15_2 (And.intro checked15_3 (And.intro checked15_4 (And.intro checked15_5 (And.intro checked15_6 (And.intro checked15_7 (checked15_8))))))))

theorem step15 (Q Z : List Nat) (he : Accept (tableFrame 15) Q Z)
    (hp : HasPrefix prefixes15 Q) : HasPrefix prefixes16 Z :=
  transfer (tableFrame 15) prefixes15 prefixes16 Q Z (by decide)
    (by decide) (by decide) check15 hp he

#print axioms step15
end N228RootPrefix173OddFourths

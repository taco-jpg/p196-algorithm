import P196.N228RootPrefix173Third.Data

namespace N228RootPrefix173Third
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source4_0 : List (List Nat) := [[1,9,9,2],[1,9,9,3],[1,9,9,4],[1,9,9,5],[1,9,9,6],[1,9,9,7],[1,9,9,8],[1,9,9,9],[1,9,9,11],[1,9,9,12],[1,9,9,13],[1,9,9,14],[1,9,9,15],[1,9,9,16],[1,9,9,17],[1,9,9,18],[1,9,11,2],[1,9,11,3],[1,9,11,4],[1,9,11,5],[1,9,11,6],[1,9,11,7],[1,9,11,8],[1,9,11,9],[1,9,11,10],[1,9,11,11],[1,9,11,12],[1,9,11,13],[1,9,11,14],[1,9,11,15],[1,9,11,16],[1,9,11,17]]

def indices4_0 : List (Nat × Nat) := [(0,0),(1,1),(2,2),(3,3),(4,4),(5,5),(6,6),(7,80),(72,72),(73,73),(74,74),(75,75),(76,76),(77,77),(78,78),(79,79),(11,11),(12,12),(13,13),(14,14),(15,15),(16,16),(17,17),(8,9),(10,10),(11,11),(12,12),(13,13),(14,14),(15,15),(16,16),(17,17)]

theorem indexed4_0 : N228IndexedPrefixCertificate.check
    (tableFrame 4) prefixes5 source4_0 indices4_0 = true := by
  decide +kernel

theorem checked4_0 : stepCheck (tableFrame 4) source4_0 prefixes5 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 4) prefixes5 source4_0
    indices4_0 indexed4_0

def source4_1 : List (List Nat) := [[1,9,11,18],[1,9,12,0],[1,9,12,1],[1,9,12,2],[1,9,12,3],[1,9,12,9],[1,9,13,4],[1,9,13,5],[1,9,13,6],[1,9,13,7],[1,9,13,8],[1,9,13,9],[1,9,13,10],[1,9,13,11],[1,9,13,12],[1,9,13,13],[1,9,13,14],[1,9,13,15],[1,9,13,16],[1,9,13,17],[1,9,15,6],[1,9,15,7],[1,9,15,8],[1,9,15,9],[1,9,15,10],[1,9,15,11],[1,9,15,12],[1,9,15,13],[1,9,15,14],[1,9,15,15],[1,9,15,16],[1,9,15,17]]

def indices4_1 : List (Nat × Nat) := [(18,18),(20,20),(21,21),(22,22),(23,23),(19,20),(29,29),(30,30),(31,31),(32,32),(33,33),(24,25),(26,26),(27,27),(28,28),(29,29),(30,30),(31,31),(32,32),(33,33),(41,41),(42,42),(43,43),(34,35),(36,36),(37,37),(38,38),(39,39),(40,40),(41,41),(42,42),(43,43)]

theorem indexed4_1 : N228IndexedPrefixCertificate.check
    (tableFrame 4) prefixes5 source4_1 indices4_1 = true := by
  decide +kernel

theorem checked4_1 : stepCheck (tableFrame 4) source4_1 prefixes5 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 4) prefixes5 source4_1
    indices4_1 indexed4_1

def source4_2 : List (List Nat) := [[1,9,15,18],[1,9,16,0],[1,9,16,1],[1,9,16,2],[1,9,16,3],[1,9,16,4],[1,9,16,5],[1,9,16,6],[1,9,16,7],[1,9,16,9],[1,9,17,8],[1,9,17,9],[1,9,17,10],[1,9,17,11],[1,9,17,12],[1,9,17,13],[1,9,17,14],[1,9,17,15],[1,9,17,16],[1,9,17,17],[1,9,17,18],[1,9,18,0],[1,9,18,1],[1,9,18,2],[1,9,18,3],[1,9,18,4],[1,9,18,5],[1,9,18,9],[2,0,0,0],[2,0,0,1],[2,0,0,2],[2,0,0,3]]

def indices4_2 : List (Nat × Nat) := [(44,44),(46,46),(47,47),(48,48),(49,49),(50,50),(51,51),(52,52),(53,53),(45,46),(63,63),(54,55),(56,56),(57,57),(58,58),(59,59),(60,60),(61,61),(62,62),(63,63),(64,64),(66,66),(67,67),(68,68),(69,69),(70,70),(71,71),(65,66),(81,81),(82,82),(83,83),(84,84)]

theorem indexed4_2 : N228IndexedPrefixCertificate.check
    (tableFrame 4) prefixes5 source4_2 indices4_2 = true := by
  decide +kernel

theorem checked4_2 : stepCheck (tableFrame 4) source4_2 prefixes5 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 4) prefixes5 source4_2
    indices4_2 indexed4_2

def source4_3 : List (List Nat) := [[2,0,0,4],[2,0,0,5],[2,0,0,6],[2,0,0,7],[2,0,0,8],[2,0,0,9],[2,0,0,10],[2,0,0,11],[2,0,0,12],[2,0,1,9],[2,0,1,13],[2,0,1,14],[2,0,1,15],[2,0,1,16],[2,0,1,17],[2,0,1,18],[2,0,2,0],[2,0,2,1],[2,0,2,2],[2,0,2,3],[2,0,2,4],[2,0,2,5],[2,0,2,6],[2,0,2,7],[2,0,2,8],[2,0,2,9],[2,0,2,10],[2,0,2,11],[2,0,2,12],[2,0,4,15],[2,0,4,16],[2,0,5,9]]

def indices4_3 : List (Nat × Nat) := [(85,85),(86,86),(87,87),(88,88),(89,89),(90,91),(82,82),(83,83),(84,84),(97,98),(92,92),(93,93),(94,94),(95,95),(96,96),(97,97),(99,99),(100,100),(101,101),(102,102),(103,103),(104,104),(105,105),(106,106),(107,107),(108,109),(100,100),(101,101),(102,102),(110,110),(111,111),(113,114)]

theorem indexed4_3 : N228IndexedPrefixCertificate.check
    (tableFrame 4) prefixes5 source4_3 indices4_3 = true := by
  decide +kernel

theorem checked4_3 : stepCheck (tableFrame 4) source4_3 prefixes5 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 4) prefixes5 source4_3
    indices4_3 indexed4_3

def source4_4 : List (List Nat) := [[2,0,5,17],[2,0,5,18],[2,0,6,0],[2,0,6,1],[2,0,6,2],[2,0,6,3],[2,0,6,4],[2,0,6,5],[2,0,6,6],[2,0,6,7],[2,0,6,8],[2,0,6,9],[2,0,6,10],[2,0,6,11],[2,0,6,12],[2,0,6,13],[2,0,6,14],[2,0,6,15],[2,0,6,16],[2,0,6,17],[2,0,6,18],[2,0,7,9],[2,0,8,0],[2,1,9,0],[2,1,9,1],[2,1,9,2],[2,1,9,3],[2,1,9,4],[2,1,9,5],[2,1,9,6],[2,1,9,7],[2,1,9,8]]

def indices4_4 : List (Nat × Nat) := [(112,112),(113,113),(115,115),(116,116),(117,117),(118,118),(119,119),(120,120),(121,121),(122,122),(123,123),(124,125),(116,116),(117,117),(118,118),(119,119),(120,120),(121,121),(122,122),(123,123),(124,124),(126,127),(128,128),(178,178),(179,179),(180,180),(181,181),(182,182),(183,183),(184,184),(185,185),(186,186)]

theorem indexed4_4 : N228IndexedPrefixCertificate.check
    (tableFrame 4) prefixes5 source4_4 indices4_4 = true := by
  decide +kernel

theorem checked4_4 : stepCheck (tableFrame 4) source4_4 prefixes5 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 4) prefixes5 source4_4
    indices4_4 indexed4_4

def source4_5 : List (List Nat) := [[2,1,9,9],[2,1,9,10],[2,1,9,11],[2,1,9,12],[2,1,9,13],[2,1,9,14],[2,1,9,15],[2,1,9,16],[2,1,9,17],[2,1,9,18],[2,1,10,0],[2,1,10,1],[2,1,10,9],[2,1,11,18],[2,1,12,0],[2,1,12,1],[2,1,12,2],[2,1,12,3],[2,1,12,9],[2,1,13,4],[2,1,13,5],[2,1,13,6],[2,1,13,7],[2,1,13,8],[2,1,13,9],[2,1,13,10],[2,1,13,11],[2,1,13,12],[2,1,13,13],[2,1,13,14],[2,1,13,15],[2,1,13,16]]

def indices4_5 : List (Nat × Nat) := [(187,197),(188,188),(189,189),(190,190),(191,191),(192,192),(193,193),(194,194),(195,195),(196,196),(130,130),(131,131),(129,130),(132,132),(134,134),(135,135),(136,136),(137,137),(133,134),(143,143),(144,144),(145,145),(146,146),(147,147),(138,139),(140,140),(141,141),(142,142),(143,143),(144,144),(145,145),(146,146)]

theorem indexed4_5 : N228IndexedPrefixCertificate.check
    (tableFrame 4) prefixes5 source4_5 indices4_5 = true := by
  decide +kernel

theorem checked4_5 : stepCheck (tableFrame 4) source4_5 prefixes5 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 4) prefixes5 source4_5
    indices4_5 indexed4_5

def source4_6 : List (List Nat) := [[2,1,13,17],[2,1,13,18],[2,1,14,0],[2,1,14,1],[2,1,14,2],[2,1,14,3],[2,1,14,4],[2,1,14,5],[2,1,14,9],[2,1,15,18],[2,1,16,0],[2,1,16,1],[2,1,16,2],[2,1,16,3],[2,1,16,4],[2,1,16,5],[2,1,16,6],[2,1,16,7],[2,1,16,9],[2,1,17,8],[2,1,17,9],[2,1,17,10],[2,1,17,11],[2,1,17,12],[2,1,17,13],[2,1,17,14],[2,1,17,15],[2,1,17,16],[2,1,17,17],[2,1,17,18],[2,1,18,0],[2,1,18,1]]

def indices4_6 : List (Nat × Nat) := [(147,147),(148,148),(150,150),(151,151),(152,152),(153,153),(154,154),(155,155),(149,150),(156,156),(158,158),(159,159),(160,160),(161,161),(162,162),(163,163),(164,164),(165,165),(157,158),(175,175),(166,167),(168,168),(169,169),(170,170),(171,171),(172,172),(173,173),(174,174),(175,175),(176,176),(178,178),(179,179)]

theorem indexed4_6 : N228IndexedPrefixCertificate.check
    (tableFrame 4) prefixes5 source4_6 indices4_6 = true := by
  decide +kernel

theorem checked4_6 : stepCheck (tableFrame 4) source4_6 prefixes5 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 4) prefixes5 source4_6
    indices4_6 indexed4_6

def source4_7 : List (List Nat) := [[2,1,18,2],[2,1,18,3],[2,1,18,4],[2,1,18,5],[2,1,18,6],[2,1,18,7],[2,1,18,8],[2,1,18,9],[2,2,0,7],[2,2,0,8],[2,2,0,9],[2,2,0,10],[2,2,0,11],[2,2,0,12],[2,2,1,9],[2,2,1,13],[2,2,1,14],[2,2,1,15],[2,2,1,16],[2,2,1,17],[2,2,1,18],[2,2,2,0],[2,2,2,1],[2,2,2,2],[2,2,2,3],[2,2,2,4],[2,2,2,5],[2,2,2,6],[2,2,2,7],[2,2,2,8],[2,2,2,9],[2,2,2,10]]

def indices4_7 : List (Nat × Nat) := [(180,180),(181,181),(182,182),(183,183),(184,184),(185,185),(186,186),(177,178),(201,201),(202,202),(203,204),(198,198),(199,199),(200,200),(210,211),(205,205),(206,206),(207,207),(208,208),(209,209),(210,210),(212,212),(213,213),(214,214),(215,215),(216,216),(217,217),(218,218),(219,219),(220,220),(221,222),(213,213)]

theorem indexed4_7 : N228IndexedPrefixCertificate.check
    (tableFrame 4) prefixes5 source4_7 indices4_7 = true := by
  decide +kernel

theorem checked4_7 : stepCheck (tableFrame 4) source4_7 prefixes5 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 4) prefixes5 source4_7
    indices4_7 indexed4_7

def source4_8 : List (List Nat) := [[2,2,2,11],[2,2,2,12],[2,2,2,13],[2,2,2,14],[2,2,3,9],[2,2,3,17],[2,2,3,18],[2,2,4,0],[2,2,4,1],[2,2,4,2],[2,2,4,3],[2,2,4,4],[2,2,4,5],[2,2,4,6],[2,2,4,7],[2,2,4,8],[2,2,4,9],[2,2,4,10],[2,2,4,11],[2,2,4,12],[2,2,4,13],[2,2,4,14],[2,2,4,15],[2,2,4,16],[2,2,5,17],[2,2,5,18]]

def indices4_8 : List (Nat × Nat) := [(214,214),(215,215),(216,216),(217,217),(224,225),(223,223),(224,224),(226,226),(227,227),(228,228),(229,229),(230,230),(231,231),(232,232),(233,233),(234,234),(235,236),(227,227),(228,228),(229,229),(230,230),(231,231),(232,232),(233,233),(237,237),(238,238)]

theorem indexed4_8 : N228IndexedPrefixCertificate.check
    (tableFrame 4) prefixes5 source4_8 indices4_8 = true := by
  decide +kernel

theorem checked4_8 : stepCheck (tableFrame 4) source4_8 prefixes5 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 4) prefixes5 source4_8
    indices4_8 indexed4_8

theorem check4 : stepCheck (tableFrame 4) prefixes4 prefixes5 = true := by
  have hs : prefixes4 = source4_0 ++ source4_1 ++ source4_2 ++ source4_3 ++ source4_4 ++ source4_5 ++ source4_6 ++ source4_7 ++ source4_8 := rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (checked4_0) checked4_1) checked4_2) checked4_3) checked4_4) checked4_5) checked4_6) checked4_7) checked4_8

theorem step4 (Q Z : List Nat) (hE : Accept (tableFrame 4) Q Z)
    (hp : HasPrefix prefixes4 Q) : HasPrefix prefixes5 Z :=
  transfer (tableFrame 4) prefixes4 prefixes5 Q Z (by decide)
    (by decide) (by decide) check4 hp hE

#print axioms step4
end N228RootPrefix173Third

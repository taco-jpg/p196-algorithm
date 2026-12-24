import P196.N228RootPrefix173Third.Data

namespace N228RootPrefix173Third
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source12_0 : List (List Nat) := [[0,0,0],[0,0,1],[0,0,2],[0,0,3],[0,0,4],[0,0,5],[0,0,6],[0,0,7],[0,0,8],[0,0,9],[0,0,10],[0,0,11],[0,0,12],[0,0,13],[0,0,14],[0,1,9],[0,1,13],[0,1,14],[0,1,15],[0,1,16],[0,1,17],[0,1,18],[0,2,0],[0,2,1],[0,2,2],[0,2,3],[0,2,4],[0,2,5],[0,2,6],[0,2,7],[0,2,8],[0,2,9]]

def indices12_0 : List (Nat × Nat) := [(0,0),(1,1),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(9,10),(1,1),(2,2),(3,3),(4,4),(5,5),(16,17),(11,11),(12,12),(13,13),(14,14),(15,15),(16,16),(18,18),(19,19),(20,20),(21,21),(22,22),(23,23),(24,24),(25,25),(26,26),(27,28)]

theorem indexed12_0 : N228IndexedPrefixCertificate.check
    (tableFrame 12) prefixes13 source12_0 indices12_0 = true := by
  decide +kernel

theorem checked12_0 : stepCheck (tableFrame 12) source12_0 prefixes13 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 12) prefixes13 source12_0
    indices12_0 indexed12_0

def source12_1 : List (List Nat) := [[0,2,10],[0,2,11],[0,2,12],[0,2,13],[0,2,14],[0,3,9],[0,3,17],[0,3,18],[0,4,0],[0,4,15],[0,4,16],[0,4,17],[0,4,18],[1,13,12],[1,13,13],[1,13,14],[1,13,15],[1,13,16],[1,13,17],[1,13,18],[1,14,9],[1,16,2],[1,16,3],[1,16,4],[1,16,5],[1,16,6],[1,16,7],[1,17,8],[1,17,9],[1,17,10],[1,17,11],[1,17,12]]

def indices12_1 : List (Nat × Nat) := [(19,19),(20,20),(21,21),(22,22),(23,23),(30,31),(29,29),(30,30),(32,32),(33,33),(34,34),(35,35),(36,36),(37,37),(38,38),(39,39),(40,40),(41,41),(42,42),(43,43),(44,45),(46,46),(47,47),(48,48),(49,49),(50,50),(51,51),(61,61),(52,53),(54,54),(55,55),(56,56)]

theorem indexed12_1 : N228IndexedPrefixCertificate.check
    (tableFrame 12) prefixes13 source12_1 indices12_1 = true := by
  decide +kernel

theorem checked12_1 : stepCheck (tableFrame 12) source12_1 prefixes13 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 12) prefixes13 source12_1
    indices12_1 indexed12_1

def source12_2 : List (List Nat) := [[1,17,13],[1,17,14],[1,17,15],[1,17,16],[1,17,17],[1,17,18],[1,18,0],[1,18,1],[1,18,2],[1,18,3],[1,18,4],[1,18,5],[1,18,6],[1,18,7],[1,18,8],[1,18,9],[3,9,7],[3,9,8],[3,9,9],[3,9,10],[3,13,0],[3,13,1],[3,13,2],[3,13,3],[3,13,4],[3,13,5],[3,13,6],[3,13,7],[3,13,8],[3,13,9],[3,13,16],[3,13,17]]

def indices12_2 : List (Nat × Nat) := [(57,57),(58,58),(59,59),(60,60),(61,61),(62,62),(64,64),(65,65),(66,66),(67,67),(68,68),(69,69),(70,70),(71,71),(72,72),(63,64),(98,98),(99,99),(100,102),(101,101),(74,74),(75,75),(76,76),(77,77),(78,78),(79,79),(80,80),(81,81),(82,82),(73,74),(81,81),(82,82)]

theorem indexed12_2 : N228IndexedPrefixCertificate.check
    (tableFrame 12) prefixes13 source12_2 indices12_2 = true := by
  decide +kernel

theorem checked12_2 : stepCheck (tableFrame 12) source12_2 prefixes13 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 12) prefixes13 source12_2
    indices12_2 indexed12_2

def source12_3 : List (List Nat) := [[3,13,18],[3,14,9],[3,15,12],[3,15,13],[3,15,14],[3,15,15],[3,15,16],[3,15,17],[3,15,18],[3,16,0],[3,16,1],[3,16,2],[3,16,3],[3,16,9],[4,0,1],[4,0,2],[4,0,3],[4,0,4],[4,0,5],[4,0,6],[4,0,7],[4,0,8],[4,1,9],[4,1,10],[4,1,11],[4,1,12],[4,1,13],[4,1,14],[4,1,15],[4,1,16],[4,1,17],[4,1,18]]

def indices12_3 : List (Nat × Nat) := [(83,83),(84,85),(86,86),(87,87),(88,88),(89,89),(90,90),(91,91),(92,92),(94,94),(95,95),(96,96),(97,97),(93,94),(103,103),(104,104),(105,105),(106,106),(107,107),(108,108),(109,109),(110,110),(120,121),(112,112),(113,113),(114,114),(115,115),(116,116),(117,117),(118,118),(119,119),(120,120)]

theorem indexed12_3 : N228IndexedPrefixCertificate.check
    (tableFrame 12) prefixes13 source12_3 indices12_3 = true := by
  decide +kernel

theorem checked12_3 : stepCheck (tableFrame 12) source12_3 prefixes13 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 12) prefixes13 source12_3
    indices12_3 indexed12_3

def source12_4 : List (List Nat) := [[4,2,0],[4,2,1],[4,2,2],[4,2,3],[4,2,4],[4,2,5],[4,2,6],[4,2,7],[4,2,8],[4,3,11],[4,3,12],[4,3,13],[4,3,14],[4,4,9],[4,4,10],[4,4,11],[4,4,12],[4,5,9],[4,5,15],[4,5,16],[4,5,17],[4,5,18],[4,6,0],[4,6,1],[4,6,2],[4,6,3],[4,6,4],[4,6,5],[4,6,6],[4,6,7],[4,6,8],[4,6,9]]

def indices12_4 : List (Nat × Nat) := [(122,122),(123,123),(124,124),(125,125),(126,126),(127,127),(128,128),(129,129),(130,130),(131,131),(132,132),(133,133),(134,134),(138,139),(135,135),(136,136),(137,137),(143,144),(140,140),(141,141),(142,142),(143,143),(145,145),(146,146),(147,147),(148,148),(149,149),(150,150),(151,151),(152,152),(153,153),(154,155)]

theorem indexed12_4 : N228IndexedPrefixCertificate.check
    (tableFrame 12) prefixes13 source12_4 indices12_4 = true := by
  decide +kernel

theorem checked12_4 : stepCheck (tableFrame 12) source12_4 prefixes13 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 12) prefixes13 source12_4
    indices12_4 indexed12_4

def source12_5 : List (List Nat) := [[4,6,10],[4,6,11],[4,6,12],[4,6,13],[4,6,14],[4,7,9],[4,7,15],[4,7,16],[4,7,17],[4,7,18],[4,8,0],[4,8,1],[4,8,2],[4,8,3],[4,8,4],[4,8,5],[4,8,6],[4,8,7],[4,8,8],[4,8,9],[4,8,10],[4,8,11],[4,8,12],[4,8,13],[4,8,14],[4,8,15],[4,8,16],[4,9,9],[4,10,0]]

def indices12_5 : List (Nat × Nat) := [(146,146),(147,147),(148,148),(149,149),(150,150),(159,160),(156,156),(157,157),(158,158),(159,159),(161,161),(162,162),(163,163),(164,164),(165,165),(166,166),(167,167),(168,168),(169,169),(170,171),(162,162),(163,163),(164,164),(165,165),(166,166),(167,167),(168,168),(172,173),(111,111)]

theorem indexed12_5 : N228IndexedPrefixCertificate.check
    (tableFrame 12) prefixes13 source12_5 indices12_5 = true := by
  decide +kernel

theorem checked12_5 : stepCheck (tableFrame 12) source12_5 prefixes13 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 12) prefixes13 source12_5
    indices12_5 indexed12_5

theorem check12 : stepCheck (tableFrame 12) prefixes12 prefixes13 = true := by
  have hs : prefixes12 = source12_0 ++ source12_1 ++ source12_2 ++ source12_3 ++ source12_4 ++ source12_5 := rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    And.intro (And.intro (And.intro (And.intro (And.intro (checked12_0) checked12_1) checked12_2) checked12_3) checked12_4) checked12_5

theorem step12 (Q Z : List Nat) (hE : Accept (tableFrame 12) Q Z)
    (hp : HasPrefix prefixes12 Q) : HasPrefix prefixes13 Z :=
  transfer (tableFrame 12) prefixes12 prefixes13 Q Z (by decide)
    (by decide) (by decide) check12 hp hE

#print axioms step12
end N228RootPrefix173Third

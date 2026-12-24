import P196.N228RootPrefix173Third.Data

namespace N228RootPrefix173Third
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source14_0 : List (List Nat) := [[4,0,0],[4,0,1],[4,0,2],[4,0,3],[4,0,4],[4,0,5],[4,0,6],[4,0,7],[4,0,8],[4,0,9],[4,0,10],[4,0,11],[4,0,12],[4,0,13],[4,0,14],[4,0,15],[4,0,16],[4,0,17],[4,0,18],[4,1,0],[4,1,1],[4,1,9],[4,2,10],[4,2,11],[4,2,12],[4,2,13],[4,2,14],[4,2,15],[4,2,16],[4,2,17],[4,2,18],[4,3,0]]

def indices14_0 : List (Nat × Nat) := [(125,125),(126,126),(127,127),(128,128),(129,129),(130,130),(131,131),(132,132),(133,133),(134,135),(126,126),(127,127),(128,128),(129,129),(130,130),(131,131),(132,132),(133,133),(134,134),(136,136),(137,137),(145,146),(147,147),(148,148),(149,149),(150,150),(151,151),(152,152),(153,153),(154,154),(155,155),(156,156)]

theorem indexed14_0 : N228IndexedPrefixCertificate.check
    (tableFrame 14) prefixes15 source14_0 indices14_0 = true := by
  decide +kernel

theorem checked14_0 : stepCheck (tableFrame 14) source14_0 prefixes15 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 14) prefixes15 source14_0
    indices14_0 indexed14_0

def source14_1 : List (List Nat) := [[4,3,1],[4,3,2],[4,3,3],[4,3,9],[4,4,4],[4,4,5],[4,4,6],[4,4,7],[4,4,8],[4,4,9],[4,4,10],[4,4,11],[4,4,12],[4,4,13],[4,4,14],[4,4,15],[4,4,16],[4,4,17],[4,4,18],[4,5,0],[4,5,1],[4,5,2],[4,5,3],[4,5,4],[4,5,5],[4,5,9],[4,7,2],[4,7,3],[4,7,4],[4,7,5],[4,7,6],[4,7,7]]

def indices14_1 : List (Nat × Nat) := [(157,157),(158,158),(159,159),(165,166),(170,170),(171,171),(172,172),(173,173),(174,174),(175,176),(167,167),(168,168),(169,169),(170,170),(171,171),(172,172),(173,173),(174,174),(175,175),(177,177),(178,178),(179,179),(180,180),(181,181),(182,182),(186,187),(188,188),(189,189),(190,190),(191,191),(192,192),(193,193)]

theorem indexed14_1 : N228IndexedPrefixCertificate.check
    (tableFrame 14) prefixes15 source14_1 indices14_1 = true := by
  decide +kernel

theorem checked14_1 : stepCheck (tableFrame 14) source14_1 prefixes15 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 14) prefixes15 source14_1
    indices14_1 indexed14_1

def source14_2 : List (List Nat) := [[4,8,8],[4,8,9],[4,9,0],[4,9,1],[4,9,2],[4,9,3],[4,9,4],[4,9,5],[4,9,6],[4,9,7],[6,10,14],[6,10,15],[6,10,16],[6,10,17],[6,10,18],[6,11,0],[6,11,1],[6,11,2],[6,11,3],[6,11,4],[6,11,5],[6,11,6],[6,11,7],[6,11,9],[6,12,8],[6,12,9],[6,12,10],[6,12,11],[6,16,18],[6,17,0],[6,17,1],[6,17,2]]

def indices14_2 : List (Nat × Nat) := [(196,196),(197,198),(199,199),(200,200),(201,201),(202,202),(203,203),(204,204),(205,205),(206,206),(207,207),(208,208),(209,209),(210,210),(211,211),(213,213),(214,214),(215,215),(216,216),(217,217),(218,218),(219,219),(220,220),(212,213),(225,225),(221,222),(223,223),(224,224),(226,226),(228,228),(229,229),(230,230)]

theorem indexed14_2 : N228IndexedPrefixCertificate.check
    (tableFrame 14) prefixes15 source14_2 indices14_2 = true := by
  decide +kernel

theorem checked14_2 : stepCheck (tableFrame 14) source14_2 prefixes15 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 14) prefixes15 source14_2
    indices14_2 indexed14_2

def source14_3 : List (List Nat) := [[6,17,3],[6,17,4],[6,17,5],[6,17,6],[6,17,7],[6,17,8],[6,17,9],[6,18,14],[6,18,15],[6,18,16],[6,18,17],[6,18,18],[7,0,9],[7,0,17],[7,0,18],[7,1,0],[7,1,1],[7,1,2],[7,1,3],[7,1,4],[7,1,5],[7,1,6],[7,1,7],[7,1,8],[7,1,9],[7,1,10],[7,1,11],[7,1,12],[7,1,13],[7,1,14],[7,1,15],[7,1,16]]

def indices14_3 : List (Nat × Nat) := [(231,231),(232,232),(233,233),(234,234),(235,235),(236,236),(227,228),(237,237),(238,238),(239,239),(240,240),(241,241),(243,244),(242,242),(243,243),(245,245),(246,246),(247,247),(248,248),(249,249),(250,250),(251,251),(252,252),(253,253),(254,255),(246,246),(247,247),(248,248),(249,249),(250,250),(251,251),(252,252)]

theorem indexed14_3 : N228IndexedPrefixCertificate.check
    (tableFrame 14) prefixes15 source14_3 indices14_3 = true := by
  decide +kernel

theorem checked14_3 : stepCheck (tableFrame 14) source14_3 prefixes15 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 14) prefixes15 source14_3
    indices14_3 indexed14_3

def source14_4 : List (List Nat) := [[7,9,0],[7,9,1],[7,9,2],[7,9,3],[7,9,4],[7,9,5],[7,9,6],[7,9,7],[7,9,8],[7,9,9],[7,9,10],[7,9,11],[7,9,12],[7,9,13],[7,9,14],[7,9,15],[10,14,6],[10,14,7],[10,14,8],[10,14,9],[10,14,10],[10,14,11],[10,14,12],[10,14,13],[10,14,14],[10,14,15],[10,14,16],[10,14,17],[10,14,18],[10,15,0],[10,15,1],[10,15,2]]

def indices14_4 : List (Nat × Nat) := [(256,256),(257,257),(258,258),(259,259),(260,260),(261,261),(262,262),(263,263),(264,264),(265,272),(266,266),(267,267),(268,268),(269,269),(270,270),(271,271),(7,7),(8,8),(9,9),(0,1),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(9,9),(10,10),(12,12),(13,13),(14,14)]

theorem indexed14_4 : N228IndexedPrefixCertificate.check
    (tableFrame 14) prefixes15 source14_4 indices14_4 = true := by
  decide +kernel

theorem checked14_4 : stepCheck (tableFrame 14) source14_4 prefixes15 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 14) prefixes15 source14_4
    indices14_4 indexed14_4

def source14_5 : List (List Nat) := [[10,15,3],[10,15,4],[10,15,5],[10,15,6],[10,15,7],[10,15,9],[10,16,8],[10,16,9],[10,16,10],[10,16,11],[10,18,18],[11,0,9],[11,0,13],[11,0,14],[11,0,15],[11,0,16],[11,0,17],[11,0,18],[11,1,0],[11,1,1],[11,1,2],[11,5,13],[11,5,14],[11,5,15],[11,5,16],[11,5,17],[11,5,18],[11,6,1],[11,6,2],[11,6,9],[11,7,0],[11,9,0]]

def indices14_5 : List (Nat × Nat) := [(15,15),(16,16),(17,17),(18,18),(19,19),(11,12),(24,24),(20,21),(22,22),(23,23),(25,25),(44,45),(39,39),(40,40),(41,41),(42,42),(43,43),(44,44),(46,46),(47,47),(48,48),(49,49),(50,50),(51,51),(52,52),(53,53),(54,54),(55,55),(56,56),(57,58),(59,59),(27,27)]

theorem indexed14_5 : N228IndexedPrefixCertificate.check
    (tableFrame 14) prefixes15 source14_5 indices14_5 = true := by
  decide +kernel

theorem checked14_5 : stepCheck (tableFrame 14) source14_5 prefixes15 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 14) prefixes15 source14_5
    indices14_5 indexed14_5

def source14_6 : List (List Nat) := [[11,9,1],[11,9,2],[11,9,3],[11,9,4],[11,9,5],[11,9,6],[11,9,7],[11,9,8],[11,9,9],[11,9,10],[11,9,11],[12,8,2],[12,8,3],[12,8,4],[12,8,5],[12,8,6],[12,8,7],[12,8,8],[12,8,9],[12,8,10],[12,8,11],[12,8,12],[12,8,13],[12,8,14],[12,8,15],[12,8,16],[12,8,17],[12,10,2],[12,10,3],[12,10,4],[12,10,5],[12,10,6]]

def indices14_6 : List (Nat × Nat) := [(28,28),(29,29),(30,30),(31,31),(32,32),(33,33),(34,34),(35,35),(26,36),(37,37),(38,38),(107,107),(108,108),(109,109),(110,110),(111,111),(112,112),(113,113),(114,115),(106,106),(107,107),(108,108),(109,109),(110,110),(111,111),(112,112),(113,113),(63,63),(64,64),(65,65),(66,66),(67,67)]

theorem indexed14_6 : N228IndexedPrefixCertificate.check
    (tableFrame 14) prefixes15 source14_6 indices14_6 = true := by
  decide +kernel

theorem checked14_6 : stepCheck (tableFrame 14) source14_6 prefixes15 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 14) prefixes15 source14_6
    indices14_6 indexed14_6

def source14_7 : List (List Nat) := [[12,10,7],[12,10,8],[12,10,9],[12,10,10],[12,10,11],[12,10,12],[12,10,13],[12,10,14],[12,10,15],[12,10,16],[12,10,17],[12,10,18],[12,11,0],[12,11,1],[12,11,2],[12,11,3],[12,11,9],[12,12,4],[12,12,5],[12,12,6],[12,12,7],[12,12,8],[12,12,9],[12,12,10],[12,12,11],[12,12,12],[12,12,13],[12,12,14],[12,12,15],[12,12,16],[12,12,17],[12,12,18]]

def indices14_7 : List (Nat × Nat) := [(68,68),(69,69),(60,61),(62,62),(63,63),(64,64),(65,65),(66,66),(67,67),(68,68),(69,69),(70,70),(72,72),(73,73),(74,74),(75,75),(71,72),(81,81),(82,82),(83,83),(84,84),(85,85),(76,77),(78,78),(79,79),(80,80),(81,81),(82,82),(83,83),(84,84),(85,85),(86,86)]

theorem indexed14_7 : N228IndexedPrefixCertificate.check
    (tableFrame 14) prefixes15 source14_7 indices14_7 = true := by
  decide +kernel

theorem checked14_7 : stepCheck (tableFrame 14) source14_7 prefixes15 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 14) prefixes15 source14_7
    indices14_7 indexed14_7

def source14_8 : List (List Nat) := [[12,13,0],[12,13,1],[12,13,9],[12,14,10],[12,14,11],[12,14,12],[12,14,13],[12,14,14],[12,14,15],[12,14,16],[12,14,17],[12,16,10],[12,16,11],[12,16,12],[12,16,13],[12,16,14],[12,16,15],[12,17,6],[12,17,7],[12,17,8],[12,17,9],[13,0,9],[13,0,13],[13,0,14],[13,0,15],[13,0,16],[13,0,17],[13,0,18],[13,1,0],[13,1,1],[13,1,2],[13,1,3]]

def indices14_8 : List (Nat × Nat) := [(88,88),(89,89),(87,88),(90,90),(91,91),(92,92),(93,93),(94,94),(95,95),(96,96),(97,97),(98,98),(99,99),(100,100),(101,101),(102,102),(103,103),(111,111),(112,112),(113,113),(104,105),(134,135),(129,129),(130,130),(131,131),(132,132),(133,133),(134,134),(136,136),(137,137),(138,138),(139,139)]

theorem indexed14_8 : N228IndexedPrefixCertificate.check
    (tableFrame 14) prefixes15 source14_8 indices14_8 = true := by
  decide +kernel

theorem checked14_8 : stepCheck (tableFrame 14) source14_8 prefixes15 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 14) prefixes15 source14_8
    indices14_8 indexed14_8

def source14_9 : List (List Nat) := [[13,1,4],[13,1,5],[13,1,6],[13,1,7],[13,1,8],[13,1,9],[13,1,10],[13,1,11],[13,1,12],[13,1,13],[13,1,14],[13,3,7],[13,3,8],[13,3,9],[13,3,10],[13,3,11],[13,3,12],[13,3,13],[13,3,14],[13,3,15],[13,3,16],[13,4,9],[13,4,17],[13,4,18],[13,5,0],[13,5,1],[13,5,2],[13,5,3],[13,5,4],[13,5,5],[13,5,6],[13,5,7]]

def indices14_9 : List (Nat × Nat) := [(140,140),(141,141),(142,142),(143,143),(144,144),(145,146),(137,137),(138,138),(139,139),(140,140),(141,141),(163,163),(164,164),(165,166),(157,157),(158,158),(159,159),(160,160),(161,161),(162,162),(163,163),(175,176),(174,174),(175,175),(177,177),(178,178),(179,179),(180,180),(181,181),(182,182),(183,183),(184,184)]

theorem indexed14_9 : N228IndexedPrefixCertificate.check
    (tableFrame 14) prefixes15 source14_9 indices14_9 = true := by
  decide +kernel

theorem checked14_9 : stepCheck (tableFrame 14) source14_9 prefixes15 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 14) prefixes15 source14_9
    indices14_9 indexed14_9

def source14_10 : List (List Nat) := [[13,5,8],[13,5,9],[13,5,10],[13,5,11],[13,5,12],[13,5,13],[13,5,14],[13,5,15],[13,5,16],[13,5,17],[13,5,18],[13,7,17],[13,7,18],[13,8,9],[13,9,0],[13,9,2],[13,9,3],[13,9,4],[13,9,5],[13,9,6],[13,9,7],[13,9,8],[13,9,9],[13,9,10],[13,9,11]]

def indices14_10 : List (Nat × Nat) := [(185,185),(186,187),(178,178),(179,179),(180,180),(181,181),(182,182),(183,183),(184,184),(185,185),(186,186),(194,194),(195,195),(197,198),(117,117),(118,118),(119,119),(120,120),(121,121),(122,122),(123,123),(124,124),(116,125),(126,126),(127,127)]

theorem indexed14_10 : N228IndexedPrefixCertificate.check
    (tableFrame 14) prefixes15 source14_10 indices14_10 = true := by
  decide +kernel

theorem checked14_10 : stepCheck (tableFrame 14) source14_10 prefixes15 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 14) prefixes15 source14_10
    indices14_10 indexed14_10

theorem check14 : stepCheck (tableFrame 14) prefixes14 prefixes15 = true := by
  have hs : prefixes14 = source14_0 ++ source14_1 ++ source14_2 ++ source14_3 ++ source14_4 ++ source14_5 ++ source14_6 ++ source14_7 ++ source14_8 ++ source14_9 ++ source14_10 := rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (checked14_0) checked14_1) checked14_2) checked14_3) checked14_4) checked14_5) checked14_6) checked14_7) checked14_8) checked14_9) checked14_10

theorem step14 (Q Z : List Nat) (hE : Accept (tableFrame 14) Q Z)
    (hp : HasPrefix prefixes14 Q) : HasPrefix prefixes15 Z :=
  transfer (tableFrame 14) prefixes14 prefixes15 Q Z (by decide)
    (by decide) (by decide) check14 hp hE

#print axioms step14
end N228RootPrefix173Third

import P196.N228RootPrefix173Third.Data

namespace N228RootPrefix173Third
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source10_0 : List (List Nat) := [[1,3,18],[1,4,9],[1,5,0],[1,5,1],[1,5,4],[1,5,5],[1,5,6],[1,5,7],[1,5,8],[1,5,9],[1,5,10],[1,5,11],[1,5,12],[1,5,13],[1,5,14],[1,5,15],[1,5,16],[1,5,17],[1,5,18],[1,6,9],[1,7,0],[1,7,1],[1,7,2],[1,7,3],[1,7,4],[1,7,5],[1,7,6],[1,7,7],[1,7,8],[1,7,9],[1,7,10],[1,7,11]]

def indices10_0 : List (Nat × Nat) := [(37,37),(48,49),(51,51),(52,52),(55,55),(56,56),(57,57),(58,58),(59,59),(60,61),(52,52),(53,53),(54,54),(55,55),(56,56),(57,57),(58,58),(59,59),(60,60),(72,73),(75,75),(76,76),(77,77),(78,78),(79,79),(80,80),(81,81),(82,82),(83,83),(84,85),(76,76),(77,77)]

theorem indexed10_0 : N228IndexedPrefixCertificate.check
    (tableFrame 10) prefixes11 source10_0 indices10_0 = true := by
  decide +kernel

theorem checked10_0 : stepCheck (tableFrame 10) source10_0 prefixes11 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 10) prefixes11 source10_0
    indices10_0 indexed10_0

def source10_1 : List (List Nat) := [[1,7,12],[1,7,13],[1,7,14],[1,7,15],[1,7,16],[1,7,17],[1,7,18],[1,8,0],[1,8,1],[1,8,2],[1,8,3],[1,8,9],[1,9,2],[1,9,3],[1,9,4],[1,9,5],[1,9,8],[1,9,9],[1,9,10],[1,9,11],[1,9,12],[1,9,13],[1,9,14],[1,9,15],[1,9,16],[1,9,17],[1,9,18],[1,10,0],[1,10,1],[1,10,2],[1,10,3],[1,10,9]]

def indices10_1 : List (Nat × Nat) := [(78,78),(79,79),(80,80),(81,81),(82,82),(83,83),(84,84),(86,86),(87,87),(88,88),(89,89),(95,96),(100,100),(101,101),(102,102),(103,103),(106,106),(107,117),(108,108),(109,109),(110,110),(111,111),(112,112),(113,113),(114,114),(115,115),(116,116),(7,7),(8,8),(9,9),(10,10),(6,7)]

theorem indexed10_1 : N228IndexedPrefixCertificate.check
    (tableFrame 10) prefixes11 source10_1 indices10_1 = true := by
  decide +kernel

theorem checked10_1 : stepCheck (tableFrame 10) source10_1 prefixes11 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 10) prefixes11 source10_1
    indices10_1 indexed10_1

def source10_2 : List (List Nat) := [[1,11,6],[1,11,7],[1,11,8],[1,11,9],[1,11,10],[1,11,11],[1,11,12],[1,11,13],[1,11,14],[1,11,15],[1,11,16],[1,11,17],[1,11,18],[1,12,0],[1,12,1],[1,12,2],[1,12,3],[1,12,4],[1,12,5],[1,12,6],[1,12,7],[1,12,9],[1,13,6],[1,13,7],[1,13,8],[1,13,9],[1,13,10],[1,13,11],[1,13,12],[1,13,13],[1,13,14],[1,13,15]]

def indices10_2 : List (Nat × Nat) := [(23,23),(24,24),(25,25),(16,17),(18,18),(19,19),(20,20),(21,21),(22,22),(23,23),(24,24),(25,25),(26,26),(28,28),(29,29),(30,30),(31,31),(32,32),(33,33),(34,34),(35,35),(27,28),(45,45),(46,46),(47,47),(38,39),(40,40),(41,41),(42,42),(43,43),(44,44),(45,45)]

theorem indexed10_2 : N228IndexedPrefixCertificate.check
    (tableFrame 10) prefixes11 source10_2 indices10_2 = true := by
  decide +kernel

theorem checked10_2 : stepCheck (tableFrame 10) source10_2 prefixes11 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 10) prefixes11 source10_2
    indices10_2 indexed10_2

def source10_3 : List (List Nat) := [[1,13,16],[1,13,17],[1,13,18],[1,14,0],[1,14,1],[1,14,2],[1,14,3],[1,14,4],[1,14,5],[1,14,6],[1,14,7],[1,14,9],[1,15,8],[1,15,9],[1,15,10],[1,15,11],[1,15,12],[1,15,13],[1,15,14],[1,15,15],[1,15,16],[1,15,17],[1,15,18],[1,16,0],[1,16,1],[1,16,2],[1,16,3],[1,16,4],[1,16,5],[1,16,6],[1,16,7],[1,16,8]]

def indices10_3 : List (Nat × Nat) := [(46,46),(47,47),(48,48),(51,51),(52,52),(53,53),(54,54),(55,55),(56,56),(57,57),(58,58),(50,51),(71,71),(62,63),(64,64),(65,65),(66,66),(67,67),(68,68),(69,69),(70,70),(71,71),(72,72),(75,75),(76,76),(77,77),(78,78),(79,79),(80,80),(81,81),(82,82),(83,83)]

theorem indexed10_3 : N228IndexedPrefixCertificate.check
    (tableFrame 10) prefixes11 source10_3 indices10_3 = true := by
  decide +kernel

theorem checked10_3 : stepCheck (tableFrame 10) source10_3 prefixes11 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 10) prefixes11 source10_3
    indices10_3 indexed10_3

def source10_4 : List (List Nat) := [[1,16,9],[1,16,10],[1,16,11],[1,17,10],[1,17,11],[1,17,12],[1,17,13],[1,17,14],[1,17,15],[1,17,16],[1,17,17],[1,17,18],[1,18,0],[1,18,1],[1,18,2],[1,18,3],[1,18,4],[1,18,5],[1,18,6],[1,18,7],[1,18,8],[1,18,9],[1,18,10],[1,18,11],[2,0,0],[2,0,1],[2,0,2],[2,0,3],[2,0,4],[2,0,5],[2,0,6],[2,0,7]]

def indices10_4 : List (Nat × Nat) := [(74,75),(76,76),(77,77),(87,87),(88,88),(89,89),(90,90),(91,91),(92,92),(93,93),(94,94),(95,95),(98,98),(99,99),(100,100),(101,101),(102,102),(103,103),(104,104),(105,105),(106,106),(97,98),(99,99),(100,100),(120,120),(121,121),(122,122),(123,123),(124,124),(125,125),(126,126),(127,127)]

theorem indexed10_4 : N228IndexedPrefixCertificate.check
    (tableFrame 10) prefixes11 source10_4 indices10_4 = true := by
  decide +kernel

theorem checked10_4 : stepCheck (tableFrame 10) source10_4 prefixes11 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 10) prefixes11 source10_4
    indices10_4 indexed10_4

def source10_5 : List (List Nat) := [[2,0,8],[2,0,9],[2,0,10],[2,0,11],[2,0,12],[2,0,13],[2,0,14],[2,1,9],[2,1,15],[2,1,16],[2,1,17],[2,1,18],[2,2,0],[2,2,1],[2,2,2],[2,2,3],[2,2,4],[2,2,5],[2,2,6],[2,2,7],[2,2,8],[2,2,9],[2,2,10],[2,2,11],[2,2,12],[2,2,13],[2,2,14],[2,2,15],[2,2,16],[2,2,17],[2,2,18],[2,3,9]]

def indices10_5 : List (Nat × Nat) := [(128,128),(129,130),(121,121),(122,122),(123,123),(124,124),(125,125),(134,135),(131,131),(132,132),(133,133),(134,134),(136,136),(137,137),(138,138),(139,139),(140,140),(141,141),(142,142),(143,143),(144,144),(145,146),(137,137),(138,138),(139,139),(140,140),(141,141),(142,142),(143,143),(144,144),(145,145),(148,149)]

theorem indexed10_5 : N228IndexedPrefixCertificate.check
    (tableFrame 10) prefixes11 source10_5 indices10_5 = true := by
  decide +kernel

theorem checked10_5 : stepCheck (tableFrame 10) source10_5 prefixes11 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 10) prefixes11 source10_5
    indices10_5 indexed10_5

def source10_6 : List (List Nat) := [[2,3,17],[2,3,18],[2,4,0],[2,4,1],[2,4,2],[2,4,3],[2,4,4],[2,4,5],[2,4,6],[2,4,7],[2,4,8],[2,4,9],[2,4,10],[2,4,11],[2,4,12],[2,4,13],[2,4,14],[2,4,15],[2,4,16],[2,4,17],[2,4,18],[2,5,1],[2,5,2],[2,5,3],[2,5,4],[2,5,5],[2,5,6],[2,5,7],[2,5,8],[2,5,9],[2,5,10],[2,5,11]]

def indices10_6 : List (Nat × Nat) := [(147,147),(148,148),(150,150),(151,151),(152,152),(153,153),(154,154),(155,155),(156,156),(157,157),(158,158),(159,160),(151,151),(152,152),(153,153),(154,154),(155,155),(156,156),(157,157),(158,158),(159,159),(161,161),(162,162),(163,163),(164,164),(165,165),(166,166),(167,167),(168,168),(169,170),(161,161),(162,162)]

theorem indexed10_6 : N228IndexedPrefixCertificate.check
    (tableFrame 10) prefixes11 source10_6 indices10_6 = true := by
  decide +kernel

theorem checked10_6 : stepCheck (tableFrame 10) source10_6 prefixes11 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 10) prefixes11 source10_6
    indices10_6 indexed10_6

def source10_7 : List (List Nat) := [[2,5,12],[2,5,13],[2,5,14],[2,5,15],[2,5,16],[2,5,17],[2,5,18],[2,6,0],[3,7,0],[3,7,1],[3,7,2],[3,7,3],[3,7,4],[3,7,5],[3,7,6],[3,7,7],[3,7,18],[3,8,0],[3,8,1],[3,8,9],[3,10,0],[3,10,1],[3,10,2],[3,10,3],[3,11,4],[3,11,5],[3,11,6],[3,11,7],[3,11,8],[3,11,9],[3,11,10],[3,11,11]]

def indices10_7 : List (Nat × Nat) := [(163,163),(164,164),(165,165),(166,166),(167,167),(168,168),(169,169),(172,172),(245,245),(246,246),(247,247),(248,248),(249,249),(250,250),(251,251),(252,252),(254,254),(255,255),(256,256),(257,258),(197,197),(198,198),(199,199),(200,200),(213,213),(214,214),(215,215),(216,216),(217,217),(208,209),(210,210),(211,211)]

theorem indexed10_7 : N228IndexedPrefixCertificate.check
    (tableFrame 10) prefixes11 source10_7 indices10_7 = true := by
  decide +kernel

theorem checked10_7 : stepCheck (tableFrame 10) source10_7 prefixes11 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 10) prefixes11 source10_7
    indices10_7 indexed10_7

def source10_8 : List (List Nat) := [[3,11,12],[3,11,13],[3,11,14],[3,11,15],[3,11,16],[3,11,17],[3,15,10],[3,15,11],[3,15,12],[3,15,13],[3,15,14],[3,15,15],[3,16,6],[3,16,7],[3,16,8],[3,16,9],[4,2,13],[4,2,14],[4,2,15],[4,2,16],[4,3,9],[4,3,17],[4,3,18],[4,4,0],[4,4,1],[4,4,2],[4,4,3],[4,4,4],[4,4,5],[4,4,6],[4,4,7],[4,4,8]]

def indices10_8 : List (Nat × Nat) := [(212,212),(213,213),(214,214),(215,215),(216,216),(217,217),(234,234),(235,235),(236,236),(237,237),(238,238),(239,239),(251,251),(252,252),(253,253),(244,245),(259,259),(260,260),(261,261),(262,262),(264,265),(263,263),(264,264),(266,266),(267,267),(268,268),(269,269),(270,270),(271,271),(272,272),(273,273),(274,274)]

theorem indexed10_8 : N228IndexedPrefixCertificate.check
    (tableFrame 10) prefixes11 source10_8 indices10_8 = true := by
  decide +kernel

theorem checked10_8 : stepCheck (tableFrame 10) source10_8 prefixes11 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 10) prefixes11 source10_8
    indices10_8 indexed10_8

def source10_9 : List (List Nat) := [[4,4,9],[4,4,10],[10,5,9],[10,5,11],[10,5,12],[10,5,13],[10,5,14],[10,5,15],[10,5,16],[10,5,17],[10,5,18],[10,6,0],[10,6,1],[10,6,2],[10,6,3],[10,6,4],[10,6,5],[10,6,6],[10,6,7],[10,6,8],[10,6,9],[10,6,10],[10,6,11],[10,6,12],[10,7,13],[10,7,14],[10,7,15],[10,7,16],[10,7,17],[10,7,18],[10,9,9],[10,9,15]]

def indices10_9 : List (Nat × Nat) := [(275,276),(267,267),(60,61),(53,53),(54,54),(55,55),(56,56),(57,57),(58,58),(59,59),(60,60),(63,63),(64,64),(65,65),(66,66),(67,67),(68,68),(69,69),(70,70),(71,71),(72,73),(64,64),(65,65),(66,66),(79,79),(80,80),(81,81),(82,82),(83,83),(84,84),(0,1),(2,2)]

theorem indexed10_9 : N228IndexedPrefixCertificate.check
    (tableFrame 10) prefixes11 source10_9 indices10_9 = true := by
  decide +kernel

theorem checked10_9 : stepCheck (tableFrame 10) source10_9 prefixes11 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 10) prefixes11 source10_9
    indices10_9 indexed10_9

def source10_10 : List (List Nat) := [[10,9,16],[10,9,17],[10,9,18],[10,10,0],[10,10,1],[10,10,2],[10,10,3],[10,10,4],[10,10,5],[10,10,6],[10,10,7],[10,10,8],[10,10,9],[10,10,10],[10,10,11],[10,10,12],[10,10,13],[10,10,14],[10,10,15],[10,10,16],[10,11,9],[10,11,17],[10,11,18],[10,12,0],[10,12,9],[10,12,10],[10,12,11],[10,12,12],[10,12,13],[10,12,14],[10,12,15],[10,12,16]]

def indices10_10 : List (Nat × Nat) := [(3,3),(4,4),(5,5),(7,7),(8,8),(9,9),(10,10),(11,11),(12,12),(13,13),(14,14),(15,15),(6,7),(8,8),(9,9),(10,10),(11,11),(12,12),(13,13),(14,14),(16,17),(25,25),(26,26),(28,28),(27,28),(29,29),(30,30),(31,31),(32,32),(33,33),(34,34),(35,35)]

theorem indexed10_10 : N228IndexedPrefixCertificate.check
    (tableFrame 10) prefixes11 source10_10 indices10_10 = true := by
  decide +kernel

theorem checked10_10 : stepCheck (tableFrame 10) source10_10 prefixes11 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 10) prefixes11 source10_10
    indices10_10 indexed10_10

def source10_11 : List (List Nat) := [[10,12,17],[10,12,18],[10,13,1],[10,13,2],[10,13,3],[10,13,4],[10,13,5],[10,13,6],[10,13,7],[10,13,8],[10,13,9],[10,13,10],[10,13,11],[10,13,12],[10,13,13],[10,13,14],[10,13,15],[10,13,16],[10,13,17],[10,13,18],[10,14,0],[11,9,5],[11,9,6],[11,15,0],[11,15,1],[11,15,2],[11,15,3],[11,15,4],[11,15,5],[11,15,6],[11,15,7],[11,15,8]]

def indices10_11 : List (Nat × Nat) := [(36,36),(37,37),(40,40),(41,41),(42,42),(43,43),(44,44),(45,45),(46,46),(47,47),(38,39),(40,40),(41,41),(42,42),(43,43),(44,44),(45,45),(46,46),(47,47),(48,48),(51,51),(118,118),(119,119),(172,172),(173,173),(174,174),(175,175),(176,176),(177,177),(178,178),(179,179),(180,180)]

theorem indexed10_11 : N228IndexedPrefixCertificate.check
    (tableFrame 10) prefixes11 source10_11 indices10_11 = true := by
  decide +kernel

theorem checked10_11 : stepCheck (tableFrame 10) source10_11 prefixes11 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 10) prefixes11 source10_11
    indices10_11 indexed10_11

def source10_12 : List (List Nat) := [[11,15,9],[11,15,10],[11,15,11],[11,15,12],[11,15,13],[11,17,0],[11,17,1],[11,17,2],[11,17,3],[11,17,4],[11,17,5],[11,17,6],[11,17,7],[11,17,8],[11,17,9],[11,17,10],[11,17,11],[11,17,12],[11,17,13],[11,17,14],[11,17,15],[11,17,16],[11,17,17],[11,17,18],[11,18,0],[11,18,1],[11,18,2],[11,18,3],[11,18,9],[12,1,5],[12,1,6],[12,1,7]]

def indices10_12 : List (Nat × Nat) := [(171,172),(173,173),(174,174),(175,175),(176,176),(182,182),(183,183),(184,184),(185,185),(186,186),(187,187),(188,188),(189,189),(190,190),(181,182),(183,183),(184,184),(185,185),(186,186),(187,187),(188,188),(189,189),(190,190),(191,191),(193,193),(194,194),(195,195),(196,196),(192,193),(202,202),(203,203),(204,204)]

theorem indexed10_12 : N228IndexedPrefixCertificate.check
    (tableFrame 10) prefixes11 source10_12 indices10_12 = true := by
  decide +kernel

theorem checked10_12 : stepCheck (tableFrame 10) source10_12 prefixes11 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 10) prefixes11 source10_12
    indices10_12 indexed10_12

def source10_13 : List (List Nat) := [[12,1,8],[12,1,9],[12,1,10],[12,1,11],[12,1,12],[12,1,13],[12,1,14],[12,1,15],[12,1,16],[12,1,17],[12,1,18],[12,2,0],[12,2,1],[12,2,2],[12,2,3],[12,2,4],[12,2,5],[12,2,6],[12,6,3],[12,6,4],[12,6,5],[12,6,6],[12,6,7],[12,6,8],[12,6,9],[12,6,10],[12,10,13],[12,10,14],[12,10,15],[12,10,16],[12,11,9],[12,11,17]]

def indices10_13 : List (Nat × Nat) := [(205,205),(206,207),(198,198),(199,199),(200,200),(201,201),(202,202),(203,203),(204,204),(205,205),(206,206),(209,209),(210,210),(211,211),(212,212),(213,213),(214,214),(215,215),(236,236),(237,237),(238,238),(239,239),(240,240),(241,241),(242,243),(234,234),(201,201),(202,202),(203,203),(204,204),(208,209),(217,217)]

theorem indexed10_13 : N228IndexedPrefixCertificate.check
    (tableFrame 10) prefixes11 source10_13 indices10_13 = true := by
  decide +kernel

theorem checked10_13 : stepCheck (tableFrame 10) source10_13 prefixes11 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 10) prefixes11 source10_13
    indices10_13 indexed10_13

def source10_14 : List (List Nat) := [[12,11,18],[12,12,0],[12,12,1],[12,12,2],[12,12,3],[12,12,4],[12,12,5],[12,12,6],[12,12,7],[12,12,8],[12,12,9],[12,12,10],[12,12,11],[12,12,12],[12,12,13],[12,12,14],[12,12,15],[12,12,16],[12,12,17],[12,12,18],[12,14,17],[12,14,18],[12,15,9],[12,15,11],[12,15,12],[12,15,13],[12,15,14],[12,15,15],[12,15,16],[12,15,17],[12,15,18],[12,16,0]]

def indices10_14 : List (Nat × Nat) := [(218,218),(220,220),(221,221),(222,222),(223,223),(224,224),(225,225),(226,226),(227,227),(228,228),(219,220),(221,221),(222,222),(223,223),(224,224),(225,225),(226,226),(227,227),(228,228),(229,229),(230,230),(231,231),(232,233),(235,235),(236,236),(237,237),(238,238),(239,239),(240,240),(241,241),(242,242),(245,245)]

theorem indexed10_14 : N228IndexedPrefixCertificate.check
    (tableFrame 10) prefixes11 source10_14 indices10_14 = true := by
  decide +kernel

theorem checked10_14 : stepCheck (tableFrame 10) source10_14 prefixes11 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 10) prefixes11 source10_14
    indices10_14 indexed10_14

def source10_15 : List (List Nat) := [[14,10,7],[14,10,8],[14,10,9],[14,10,10],[14,10,11],[14,10,12],[14,11,13],[14,11,14],[14,11,15],[14,11,16],[14,11,17],[14,11,18],[14,13,9],[14,13,15],[14,13,16],[14,13,17],[14,13,18],[14,14,0],[14,14,1],[14,14,2],[14,14,3],[14,14,4],[14,14,5],[14,14,6],[14,14,7],[14,14,8],[14,14,9],[14,14,10],[14,14,11],[14,14,12],[14,14,13],[14,14,14]]

def indices10_15 : List (Nat × Nat) := [(282,282),(283,283),(277,278),(279,279),(280,280),(281,281),(284,284),(285,285),(286,286),(287,287),(288,288),(289,289),(290,291),(292,292),(293,293),(294,294),(295,295),(297,297),(298,298),(299,299),(300,300),(301,301),(302,302),(303,303),(304,304),(305,305),(296,297),(298,298),(299,299),(300,300),(301,301),(302,302)]

theorem indexed10_15 : N228IndexedPrefixCertificate.check
    (tableFrame 10) prefixes11 source10_15 indices10_15 = true := by
  decide +kernel

theorem checked10_15 : stepCheck (tableFrame 10) source10_15 prefixes11 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 10) prefixes11 source10_15
    indices10_15 indexed10_15

def source10_16 : List (List Nat) := [[14,14,15],[14,14,16],[14,15,9],[14,15,17],[14,15,18],[14,16,0],[14,16,1],[14,16,2],[14,16,3],[14,16,4],[14,16,5],[14,16,6],[14,16,13],[14,16,14],[14,16,15],[14,16,16],[14,16,17],[14,16,18],[14,17,1],[14,17,2],[14,17,3],[14,17,4],[14,17,5],[14,17,6],[14,17,7],[14,17,8],[14,17,9],[14,17,10],[14,17,11],[14,17,12],[14,17,13],[14,17,14]]

def indices10_16 : List (Nat × Nat) := [(303,303),(304,304),(306,307),(308,308),(309,309),(310,310),(311,311),(312,312),(313,313),(314,314),(315,315),(316,316),(314,314),(315,315),(316,316),(317,317),(318,318),(319,319),(322,322),(323,323),(324,324),(325,325),(326,326),(327,327),(328,328),(329,329),(320,321),(322,322),(323,323),(324,324),(325,325),(326,326)]

theorem indexed10_16 : N228IndexedPrefixCertificate.check
    (tableFrame 10) prefixes11 source10_16 indices10_16 = true := by
  decide +kernel

theorem checked10_16 : stepCheck (tableFrame 10) source10_16 prefixes11 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 10) prefixes11 source10_16
    indices10_16 indexed10_16

def source10_17 : List (List Nat) := [[14,17,15],[14,17,16],[14,17,17],[14,17,18],[14,18,0]]

def indices10_17 : List (Nat × Nat) := [(327,327),(328,328),(329,329),(330,330),(331,331)]

theorem indexed10_17 : N228IndexedPrefixCertificate.check
    (tableFrame 10) prefixes11 source10_17 indices10_17 = true := by
  decide +kernel

theorem checked10_17 : stepCheck (tableFrame 10) source10_17 prefixes11 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 10) prefixes11 source10_17
    indices10_17 indexed10_17

theorem check10 : stepCheck (tableFrame 10) prefixes10 prefixes11 = true := by
  have hs : prefixes10 = source10_0 ++ source10_1 ++ source10_2 ++ source10_3 ++ source10_4 ++ source10_5 ++ source10_6 ++ source10_7 ++ source10_8 ++ source10_9 ++ source10_10 ++ source10_11 ++ source10_12 ++ source10_13 ++ source10_14 ++ source10_15 ++ source10_16 ++ source10_17 := rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (checked10_0) checked10_1) checked10_2) checked10_3) checked10_4) checked10_5) checked10_6) checked10_7) checked10_8) checked10_9) checked10_10) checked10_11) checked10_12) checked10_13) checked10_14) checked10_15) checked10_16) checked10_17

theorem step10 (Q Z : List Nat) (hE : Accept (tableFrame 10) Q Z)
    (hp : HasPrefix prefixes10 Q) : HasPrefix prefixes11 Z :=
  transfer (tableFrame 10) prefixes10 prefixes11 Q Z (by decide)
    (by decide) (by decide) check10 hp hE

#print axioms step10
end N228RootPrefix173Third

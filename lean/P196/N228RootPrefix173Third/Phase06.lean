import P196.N228RootPrefix173Third.Data

namespace N228RootPrefix173Third
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source6_0 : List (List Nat) := [[6,1,18,3],[6,1,18,4],[6,1,18,5],[6,1,18,6],[6,1,18,7],[6,1,18,8],[6,1,18,9],[6,1,18,10],[6,1,18,11],[6,1,18,12],[6,1,18,13],[6,1,18,14],[6,1,18,15],[6,1,18,16],[6,1,18,17],[6,1,18,18],[6,2,3,2],[6,2,3,3],[6,2,3,4],[6,2,3,5],[6,2,3,6],[6,2,3,7],[6,2,3,8],[6,2,3,9],[6,2,3,10],[6,2,3,11],[6,2,3,12],[6,2,3,13],[6,2,3,14],[6,2,3,15],[6,2,3,16],[6,2,3,17]]

def indices6_0 : List (Nat × Nat) := [(4,4),(5,5),(6,6),(7,7),(8,8),(9,9),(0,1),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(9,9),(10,10),(23,23),(24,24),(25,25),(26,26),(27,27),(28,28),(29,29),(30,31),(22,22),(23,23),(24,24),(25,25),(26,26),(27,27),(28,28),(29,29)]

theorem indexed6_0 : N228IndexedPrefixCertificate.check
    (tableFrame 6) prefixes7 source6_0 indices6_0 = true := by
  decide +kernel

theorem checked6_0 : stepCheck (tableFrame 6) source6_0 prefixes7 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 6) prefixes7 source6_0
    indices6_0 indexed6_0

def source6_1 : List (List Nat) := [[6,2,3,18],[6,2,4,0],[6,2,4,1],[6,2,4,2],[6,2,4,3],[6,2,4,9],[6,2,5,4],[6,2,5,5],[6,2,5,6],[6,2,5,7],[6,2,5,8],[6,2,5,9],[6,2,5,10],[6,2,5,11],[6,2,5,12],[6,2,5,13],[6,2,7,6],[6,2,7,7],[6,2,7,8],[6,2,7,9],[6,2,7,10],[6,2,7,11],[6,2,7,12],[6,2,7,13],[6,2,7,14],[6,2,7,15],[6,2,7,16],[6,2,7,17],[6,2,7,18],[6,2,8,0],[6,2,8,1],[6,2,8,2]]

def indices6_1 : List (Nat × Nat) := [(30,30),(32,32),(33,33),(34,34),(35,35),(41,42),(48,48),(49,49),(50,50),(51,51),(52,52),(53,54),(45,45),(46,46),(47,47),(48,48),(67,67),(68,68),(69,69),(70,71),(62,62),(63,63),(64,64),(65,65),(66,66),(67,67),(68,68),(69,69),(70,70),(72,72),(73,73),(74,74)]

theorem indexed6_1 : N228IndexedPrefixCertificate.check
    (tableFrame 6) prefixes7 source6_1 indices6_1 = true := by
  decide +kernel

theorem checked6_1 : stepCheck (tableFrame 6) source6_1 prefixes7 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 6) prefixes7 source6_1
    indices6_1 indexed6_1

def source6_2 : List (List Nat) := [[6,2,8,3],[6,2,8,4],[6,2,8,5],[6,2,8,9],[6,2,9,3],[6,2,9,4],[6,2,9,5],[6,2,9,6],[6,2,9,7],[6,2,9,8],[6,2,9,9],[6,2,9,10],[6,2,9,11],[6,2,9,12],[6,2,9,13],[6,2,9,14],[6,2,9,15],[6,2,9,16],[6,2,9,17],[6,2,9,18],[6,2,11,10],[6,2,11,11],[6,2,11,12],[6,2,11,13],[6,2,11,14],[6,2,11,15],[6,2,11,16],[6,2,11,17],[6,2,11,18],[6,2,12,0],[6,2,12,1],[6,2,12,2]]

def indices6_2 : List (Nat × Nat) := [(75,75),(76,76),(77,77),(80,81),(86,86),(87,87),(88,88),(89,89),(90,90),(91,91),(92,102),(93,93),(94,94),(95,95),(96,96),(97,97),(98,98),(99,99),(100,100),(101,101),(11,11),(12,12),(13,13),(14,14),(15,15),(16,16),(17,17),(18,18),(19,19),(21,21),(22,22),(23,23)]

theorem indexed6_2 : N228IndexedPrefixCertificate.check
    (tableFrame 6) prefixes7 source6_2 indices6_2 = true := by
  decide +kernel

theorem checked6_2 : stepCheck (tableFrame 6) source6_2 prefixes7 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 6) prefixes7 source6_2
    indices6_2 indexed6_2

def source6_3 : List (List Nat) := [[6,2,12,3],[6,2,12,4],[6,2,12,5],[6,2,12,6],[6,2,12,7],[6,2,12,8],[6,2,12,9],[6,2,12,10],[6,2,12,11],[6,2,13,12],[6,2,13,13],[6,2,13,14],[6,2,13,15],[6,2,13,16],[6,2,13,17],[6,2,13,18],[6,2,14,0],[6,2,14,1],[6,2,14,2],[6,2,14,3],[6,2,14,4],[6,2,14,5],[6,2,14,6],[6,2,14,7],[6,2,14,8],[6,2,14,9],[6,2,15,14],[6,2,15,15],[6,2,15,16],[6,2,15,17],[6,2,15,18],[6,2,16,0]]

def indices6_3 : List (Nat × Nat) := [(24,24),(25,25),(26,26),(27,27),(28,28),(29,29),(20,21),(22,22),(23,23),(35,35),(36,36),(37,37),(38,38),(39,39),(40,40),(41,41),(44,44),(45,45),(46,46),(47,47),(48,48),(49,49),(50,50),(51,51),(52,52),(43,44),(55,55),(56,56),(57,57),(58,58),(59,59),(61,61)]

theorem indexed6_3 : N228IndexedPrefixCertificate.check
    (tableFrame 6) prefixes7 source6_3 indices6_3 = true := by
  decide +kernel

theorem checked6_3 : stepCheck (tableFrame 6) source6_3 prefixes7 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 6) prefixes7 source6_3
    indices6_3 indexed6_3

def source6_4 : List (List Nat) := [[6,2,16,1],[6,2,16,2],[6,2,16,3],[6,2,16,4],[6,2,16,5],[6,2,16,6],[6,2,16,7],[6,2,16,8],[6,2,16,9],[6,2,16,10],[6,2,16,11],[6,2,16,12],[6,2,16,13],[6,2,16,14],[6,2,16,15],[6,2,17,16],[6,2,17,17],[6,2,17,18],[6,2,18,0],[6,2,18,1],[6,2,18,2],[6,2,18,3],[6,2,18,4],[6,2,18,5],[6,2,18,6],[6,2,18,7],[6,2,18,8],[6,2,18,9],[6,3,0,0],[7,4,0,0],[7,4,0,1],[7,4,0,2]]

def indices6_4 : List (Nat × Nat) := [(62,62),(63,63),(64,64),(65,65),(66,66),(67,67),(68,68),(69,69),(60,61),(62,62),(63,63),(64,64),(65,65),(66,66),(67,67),(78,78),(79,79),(80,80),(83,83),(84,84),(85,85),(86,86),(87,87),(88,88),(89,89),(90,90),(91,91),(82,83),(103,103),(104,104),(105,105),(106,106)]

theorem indexed6_4 : N228IndexedPrefixCertificate.check
    (tableFrame 6) prefixes7 source6_4 indices6_4 = true := by
  decide +kernel

theorem checked6_4 : stepCheck (tableFrame 6) source6_4 prefixes7 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 6) prefixes7 source6_4
    indices6_4 indexed6_4

def source6_5 : List (List Nat) := [[7,4,0,3],[7,4,0,4],[7,4,0,5],[7,4,0,6],[7,4,0,7],[7,4,0,8],[7,4,0,9],[7,4,0,10],[7,4,0,11],[7,4,0,12],[7,4,0,13],[7,4,0,14],[7,4,0,15],[7,4,0,16],[7,4,0,17],[7,4,0,18],[7,4,1,0],[7,4,1,1],[7,4,1,9],[7,4,2,10],[7,4,2,11],[7,4,2,12],[7,4,2,13],[7,4,2,14],[7,4,2,15],[7,4,2,16],[7,4,2,17],[7,4,2,18],[7,4,3,0],[7,4,3,1],[7,4,3,2],[7,4,3,3]]

def indices6_5 : List (Nat × Nat) := [(107,107),(108,108),(109,109),(110,110),(111,111),(112,112),(113,114),(105,105),(106,106),(107,107),(108,108),(109,109),(110,110),(111,111),(112,112),(113,113),(115,115),(116,116),(117,118),(121,121),(122,122),(123,123),(124,124),(125,125),(126,126),(127,127),(128,128),(129,129),(130,130),(131,131),(132,132),(133,133)]

theorem indexed6_5 : N228IndexedPrefixCertificate.check
    (tableFrame 6) prefixes7 source6_5 indices6_5 = true := by
  decide +kernel

theorem checked6_5 : stepCheck (tableFrame 6) source6_5 prefixes7 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 6) prefixes7 source6_5
    indices6_5 indexed6_5

def source6_6 : List (List Nat) := [[7,4,3,9],[7,4,4,4],[7,4,4,5],[7,4,4,6],[7,4,4,7],[7,4,4,8],[7,4,4,9],[7,4,4,10],[7,4,4,11],[7,4,4,12],[7,4,4,13],[7,4,4,14],[7,4,4,15],[7,4,4,16],[7,4,4,17],[7,4,4,18],[7,4,5,0],[7,4,5,1],[7,4,5,2],[7,4,5,3],[7,4,5,4],[7,4,5,5],[7,4,5,9],[7,4,9,0],[7,4,9,1],[7,4,9,2],[7,4,9,3],[7,4,11,6],[7,4,11,7],[7,4,11,8],[7,4,11,9],[7,4,11,10]]

def indices6_6 : List (Nat × Nat) := [(139,140),(146,146),(147,147),(148,148),(149,149),(150,150),(151,152),(143,143),(144,144),(145,145),(146,146),(147,147),(148,148),(149,149),(150,150),(151,151),(153,153),(154,154),(155,155),(156,156),(157,157),(158,158),(159,160),(167,167),(168,168),(169,169),(170,170),(126,126),(127,127),(128,128),(119,120),(121,121)]

theorem indexed6_6 : N228IndexedPrefixCertificate.check
    (tableFrame 6) prefixes7 source6_6 indices6_6 = true := by
  decide +kernel

theorem checked6_6 : stepCheck (tableFrame 6) source6_6 prefixes7 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 6) prefixes7 source6_6
    indices6_6 indexed6_6

def source6_7 : List (List Nat) := [[7,4,11,11],[7,4,12,12],[7,4,12,13],[7,4,12,14],[7,4,12,15],[7,4,12,16],[7,4,12,17],[7,4,12,18],[7,4,13,0],[7,4,13,1],[7,4,13,2],[7,4,13,3],[7,4,13,4],[7,4,13,5],[7,4,13,6],[7,4,13,7],[7,4,13,8],[7,4,13,9],[7,4,13,10],[7,4,13,11],[7,4,13,12],[7,4,13,13],[7,4,15,12],[7,4,15,13],[7,4,15,14],[7,4,15,15],[7,4,16,16],[7,4,16,17],[7,6,4,0],[7,6,4,1],[7,6,4,2],[7,6,4,3]]

def indices6_7 : List (Nat × Nat) := [(122,122),(133,133),(134,134),(135,135),(136,136),(137,137),(138,138),(139,139),(142,142),(143,143),(144,144),(145,145),(146,146),(147,147),(148,148),(149,149),(150,150),(141,142),(143,143),(144,144),(145,145),(146,146),(161,161),(162,162),(163,163),(164,164),(165,165),(166,166),(203,203),(204,204),(205,205),(206,206)]

theorem indexed6_7 : N228IndexedPrefixCertificate.check
    (tableFrame 6) prefixes7 source6_7 indices6_7 = true := by
  decide +kernel

theorem checked6_7 : stepCheck (tableFrame 6) source6_7 prefixes7 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 6) prefixes7 source6_7
    indices6_7 indexed6_7

def source6_8 : List (List Nat) := [[7,6,4,4],[7,6,4,5],[7,6,7,2],[7,6,7,3],[7,6,8,4],[7,6,8,5],[7,6,8,6],[7,6,8,7],[7,6,8,8],[7,6,8,9],[7,6,8,10],[7,6,8,11],[7,6,8,12],[7,6,8,13],[7,6,10,6],[7,6,10,7],[7,6,10,8],[7,6,10,9],[7,6,10,10],[7,6,10,11],[7,6,10,12],[7,6,10,13],[7,6,10,14],[7,6,10,15],[7,6,10,16],[7,6,10,17],[7,6,10,18],[7,6,11,0],[7,6,11,1],[7,6,11,2],[7,6,11,3],[7,6,11,4]]

def indices6_8 : List (Nat × Nat) := [(207,207),(208,208),(211,211),(212,212),(224,224),(225,225),(226,226),(227,227),(228,228),(229,230),(221,221),(222,222),(223,223),(224,224),(178,178),(179,179),(180,180),(171,172),(173,173),(174,174),(175,175),(176,176),(177,177),(178,178),(179,179),(180,180),(181,181),(183,183),(184,184),(185,185),(186,186),(187,187)]

theorem indexed6_8 : N228IndexedPrefixCertificate.check
    (tableFrame 6) prefixes7 source6_8 indices6_8 = true := by
  decide +kernel

theorem checked6_8 : stepCheck (tableFrame 6) source6_8 prefixes7 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 6) prefixes7 source6_8
    indices6_8 indexed6_8

def source6_9 : List (List Nat) := [[7,6,11,5],[7,6,11,6],[7,6,11,7],[7,6,11,9],[7,6,12,8],[7,6,12,9],[7,6,12,10],[7,6,12,11],[7,6,12,12],[7,6,12,13],[7,6,12,14],[7,6,12,15],[7,6,12,16],[7,6,12,17],[7,6,12,18],[7,6,13,0],[7,6,13,1],[7,6,13,9],[7,6,15,10],[7,6,15,11],[7,6,16,12],[7,6,16,13],[7,6,16,14],[7,6,16,15],[7,6,16,16],[7,6,16,17],[7,6,16,18],[7,6,17,0],[7,6,17,1],[7,6,17,2],[7,6,17,3],[7,6,17,4]]

def indices6_9 : List (Nat × Nat) := [(188,188),(189,189),(190,190),(182,183),(200,200),(191,192),(193,193),(194,194),(195,195),(196,196),(197,197),(198,198),(199,199),(200,200),(201,201),(203,203),(204,204),(202,203),(209,209),(210,210),(212,212),(213,213),(214,214),(215,215),(216,216),(217,217),(218,218),(220,220),(221,221),(222,222),(223,223),(224,224)]

theorem indexed6_9 : N228IndexedPrefixCertificate.check
    (tableFrame 6) prefixes7 source6_9 indices6_9 = true := by
  decide +kernel

theorem checked6_9 : stepCheck (tableFrame 6) source6_9 prefixes7 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 6) prefixes7 source6_9
    indices6_9 indexed6_9

def source6_10 : List (List Nat) := [[7,6,17,5],[7,6,17,6],[7,6,17,7],[7,6,17,8],[7,6,17,9],[7,6,18,14],[7,6,18,15],[7,6,18,16],[7,6,18,17],[7,6,18,18],[7,7,0,9],[7,7,0,17],[7,7,0,18],[7,7,1,0],[7,7,1,1],[7,7,1,2],[7,7,1,3],[7,7,1,4],[7,7,1,5],[7,7,1,6],[7,7,1,7],[7,7,1,8],[7,7,1,9],[7,7,1,10],[7,7,1,11],[7,7,1,12],[7,7,1,13],[7,7,1,14],[7,7,1,15],[7,7,1,16],[7,7,1,17],[7,7,1,18]]

def indices6_10 : List (Nat × Nat) := [(225,225),(226,226),(227,227),(228,228),(219,220),(231,231),(232,232),(233,233),(234,234),(235,235),(237,238),(236,236),(237,237),(239,239),(240,240),(241,241),(242,242),(243,243),(244,244),(245,245),(246,246),(247,247),(248,249),(240,240),(241,241),(242,242),(243,243),(244,244),(245,245),(246,246),(247,247),(248,248)]

theorem indexed6_10 : N228IndexedPrefixCertificate.check
    (tableFrame 6) prefixes7 source6_10 indices6_10 = true := by
  decide +kernel

theorem checked6_10 : stepCheck (tableFrame 6) source6_10 prefixes7 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 6) prefixes7 source6_10
    indices6_10 indexed6_10

def source6_11 : List (List Nat) := [[7,7,2,1],[7,7,2,2],[7,7,2,3],[7,7,2,4],[7,7,2,5],[7,7,2,6],[7,7,2,7],[7,7,2,8],[7,7,2,9],[7,7,2,10],[7,7,2,11],[7,7,2,12],[7,7,2,13],[7,7,2,14],[7,7,2,15],[7,7,2,16],[7,7,2,17],[7,7,2,18],[7,7,3,0],[7,7,9,0],[7,7,9,1],[7,7,9,2],[7,7,9,3],[7,7,9,4],[7,7,9,5],[7,7,9,6],[7,7,9,7],[7,7,9,8],[7,7,9,9],[7,7,9,10],[7,7,9,11],[7,7,9,12]]

def indices6_11 : List (Nat × Nat) := [(250,250),(251,251),(252,252),(253,253),(254,254),(255,255),(256,256),(257,257),(258,259),(250,250),(251,251),(252,252),(253,253),(254,254),(255,255),(256,256),(257,257),(258,258),(260,260),(261,261),(262,262),(263,263),(264,264),(265,265),(266,266),(267,267),(268,268),(269,269),(270,277),(271,271),(272,272),(273,273)]

theorem indexed6_11 : N228IndexedPrefixCertificate.check
    (tableFrame 6) prefixes7 source6_11 indices6_11 = true := by
  decide +kernel

theorem checked6_11 : stepCheck (tableFrame 6) source6_11 prefixes7 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 6) prefixes7 source6_11
    indices6_11 indexed6_11

def source6_12 : List (List Nat) := [[7,7,9,13],[7,7,9,14],[7,7,9,15],[7,8,4,2],[7,8,4,3],[7,8,4,4],[7,8,4,5],[7,8,4,6],[7,8,4,7],[7,8,4,14],[7,8,4,15],[7,8,4,16],[7,8,4,17],[7,8,4,18],[7,8,5,0],[7,8,5,1],[7,8,5,9],[7,8,6,10],[7,8,6,11],[7,8,6,12],[7,8,6,13],[7,8,6,14],[7,8,6,15],[7,8,6,16],[7,8,6,17],[7,8,6,18],[7,8,7,0],[7,8,7,1],[7,8,7,2],[7,8,7,3],[7,8,7,9],[7,8,8,4]]

def indices6_12 : List (Nat × Nat) := [(274,274),(275,275),(276,276),(298,298),(299,299),(300,300),(301,301),(302,302),(303,303),(301,301),(302,302),(303,303),(304,304),(305,305),(306,306),(307,307),(308,309),(312,312),(313,313),(314,314),(315,315),(316,316),(317,317),(318,318),(319,319),(320,320),(321,321),(322,322),(323,323),(324,324),(325,326),(330,330)]

theorem indexed6_12 : N228IndexedPrefixCertificate.check
    (tableFrame 6) prefixes7 source6_12 indices6_12 = true := by
  decide +kernel

theorem checked6_12 : stepCheck (tableFrame 6) source6_12 prefixes7 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 6) prefixes7 source6_12
    indices6_12 indexed6_12

def source6_13 : List (List Nat) := [[7,8,8,5],[7,8,8,6],[7,8,8,7],[7,8,8,8],[7,8,8,9],[7,8,8,10],[7,8,8,11],[7,8,8,12],[7,8,8,13],[7,8,8,14],[7,8,8,15],[7,8,8,16],[7,8,8,17],[7,8,8,18],[7,8,9,0],[7,8,9,1],[7,8,9,2],[7,8,9,3],[7,8,9,4],[7,8,9,5],[7,8,9,9],[7,8,11,2],[7,8,11,3],[7,8,11,4],[7,8,11,5],[7,8,11,6],[7,8,11,7],[7,8,12,8],[7,8,12,9],[7,8,12,10],[7,8,12,11],[7,8,12,12]]

def indices6_13 : List (Nat × Nat) := [(331,331),(332,332),(333,333),(334,334),(335,336),(327,327),(328,328),(329,329),(330,330),(331,331),(332,332),(333,333),(334,334),(335,335),(337,337),(338,338),(339,339),(340,340),(341,341),(342,342),(343,344),(278,278),(279,279),(280,280),(281,281),(282,282),(283,283),(293,293),(284,285),(286,286),(287,287),(288,288)]

theorem indexed6_13 : N228IndexedPrefixCertificate.check
    (tableFrame 6) prefixes7 source6_13 indices6_13 = true := by
  decide +kernel

theorem checked6_13 : stepCheck (tableFrame 6) source6_13 prefixes7 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 6) prefixes7 source6_13
    indices6_13 indexed6_13

def source6_14 : List (List Nat) := [[7,8,12,13],[7,8,12,14],[7,8,12,15],[7,8,12,16],[7,8,12,17],[7,8,12,18],[7,8,13,0],[7,8,13,1],[7,8,13,2],[7,8,13,3],[7,8,13,4],[7,8,13,5],[7,8,13,6],[7,8,13,7],[7,8,13,8],[7,8,13,9],[7,8,15,6],[7,8,15,7],[7,8,15,8],[7,8,15,9]]

def indices6_14 : List (Nat × Nat) := [(289,289),(290,290),(291,291),(292,292),(293,293),(294,294),(296,296),(297,297),(298,298),(299,299),(300,300),(301,301),(302,302),(303,303),(304,304),(295,296),(317,317),(318,318),(319,319),(310,311)]

theorem indexed6_14 : N228IndexedPrefixCertificate.check
    (tableFrame 6) prefixes7 source6_14 indices6_14 = true := by
  decide +kernel

theorem checked6_14 : stepCheck (tableFrame 6) source6_14 prefixes7 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 6) prefixes7 source6_14
    indices6_14 indexed6_14

theorem check6 : stepCheck (tableFrame 6) prefixes6 prefixes7 = true := by
  have hs : prefixes6 = source6_0 ++ source6_1 ++ source6_2 ++ source6_3 ++ source6_4 ++ source6_5 ++ source6_6 ++ source6_7 ++ source6_8 ++ source6_9 ++ source6_10 ++ source6_11 ++ source6_12 ++ source6_13 ++ source6_14 := rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (checked6_0) checked6_1) checked6_2) checked6_3) checked6_4) checked6_5) checked6_6) checked6_7) checked6_8) checked6_9) checked6_10) checked6_11) checked6_12) checked6_13) checked6_14

theorem step6 (Q Z : List Nat) (hE : Accept (tableFrame 6) Q Z)
    (hp : HasPrefix prefixes6 Q) : HasPrefix prefixes7 Z :=
  transfer (tableFrame 6) prefixes6 prefixes7 Q Z (by decide)
    (by decide) (by decide) check6 hp hE

#print axioms step6
end N228RootPrefix173Third

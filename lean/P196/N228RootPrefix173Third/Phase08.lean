import P196.N228RootPrefix173Third.Data

namespace N228RootPrefix173Third
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source8_0 : List (List Nat) := [[2,9,0],[2,9,1],[2,9,2],[2,9,3],[2,9,4],[2,9,5],[2,9,6],[2,9,7],[2,9,8],[2,9,9],[2,9,10],[2,9,11],[2,9,12],[2,9,13],[2,9,14],[2,9,15],[2,9,16],[2,9,17],[2,9,18],[2,10,0],[2,10,1],[2,10,9],[2,11,2],[2,11,3],[2,11,4],[2,11,5],[2,12,0],[2,12,1],[2,12,2],[2,12,3],[2,13,2],[2,13,3]]

def indices8_0 : List (Nat × Nat) := [(134,134),(135,135),(136,136),(137,137),(138,138),(139,139),(140,140),(141,141),(142,142),(143,153),(144,144),(145,145),(146,146),(147,147),(148,148),(149,149),(150,150),(151,151),(152,152),(44,44),(45,45),(43,44),(57,57),(58,58),(59,59),(60,60),(65,65),(66,66),(67,67),(68,68),(79,79),(80,80)]

theorem indexed8_0 : N228IndexedPrefixCertificate.check
    (tableFrame 8) prefixes9 source8_0 indices8_0 = true := by
  decide +kernel

theorem checked8_0 : stepCheck (tableFrame 8) source8_0 prefixes9 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 8) prefixes9 source8_0
    indices8_0 indexed8_0

def source8_1 : List (List Nat) := [[2,13,4],[2,13,5],[2,13,6],[2,13,7],[2,13,8],[2,13,9],[2,13,10],[2,13,11],[2,13,12],[2,13,13],[2,13,14],[2,13,15],[2,13,16],[2,13,17],[2,13,18],[2,14,0],[2,14,1],[2,14,2],[2,14,3],[2,14,9],[2,15,6],[2,15,7],[2,15,8],[2,15,9],[2,15,10],[2,15,11],[2,15,12],[2,15,13],[2,15,14],[2,15,15],[2,15,16],[2,15,17]]

def indices8_1 : List (Nat × Nat) := [(81,81),(82,82),(83,83),(84,84),(85,85),(76,77),(78,78),(79,79),(80,80),(81,81),(82,82),(83,83),(84,84),(85,85),(86,86),(88,88),(89,89),(90,90),(91,91),(87,88),(106,106),(107,107),(108,108),(99,100),(101,101),(102,102),(103,103),(104,104),(105,105),(106,106),(107,107),(108,108)]

theorem indexed8_1 : N228IndexedPrefixCertificate.check
    (tableFrame 8) prefixes9 source8_1 indices8_1 = true := by
  decide +kernel

theorem checked8_1 : stepCheck (tableFrame 8) source8_1 prefixes9 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 8) prefixes9 source8_1
    indices8_1 indexed8_1

def source8_2 : List (List Nat) := [[2,15,18],[2,16,0],[2,16,1],[2,16,2],[2,16,3],[2,16,4],[2,16,5],[2,16,6],[2,16,7],[2,16,9],[2,17,6],[2,17,7],[2,17,8],[2,17,9],[2,17,10],[2,17,11],[2,17,12],[2,17,13],[2,17,14],[2,17,15],[2,17,16],[2,17,17],[2,17,18],[2,18,0],[2,18,1],[2,18,2],[2,18,3],[2,18,4],[2,18,5],[2,18,6],[2,18,7],[2,18,8]]

def indices8_2 : List (Nat × Nat) := [(109,109),(111,111),(112,112),(113,113),(114,114),(115,115),(116,116),(117,117),(118,118),(110,111),(128,128),(129,129),(130,130),(121,122),(123,123),(124,124),(125,125),(126,126),(127,127),(128,128),(129,129),(130,130),(131,131),(134,134),(135,135),(136,136),(137,137),(138,138),(139,139),(140,140),(141,141),(142,142)]

theorem indexed8_2 : N228IndexedPrefixCertificate.check
    (tableFrame 8) prefixes9 source8_2 indices8_2 = true := by
  decide +kernel

theorem checked8_2 : stepCheck (tableFrame 8) source8_2 prefixes9 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 8) prefixes9 source8_2
    indices8_2 indexed8_2

def source8_3 : List (List Nat) := [[2,18,9],[3,0,0],[3,0,1],[3,0,2],[3,0,9],[3,0,10],[3,0,11],[3,0,12],[3,1,9],[3,2,0],[3,2,1],[3,2,2],[3,2,3],[3,2,4],[3,2,5],[3,2,6],[3,4,9],[3,4,10],[3,4,11],[3,4,12],[3,7,9],[3,8,0],[3,8,1],[3,8,2],[3,8,3],[3,8,4],[3,8,5],[3,8,6],[6,9,5],[6,9,6],[6,9,7],[6,9,8]]

def indices8_3 : List (Nat × Nat) := [(133,134),(154,154),(155,155),(156,156),(158,159),(155,155),(156,156),(157,157),(160,161),(162,162),(163,163),(164,164),(165,165),(166,166),(167,167),(168,168),(172,173),(169,169),(170,170),(171,171),(174,175),(176,176),(177,177),(178,178),(179,179),(180,180),(181,181),(182,182),(210,210),(211,211),(212,212),(213,213)]

theorem indexed8_3 : N228IndexedPrefixCertificate.check
    (tableFrame 8) prefixes9 source8_3 indices8_3 = true := by
  decide +kernel

theorem checked8_3 : stepCheck (tableFrame 8) source8_3 prefixes9 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 8) prefixes9 source8_3
    indices8_3 indexed8_3

def source8_4 : List (List Nat) := [[6,9,9],[6,9,10],[6,9,11],[6,9,12],[6,9,13],[6,9,14],[6,9,15],[6,9,16],[6,9,17],[6,9,18],[6,15,0],[6,15,1],[6,15,2],[6,15,3],[6,15,4],[6,15,5],[6,15,6],[6,15,7],[6,15,8],[6,15,9],[6,15,10],[6,15,11],[6,15,12],[6,15,13],[6,15,14],[6,15,15],[6,15,16],[6,15,17],[6,15,18],[6,16,0],[6,16,1],[6,16,9]]

def indices8_4 : List (Nat × Nat) := [(214,224),(215,215),(216,216),(217,217),(218,218),(219,219),(220,220),(221,221),(222,222),(223,223),(184,184),(185,185),(186,186),(187,187),(188,188),(189,189),(190,190),(191,191),(192,192),(183,184),(185,185),(186,186),(187,187),(188,188),(189,189),(190,190),(191,191),(192,192),(193,193),(195,195),(196,196),(194,195)]

theorem indexed8_4 : N228IndexedPrefixCertificate.check
    (tableFrame 8) prefixes9 source8_4 indices8_4 = true := by
  decide +kernel

theorem checked8_4 : stepCheck (tableFrame 8) source8_4 prefixes9 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 8) prefixes9 source8_4
    indices8_4 indexed8_4

def source8_5 : List (List Nat) := [[6,17,2],[6,17,3],[6,17,4],[6,17,5],[6,17,6],[6,17,7],[6,17,8],[6,17,9],[6,17,10],[6,17,11],[6,17,12],[6,17,13],[6,17,14],[6,17,15],[6,17,16],[6,17,17],[6,17,18],[6,18,9],[7,0,0],[7,0,1],[7,0,2],[7,0,3],[7,0,4],[7,0,5],[7,0,6],[7,1,7],[7,1,8],[7,1,9],[7,1,10],[7,1,11],[7,1,12],[7,1,13]]

def indices8_5 : List (Nat × Nat) := [(200,200),(201,201),(202,202),(203,203),(204,204),(205,205),(206,206),(197,198),(199,199),(200,200),(201,201),(202,202),(203,203),(204,204),(205,205),(206,206),(207,207),(208,209),(225,225),(226,226),(227,227),(228,228),(229,229),(230,230),(231,231),(240,240),(241,241),(242,243),(234,234),(235,235),(236,236),(237,237)]

theorem indexed8_5 : N228IndexedPrefixCertificate.check
    (tableFrame 8) prefixes9 source8_5 indices8_5 = true := by
  decide +kernel

theorem checked8_5 : stepCheck (tableFrame 8) source8_5 prefixes9 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 8) prefixes9 source8_5
    indices8_5 indexed8_5

def source8_6 : List (List Nat) := [[7,1,14],[7,1,15],[7,1,16],[7,1,17],[7,1,18],[7,2,0],[7,5,15],[7,5,16],[7,5,17],[7,5,18],[7,7,9],[7,8,0],[7,8,1],[7,8,2],[7,8,3],[7,8,4],[7,8,5],[7,8,6],[7,8,7],[7,8,8],[7,8,9],[7,8,10],[7,8,11],[7,8,12],[7,8,13],[7,8,14],[7,9,9],[7,9,15],[7,9,16],[7,9,17],[7,9,18],[7,10,0]]

def indices8_6 : List (Nat × Nat) := [(238,238),(239,239),(240,240),(241,241),(242,242),(244,244),(256,256),(257,257),(258,258),(259,259),(260,261),(262,262),(263,263),(264,264),(265,265),(266,266),(267,267),(268,268),(269,269),(270,270),(271,272),(263,263),(264,264),(265,265),(266,266),(267,267),(273,278),(274,274),(275,275),(276,276),(277,277),(233,233)]

theorem indexed8_6 : N228IndexedPrefixCertificate.check
    (tableFrame 8) prefixes9 source8_6 indices8_6 = true := by
  decide +kernel

theorem checked8_6 : stepCheck (tableFrame 8) source8_6 prefixes9 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 8) prefixes9 source8_6
    indices8_6 indexed8_6

def source8_7 : List (List Nat) := [[7,10,1],[7,10,2],[7,10,3],[7,10,4],[7,10,5],[7,10,6],[7,10,7],[7,10,8],[7,10,9],[7,10,10],[7,10,11],[7,10,12],[7,10,13],[7,10,14],[7,10,15],[7,10,16],[7,10,17],[7,10,18],[7,12,9],[7,12,10],[7,12,11],[7,12,12],[7,12,13],[7,12,14],[7,12,15],[7,12,16],[7,12,17],[7,12,18],[8,9,7],[8,9,8],[8,9,9],[8,9,10]]

def indices8_7 : List (Nat × Nat) := [(234,234),(235,235),(236,236),(237,237),(238,238),(239,239),(240,240),(241,241),(232,233),(234,234),(235,235),(236,236),(237,237),(238,238),(239,239),(240,240),(241,241),(242,242),(245,246),(247,247),(248,248),(249,249),(250,250),(251,251),(252,252),(253,253),(254,254),(255,255),(301,301),(302,302),(303,313),(304,304)]

theorem indexed8_7 : N228IndexedPrefixCertificate.check
    (tableFrame 8) prefixes9 source8_7 indices8_7 = true := by
  decide +kernel

theorem checked8_7 : stepCheck (tableFrame 8) source8_7 prefixes9 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 8) prefixes9 source8_7
    indices8_7 indexed8_7

def source8_8 : List (List Nat) := [[8,9,11],[8,9,12],[8,9,13],[8,9,14],[8,9,15],[8,9,16],[8,9,17],[8,9,18],[8,15,16],[8,15,17],[8,15,18],[8,16,0],[8,16,1],[8,16,9],[8,17,2],[8,17,3],[8,17,4],[8,17,5],[8,17,6],[8,17,7],[8,17,8],[8,17,9],[8,17,10],[8,17,11],[8,17,12],[8,17,13],[8,17,14],[8,17,15],[8,17,16],[8,17,17],[8,17,18],[8,18,0]]

def indices8_8 : List (Nat × Nat) := [(305,305),(306,306),(307,307),(308,308),(309,309),(310,310),(311,311),(312,312),(279,279),(280,280),(281,281),(283,283),(284,284),(282,283),(288,288),(289,289),(290,290),(291,291),(292,292),(293,293),(294,294),(285,286),(287,287),(288,288),(289,289),(290,290),(291,291),(292,292),(293,293),(294,294),(295,295),(297,297)]

theorem indexed8_8 : N228IndexedPrefixCertificate.check
    (tableFrame 8) prefixes9 source8_8 indices8_8 = true := by
  decide +kernel

theorem checked8_8 : stepCheck (tableFrame 8) source8_8 prefixes9 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 8) prefixes9 source8_8
    indices8_8 indexed8_8

def source8_9 : List (List Nat) := [[8,18,1],[8,18,2],[8,18,3],[8,18,9],[9,0,0],[9,0,1],[9,0,2],[9,0,3],[9,0,4],[9,0,5],[9,0,6],[9,1,7],[9,1,8],[9,13,9],[9,14,0],[9,14,1],[9,14,2],[9,14,3],[9,14,4],[9,14,5],[9,14,6],[9,14,7],[9,14,8],[9,14,9],[9,14,10],[9,14,11],[9,14,12],[9,14,13],[9,14,14],[9,14,15],[9,14,16],[9,14,17]]

def indices8_9 : List (Nat × Nat) := [(298,298),(299,299),(300,300),(296,297),(0,0),(1,1),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(9,10),(12,12),(13,13),(14,14),(15,15),(16,16),(17,17),(18,18),(19,19),(20,20),(11,12),(13,13),(14,14),(15,15),(16,16),(17,17),(18,18),(19,19),(20,20)]

theorem indexed8_9 : N228IndexedPrefixCertificate.check
    (tableFrame 8) prefixes9 source8_9 indices8_9 = true := by
  decide +kernel

theorem checked8_9 : stepCheck (tableFrame 8) source8_9 prefixes9 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 8) prefixes9 source8_9
    indices8_9 indexed8_9

def source8_10 : List (List Nat) := [[9,14,18],[9,15,1],[9,15,2],[9,15,3],[9,15,4],[9,15,5],[9,15,6],[9,15,7],[9,15,8],[9,15,9],[9,15,10],[9,15,11],[9,15,12],[9,16,0],[11,1,9],[11,1,10],[11,1,11],[11,1,12],[11,1,13],[11,1,14],[11,1,15],[11,1,16],[11,1,17],[11,1,18],[11,2,0],[11,3,5],[11,3,6],[11,3,7],[11,3,8],[11,3,9],[11,3,10],[11,3,11]]

def indices8_10 : List (Nat × Nat) := [(21,21),(24,24),(25,25),(26,26),(27,27),(28,28),(29,29),(30,30),(31,31),(22,23),(24,24),(25,25),(26,26),(32,32),(53,54),(45,45),(46,46),(47,47),(48,48),(49,49),(50,50),(51,51),(52,52),(53,53),(56,56),(70,70),(71,71),(72,72),(73,73),(74,75),(66,66),(67,67)]

theorem indexed8_10 : N228IndexedPrefixCertificate.check
    (tableFrame 8) prefixes9 source8_10 indices8_10 = true := by
  decide +kernel

theorem checked8_10 : stepCheck (tableFrame 8) source8_10 prefixes9 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 8) prefixes9 source8_10
    indices8_10 indexed8_10

def source8_11 : List (List Nat) := [[11,3,12],[11,3,13],[11,3,14],[11,3,15],[11,3,16],[11,3,17],[11,3,18],[11,4,0],[11,4,1],[11,4,2],[11,4,3],[11,4,4],[11,4,5],[11,4,6],[11,5,7],[11,5,8],[11,5,9],[11,5,10],[11,5,11],[11,5,12],[11,5,13],[11,5,14],[11,5,15],[11,5,16],[11,5,17],[11,5,18],[11,6,0],[11,6,1],[11,6,2],[11,6,3],[11,6,4],[11,6,5]]

def indices8_11 : List (Nat × Nat) := [(68,68),(69,69),(70,70),(71,71),(72,72),(73,73),(74,74),(77,77),(78,78),(79,79),(80,80),(81,81),(82,82),(83,83),(95,95),(96,96),(97,98),(89,89),(90,90),(91,91),(92,92),(93,93),(94,94),(95,95),(96,96),(97,97),(100,100),(101,101),(102,102),(103,103),(104,104),(105,105)]

theorem indexed8_11 : N228IndexedPrefixCertificate.check
    (tableFrame 8) prefixes9 source8_11 indices8_11 = true := by
  decide +kernel

theorem checked8_11 : stepCheck (tableFrame 8) source8_11 prefixes9 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 8) prefixes9 source8_11
    indices8_11 indexed8_11

def source8_12 : List (List Nat) := [[11,6,6],[11,6,7],[11,6,8],[11,7,11],[11,7,12],[11,7,13],[11,7,14],[11,8,9],[11,8,10],[11,8,11],[11,8,12],[11,9,9],[11,9,11],[11,9,12],[11,9,13],[11,9,14],[11,9,15],[11,9,16],[11,9,17],[11,9,18],[11,10,0],[11,10,1],[11,10,2],[11,10,3],[11,10,4],[11,10,5],[11,10,6],[11,10,7],[11,10,8],[11,10,9],[11,10,10],[11,10,11]]

def indices8_12 : List (Nat × Nat) := [(106,106),(107,107),(108,108),(113,113),(114,114),(115,115),(116,116),(131,132),(123,123),(124,124),(125,125),(33,34),(35,35),(36,36),(37,37),(38,38),(39,39),(40,40),(41,41),(42,42),(44,44),(45,45),(46,46),(47,47),(48,48),(49,49),(50,50),(51,51),(52,52),(43,44),(45,45),(46,46)]

theorem indexed8_12 : N228IndexedPrefixCertificate.check
    (tableFrame 8) prefixes9 source8_12 indices8_12 = true := by
  decide +kernel

theorem checked8_12 : stepCheck (tableFrame 8) source8_12 prefixes9 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 8) prefixes9 source8_12
    indices8_12 indexed8_12

def source8_13 : List (List Nat) := [[11,10,12],[11,11,9],[11,11,15],[11,11,16],[11,11,17],[11,11,18],[11,12,0],[11,12,1],[11,12,2],[11,12,13],[11,12,14],[11,12,15],[11,12,16],[11,13,9],[11,14,0],[11,14,1],[11,14,2],[11,14,3],[11,14,4],[11,14,5],[11,14,6],[11,14,7],[11,14,8],[11,14,9],[11,14,10],[11,14,11],[11,14,12],[11,14,13],[11,14,14],[11,14,15],[11,14,16],[11,14,17]]

def indices8_13 : List (Nat × Nat) := [(47,47),(55,56),(61,61),(62,62),(63,63),(64,64),(65,65),(66,66),(67,67),(69,69),(70,70),(71,71),(72,72),(76,77),(88,88),(89,89),(90,90),(91,91),(92,92),(93,93),(94,94),(95,95),(96,96),(87,88),(89,89),(90,90),(91,91),(92,92),(93,93),(94,94),(95,95),(96,96)]

theorem indexed8_13 : N228IndexedPrefixCertificate.check
    (tableFrame 8) prefixes9 source8_13 indices8_13 = true := by
  decide +kernel

theorem checked8_13 : stepCheck (tableFrame 8) source8_13 prefixes9 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 8) prefixes9 source8_13
    indices8_13 indexed8_13

def source8_14 : List (List Nat) := [[11,14,18],[11,15,9],[11,16,0],[11,16,1],[11,16,2],[11,16,3],[11,16,4],[11,16,5],[11,16,6],[11,16,7],[11,16,8],[11,16,9],[11,16,10],[11,16,17],[11,16,18],[11,17,9],[11,18,0]]

def indices8_14 : List (Nat × Nat) := [(97,97),(99,100),(111,111),(112,112),(113,113),(114,114),(115,115),(116,116),(117,117),(118,118),(119,119),(110,111),(112,112),(119,119),(120,120),(121,122),(134,134)]

theorem indexed8_14 : N228IndexedPrefixCertificate.check
    (tableFrame 8) prefixes9 source8_14 indices8_14 = true := by
  decide +kernel

theorem checked8_14 : stepCheck (tableFrame 8) source8_14 prefixes9 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 8) prefixes9 source8_14
    indices8_14 indexed8_14

theorem check8 : stepCheck (tableFrame 8) prefixes8 prefixes9 = true := by
  have hs : prefixes8 = source8_0 ++ source8_1 ++ source8_2 ++ source8_3 ++ source8_4 ++ source8_5 ++ source8_6 ++ source8_7 ++ source8_8 ++ source8_9 ++ source8_10 ++ source8_11 ++ source8_12 ++ source8_13 ++ source8_14 := rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (checked8_0) checked8_1) checked8_2) checked8_3) checked8_4) checked8_5) checked8_6) checked8_7) checked8_8) checked8_9) checked8_10) checked8_11) checked8_12) checked8_13) checked8_14

theorem step8 (Q Z : List Nat) (hE : Accept (tableFrame 8) Q Z)
    (hp : HasPrefix prefixes8 Q) : HasPrefix prefixes9 Z :=
  transfer (tableFrame 8) prefixes8 prefixes9 Q Z (by decide)
    (by decide) (by decide) check8 hp hE

#print axioms step8
end N228RootPrefix173Third

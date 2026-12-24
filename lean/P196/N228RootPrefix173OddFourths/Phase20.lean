import P196.N228RootPrefix173OddFourths.Data

namespace N228RootPrefix173OddFourths
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def source20_0 : List (List Nat) := [[0,0,0],[0,0,1],[0,0,2],[0,0,3],[0,0,4],[0,0,5],[0,0,6],[0,1,7],[0,1,8],[0,1,9],[0,1,10],[0,1,11],[0,1,12],[0,7,9],[0,7,17],[0,7,18],[0,8,0],[0,8,13],[0,8,14],[0,9,9],[0,9,15],[0,9,16],[0,9,17],[0,9,18]]

def indices20_0 : List (Nat × Nat) := [(0,0),(1,1),(2,2),(3,3),(4,4),(5,5),(6,6),(15,15),(16,16),(17,18),(9,9),(10,10),(11,11),(31,32),(30,30),(31,31),(33,33),(34,34),(35,35),(36,41),(37,37),(38,38),(39,39),(40,40)]

theorem indexed20_0 : N228IndexedPrefixCertificate.check
    (tableFrame 20) prefixes21 source20_0 indices20_0 = true := by
  decide +kernel

theorem checked20_0 : stepCheck (tableFrame 20) source20_0 prefixes21 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 20) prefixes21 source20_0
    indices20_0 indexed20_0

def source20_1 : List (List Nat) := [[0,10,0],[0,10,1],[0,10,2],[0,10,3],[0,10,4],[0,10,5],[0,10,6],[0,10,7],[0,10,8],[0,10,9],[0,10,10],[0,10,11],[0,10,12],[0,10,13],[0,10,14],[0,12,9],[0,12,10],[0,12,11],[0,12,12],[0,12,13],[0,12,14],[0,12,15],[0,12,16],[0,12,17]]

def indices20_1 : List (Nat × Nat) := [(8,8),(9,9),(10,10),(11,11),(12,12),(13,13),(14,14),(15,15),(16,16),(7,8),(9,9),(10,10),(11,11),(12,12),(13,13),(19,20),(21,21),(22,22),(23,23),(24,24),(25,25),(26,26),(27,27),(28,28)]

theorem indexed20_1 : N228IndexedPrefixCertificate.check
    (tableFrame 20) prefixes21 source20_1 indices20_1 = true := by
  decide +kernel

theorem checked20_1 : stepCheck (tableFrame 20) source20_1 prefixes21 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 20) prefixes21 source20_1
    indices20_1 indexed20_1

def source20_2 : List (List Nat) := [[0,12,18],[1,9,3],[1,9,4],[1,9,5],[1,9,6],[1,9,7],[1,9,8],[1,9,9],[1,9,10],[1,9,11],[1,9,12],[1,9,13],[1,9,14],[1,9,15],[1,9,16],[1,9,17],[1,9,18],[1,13,18],[1,14,0],[1,14,1],[1,14,2],[1,14,3],[1,14,4],[1,14,5]]

def indices20_2 : List (Nat × Nat) := [(29,29),(80,80),(81,81),(82,82),(83,83),(84,84),(85,85),(86,96),(87,87),(88,88),(89,89),(90,90),(91,91),(92,92),(93,93),(94,94),(95,95),(42,42),(44,44),(45,45),(46,46),(47,47),(48,48),(49,49)]

theorem indexed20_2 : N228IndexedPrefixCertificate.check
    (tableFrame 20) prefixes21 source20_2 indices20_2 = true := by
  decide +kernel

theorem checked20_2 : stepCheck (tableFrame 20) source20_2 prefixes21 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 20) prefixes21 source20_2
    indices20_2 indexed20_2

def source20_3 : List (List Nat) := [[1,14,6],[1,14,7],[1,14,8],[1,14,9],[1,14,10],[1,14,11],[1,15,0],[1,15,1],[1,15,12],[1,15,13],[1,15,14],[1,15,15],[1,15,16],[1,15,17],[1,15,18],[1,16,0],[1,16,1],[1,16,9],[1,17,2],[1,17,3],[1,17,4],[1,17,5],[1,17,6],[1,17,7]]

def indices20_3 : List (Nat × Nat) := [(50,50),(51,51),(52,52),(43,44),(45,45),(46,46),(53,53),(54,54),(55,55),(56,56),(57,57),(58,58),(59,59),(60,60),(61,61),(63,63),(64,64),(62,63),(68,68),(69,69),(70,70),(71,71),(72,72),(73,73)]

theorem indexed20_3 : N228IndexedPrefixCertificate.check
    (tableFrame 20) prefixes21 source20_3 indices20_3 = true := by
  decide +kernel

theorem checked20_3 : stepCheck (tableFrame 20) source20_3 prefixes21 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 20) prefixes21 source20_3
    indices20_3 indexed20_3

def source20_4 : List (List Nat) := [[1,17,8],[1,17,9],[1,17,10],[1,17,11],[1,17,12],[1,17,13],[1,17,14],[1,17,15],[1,17,16],[1,17,17],[1,17,18],[1,18,0],[1,18,1],[1,18,2],[1,18,3],[1,18,9],[2,0,0],[2,0,1],[2,0,2],[2,0,3],[2,0,4],[2,0,5],[2,0,6],[2,1,7]]

def indices20_4 : List (Nat × Nat) := [(74,74),(65,66),(67,67),(68,68),(69,69),(70,70),(71,71),(72,72),(73,73),(74,74),(75,75),(77,77),(78,78),(79,79),(80,80),(76,77),(97,97),(98,98),(99,99),(100,100),(101,101),(102,102),(103,103),(112,112)]

theorem indexed20_4 : N228IndexedPrefixCertificate.check
    (tableFrame 20) prefixes21 source20_4 indices20_4 = true := by
  decide +kernel

theorem checked20_4 : stepCheck (tableFrame 20) source20_4 prefixes21 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 20) prefixes21 source20_4
    indices20_4 indexed20_4

def source20_5 : List (List Nat) := [[2,1,8],[2,1,9],[2,1,10],[2,1,13],[2,1,14],[2,1,15],[2,1,16],[2,1,17],[2,1,18],[2,2,0],[2,2,1],[2,2,2],[2,2,3],[2,2,4],[2,2,5],[2,2,6],[2,2,7],[2,2,8],[2,3,7],[2,3,8],[2,3,9],[2,3,10],[2,3,11],[2,3,12]]

def indices20_5 : List (Nat × Nat) := [(113,113),(114,115),(106,106),(109,109),(110,110),(111,111),(112,112),(113,113),(114,114),(116,116),(117,117),(118,118),(119,119),(120,120),(121,121),(122,122),(123,123),(124,124),(133,133),(134,134),(135,136),(127,127),(128,128),(129,129)]

theorem indexed20_5 : N228IndexedPrefixCertificate.check
    (tableFrame 20) prefixes21 source20_5 indices20_5 = true := by
  decide +kernel

theorem checked20_5 : stepCheck (tableFrame 20) source20_5 prefixes21 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 20) prefixes21 source20_5
    indices20_5 indexed20_5

def source20_6 : List (List Nat) := [[2,3,13],[2,3,14],[2,3,15],[2,3,16],[2,3,17],[2,3,18],[2,4,0],[2,4,1],[2,4,2],[2,4,3],[2,4,4],[2,4,5],[2,4,6],[2,4,7],[2,4,8],[2,4,9],[2,4,10],[2,5,11],[2,5,12],[2,5,13],[2,5,14],[2,6,9],[2,6,10],[2,6,11]]

def indices20_6 : List (Nat × Nat) := [(130,130),(131,131),(132,132),(133,133),(134,134),(135,135),(137,137),(138,138),(139,139),(140,140),(141,141),(142,142),(143,143),(144,144),(145,145),(146,147),(138,138),(148,148),(149,149),(150,150),(151,151),(155,156),(152,152),(153,153)]

theorem indexed20_6 : N228IndexedPrefixCertificate.check
    (tableFrame 20) prefixes21 source20_6 indices20_6 = true := by
  decide +kernel

theorem checked20_6 : stepCheck (tableFrame 20) source20_6 prefixes21 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 20) prefixes21 source20_6
    indices20_6 indexed20_6

def source20_7 : List (List Nat) := [[2,6,12],[2,7,9],[2,7,15],[2,7,16],[2,7,17],[2,7,18],[2,8,0],[2,8,1],[2,8,2],[2,8,3],[2,8,4],[2,8,5],[2,8,6],[2,8,7],[2,8,8],[2,10,9],[2,10,10],[2,10,11],[2,10,12],[2,12,1],[2,12,2],[2,12,3],[2,12,4],[2,12,5]]

def indices20_7 : List (Nat × Nat) := [(154,154),(160,161),(157,157),(158,158),(159,159),(160,160),(162,162),(163,163),(164,164),(165,165),(166,166),(167,167),(168,168),(169,169),(170,170),(104,105),(106,106),(107,107),(108,108),(127,127),(128,128),(129,129),(130,130),(131,131)]

theorem indexed20_7 : N228IndexedPrefixCertificate.check
    (tableFrame 20) prefixes21 source20_7 indices20_7 = true := by
  decide +kernel

theorem checked20_7 : stepCheck (tableFrame 20) source20_7 prefixes21 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 20) prefixes21 source20_7
    indices20_7 indexed20_7

def source20_8 : List (List Nat) := [[2,12,6],[2,12,7],[2,12,8],[2,12,9],[2,12,10],[2,12,11],[2,12,12],[2,12,13],[2,12,14],[2,12,15],[2,12,16],[3,9,3],[3,9,4],[3,17,18],[3,18,0],[3,18,1],[3,18,9],[4,17,13],[4,17,14],[4,17,15],[4,17,16],[6,15,9],[6,16,0],[6,16,1]]

def indices20_8 : List (Nat × Nat) := [(132,132),(133,133),(134,134),(125,126),(127,127),(128,128),(129,129),(130,130),(131,131),(132,132),(133,133),(175,175),(176,176),(171,171),(173,173),(174,174),(172,173),(177,177),(178,178),(179,179),(180,180),(181,182),(184,184),(185,185)]

theorem indexed20_8 : N228IndexedPrefixCertificate.check
    (tableFrame 20) prefixes21 source20_8 indices20_8 = true := by
  decide +kernel

theorem checked20_8 : stepCheck (tableFrame 20) source20_8 prefixes21 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 20) prefixes21 source20_8
    indices20_8 indexed20_8

def source20_9 : List (List Nat) := [[6,16,2],[6,16,5],[6,16,6],[6,16,7],[6,16,8],[6,16,9],[6,16,10],[6,16,11],[6,16,12],[6,16,13],[6,16,14],[6,16,15],[6,16,16],[6,16,17],[6,16,18],[6,17,9],[6,18,0],[6,18,1],[6,18,2],[6,18,3],[6,18,4],[6,18,5],[6,18,6],[6,18,17]]

def indices20_9 : List (Nat × Nat) := [(186,186),(189,189),(190,190),(191,191),(192,192),(183,184),(185,185),(186,186),(187,187),(188,188),(189,189),(190,190),(191,191),(192,192),(193,193),(194,195),(196,196),(197,197),(198,198),(199,199),(200,200),(201,201),(202,202),(203,203)]

theorem indexed20_9 : N228IndexedPrefixCertificate.check
    (tableFrame 20) prefixes21 source20_9 indices20_9 = true := by
  decide +kernel

theorem checked20_9 : stepCheck (tableFrame 20) source20_9 prefixes21 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 20) prefixes21 source20_9
    indices20_9 indexed20_9

def source20_10 : List (List Nat) := [[6,18,18],[7,9,9],[8,0,0]]

def indices20_10 : List (Nat × Nat) := [(204,204),(205,206),(207,207)]

theorem indexed20_10 : N228IndexedPrefixCertificate.check
    (tableFrame 20) prefixes21 source20_10 indices20_10 = true := by
  decide +kernel

theorem checked20_10 : stepCheck (tableFrame 20) source20_10 prefixes21 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 20) prefixes21 source20_10
    indices20_10 indexed20_10

theorem check20 : stepCheck (tableFrame 20) prefixes20 prefixes21 = true := by
  have hs : prefixes20 = source20_0 ++ (source20_1 ++ (source20_2 ++ (source20_3 ++ (source20_4 ++ (source20_5 ++ (source20_6 ++ (source20_7 ++ (source20_8 ++ (source20_9 ++ (source20_10)))))))))) := rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    And.intro checked20_0 (And.intro checked20_1 (And.intro checked20_2 (And.intro checked20_3 (And.intro checked20_4 (And.intro checked20_5 (And.intro checked20_6 (And.intro checked20_7 (And.intro checked20_8 (And.intro checked20_9 (checked20_10))))))))))

theorem step20 (Q Z : List Nat) (he : Accept (tableFrame 20) Q Z)
    (hp : HasPrefix prefixes20 Q) : HasPrefix prefixes21 Z :=
  transfer (tableFrame 20) prefixes20 prefixes21 Q Z (by decide)
    (by decide) (by decide) check20 hp he

def source21_0 : List (List Nat) := [[0,0,0],[0,0,1],[0,0,2],[0,0,3],[0,0,4],[0,0,5],[0,0,6],[0,1,0],[0,1,1],[0,1,2],[0,1,3],[0,1,4],[0,1,5],[0,1,6],[0,1,7],[0,1,8],[0,1,9],[0,1,10],[0,1,11],[0,3,2],[0,3,3],[0,3,4],[0,3,5],[0,3,6]]

def indices21_0 : List (Nat × Nat) := [(0,1),(2,3),(4,5),(6,7),(8,9),(10,11),(12,13),(14,15),(16,17),(18,19),(20,21),(22,23),(24,25),(26,27),(28,29),(30,31),(32,37),(33,34),(35,36),(38,39),(40,41),(42,43),(44,45),(46,47)]

theorem indexed21_0 : N228IndexedPrefixCertificate.check
    (tableFrame 21) prefixes22 source21_0 indices21_0 = true := by
  decide +kernel

theorem checked21_0 : stepCheck (tableFrame 21) source21_0 prefixes22 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 21) prefixes22 source21_0
    indices21_0 indexed21_0

def source21_1 : List (List Nat) := [[0,3,7],[0,3,8],[0,3,9],[0,3,10],[0,3,11],[0,3,12],[0,7,15],[0,7,16],[0,7,17],[0,8,8],[0,8,12],[0,8,13],[0,9,18],[0,10,5],[0,10,6],[0,10,7],[0,10,8],[0,10,9],[1,5,13],[1,6,4],[1,6,5],[1,6,6],[1,6,7],[1,6,8]]

def indices21_1 : List (Nat × Nat) := [(48,49),(50,51),(52,59),(53,54),(55,56),(57,58),(60,61),(62,63),(64,65),(66,67),(68,69),(70,71),(82,83),(73,74),(75,76),(77,78),(79,80),(72,81),(84,85),(86,87),(88,89),(90,91),(92,93),(94,95)]

theorem indexed21_1 : N228IndexedPrefixCertificate.check
    (tableFrame 21) prefixes22 source21_1 indices21_1 = true := by
  decide +kernel

theorem checked21_1 : stepCheck (tableFrame 21) source21_1 prefixes22 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 21) prefixes22 source21_1
    indices21_1 indexed21_1

def source21_2 : List (List Nat) := [[1,6,9],[1,6,10],[1,6,11],[1,6,12],[1,6,13],[1,7,6],[1,7,7],[1,7,9],[1,7,10],[1,7,11],[1,7,12],[1,7,13],[1,7,14],[1,7,15],[1,8,6],[1,8,7],[1,8,8],[1,9,7],[1,9,8],[1,9,9],[1,9,10],[1,9,11],[1,9,12],[1,9,13]]

def indices21_2 : List (Nat × Nat) := [(96,105),(97,98),(99,100),(101,102),(103,104),(106,107),(108,109),(110,120),(111,112),(113,114),(115,116),(117,118),(119,120),(121,122),(123,124),(125,126),(127,128),(129,130),(131,132),(133,184),(175,176),(177,178),(179,180),(181,182)]

theorem indexed21_2 : N228IndexedPrefixCertificate.check
    (tableFrame 21) prefixes22 source21_2 indices21_2 = true := by
  decide +kernel

theorem checked21_2 : stepCheck (tableFrame 21) source21_2 prefixes22 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 21) prefixes22 source21_2
    indices21_2 indexed21_2

def source21_3 : List (List Nat) := [[1,9,14],[1,9,15],[1,9,16],[1,9,17],[1,10,8],[1,10,9],[1,10,10],[1,10,11],[1,10,12],[1,10,13],[1,10,14],[1,10,15],[1,10,16],[1,10,17],[1,10,18],[1,11,0],[1,11,1],[1,11,2],[1,11,3],[1,11,4],[1,11,5],[1,11,6],[1,11,7],[1,11,8]]

def indices21_3 : List (Nat × Nat) := [(183,184),(185,186),(187,188),(189,190),(135,136),(134,137),(138,139),(140,141),(142,143),(144,145),(146,147),(148,149),(150,151),(152,153),(154,155),(156,157),(158,159),(160,161),(162,163),(164,165),(166,167),(168,169),(170,171),(172,173)]

theorem indexed21_3 : N228IndexedPrefixCertificate.check
    (tableFrame 21) prefixes22 source21_3 indices21_3 = true := by
  decide +kernel

theorem checked21_3 : stepCheck (tableFrame 21) source21_3 prefixes22 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 21) prefixes22 source21_3
    indices21_3 indexed21_3

def source21_4 : List (List Nat) := [[1,11,9],[2,2,0],[2,2,1],[2,2,2],[2,2,3],[2,2,4],[2,2,5],[2,2,6],[2,3,0],[2,3,1],[2,3,2],[2,3,3],[2,3,4],[2,3,5],[2,3,6],[2,3,7],[2,3,8],[2,3,9],[2,3,10],[2,3,11],[2,4,2],[2,4,3],[2,4,4],[2,4,5]]

def indices21_4 : List (Nat × Nat) := [(164,174),(191,192),(193,194),(195,196),(197,198),(199,200),(201,202),(203,204),(205,206),(207,208),(209,210),(211,212),(213,214),(215,216),(217,218),(219,220),(221,222),(223,228),(224,225),(226,227),(229,230),(231,232),(233,234),(235,236)]

theorem indexed21_4 : N228IndexedPrefixCertificate.check
    (tableFrame 21) prefixes22 source21_4 indices21_4 = true := by
  decide +kernel

theorem checked21_4 : stepCheck (tableFrame 21) source21_4 prefixes22 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 21) prefixes22 source21_4
    indices21_4 indexed21_4

def source21_5 : List (List Nat) := [[2,4,6],[2,4,7],[2,4,8],[2,4,9],[2,4,10],[2,5,2],[2,5,3],[2,5,4],[2,5,5],[2,5,6],[2,5,7],[2,5,8],[2,5,9],[2,5,10],[2,5,11],[2,5,12],[2,5,13],[2,6,4],[2,6,5],[2,6,6],[2,6,7],[2,6,8],[2,6,9],[2,6,10]]

def indices21_5 : List (Nat × Nat) := [(237,238),(239,240),(241,242),(243,246),(244,245),(247,248),(249,250),(251,252),(253,254),(255,256),(257,258),(259,260),(261,270),(262,263),(264,265),(266,267),(268,269),(271,272),(273,274),(275,276),(277,278),(279,280),(281,291),(282,283)]

theorem indexed21_5 : N228IndexedPrefixCertificate.check
    (tableFrame 21) prefixes22 source21_5 indices21_5 = true := by
  decide +kernel

theorem checked21_5 : stepCheck (tableFrame 21) source21_5 prefixes22 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 21) prefixes22 source21_5
    indices21_5 indexed21_5

def source21_6 : List (List Nat) := [[2,6,11],[2,6,12],[2,6,13],[2,6,14],[2,7,7],[2,7,8],[2,7,9],[2,7,10],[2,8,7],[2,8,8],[2,8,9],[2,8,15],[2,8,16],[2,9,13],[2,9,14],[2,9,15],[2,9,16],[2,9,17],[2,10,8],[2,10,9],[2,10,10],[2,10,11],[2,10,12],[2,10,13]]

def indices21_6 : List (Nat × Nat) := [(284,285),(286,287),(288,289),(290,291),(292,293),(294,295),(296,299),(297,298),(300,301),(302,303),(304,305),(306,307),(308,309),(328,329),(330,331),(332,333),(334,335),(336,337),(311,312),(310,313),(314,315),(316,317),(318,319),(320,321)]

theorem indexed21_6 : N228IndexedPrefixCertificate.check
    (tableFrame 21) prefixes22 source21_6 indices21_6 = true := by
  decide +kernel

theorem checked21_6 : stepCheck (tableFrame 21) source21_6 prefixes22 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 21) prefixes22 source21_6
    indices21_6 indexed21_6

def source21_7 : List (List Nat) := [[2,10,14],[2,10,15],[2,10,16],[3,11,17],[3,12,8],[3,12,9],[3,12,10],[3,12,12],[3,12,13],[4,12,12],[4,12,13],[4,12,14],[4,12,15],[6,12,5],[6,12,6],[6,13,6],[6,13,7],[6,13,8],[6,13,9],[6,13,10],[6,13,11],[6,13,12],[6,13,13],[6,13,14]]

def indices21_7 : List (Nat × Nat) := [(322,323),(324,325),(326,327),(338,339),(341,342),(340,343),(344,345),(346,347),(348,349),(350,351),(352,353),(354,355),(356,357),(358,359),(360,361),(363,364),(365,366),(367,368),(362,369),(370,371),(372,373),(374,375),(376,377),(378,379)]

theorem indexed21_7 : N228IndexedPrefixCertificate.check
    (tableFrame 21) prefixes22 source21_7 indices21_7 = true := by
  decide +kernel

theorem checked21_7 : stepCheck (tableFrame 21) source21_7 prefixes22 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 21) prefixes22 source21_7
    indices21_7 indexed21_7

def source21_8 : List (List Nat) := [[6,13,15],[6,13,16],[6,14,7],[6,14,8],[6,15,9],[6,15,10],[6,15,11],[6,15,12],[6,15,13],[6,15,14],[6,15,15],[6,15,17],[6,15,18],[7,16,18],[7,17,9],[8,8,0]]

def indices21_8 : List (Nat × Nat) := [(380,381),(382,383),(384,385),(386,387),(388,389),(390,391),(392,393),(394,395),(396,397),(398,399),(400,401),(402,403),(404,405),(406,407),(408,409),(410,411)]

theorem indexed21_8 : N228IndexedPrefixCertificate.check
    (tableFrame 21) prefixes22 source21_8 indices21_8 = true := by
  decide +kernel

theorem checked21_8 : stepCheck (tableFrame 21) source21_8 prefixes22 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 21) prefixes22 source21_8
    indices21_8 indexed21_8

theorem check21 : stepCheck (tableFrame 21) prefixes21 prefixes22 = true := by
  have hs : prefixes21 = source21_0 ++ (source21_1 ++ (source21_2 ++ (source21_3 ++ (source21_4 ++ (source21_5 ++ (source21_6 ++ (source21_7 ++ (source21_8)))))))) := rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    And.intro checked21_0 (And.intro checked21_1 (And.intro checked21_2 (And.intro checked21_3 (And.intro checked21_4 (And.intro checked21_5 (And.intro checked21_6 (And.intro checked21_7 (checked21_8))))))))

theorem step21 (Q Z : List Nat) (he : Accept (tableFrame 21) Q Z)
    (hp : HasPrefix prefixes21 Q) : HasPrefix prefixes22 Z :=
  transfer (tableFrame 21) prefixes21 prefixes22 Q Z (by decide)
    (by decide) (by decide) check21 hp he

def source22_0 : List (List Nat) := [[0,0,0],[0,0,1],[0,0,2],[0,0,3],[0,0,4],[0,0,5],[0,0,6],[0,0,7],[0,0,8],[0,0,9],[0,0,10],[0,0,11],[0,0,12],[0,0,13],[0,2,0],[0,2,1],[0,2,2],[0,2,3],[0,2,4],[0,2,5],[0,2,6],[0,2,7],[0,2,8],[0,2,9]]

def indices22_0 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem indexed22_0 : N228IndexedPrefixCertificate.check
    (tableFrame 22) prefixes23 source22_0 indices22_0 = true := by
  decide +kernel

theorem checked22_0 : stepCheck (tableFrame 22) source22_0 prefixes23 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 22) prefixes23 source22_0
    indices22_0 indexed22_0

def source22_1 : List (List Nat) := [[0,2,10],[0,2,11],[0,2,12],[0,2,13],[0,2,14],[0,2,15],[0,2,16],[0,2,17],[0,2,18],[0,3,0],[0,3,1],[0,3,2],[0,3,3],[0,3,9],[0,6,4],[0,6,5],[0,6,6],[0,6,7],[0,6,8],[0,6,9],[0,6,10],[0,6,11],[0,6,12],[0,6,13]]

def indices22_1 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem indexed22_1 : N228IndexedPrefixCertificate.check
    (tableFrame 22) prefixes23 source22_1 indices22_1 = true := by
  decide +kernel

theorem checked22_1 : stepCheck (tableFrame 22) source22_1 prefixes23 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 22) prefixes23 source22_1
    indices22_1 indexed22_1

def source22_2 : List (List Nat) := [[0,6,14],[0,6,15],[0,6,16],[0,6,17],[0,6,18],[0,7,0],[0,7,1],[0,7,2],[0,7,3],[0,7,4],[0,7,5],[0,7,9],[0,15,10],[0,15,11],[0,15,12],[0,15,13],[0,15,14],[0,15,15],[0,16,16],[0,16,17],[0,17,4],[0,17,5],[0,17,6],[0,17,7]]

def indices22_2 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem indexed22_2 : N228IndexedPrefixCertificate.check
    (tableFrame 22) prefixes23 source22_2 indices22_2 = true := by
  decide +kernel

theorem checked22_2 : stepCheck (tableFrame 22) source22_2 prefixes23 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 22) prefixes23 source22_2
    indices22_2 indexed22_2

def source22_3 : List (List Nat) := [[1,0,9],[1,0,11],[1,0,12],[1,0,13],[1,0,14],[1,0,15],[1,0,16],[1,0,17],[1,0,18],[1,1,0],[1,9,16],[1,9,17],[2,11,6],[2,11,7],[2,12,8],[2,12,9],[2,12,10],[2,12,11],[2,12,12],[2,12,13],[2,12,14],[2,12,15],[2,12,16],[2,12,17]]

def indices22_3 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem indexed22_3 : N228IndexedPrefixCertificate.check
    (tableFrame 22) prefixes23 source22_3 indices22_3 = true := by
  decide +kernel

theorem checked22_3 : stepCheck (tableFrame 22) source22_3 prefixes23 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 22) prefixes23 source22_3
    indices22_3 indexed22_3

def source22_4 : List (List Nat) := [[2,12,18],[2,13,0],[2,13,1],[2,13,2],[2,13,3],[2,13,4],[2,13,5],[2,13,6],[2,13,7],[2,13,9],[2,14,12],[2,14,13],[2,14,14],[2,14,15],[2,14,18],[2,15,0],[2,15,1],[2,15,2],[2,15,3],[2,15,4],[2,15,5],[2,15,6],[2,15,7],[2,15,8]]

def indices22_4 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem indexed22_4 : N228IndexedPrefixCertificate.check
    (tableFrame 22) prefixes23 source22_4 indices22_4 = true := by
  decide +kernel

theorem checked22_4 : stepCheck (tableFrame 22) source22_4 prefixes23 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 22) prefixes23 source22_4
    indices22_4 indexed22_4

def source22_5 : List (List Nat) := [[2,15,9],[2,15,10],[2,15,11],[2,16,12],[2,16,13],[2,16,14],[2,16,15],[2,16,16],[2,16,17],[2,18,14],[2,18,15],[2,18,16],[2,18,17],[2,18,18],[3,0,9],[3,0,17],[3,0,18],[3,1,0],[3,1,1],[3,1,2],[3,1,3],[3,1,4],[3,1,5],[3,1,6]]

def indices22_5 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem indexed22_5 : N228IndexedPrefixCertificate.check
    (tableFrame 22) prefixes23 source22_5 indices22_5 = true := by
  decide +kernel

theorem checked22_5 : stepCheck (tableFrame 22) source22_5 prefixes23 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 22) prefixes23 source22_5
    indices22_5 indexed22_5

def source22_6 : List (List Nat) := [[3,1,7],[3,1,8],[3,1,9],[3,1,10],[3,1,11],[3,1,12],[3,1,13],[3,1,14],[3,1,15],[3,1,16],[3,1,17],[3,1,18],[3,2,1],[3,2,2],[3,2,3],[3,2,4],[3,2,5],[3,2,6],[3,2,7],[3,2,8],[3,2,9],[3,2,10],[3,2,11],[3,2,12]]

def indices22_6 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem indexed22_6 : N228IndexedPrefixCertificate.check
    (tableFrame 22) prefixes23 source22_6 indices22_6 = true := by
  decide +kernel

theorem checked22_6 : stepCheck (tableFrame 22) source22_6 prefixes23 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 22) prefixes23 source22_6
    indices22_6 indexed22_6

def source22_7 : List (List Nat) := [[3,2,13],[3,2,14],[3,2,15],[3,2,16],[3,2,17],[3,2,18],[3,3,0],[3,9,0],[3,9,1],[3,9,2],[3,9,3],[3,9,4],[3,9,5],[3,9,6],[3,9,7],[3,9,8],[3,9,9],[3,9,10],[3,9,11],[3,9,12],[3,9,13],[3,9,14],[3,9,15],[4,4,0]]

def indices22_7 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem indexed22_7 : N228IndexedPrefixCertificate.check
    (tableFrame 22) prefixes23 source22_7 indices22_7 = true := by
  decide +kernel

theorem checked22_7 : stepCheck (tableFrame 22) source22_7 prefixes23 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 22) prefixes23 source22_7
    indices22_7 indexed22_7

def source22_8 : List (List Nat) := [[4,4,1],[4,4,2],[4,4,3],[4,4,4],[4,4,5],[4,4,6],[4,4,7],[4,4,8],[4,4,9],[4,4,10],[4,4,11],[4,4,12],[4,4,13],[4,6,0],[4,6,1],[4,6,2],[4,6,3],[4,6,4],[4,6,5],[4,6,6],[4,6,7],[4,6,8],[4,6,9],[4,6,10]]

def indices22_8 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem indexed22_8 : N228IndexedPrefixCertificate.check
    (tableFrame 22) prefixes23 source22_8 indices22_8 = true := by
  decide +kernel

theorem checked22_8 : stepCheck (tableFrame 22) source22_8 prefixes23 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 22) prefixes23 source22_8
    indices22_8 indexed22_8

def source22_9 : List (List Nat) := [[4,6,11],[4,6,12],[4,6,13],[4,6,14],[4,6,15],[4,6,16],[4,6,17],[4,6,18],[4,7,0],[4,7,1],[4,7,2],[4,7,3],[4,7,9],[4,8,4],[4,8,5],[4,8,6],[4,8,7],[4,8,8],[4,8,9],[4,8,10],[4,8,11],[4,8,12],[4,8,13],[4,8,14]]

def indices22_9 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem indexed22_9 : N228IndexedPrefixCertificate.check
    (tableFrame 22) prefixes23 source22_9 indices22_9 = true := by
  decide +kernel

theorem checked22_9 : stepCheck (tableFrame 22) source22_9 prefixes23 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 22) prefixes23 source22_9
    indices22_9 indexed22_9

def source22_10 : List (List Nat) := [[4,8,15],[4,8,16],[4,8,17],[4,8,18],[4,9,0],[4,9,1],[4,9,9],[4,10,4],[4,10,5],[4,10,6],[4,10,7],[4,10,8],[4,10,9],[4,10,10],[4,10,11],[4,10,12],[4,10,13],[4,10,14],[4,10,15],[4,10,16],[4,10,17],[4,10,18],[4,11,0],[4,11,1]]

def indices22_10 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem indexed22_10 : N228IndexedPrefixCertificate.check
    (tableFrame 22) prefixes23 source22_10 indices22_10 = true := by
  decide +kernel

theorem checked22_10 : stepCheck (tableFrame 22) source22_10 prefixes23 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 22) prefixes23 source22_10
    indices22_10 indexed22_10

def source22_11 : List (List Nat) := [[4,11,2],[4,11,3],[4,11,4],[4,11,5],[4,11,6],[4,11,7],[4,11,9],[4,12,8],[4,12,9],[4,12,10],[4,12,11],[4,12,12],[4,12,13],[4,12,14],[4,12,15],[4,12,16],[4,12,17],[4,12,18],[4,13,0],[4,13,1],[4,13,2],[4,13,3],[4,13,4],[4,13,5]]

def indices22_11 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem indexed22_11 : N228IndexedPrefixCertificate.check
    (tableFrame 22) prefixes23 source22_11 indices22_11 = true := by
  decide +kernel

theorem checked22_11 : stepCheck (tableFrame 22) source22_11 prefixes23 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 22) prefixes23 source22_11
    indices22_11 indexed22_11

def source22_12 : List (List Nat) := [[4,13,6],[4,13,7],[4,13,8],[4,13,9],[4,14,14],[4,14,15],[4,14,16],[4,14,17],[4,14,18],[4,15,0],[4,15,1],[4,15,9],[4,16,14],[4,16,15],[4,16,16],[4,16,17],[4,16,18],[4,17,9],[4,17,10],[4,17,11],[4,17,12],[4,17,13],[5,0,9],[5,0,17]]

def indices22_12 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem indexed22_12 : N228IndexedPrefixCertificate.check
    (tableFrame 22) prefixes23 source22_12 indices22_12 = true := by
  decide +kernel

theorem checked22_12 : stepCheck (tableFrame 22) source22_12 prefixes23 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 22) prefixes23 source22_12
    indices22_12 indexed22_12

def source22_13 : List (List Nat) := [[5,0,18],[5,1,0],[5,1,1],[5,1,2],[5,1,3],[5,1,4],[5,1,5],[5,1,6],[5,1,7],[5,1,8],[5,1,9],[5,1,10],[5,1,11],[5,1,12],[5,1,13],[5,1,14],[5,9,6],[5,9,7],[5,9,8],[5,9,9],[5,9,10],[5,9,11],[5,9,12],[5,9,13]]

def indices22_13 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem indexed22_13 : N228IndexedPrefixCertificate.check
    (tableFrame 22) prefixes23 source22_13 indices22_13 = true := by
  decide +kernel

theorem checked22_13 : stepCheck (tableFrame 22) source22_13 prefixes23 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 22) prefixes23 source22_13
    indices22_13 indexed22_13

def source22_14 : List (List Nat) := [[5,9,14],[5,9,15],[7,3,15],[7,3,16],[7,4,9],[7,4,17],[7,4,18],[7,5,0],[7,5,1],[7,5,2],[7,5,5],[7,5,6],[7,5,7],[7,5,8],[9,5,5],[9,5,6],[9,5,7],[9,5,8],[9,5,9],[9,5,10],[9,5,11],[9,5,12],[13,4,11],[13,4,12]]

def indices22_14 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem indexed22_14 : N228IndexedPrefixCertificate.check
    (tableFrame 22) prefixes23 source22_14 indices22_14 = true := by
  decide +kernel

theorem checked22_14 : stepCheck (tableFrame 22) source22_14 prefixes23 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 22) prefixes23 source22_14
    indices22_14 indexed22_14

def source22_15 : List (List Nat) := [[13,4,13],[13,4,14],[13,6,9],[13,6,13],[13,6,14],[13,6,15],[13,6,16],[13,6,17],[13,6,18],[13,7,0],[13,7,1],[13,7,2],[13,7,3],[13,7,4],[13,7,5],[13,7,6],[13,7,7],[13,7,8],[13,7,9],[13,7,10],[13,7,11],[13,7,12],[13,7,13],[13,7,14]]

def indices22_15 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem indexed22_15 : N228IndexedPrefixCertificate.check
    (tableFrame 22) prefixes23 source22_15 indices22_15 = true := by
  decide +kernel

theorem checked22_15 : stepCheck (tableFrame 22) source22_15 prefixes23 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 22) prefixes23 source22_15
    indices22_15 indexed22_15

def source22_16 : List (List Nat) := [[13,8,15],[13,8,16],[13,8,17],[13,8,18],[13,10,9],[13,11,0],[13,11,1],[13,11,2],[13,11,3],[13,11,4],[13,11,5],[13,11,6],[13,11,7],[13,11,8],[13,11,9],[13,11,10],[13,11,11],[13,11,12],[13,11,15],[13,11,16],[13,11,17],[13,11,18],[15,13,17],[15,13,18]]

def indices22_16 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(1,1)]

theorem indexed22_16 : N228IndexedPrefixCertificate.check
    (tableFrame 22) prefixes23 source22_16 indices22_16 = true := by
  decide +kernel

theorem checked22_16 : stepCheck (tableFrame 22) source22_16 prefixes23 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 22) prefixes23 source22_16
    indices22_16 indexed22_16

def source22_17 : List (List Nat) := [[15,14,9],[15,15,0],[16,16,0],[16,16,1]]

def indices22_17 : List (Nat × Nat) := [(2,3),(4,4),(0,0),(0,0)]

theorem indexed22_17 : N228IndexedPrefixCertificate.check
    (tableFrame 22) prefixes23 source22_17 indices22_17 = true := by
  decide +kernel

theorem checked22_17 : stepCheck (tableFrame 22) source22_17 prefixes23 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 22) prefixes23 source22_17
    indices22_17 indexed22_17

theorem check22 : stepCheck (tableFrame 22) prefixes22 prefixes23 = true := by
  have hs : prefixes22 = source22_0 ++ (source22_1 ++ (source22_2 ++ (source22_3 ++ (source22_4 ++ (source22_5 ++ (source22_6 ++ (source22_7 ++ (source22_8 ++ (source22_9 ++ (source22_10 ++ (source22_11 ++ (source22_12 ++ (source22_13 ++ (source22_14 ++ (source22_15 ++ (source22_16 ++ (source22_17))))))))))))))))) := rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    And.intro checked22_0 (And.intro checked22_1 (And.intro checked22_2 (And.intro checked22_3 (And.intro checked22_4 (And.intro checked22_5 (And.intro checked22_6 (And.intro checked22_7 (And.intro checked22_8 (And.intro checked22_9 (And.intro checked22_10 (And.intro checked22_11 (And.intro checked22_12 (And.intro checked22_13 (And.intro checked22_14 (And.intro checked22_15 (And.intro checked22_16 (checked22_17)))))))))))))))))

theorem step22 (Q Z : List Nat) (he : Accept (tableFrame 22) Q Z)
    (hp : HasPrefix prefixes22 Q) : HasPrefix prefixes23 Z :=
  transfer (tableFrame 22) prefixes22 prefixes23 Q Z (by decide)
    (by decide) (by decide) check22 hp he

def source23_0 : List (List Nat) := [[10,12],[10,13],[11,4],[11,5],[12,6]]

def indices23_0 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem indexed23_0 : N228IndexedPrefixCertificate.check
    (tableFrame 23) prefixes24 source23_0 indices23_0 = true := by
  decide +kernel

theorem checked23_0 : stepCheck (tableFrame 23) source23_0 prefixes24 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 23) prefixes24 source23_0
    indices23_0 indexed23_0

theorem check23 : stepCheck (tableFrame 23) prefixes23 prefixes24 = true := by
  have hs : prefixes23 = source23_0 := rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    checked23_0

theorem step23 (Q Z : List Nat) (he : Accept (tableFrame 23) Q Z)
    (hp : HasPrefix prefixes23 Q) : HasPrefix prefixes24 Z :=
  transfer (tableFrame 23) prefixes23 prefixes24 Q Z (by decide)
    (by decide) (by decide) check23 hp he

#print axioms step23
end N228RootPrefix173OddFourths

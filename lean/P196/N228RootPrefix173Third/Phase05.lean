import P196.N228RootPrefix173Third.Data

namespace N228RootPrefix173Third
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source5_0 : List (List Nat) := [[2,10,18,11],[2,10,18,12],[2,10,18,13],[2,10,18,14],[2,10,18,15],[2,10,18,16],[2,10,18,17],[2,10,18,18],[2,11,1,1],[2,11,1,2],[2,11,1,3],[2,11,1,4],[2,11,1,5],[2,11,1,6],[2,11,1,7],[2,11,1,8],[2,11,1,9],[2,11,1,10],[2,11,1,11],[2,11,2,2],[2,11,2,3],[2,11,2,4],[2,11,2,5],[2,11,2,6],[2,11,3,3],[2,11,3,4],[2,11,3,5],[2,11,3,6],[2,11,3,7],[2,11,3,8],[2,11,3,9],[2,11,3,10]]

def indices5_0 : List (Nat × Nat) := [(0,1),(2,3),(4,5),(6,7),(8,9),(10,11),(12,13),(14,15),(16,17),(18,19),(20,21),(22,23),(24,25),(26,27),(28,29),(30,31),(32,37),(33,34),(35,36),(38,39),(40,41),(42,43),(44,45),(46,47),(48,49),(50,51),(52,53),(54,55),(56,57),(58,59),(60,67),(61,62)]

theorem indexed5_0 : N228IndexedPrefixCertificate.check
    (tableFrame 5) prefixes6 source5_0 indices5_0 = true := by
  decide +kernel

theorem checked5_0 : stepCheck (tableFrame 5) source5_0 prefixes6 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 5) prefixes6 source5_0
    indices5_0 indexed5_0

def source5_1 : List (List Nat) := [[2,11,3,11],[2,11,3,12],[2,11,5,5],[2,11,5,6],[2,11,5,7],[2,11,5,8],[2,11,5,9],[2,11,5,10],[2,11,5,11],[2,11,5,12],[2,11,5,13],[2,11,5,14],[2,11,5,15],[2,11,6,6],[2,11,6,7],[2,11,6,8],[2,11,6,9],[2,11,6,10],[2,11,6,11],[2,11,6,12],[2,11,6,13],[2,11,6,14],[2,11,7,7],[2,11,7,8],[2,11,7,9],[2,11,7,10],[2,11,7,11],[2,11,7,12],[2,11,7,13],[2,11,7,14],[2,11,7,15],[2,11,7,16]]

def indices5_1 : List (Nat × Nat) := [(63,64),(65,66),(84,85),(86,87),(88,89),(90,91),(92,102),(93,94),(95,96),(97,98),(99,100),(101,102),(103,104),(105,106),(107,108),(109,110),(111,121),(112,113),(114,115),(116,117),(118,119),(120,121),(122,123),(124,125),(126,136),(127,128),(129,130),(131,132),(133,134),(135,136),(137,138),(139,140)]

theorem indexed5_1 : N228IndexedPrefixCertificate.check
    (tableFrame 5) prefixes6 source5_1 indices5_1 = true := by
  decide +kernel

theorem checked5_1 : stepCheck (tableFrame 5) source5_1 prefixes6 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 5) prefixes6 source5_1
    indices5_1 indexed5_1

def source5_2 : List (List Nat) := [[2,11,7,17],[2,11,8,8],[2,11,8,9],[2,11,8,10],[2,11,8,11],[2,11,8,12],[2,11,8,13],[2,11,8,14],[2,11,9,1],[2,11,9,2],[2,11,9,3],[2,11,9,4],[2,11,9,5],[2,11,9,6],[2,11,9,7],[2,11,9,8],[2,11,9,9],[3,2,0,0],[3,2,0,1],[3,2,0,2],[3,2,0,3],[3,2,0,4],[3,2,0,5],[3,2,0,6],[3,2,0,7],[3,2,0,8],[3,2,0,9],[3,2,0,10],[3,2,1,5],[3,2,1,6],[3,2,1,7],[3,2,1,8]]

def indices5_2 : List (Nat × Nat) := [(141,142),(143,144),(145,155),(146,147),(148,149),(150,151),(152,153),(154,155),(68,69),(70,71),(72,73),(74,75),(76,77),(78,79),(80,81),(82,83),(74,156),(157,158),(159,160),(161,162),(163,164),(165,166),(167,168),(169,170),(171,172),(173,174),(175,178),(176,177),(179,180),(181,182),(183,184),(185,186)]

theorem indexed5_2 : N228IndexedPrefixCertificate.check
    (tableFrame 5) prefixes6 source5_2 indices5_2 = true := by
  decide +kernel

theorem checked5_2 : stepCheck (tableFrame 5) source5_2 prefixes6 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 5) prefixes6 source5_2
    indices5_2 indexed5_2

def source5_3 : List (List Nat) := [[3,2,1,9],[3,2,1,10],[3,2,1,11],[3,2,2,2],[3,2,2,3],[3,2,2,4],[3,2,2,5],[3,2,2,6],[3,2,2,7],[3,2,2,8],[3,2,2,9],[3,2,2,10],[3,2,2,11],[3,2,2,12],[3,2,4,10],[3,2,4,11],[3,2,5,13],[3,2,5,14],[3,2,5,15],[3,2,6,6],[3,2,6,7],[3,2,6,8],[3,2,6,9],[3,2,6,10],[3,2,6,11],[3,2,6,12],[3,2,6,13],[3,2,6,14],[3,2,6,15],[3,2,6,16],[3,2,7,16],[3,2,7,17]]

def indices5_3 : List (Nat × Nat) := [(187,192),(188,189),(190,191),(193,194),(195,196),(197,198),(199,200),(201,202),(203,204),(205,206),(207,214),(208,209),(210,211),(212,213),(215,216),(217,218),(219,220),(221,222),(223,224),(225,226),(227,228),(229,230),(231,241),(232,233),(234,235),(236,237),(238,239),(240,241),(242,243),(244,245),(246,247),(248,249)]

theorem indexed5_3 : N228IndexedPrefixCertificate.check
    (tableFrame 5) prefixes6 source5_3 indices5_3 = true := by
  decide +kernel

theorem checked5_3 : stepCheck (tableFrame 5) source5_3 prefixes6 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 5) prefixes6 source5_3
    indices5_3 indexed5_3

def source5_4 : List (List Nat) := [[3,2,8,8],[3,3,2,0],[3,3,2,1],[3,3,2,2],[3,3,3,11],[3,3,4,2],[3,3,4,3],[3,3,4,4],[3,3,4,5],[3,3,4,6],[3,3,5,3],[3,3,5,4],[3,3,5,5],[3,3,5,6],[3,3,5,7],[3,3,5,8],[3,3,5,9],[3,3,5,10],[3,3,5,11],[3,3,5,12],[3,3,5,13],[3,3,6,4],[3,3,6,5],[3,3,6,6],[3,3,6,7],[3,3,6,8],[3,3,6,9],[3,3,6,10],[3,3,7,15],[3,3,8,6],[3,3,8,7],[3,3,8,8]]

def indices5_4 : List (Nat × Nat) := [(250,251),(252,253),(254,255),(256,257),(258,259),(260,261),(262,263),(264,265),(266,267),(268,269),(270,271),(272,273),(274,275),(276,277),(278,279),(280,281),(282,291),(283,284),(285,286),(287,288),(289,290),(292,293),(294,295),(296,297),(298,299),(300,301),(302,305),(303,304),(306,307),(308,309),(310,311),(312,313)]

theorem indexed5_4 : N228IndexedPrefixCertificate.check
    (tableFrame 5) prefixes6 source5_4 indices5_4 = true := by
  decide +kernel

theorem checked5_4 : stepCheck (tableFrame 5) source5_4 prefixes6 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 5) prefixes6 source5_4
    indices5_4 indexed5_4

def source5_5 : List (List Nat) := [[3,3,8,9],[3,3,8,10],[3,3,8,11],[3,3,8,12],[3,3,8,13],[3,3,8,14],[3,3,9,7],[3,3,9,8],[3,3,9,9],[3,3,9,10],[3,3,9,11],[3,3,9,12],[3,3,9,13],[3,3,9,14],[3,3,9,15],[3,3,9,16],[3,3,9,17],[3,3,10,8],[3,3,10,9],[3,3,10,10],[3,3,10,11],[3,3,10,12],[3,3,10,13],[3,3,10,14],[3,3,10,15],[3,3,10,16],[3,3,10,17],[3,3,10,18],[3,3,11,0],[3,3,11,1],[3,3,11,2],[3,3,11,3]]

def indices5_5 : List (Nat × Nat) := [(314,324),(315,316),(317,318),(319,320),(321,322),(323,324),(325,326),(327,328),(329,380),(371,372),(373,374),(375,376),(377,378),(379,380),(381,382),(383,384),(385,386),(331,332),(330,333),(334,335),(336,337),(338,339),(340,341),(342,343),(344,345),(346,347),(348,349),(350,351),(352,353),(354,355),(356,357),(358,359)]

theorem indexed5_5 : N228IndexedPrefixCertificate.check
    (tableFrame 5) prefixes6 source5_5 indices5_5 = true := by
  decide +kernel

theorem checked5_5 : stepCheck (tableFrame 5) source5_5 prefixes6 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 5) prefixes6 source5_5
    indices5_5 indexed5_5

def source5_6 : List (List Nat) := [[3,3,11,4],[3,3,11,5],[3,3,11,6],[3,3,11,7],[3,3,11,8],[3,3,11,9],[3,4,2,1],[3,4,2,2],[3,4,2,3],[3,4,2,7],[3,4,2,8],[3,4,2,9],[3,4,2,10],[3,4,3,5],[3,4,3,6],[3,4,3,7],[3,4,3,8],[3,4,3,9],[3,4,3,10],[3,4,3,11],[3,4,4,2],[3,4,4,3],[3,4,4,4],[3,4,4,5],[3,4,4,6],[3,4,4,7],[3,4,4,8],[3,4,4,9],[3,4,4,10],[3,4,4,11],[3,4,4,12],[3,4,5,11]]

def indices5_6 : List (Nat × Nat) := [(360,361),(362,363),(364,365),(366,367),(368,369),(360,370),(387,388),(389,390),(391,392),(393,394),(395,396),(397,400),(398,399),(401,402),(403,404),(405,406),(407,408),(409,414),(410,411),(412,413),(415,416),(417,418),(419,420),(421,422),(423,424),(425,426),(427,428),(429,436),(430,431),(432,433),(434,435),(437,438)]

theorem indexed5_6 : N228IndexedPrefixCertificate.check
    (tableFrame 5) prefixes6 source5_6 indices5_6 = true := by
  decide +kernel

theorem checked5_6 : stepCheck (tableFrame 5) source5_6 prefixes6 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 5) prefixes6 source5_6
    indices5_6 indexed5_6

def source5_7 : List (List Nat) := [[3,4,5,12],[3,4,5,13],[3,4,6,4],[3,4,6,5],[3,4,6,6],[3,4,6,7],[3,4,6,8],[3,4,6,9],[3,4,6,10],[3,4,6,11],[3,4,6,12],[3,4,6,13],[3,4,6,14],[3,4,7,13],[3,4,7,14]]

def indices5_7 : List (Nat × Nat) := [(439,440),(441,442),(443,444),(445,446),(447,448),(449,450),(451,452),(453,463),(454,455),(456,457),(458,459),(460,461),(462,463),(464,465),(466,467)]

theorem indexed5_7 : N228IndexedPrefixCertificate.check
    (tableFrame 5) prefixes6 source5_7 indices5_7 = true := by
  decide +kernel

theorem checked5_7 : stepCheck (tableFrame 5) source5_7 prefixes6 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 5) prefixes6 source5_7
    indices5_7 indexed5_7

theorem check5 : stepCheck (tableFrame 5) prefixes5 prefixes6 = true := by
  have hs : prefixes5 = source5_0 ++ source5_1 ++ source5_2 ++ source5_3 ++ source5_4 ++ source5_5 ++ source5_6 ++ source5_7 := rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (checked5_0) checked5_1) checked5_2) checked5_3) checked5_4) checked5_5) checked5_6) checked5_7

theorem step5 (Q Z : List Nat) (hE : Accept (tableFrame 5) Q Z)
    (hp : HasPrefix prefixes5 Q) : HasPrefix prefixes6 Z :=
  transfer (tableFrame 5) prefixes5 prefixes6 Q Z (by decide)
    (by decide) (by decide) check5 hp hE

#print axioms step5
end N228RootPrefix173Third

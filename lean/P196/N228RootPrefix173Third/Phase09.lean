import P196.N228RootPrefix173Third.Data

namespace N228RootPrefix173Third
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source9_0 : List (List Nat) := [[7,10,0],[7,10,1],[7,10,2],[7,10,3],[7,10,4],[7,10,5],[7,10,6],[7,11,8],[7,11,9],[8,4,3],[8,4,4],[8,5,4],[8,5,5],[8,5,6],[8,5,7],[8,5,8],[8,5,9],[8,5,10],[8,5,11],[8,5,12],[8,5,13],[8,5,14],[8,6,5],[8,6,6],[8,6,7],[8,6,8],[8,6,9],[8,6,10],[8,6,11],[8,6,12],[8,6,13],[8,6,14]]

def indices9_0 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem indexed9_0 : N228IndexedPrefixCertificate.check
    (tableFrame 9) prefixes10 source9_0 indices9_0 = true := by
  decide +kernel

theorem checked9_0 : stepCheck (tableFrame 9) source9_0 prefixes10 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 9) prefixes10 source9_0
    indices9_0 indexed9_0

def source9_1 : List (List Nat) := [[8,7,7],[10,1,9],[10,2,0],[10,2,2],[10,2,3],[10,2,4],[10,2,5],[10,2,6],[10,2,7],[10,2,8],[10,2,9],[10,3,0],[10,3,1],[10,3,2],[10,3,3],[10,3,4],[10,3,5],[10,3,6],[10,3,7],[10,3,8],[10,3,9],[10,3,10],[10,3,11],[10,4,1],[10,4,2],[10,4,4],[10,4,5],[10,4,6],[10,4,7],[10,4,8],[10,4,9],[10,4,10]]

def indices9_1 : List (Nat × Nat) := [(0,0),(0,1),(2,3),(4,5),(6,7),(8,9),(10,11),(12,13),(14,15),(16,17),(18,19),(20,21),(22,23),(24,25),(26,27),(28,29),(30,31),(32,33),(34,35),(36,37),(38,43),(39,40),(41,42),(44,45),(46,47),(48,49),(50,51),(52,53),(54,55),(56,57),(58,63),(59,60)]

theorem indexed9_1 : N228IndexedPrefixCertificate.check
    (tableFrame 9) prefixes10 source9_1 indices9_1 = true := by
  decide +kernel

theorem checked9_1 : stepCheck (tableFrame 9) source9_1 prefixes10 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 9) prefixes10 source9_1
    indices9_1 indexed9_1

def source9_2 : List (List Nat) := [[10,4,11],[10,5,3],[10,5,4],[10,5,5],[10,5,6],[10,5,7],[10,5,8],[10,5,9],[10,5,10],[10,5,11],[10,5,12],[10,5,13],[10,6,3],[10,6,4],[10,6,5],[10,6,6],[10,6,7],[10,6,8],[10,6,9],[10,6,10],[10,6,11],[10,6,12],[10,6,13],[10,7,4],[10,7,5],[10,7,6],[10,7,7],[10,7,8],[10,7,9],[10,7,10],[10,7,11],[10,7,12]]

def indices9_2 : List (Nat × Nat) := [(61,62),(64,65),(66,67),(68,69),(70,71),(72,73),(74,75),(76,85),(77,78),(79,80),(81,82),(83,84),(86,87),(88,89),(90,91),(92,93),(94,95),(96,97),(98,107),(99,100),(101,102),(103,104),(105,106),(108,109),(110,111),(112,113),(114,115),(116,117),(118,128),(119,120),(121,122),(123,124)]

theorem indexed9_2 : N228IndexedPrefixCertificate.check
    (tableFrame 9) prefixes10 source9_2 indices9_2 = true := by
  decide +kernel

theorem checked9_2 : stepCheck (tableFrame 9) source9_2 prefixes10 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 9) prefixes10 source9_2
    indices9_2 indexed9_2

def source9_3 : List (List Nat) := [[10,7,13],[10,7,14],[10,7,15],[10,8,5],[10,8,6],[10,8,7],[10,8,8],[10,8,9],[10,8,10],[10,8,11],[10,8,12],[10,8,13],[10,8,14],[10,8,15],[10,9,6],[10,9,7],[10,9,8],[10,9,9],[10,9,10],[10,9,11],[10,9,12],[10,9,13],[10,9,14],[10,9,15],[10,9,16],[10,10,7],[10,10,8],[10,10,9],[10,10,10],[10,10,11],[10,10,12],[10,10,13]]

def indices9_3 : List (Nat × Nat) := [(125,126),(127,128),(129,130),(131,132),(133,134),(135,136),(137,138),(139,149),(140,141),(142,143),(144,145),(146,147),(148,149),(150,151),(53,54),(55,56),(57,58),(49,152),(153,154),(155,156),(157,158),(159,160),(161,162),(163,164),(165,166),(168,169),(170,171),(167,172),(173,174),(175,176),(177,178),(179,180)]

theorem indexed9_3 : N228IndexedPrefixCertificate.check
    (tableFrame 9) prefixes10 source9_3 indices9_3 = true := by
  decide +kernel

theorem checked9_3 : stepCheck (tableFrame 9) source9_3 prefixes10 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 9) prefixes10 source9_3
    indices9_3 indexed9_3

def source9_4 : List (List Nat) := [[10,10,14],[10,10,15],[10,10,16],[10,10,17],[10,10,18],[10,11,8],[10,11,9],[10,11,10],[10,11,11],[10,11,12],[10,11,13],[10,11,14],[10,11,15],[10,11,16],[10,11,17],[10,11,18],[10,12,0],[10,12,1],[10,12,2],[10,12,3],[10,12,4],[10,12,5],[10,12,6],[10,12,7],[10,12,8],[10,12,9],[11,3,0],[11,3,1],[11,3,2],[11,3,3],[11,3,9],[11,3,10]]

def indices9_4 : List (Nat × Nat) := [(181,182),(183,184),(185,186),(187,188),(189,190),(192,193),(191,194),(195,196),(197,198),(199,200),(201,202),(203,204),(205,206),(207,208),(209,210),(211,212),(213,214),(215,216),(217,218),(219,220),(221,222),(223,224),(225,226),(227,228),(229,230),(221,231),(232,233),(234,235),(236,237),(238,239),(240,243),(241,242)]

theorem indexed9_4 : N228IndexedPrefixCertificate.check
    (tableFrame 9) prefixes10 source9_4 indices9_4 = true := by
  decide +kernel

theorem checked9_4 : stepCheck (tableFrame 9) source9_4 prefixes10 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 9) prefixes10 source9_4
    indices9_4 indexed9_4

def source9_5 : List (List Nat) := [[11,4,10],[11,4,11],[11,5,2],[11,5,3],[11,5,4],[11,5,5],[11,5,6],[11,5,7],[11,5,8],[11,7,5],[11,7,6],[11,7,7],[11,7,13],[11,7,14],[11,10,16],[11,10,17],[11,11,8],[11,11,9],[11,11,10],[11,11,11],[11,11,12],[11,11,13],[11,11,14],[14,12,5],[14,12,6],[14,12,7],[14,12,8],[14,12,9],[14,12,10],[14,12,11],[14,12,12],[14,12,13]]

def indices9_5 : List (Nat × Nat) := [(244,245),(246,247),(248,249),(250,251),(252,253),(254,255),(256,257),(258,259),(260,261),(262,263),(264,265),(266,267),(268,269),(270,271),(272,273),(274,275),(277,278),(276,279),(280,281),(282,283),(284,285),(286,287),(288,289),(291,292),(293,294),(295,296),(297,298),(290,299),(300,301),(302,303),(304,305),(306,307)]

theorem indexed9_5 : N228IndexedPrefixCertificate.check
    (tableFrame 9) prefixes10 source9_5 indices9_5 = true := by
  decide +kernel

theorem checked9_5 : stepCheck (tableFrame 9) source9_5 prefixes10 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 9) prefixes10 source9_5
    indices9_5 indexed9_5

def source9_6 : List (List Nat) := [[14,12,14],[14,12,15],[14,13,6],[14,13,7],[14,13,8],[14,14,7],[14,14,8],[14,14,9],[14,14,10],[14,14,11],[14,14,12],[14,14,13],[14,14,14],[14,14,15],[14,14,16],[14,14,17],[14,15,8],[14,15,9],[14,15,14],[14,15,15],[14,15,16],[14,15,17],[14,15,18],[14,16,0],[14,16,1],[14,16,2],[14,16,3],[14,16,4],[14,16,5],[14,16,6],[14,16,7],[14,16,8]]

def indices9_6 : List (Nat × Nat) := [(308,309),(310,311),(312,313),(314,315),(316,317),(319,320),(321,322),(318,323),(324,325),(326,327),(328,329),(330,331),(332,333),(334,335),(336,337),(338,339),(341,342),(340,343),(344,345),(346,347),(348,349),(350,351),(352,353),(354,355),(356,357),(358,359),(360,361),(362,363),(364,365),(366,367),(368,369),(370,371)]

theorem indexed9_6 : N228IndexedPrefixCertificate.check
    (tableFrame 9) prefixes10 source9_6 indices9_6 = true := by
  decide +kernel

theorem checked9_6 : stepCheck (tableFrame 9) source9_6 prefixes10 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 9) prefixes10 source9_6
    indices9_6 indexed9_6

def source9_7 : List (List Nat) := [[14,16,9],[15,7,0],[15,7,1],[15,7,2],[15,7,3],[15,7,4],[15,7,5],[15,7,6],[15,8,0],[15,8,1],[15,8,2],[15,8,3],[15,8,4],[15,8,5],[15,8,6],[15,8,7],[15,8,8],[15,8,9],[15,8,10],[15,8,11],[15,9,2],[15,10,2],[15,10,3],[15,10,4],[15,10,5],[15,10,6],[15,10,7],[15,10,8],[15,10,9],[15,10,10],[15,10,11],[15,10,12]]

def indices9_7 : List (Nat × Nat) := [(362,372),(375,376),(377,378),(379,380),(381,382),(383,384),(385,386),(387,388),(389,390),(391,392),(393,394),(395,396),(397,398),(399,400),(401,402),(403,404),(405,406),(407,412),(408,409),(410,411),(373,374),(413,414),(415,416),(417,418),(419,420),(421,422),(423,424),(425,426),(417,427),(428,429),(430,431),(432,433)]

theorem indexed9_7 : N228IndexedPrefixCertificate.check
    (tableFrame 9) prefixes10 source9_7 indices9_7 = true := by
  decide +kernel

theorem checked9_7 : stepCheck (tableFrame 9) source9_7 prefixes10 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 9) prefixes10 source9_7
    indices9_7 indexed9_7

def source9_8 : List (List Nat) := [[15,12,11],[15,12,12],[15,12,13],[15,12,14],[15,14,16],[15,14,17],[15,15,8],[15,15,9],[15,15,10],[15,15,11],[15,15,12],[15,15,13],[15,15,14],[15,15,15],[15,15,16],[15,15,17],[15,15,18],[15,16,18],[15,17,5],[15,17,6],[15,17,7],[15,17,8],[15,17,9],[16,14,13],[16,14,14],[16,14,15],[16,15,6],[16,15,7],[16,15,8],[16,16,7],[16,16,8],[16,16,9]]

def indices9_8 : List (Nat × Nat) := [(434,435),(436,437),(438,439),(440,441),(442,443),(444,445),(447,448),(446,449),(450,451),(452,453),(454,455),(456,457),(458,459),(460,461),(462,463),(464,465),(466,467),(468,469),(471,472),(473,474),(475,476),(477,478),(470,479),(480,481),(482,483),(484,485),(486,487),(488,489),(490,491),(493,494),(495,496),(492,497)]

theorem indexed9_8 : N228IndexedPrefixCertificate.check
    (tableFrame 9) prefixes10 source9_8 indices9_8 = true := by
  decide +kernel

theorem checked9_8 : stepCheck (tableFrame 9) source9_8 prefixes10 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 9) prefixes10 source9_8
    indices9_8 indexed9_8

def source9_9 : List (List Nat) := [[16,16,10],[16,16,11],[16,16,12],[16,16,13],[16,16,14],[16,16,15],[16,16,16],[16,16,17],[16,17,8],[16,17,9],[16,17,10],[16,17,11],[16,17,12],[16,17,16],[16,17,17],[16,17,18],[16,18,0],[16,18,1],[16,18,2],[16,18,3],[16,18,4],[16,18,5],[16,18,6],[16,18,7],[16,18,8],[16,18,9]]

def indices9_9 : List (Nat × Nat) := [(498,499),(500,501),(502,503),(504,505),(506,507),(508,509),(510,511),(512,513),(515,516),(514,517),(518,519),(520,521),(522,523),(524,525),(526,527),(528,529),(530,531),(532,533),(534,535),(536,537),(538,539),(540,541),(542,543),(544,545),(546,547),(538,548)]

theorem indexed9_9 : N228IndexedPrefixCertificate.check
    (tableFrame 9) prefixes10 source9_9 indices9_9 = true := by
  decide +kernel

theorem checked9_9 : stepCheck (tableFrame 9) source9_9 prefixes10 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 9) prefixes10 source9_9
    indices9_9 indexed9_9

theorem check9 : stepCheck (tableFrame 9) prefixes9 prefixes10 = true := by
  have hs : prefixes9 = source9_0 ++ source9_1 ++ source9_2 ++ source9_3 ++ source9_4 ++ source9_5 ++ source9_6 ++ source9_7 ++ source9_8 ++ source9_9 := rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (checked9_0) checked9_1) checked9_2) checked9_3) checked9_4) checked9_5) checked9_6) checked9_7) checked9_8) checked9_9

theorem step9 (Q Z : List Nat) (hE : Accept (tableFrame 9) Q Z)
    (hp : HasPrefix prefixes9 Q) : HasPrefix prefixes10 Z :=
  transfer (tableFrame 9) prefixes9 prefixes10 Q Z (by decide)
    (by decide) (by decide) check9 hp hE

#print axioms step9
end N228RootPrefix173Third

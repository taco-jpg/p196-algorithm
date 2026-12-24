import P196.N228RootPrefix173Third.Data

namespace N228RootPrefix173Third
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source7_0 : List (List Nat) := [[7,7,10,8],[7,7,10,9],[7,7,10,10],[7,7,10,11],[7,7,10,12],[7,7,10,13],[7,7,10,14],[7,7,10,15],[7,7,10,16],[7,7,10,17],[7,7,10,18],[7,8,4,3],[7,8,4,4],[7,8,4,5],[7,8,4,6],[7,8,4,7],[7,8,4,8],[7,8,4,9],[7,8,4,10],[7,8,4,11],[7,8,5,2],[7,8,5,3],[7,8,5,4],[7,8,5,5],[7,8,5,6],[7,8,5,7],[7,8,5,8],[7,8,5,9],[7,8,5,10],[7,8,5,11],[7,8,5,12],[7,8,5,13]]

def indices7_0 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem indexed7_0 : N228IndexedPrefixCertificate.check
    (tableFrame 7) prefixes8 source7_0 indices7_0 = true := by
  decide +kernel

theorem checked7_0 : stepCheck (tableFrame 7) source7_0 prefixes8 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 7) prefixes8 source7_0
    indices7_0 indexed7_0

def source7_1 : List (List Nat) := [[7,8,6,4],[7,8,6,5],[7,8,6,6],[7,8,6,7],[7,8,6,8],[7,8,6,9],[7,8,6,10],[7,8,6,11],[7,8,6,12],[7,8,6,13],[7,8,6,14],[7,8,7,4],[7,8,7,5],[7,8,7,6],[7,8,7,7],[7,8,7,8],[7,8,7,9],[7,8,7,10],[7,8,7,11],[7,8,7,12],[7,8,7,13],[7,8,7,14],[7,8,7,15],[7,8,8,11],[7,8,8,12],[7,8,8,13],[7,8,8,14],[7,8,8,15],[7,8,9,6],[7,8,9,7],[7,8,9,8],[7,8,9,9]]

def indices7_1 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem indexed7_1 : N228IndexedPrefixCertificate.check
    (tableFrame 7) prefixes8 source7_1 indices7_1 = true := by
  decide +kernel

theorem checked7_1 : stepCheck (tableFrame 7) source7_1 prefixes8 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 7) prefixes8 source7_1
    indices7_1 indexed7_1

def source7_2 : List (List Nat) := [[7,8,9,10],[7,8,9,11],[7,8,9,12],[7,8,9,13],[7,8,9,14],[7,8,9,15],[7,8,9,16],[7,8,9,17],[7,8,10,8],[7,8,10,9],[7,8,10,10],[7,8,10,11],[7,8,10,12],[7,8,10,13],[7,8,10,15],[7,8,10,16],[7,8,10,17],[7,8,10,18],[7,8,11,8],[7,8,11,9],[7,8,11,10],[7,8,11,11],[7,8,11,12],[7,8,11,13],[7,8,11,14],[7,8,11,15],[7,8,11,16],[7,8,11,17],[7,8,11,18],[7,8,12,0],[7,8,12,1],[7,8,12,2]]

def indices7_2 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem indexed7_2 : N228IndexedPrefixCertificate.check
    (tableFrame 7) prefixes8 source7_2 indices7_2 = true := by
  decide +kernel

theorem checked7_2 : stepCheck (tableFrame 7) source7_2 prefixes8 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 7) prefixes8 source7_2
    indices7_2 indexed7_2

def source7_3 : List (List Nat) := [[7,8,12,3],[7,8,12,4],[7,8,12,5],[7,8,12,6],[7,8,12,7],[7,8,12,8],[7,8,12,9],[7,9,3,0],[8,11,4,0],[8,11,4,1],[8,11,4,2],[8,11,4,3],[8,11,4,4],[8,11,4,5],[8,11,4,6],[8,11,4,7],[8,11,4,8],[8,11,4,9],[8,11,4,10],[8,11,5,1],[8,11,5,2],[8,11,5,10],[8,11,5,11],[8,11,6,1],[8,11,6,2],[8,11,6,3],[8,11,6,4],[8,11,6,5],[8,11,6,6],[8,11,6,7],[8,11,6,8],[8,11,6,9]]

def indices7_3 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,1),(2,3),(4,5),(6,7),(8,9),(10,11),(12,13),(14,15),(16,17),(18,21),(19,20),(22,23),(24,25),(26,27),(28,29),(30,31),(32,33),(34,35),(36,37),(38,39),(40,41),(42,43),(44,45),(46,51)]

theorem indexed7_3 : N228IndexedPrefixCertificate.check
    (tableFrame 7) prefixes8 source7_3 indices7_3 = true := by
  decide +kernel

theorem checked7_3 : stepCheck (tableFrame 7) source7_3 prefixes8 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 7) prefixes8 source7_3
    indices7_3 indexed7_3

def source7_4 : List (List Nat) := [[8,11,6,10],[8,11,6,11],[8,11,7,3],[8,11,7,4],[8,11,7,5],[8,11,7,6],[8,11,7,7],[8,11,7,8],[8,11,7,9],[8,11,7,10],[8,11,7,11],[8,11,7,12],[8,11,7,13],[8,11,8,3],[8,11,8,4],[8,11,8,5],[8,11,8,6],[8,11,8,7],[8,11,8,8],[8,11,8,9],[8,11,8,10],[8,11,8,11],[8,11,8,12],[8,11,8,13],[8,11,8,14],[8,11,9,5],[8,11,9,6],[8,11,9,7],[8,11,9,8],[8,11,9,9],[8,11,9,10],[8,11,9,14]]

def indices7_4 : List (Nat × Nat) := [(47,48),(49,50),(52,53),(54,55),(56,57),(58,59),(60,61),(62,63),(64,73),(65,66),(67,68),(69,70),(71,72),(74,75),(76,77),(78,79),(80,81),(82,83),(84,85),(86,96),(87,88),(89,90),(91,92),(93,94),(95,96),(11,12),(13,14),(15,16),(17,18),(9,97),(98,99),(100,101)]

theorem indexed7_4 : N228IndexedPrefixCertificate.check
    (tableFrame 7) prefixes8 source7_4 indices7_4 = true := by
  decide +kernel

theorem checked7_4 : stepCheck (tableFrame 7) source7_4 prefixes8 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 7) prefixes8 source7_4
    indices7_4 indexed7_4

def source7_5 : List (List Nat) := [[8,11,9,15],[8,11,10,9],[8,11,10,10],[8,11,10,11],[8,11,10,12],[8,11,11,14],[8,11,11,15],[8,11,13,9],[8,11,13,10],[8,11,13,11],[8,11,13,12],[8,13,7,0],[8,13,7,1],[8,13,7,2],[8,13,7,3],[8,13,7,4],[8,13,7,5],[8,13,7,6],[8,13,7,7],[8,13,7,8],[8,13,7,9],[8,13,7,10],[8,13,8,1],[8,13,8,2],[8,13,8,3],[8,13,8,4],[8,13,8,5],[8,13,8,6],[8,13,8,7],[8,13,8,8],[8,13,8,9],[8,13,9,2]]

def indices7_5 : List (Nat × Nat) := [(102,103),(104,105),(106,107),(108,109),(110,111),(112,113),(114,115),(116,117),(118,119),(120,121),(122,123),(138,139),(140,141),(142,143),(144,145),(146,147),(148,149),(150,151),(152,153),(154,155),(156,159),(157,158),(160,161),(162,163),(164,165),(166,167),(168,169),(170,171),(172,173),(174,175),(176,177),(124,125)]

theorem indexed7_5 : N228IndexedPrefixCertificate.check
    (tableFrame 7) prefixes8 source7_5 indices7_5 = true := by
  decide +kernel

theorem checked7_5 : stepCheck (tableFrame 7) source7_5 prefixes8 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 7) prefixes8 source7_5
    indices7_5 indexed7_5

def source7_6 : List (List Nat) := [[8,13,9,3],[8,13,9,4],[8,13,9,5],[8,13,9,6],[8,13,9,7],[8,13,9,8],[8,13,9,9],[8,13,9,10],[8,13,9,11],[8,13,9,12],[8,13,10,3],[8,13,10,4],[8,13,10,5],[8,13,10,6],[8,13,10,7],[8,13,10,8],[8,13,10,9],[8,13,12,7],[8,13,12,8],[8,13,13,9],[8,13,13,10],[8,13,13,11],[8,13,13,12],[8,13,13,13],[8,13,13,14],[8,13,13,15],[8,13,13,16],[8,13,14,7],[8,13,14,8],[8,13,14,9],[8,13,14,10],[8,13,14,11]]

def indices7_6 : List (Nat × Nat) := [(126,127),(128,129),(130,131),(132,133),(134,135),(136,137),(128,178),(179,180),(181,182),(183,184),(185,186),(187,188),(189,190),(191,192),(193,194),(195,196),(187,197),(198,199),(200,201),(202,203),(204,205),(206,207),(208,209),(210,211),(212,213),(214,215),(216,217),(219,220),(221,222),(218,223),(224,225),(226,227)]

theorem indexed7_6 : N228IndexedPrefixCertificate.check
    (tableFrame 7) prefixes8 source7_6 indices7_6 = true := by
  decide +kernel

theorem checked7_6 : stepCheck (tableFrame 7) source7_6 prefixes8 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 7) prefixes8 source7_6
    indices7_6 indexed7_6

def source7_7 : List (List Nat) := [[8,13,14,12],[8,13,14,13],[8,13,14,14],[8,13,14,15],[8,13,14,16],[8,13,14,17],[8,13,14,18],[8,13,15,14],[8,13,15,15],[8,13,15,16],[8,13,15,17],[8,13,15,18],[8,14,7,8],[8,14,7,9],[8,14,7,10],[8,14,8,1],[8,14,8,2],[8,14,8,3],[8,14,8,4],[8,14,8,5],[8,14,8,6],[8,14,8,7],[8,14,8,8],[8,14,8,9],[8,14,8,10],[8,14,8,11],[8,14,9,3],[8,14,9,4],[8,14,9,5],[8,14,9,6],[8,14,9,7],[8,14,9,8]]

def indices7_7 : List (Nat × Nat) := [(228,229),(230,231),(232,233),(234,235),(236,237),(238,239),(240,241),(242,243),(244,245),(246,247),(248,249),(250,251),(264,265),(266,269),(267,268),(270,271),(272,273),(274,275),(276,277),(278,279),(280,281),(282,283),(284,285),(286,291),(287,288),(289,290),(252,253),(254,255),(256,257),(258,259),(260,261),(262,263)]

theorem indexed7_7 : N228IndexedPrefixCertificate.check
    (tableFrame 7) prefixes8 source7_7 indices7_7 = true := by
  decide +kernel

theorem checked7_7 : stepCheck (tableFrame 7) source7_7 prefixes8 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 7) prefixes8 source7_7
    indices7_7 indexed7_7

def source7_8 : List (List Nat) := [[8,14,9,9],[8,14,9,10],[8,14,9,11],[8,14,9,12],[8,14,10,3],[8,14,16,9],[8,14,16,10],[8,14,16,11],[8,14,16,12],[8,14,16,13],[8,14,16,14],[8,14,16,15],[8,14,16,16],[8,14,16,17],[8,14,16,18],[8,14,17,0],[8,14,17,1],[8,14,17,2],[8,14,17,3],[8,14,17,4],[8,14,17,5],[8,14,17,9],[8,15,10,4],[8,15,10,5],[8,15,10,6],[8,15,10,7],[8,15,10,8],[8,15,10,9],[8,15,11,2],[8,15,11,3],[8,15,11,4],[8,15,11,5]]

def indices7_8 : List (Nat × Nat) := [(254,292),(293,294),(295,296),(297,298),(299,300),(301,302),(303,304),(305,306),(307,308),(309,310),(311,312),(313,314),(315,316),(317,318),(319,320),(321,322),(323,324),(325,326),(327,328),(329,330),(331,332),(329,333),(334,335),(336,337),(338,339),(340,341),(342,343),(334,344),(345,346),(347,348),(349,350),(351,352)]

theorem indexed7_8 : N228IndexedPrefixCertificate.check
    (tableFrame 7) prefixes8 source7_8 indices7_8 = true := by
  decide +kernel

theorem checked7_8 : stepCheck (tableFrame 7) source7_8 prefixes8 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 7) prefixes8 source7_8
    indices7_8 indexed7_8

def source7_9 : List (List Nat) := [[8,15,11,6],[8,15,11,7],[8,15,11,8],[8,15,11,9],[8,15,11,10],[8,15,11,11],[8,15,11,12],[8,15,12,3],[8,15,12,4],[8,15,12,5],[8,15,12,6],[8,15,12,7],[8,15,12,8],[8,15,12,9],[8,15,12,10],[8,15,12,11],[8,15,12,12],[8,15,12,13],[8,15,13,5],[8,15,13,6],[8,15,13,14],[8,15,13,15],[8,15,14,5],[8,15,14,6],[8,15,14,7],[8,15,14,8],[8,15,14,9],[8,15,14,10],[8,15,14,11],[8,15,14,12],[8,15,14,13],[8,15,14,14]]

def indices7_9 : List (Nat × Nat) := [(353,354),(355,356),(357,358),(349,359),(360,361),(362,363),(364,365),(366,367),(368,369),(370,371),(372,373),(374,375),(376,377),(368,378),(379,380),(381,382),(383,384),(385,386),(387,388),(389,390),(391,392),(393,394),(396,397),(398,399),(400,401),(402,403),(395,404),(405,406),(407,408),(409,410),(411,412),(413,414)]

theorem indexed7_9 : N228IndexedPrefixCertificate.check
    (tableFrame 7) prefixes8 source7_9 indices7_9 = true := by
  decide +kernel

theorem checked7_9 : stepCheck (tableFrame 7) source7_9 prefixes8 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 7) prefixes8 source7_9
    indices7_9 indexed7_9

def source7_10 : List (List Nat) := [[8,15,14,15],[8,15,15,7],[8,15,15,8],[8,15,15,9],[8,15,15,10],[8,15,15,16],[8,15,15,17],[8,15,16,9],[8,15,16,10],[8,15,16,11],[8,15,16,12],[8,15,16,13],[8,15,16,14],[8,15,16,15],[8,15,16,16],[8,15,16,17],[8,15,16,18],[8,15,17,9],[8,15,17,10],[8,15,17,11],[8,15,17,12],[8,15,17,13],[8,15,17,14],[8,15,17,18],[8,15,18,9]]

def indices7_10 : List (Nat × Nat) := [(415,416),(418,419),(420,421),(417,422),(423,424),(425,426),(427,428),(429,430),(431,432),(433,434),(435,436),(437,438),(439,440),(441,442),(443,444),(445,446),(447,448),(449,450),(451,452),(453,454),(455,456),(457,458),(459,460),(461,462),(463,464)]

theorem indexed7_10 : N228IndexedPrefixCertificate.check
    (tableFrame 7) prefixes8 source7_10 indices7_10 = true := by
  decide +kernel

theorem checked7_10 : stepCheck (tableFrame 7) source7_10 prefixes8 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 7) prefixes8 source7_10
    indices7_10 indexed7_10

theorem check7 : stepCheck (tableFrame 7) prefixes7 prefixes8 = true := by
  have hs : prefixes7 = source7_0 ++ source7_1 ++ source7_2 ++ source7_3 ++ source7_4 ++ source7_5 ++ source7_6 ++ source7_7 ++ source7_8 ++ source7_9 ++ source7_10 := rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (checked7_0) checked7_1) checked7_2) checked7_3) checked7_4) checked7_5) checked7_6) checked7_7) checked7_8) checked7_9) checked7_10

theorem step7 (Q Z : List Nat) (hE : Accept (tableFrame 7) Q Z)
    (hp : HasPrefix prefixes7 Q) : HasPrefix prefixes8 Z :=
  transfer (tableFrame 7) prefixes7 prefixes8 Q Z (by decide)
    (by decide) (by decide) check7 hp hE

#print axioms step7
end N228RootPrefix173Third

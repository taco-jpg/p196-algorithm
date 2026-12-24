import P196.N228RootPrefix173Third.Data

namespace N228RootPrefix173Third
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source3_0 : List (List Nat) := [[10,9,4,1],[10,9,4,2],[10,9,4,3],[10,9,4,4],[10,9,5,1],[10,9,5,2],[10,9,5,3],[10,9,5,4],[10,9,5,5],[10,9,5,6],[10,9,5,7],[10,9,5,8],[10,9,5,9],[10,9,5,10],[10,9,5,11],[10,9,6,2],[10,9,6,3],[10,9,6,4],[10,9,6,5],[10,9,6,6],[10,9,6,7],[10,9,6,8],[10,9,7,3],[10,9,7,4],[10,9,7,5],[10,9,7,6],[10,9,7,7],[10,9,7,8],[10,9,7,9],[10,9,7,10],[10,9,7,11],[10,9,7,12]]

def indices3_0 : List (Nat × Nat) := [(0,1),(2,3),(4,5),(6,7),(16,17),(18,19),(20,21),(22,23),(24,25),(26,27),(28,29),(30,31),(32,37),(33,34),(35,36),(38,39),(40,41),(42,43),(44,45),(46,47),(48,49),(50,51),(52,53),(54,55),(56,57),(58,59),(60,61),(62,63),(64,73),(65,66),(67,68),(69,70)]

theorem indexed3_0 : N228IndexedPrefixCertificate.check
    (tableFrame 3) prefixes4 source3_0 indices3_0 = true := by
  decide +kernel

theorem checked3_0 : stepCheck (tableFrame 3) source3_0 prefixes4 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 3) prefixes4 source3_0
    indices3_0 indexed3_0

def source3_1 : List (List Nat) := [[10,9,7,13],[10,9,8,4],[10,9,8,5],[10,9,8,6],[10,9,8,7],[10,9,8,8],[10,9,8,9],[10,9,8,10],[10,9,8,11],[10,9,8,12],[10,9,9,5],[10,9,9,6],[10,9,9,7],[10,9,9,8],[10,9,9,9],[10,9,9,10],[10,9,9,11],[10,9,9,12],[10,9,9,13],[10,9,9,14],[10,9,9,15],[10,9,10,6],[10,9,10,7],[10,9,10,8],[10,9,10,9],[10,9,10,10],[10,9,10,11],[10,9,10,12],[10,9,10,13],[10,9,10,14],[10,9,10,15],[10,9,11,17]]

def indices3_1 : List (Nat × Nat) := [(71,72),(74,75),(76,77),(78,79),(80,81),(82,83),(84,91),(85,86),(87,88),(89,90),(8,9),(10,11),(12,13),(14,15),(7,92),(93,94),(95,96),(97,98),(99,100),(101,102),(103,104),(106,107),(108,109),(110,111),(105,112),(113,114),(115,116),(117,118),(119,120),(121,122),(123,124),(125,126)]

theorem indexed3_1 : N228IndexedPrefixCertificate.check
    (tableFrame 3) prefixes4 source3_1 indices3_1 = true := by
  decide +kernel

theorem checked3_1 : stepCheck (tableFrame 3) source3_1 prefixes4 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 3) prefixes4 source3_1
    indices3_1 indexed3_1

def source3_2 : List (List Nat) := [[10,9,12,8],[10,9,12,9],[10,9,12,10],[10,9,12,11],[10,9,12,12],[10,9,12,13],[10,9,12,14],[10,9,12,15],[10,9,12,16],[10,9,12,17],[10,9,12,18],[10,9,13,9],[10,10,4,0],[10,10,4,1],[10,10,4,2],[10,10,4,3],[10,10,4,4],[10,10,4,5],[10,10,4,6],[10,10,4,7],[10,10,4,8],[10,10,4,9],[10,10,4,10],[10,10,5,9],[10,10,5,10],[10,10,5,11],[10,10,6,2],[10,10,6,3],[10,10,6,4],[10,10,6,5],[10,10,6,6],[10,10,6,7]]

def indices3_2 : List (Nat × Nat) := [(128,129),(127,130),(131,132),(133,134),(135,136),(137,138),(139,140),(141,142),(143,144),(145,146),(147,148),(149,150),(151,152),(153,154),(155,156),(157,158),(159,160),(161,162),(163,164),(165,166),(167,168),(169,172),(170,171),(173,178),(174,175),(176,177),(179,180),(181,182),(183,184),(185,186),(187,188),(189,190)]

theorem indexed3_2 : N228IndexedPrefixCertificate.check
    (tableFrame 3) prefixes4 source3_2 indices3_2 = true := by
  decide +kernel

theorem checked3_2 : stepCheck (tableFrame 3) source3_2 prefixes4 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 3) prefixes4 source3_2
    indices3_2 indexed3_2

def source3_3 : List (List Nat) := [[10,10,6,8],[10,10,6,9],[10,10,6,10],[10,10,6,11],[10,10,6,12],[10,10,7,9],[10,10,7,10],[10,10,7,11],[10,10,7,12],[10,10,7,13],[10,10,8,4],[10,10,8,5],[10,10,8,6],[10,10,8,7],[10,10,8,8],[10,10,8,9],[10,10,8,10],[10,10,8,11],[10,10,8,12],[10,10,8,13],[10,10,8,14],[10,10,9,13],[10,10,9,14],[10,10,9,15],[10,10,10,6],[10,10,10,7],[10,10,10,8],[10,10,10,9],[10,10,10,10],[10,10,10,11],[10,10,10,12],[10,10,10,13]]

def indices3_3 : List (Nat × Nat) := [(191,192),(193,200),(194,195),(196,197),(198,199),(201,210),(202,203),(204,205),(206,207),(208,209),(211,212),(213,214),(215,216),(217,218),(219,220),(221,231),(222,223),(224,225),(226,227),(228,229),(230,231),(232,233),(234,235),(236,237),(239,240),(241,242),(243,244),(238,245),(246,247),(248,249),(250,251),(252,253)]

theorem indexed3_3 : N228IndexedPrefixCertificate.check
    (tableFrame 3) prefixes4 source3_3 indices3_3 = true := by
  decide +kernel

theorem checked3_3 : stepCheck (tableFrame 3) source3_3 prefixes4 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 3) prefixes4 source3_3
    indices3_3 indexed3_3

def source3_4 : List (List Nat) := [[10,10,10,14],[10,10,10,15],[10,10,10,16],[10,10,11,8],[10,10,11,9],[10,10,11,10],[10,10,11,11],[10,10,11,12],[10,10,11,13],[10,10,11,14],[10,10,11,15],[10,10,11,16],[10,10,11,17],[10,10,12,8]]

def indices3_4 : List (Nat × Nat) := [(254,255),(256,257),(258,259),(261,262),(260,263),(264,265),(266,267),(268,269),(270,271),(272,273),(274,275),(276,277),(278,279),(280,281)]

theorem indexed3_4 : N228IndexedPrefixCertificate.check
    (tableFrame 3) prefixes4 source3_4 indices3_4 = true := by
  decide +kernel

theorem checked3_4 : stepCheck (tableFrame 3) source3_4 prefixes4 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 3) prefixes4 source3_4
    indices3_4 indexed3_4

theorem check3 : stepCheck (tableFrame 3) prefixes3 prefixes4 = true := by
  have hs : prefixes3 = source3_0 ++ source3_1 ++ source3_2 ++ source3_3 ++ source3_4 := rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    And.intro (And.intro (And.intro (And.intro (checked3_0) checked3_1) checked3_2) checked3_3) checked3_4

theorem step3 (Q Z : List Nat) (hE : Accept (tableFrame 3) Q Z)
    (hp : HasPrefix prefixes3 Q) : HasPrefix prefixes4 Z :=
  transfer (tableFrame 3) prefixes3 prefixes4 Q Z (by decide)
    (by decide) (by decide) check3 hp hE

#print axioms step3
end N228RootPrefix173Third

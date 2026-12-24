import P196.N228RootPrefix173Third.Data

namespace N228RootPrefix173Third
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source0_0 : List (List Nat) := [[17,3,1,0],[17,3,1,1],[17,3,1,2],[17,3,1,3],[17,3,1,9],[17,3,1,10],[17,3,1,11],[17,3,1,12],[17,3,1,18],[17,3,2,0],[17,3,2,1],[17,3,2,2],[17,3,2,3],[17,3,2,4],[17,3,2,5],[17,3,2,6],[17,3,2,7],[17,3,2,8],[17,3,2,9],[17,3,2,10],[17,3,2,11],[17,3,2,12],[17,3,2,13],[17,3,2,14],[17,3,2,15],[17,3,2,16],[17,3,2,17],[17,3,2,18],[17,3,3,0],[17,3,3,1],[17,3,3,2],[17,3,3,3]]

def indices0_0 : List (Nat × Nat) := [(1,1),(2,2),(3,3),(4,4),(5,6),(2,2),(3,3),(4,4),(5,5),(8,8),(9,9),(10,10),(11,11),(12,12),(13,13),(14,14),(15,15),(16,16),(17,18),(9,9),(10,10),(11,11),(12,12),(13,13),(14,14),(15,15),(16,16),(17,17),(20,20),(21,21),(22,22),(23,23)]

theorem indexed0_0 : N228IndexedPrefixCertificate.check
    (tableFrame 0) prefixes1 source0_0 indices0_0 = true := by
  decide +kernel

theorem checked0_0 : stepCheck (tableFrame 0) source0_0 prefixes1 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 0) prefixes1 source0_0
    indices0_0 indexed0_0

def source0_1 : List (List Nat) := [[17,3,3,4],[17,3,3,5],[17,3,3,6],[17,3,3,7],[17,3,3,8],[17,3,3,9],[17,3,3,10],[17,3,3,11],[17,3,3,12],[17,3,3,13],[17,3,3,14],[17,3,3,15],[17,3,3,16],[17,3,3,17],[17,3,3,18],[17,3,4,0],[17,3,4,1],[17,3,4,2],[17,3,4,3],[17,3,4,4],[17,3,4,5],[17,3,4,6],[17,3,4,7],[17,3,4,8],[17,3,4,9],[17,3,4,10],[17,3,4,11],[17,3,4,12],[17,3,4,13],[17,3,4,14],[17,3,4,15],[17,3,4,16]]

def indices0_1 : List (Nat × Nat) := [(24,24),(25,25),(26,26),(27,27),(28,28),(29,30),(21,21),(22,22),(23,23),(24,24),(25,25),(26,26),(27,27),(28,28),(29,29),(32,32),(33,33),(34,34),(35,35),(36,36),(37,37),(38,38),(39,39),(40,40),(41,42),(33,33),(34,34),(35,35),(36,36),(37,37),(38,38),(39,39)]

theorem indexed0_1 : N228IndexedPrefixCertificate.check
    (tableFrame 0) prefixes1 source0_1 indices0_1 = true := by
  decide +kernel

theorem checked0_1 : stepCheck (tableFrame 0) source0_1 prefixes1 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 0) prefixes1 source0_1
    indices0_1 indexed0_1

def source0_2 : List (List Nat) := [[17,3,4,17],[17,3,4,18],[17,3,5,4],[17,3,5,5],[17,3,5,6],[17,3,5,7],[17,3,5,8],[17,3,5,9],[17,3,5,13],[17,3,5,14],[17,3,5,15],[17,3,5,16],[17,3,5,17],[17,3,5,18],[17,3,6,3],[17,3,6,4],[17,3,6,5],[17,3,6,6],[17,3,6,7],[17,3,6,8],[17,3,6,9],[17,3,6,12],[17,3,6,13],[17,3,6,14],[17,3,6,15],[17,3,6,16],[17,3,6,17],[17,3,6,18],[17,3,7,1],[17,3,7,2],[17,3,7,3],[17,3,7,4]]

def indices0_2 : List (Nat × Nat) := [(40,40),(41,41),(43,43),(44,44),(45,45),(46,46),(47,47),(48,49),(43,43),(44,44),(45,45),(46,46),(47,47),(48,48),(50,50),(51,51),(52,52),(53,53),(54,54),(55,55),(56,57),(50,50),(51,51),(52,52),(53,53),(54,54),(55,55),(56,56),(58,58),(59,59),(60,60),(61,61)]

theorem indexed0_2 : N228IndexedPrefixCertificate.check
    (tableFrame 0) prefixes1 source0_2 indices0_2 = true := by
  decide +kernel

theorem checked0_2 : stepCheck (tableFrame 0) source0_2 prefixes1 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 0) prefixes1 source0_2
    indices0_2 indexed0_2

def source0_3 : List (List Nat) := [[17,3,7,5],[17,3,7,6],[17,3,7,7],[17,3,7,8],[17,3,7,9],[17,3,7,10],[17,3,7,11],[17,3,7,12],[17,3,7,13],[17,3,7,14],[17,3,7,15],[17,3,7,16],[17,3,7,17],[17,3,7,18],[17,3,8,0],[17,3,8,1],[17,3,8,2],[17,3,8,3],[17,3,8,4],[17,3,8,5],[17,3,8,6],[17,3,8,7],[17,3,8,8],[17,3,8,9],[17,3,8,10],[17,3,8,11],[17,3,8,12],[17,3,8,13],[17,3,8,14],[17,3,8,15],[17,3,8,16],[17,3,8,17]]

def indices0_3 : List (Nat × Nat) := [(62,62),(63,63),(64,64),(65,65),(66,67),(58,58),(59,59),(60,60),(61,61),(62,62),(63,63),(64,64),(65,65),(66,66),(69,69),(70,70),(71,71),(72,72),(73,73),(74,74),(75,75),(76,76),(77,77),(78,79),(70,70),(71,71),(72,72),(73,73),(74,74),(75,75),(76,76),(77,77)]

theorem indexed0_3 : N228IndexedPrefixCertificate.check
    (tableFrame 0) prefixes1 source0_3 indices0_3 = true := by
  decide +kernel

theorem checked0_3 : stepCheck (tableFrame 0) source0_3 prefixes1 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 0) prefixes1 source0_3
    indices0_3 indexed0_3

def source0_4 : List (List Nat) := [[17,3,8,18],[17,3,9,0],[17,3,9,1],[17,3,9,2],[17,3,9,3],[17,3,9,4],[17,3,9,5],[17,3,9,6],[17,3,9,7],[17,3,9,8],[17,3,9,9],[17,3,9,10],[17,3,9,11],[17,3,9,12],[17,3,9,13],[17,3,9,14],[17,3,9,15],[17,3,9,16],[17,3,9,17],[17,3,9,18],[17,3,10,0],[17,3,10,1],[17,3,10,2],[17,3,10,3],[17,3,10,9],[17,3,10,10],[17,3,10,11],[17,3,10,12],[17,3,10,18],[17,3,11,0],[17,3,11,1],[17,3,11,2]]

def indices0_4 : List (Nat × Nat) := [(78,78),(81,81),(82,82),(83,83),(84,84),(85,85),(86,86),(87,87),(88,88),(89,89),(90,100),(91,91),(92,92),(93,93),(94,94),(95,95),(96,96),(97,97),(98,98),(99,99),(1,1),(2,2),(3,3),(4,4),(0,1),(2,2),(3,3),(4,4),(5,5),(8,8),(9,9),(10,10)]

theorem indexed0_4 : N228IndexedPrefixCertificate.check
    (tableFrame 0) prefixes1 source0_4 indices0_4 = true := by
  decide +kernel

theorem checked0_4 : stepCheck (tableFrame 0) source0_4 prefixes1 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 0) prefixes1 source0_4
    indices0_4 indexed0_4

def source0_5 : List (List Nat) := [[17,3,11,3],[17,3,11,4],[17,3,11,5],[17,3,11,6],[17,3,11,7],[17,3,11,8],[17,3,11,9],[17,3,11,10],[17,3,11,11],[17,3,11,12],[17,3,11,13],[17,3,11,14],[17,3,11,15],[17,3,11,16],[17,3,11,17],[17,3,11,18],[17,3,12,0],[17,3,12,1],[17,3,12,2],[17,3,12,3],[17,3,12,4],[17,3,12,5],[17,3,12,6],[17,3,12,7],[17,3,12,8],[17,3,12,9],[17,3,12,10],[17,3,12,11],[17,3,12,12],[17,3,12,13],[17,3,12,14],[17,3,12,15]]

def indices0_5 : List (Nat × Nat) := [(11,11),(12,12),(13,13),(14,14),(15,15),(16,16),(7,8),(9,9),(10,10),(11,11),(12,12),(13,13),(14,14),(15,15),(16,16),(17,17),(20,20),(21,21),(22,22),(23,23),(24,24),(25,25),(26,26),(27,27),(28,28),(19,20),(21,21),(22,22),(23,23),(24,24),(25,25),(26,26)]

theorem indexed0_5 : N228IndexedPrefixCertificate.check
    (tableFrame 0) prefixes1 source0_5 indices0_5 = true := by
  decide +kernel

theorem checked0_5 : stepCheck (tableFrame 0) source0_5 prefixes1 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 0) prefixes1 source0_5
    indices0_5 indexed0_5

def source0_6 : List (List Nat) := [[17,3,12,16],[17,3,12,17],[17,3,12,18],[17,3,13,0],[17,3,13,1],[17,3,13,2],[17,3,13,3],[17,3,13,4],[17,3,13,5],[17,3,13,6],[17,3,13,7],[17,3,13,8],[17,3,13,9],[17,3,13,10],[17,3,13,11],[17,3,13,12],[17,3,13,13],[17,3,13,14],[17,3,13,15],[17,3,13,16],[17,3,13,17],[17,3,13,18],[17,3,14,4],[17,3,14,5],[17,3,14,6],[17,3,14,7],[17,3,14,8],[17,3,14,13],[17,3,14,14],[17,3,14,15],[17,3,14,16],[17,3,14,17]]

def indices0_6 : List (Nat × Nat) := [(27,27),(28,28),(29,29),(32,32),(33,33),(34,34),(35,35),(36,36),(37,37),(38,38),(39,39),(40,40),(31,32),(33,33),(34,34),(35,35),(36,36),(37,37),(38,38),(39,39),(40,40),(41,41),(43,43),(44,44),(45,45),(46,46),(47,47),(43,43),(44,44),(45,45),(46,46),(47,47)]

theorem indexed0_6 : N228IndexedPrefixCertificate.check
    (tableFrame 0) prefixes1 source0_6 indices0_6 = true := by
  decide +kernel

theorem checked0_6 : stepCheck (tableFrame 0) source0_6 prefixes1 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 0) prefixes1 source0_6
    indices0_6 indexed0_6

def source0_7 : List (List Nat) := [[17,3,14,18],[17,3,15,3],[17,3,15,4],[17,3,15,5],[17,3,15,6],[17,3,15,7],[17,3,15,8],[17,3,15,12],[17,3,15,13],[17,3,15,14],[17,3,15,15],[17,3,15,16],[17,3,15,17],[17,3,15,18],[17,3,16,1],[17,3,16,2],[17,3,16,3],[17,3,16,4],[17,3,16,5],[17,3,16,6],[17,3,16,7],[17,3,16,8],[17,3,16,10],[17,3,16,11],[17,3,16,12],[17,3,16,13],[17,3,16,14],[17,3,16,15],[17,3,16,16],[17,3,16,17],[17,3,16,18],[17,3,17,0]]

def indices0_7 : List (Nat × Nat) := [(48,48),(50,50),(51,51),(52,52),(53,53),(54,54),(55,55),(50,50),(51,51),(52,52),(53,53),(54,54),(55,55),(56,56),(58,58),(59,59),(60,60),(61,61),(62,62),(63,63),(64,64),(65,65),(58,58),(59,59),(60,60),(61,61),(62,62),(63,63),(64,64),(65,65),(66,66),(69,69)]

theorem indexed0_7 : N228IndexedPrefixCertificate.check
    (tableFrame 0) prefixes1 source0_7 indices0_7 = true := by
  decide +kernel

theorem checked0_7 : stepCheck (tableFrame 0) source0_7 prefixes1 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 0) prefixes1 source0_7
    indices0_7 indexed0_7

def source0_8 : List (List Nat) := [[17,3,17,1],[17,3,17,2],[17,3,17,3],[17,3,17,4],[17,3,17,5],[17,3,17,6],[17,3,17,7],[17,3,17,8],[17,3,17,9],[17,3,17,10],[17,3,17,11],[17,3,17,12],[17,3,17,13],[17,3,17,14],[17,3,17,15],[17,3,17,16],[17,3,17,17],[17,3,17,18],[17,3,18,0],[17,3,18,1],[17,3,18,2],[17,3,18,3],[17,3,18,4],[17,3,18,5],[17,3,18,6],[17,3,18,7],[17,3,18,8],[17,3,18,9],[17,3,18,10],[17,3,18,11],[17,3,18,12],[17,3,18,13]]

def indices0_8 : List (Nat × Nat) := [(70,70),(71,71),(72,72),(73,73),(74,74),(75,75),(76,76),(77,77),(68,69),(70,70),(71,71),(72,72),(73,73),(74,74),(75,75),(76,76),(77,77),(78,78),(81,81),(82,82),(83,83),(84,84),(85,85),(86,86),(87,87),(88,88),(89,89),(80,81),(82,82),(83,83),(84,84),(85,85)]

theorem indexed0_8 : N228IndexedPrefixCertificate.check
    (tableFrame 0) prefixes1 source0_8 indices0_8 = true := by
  decide +kernel

theorem checked0_8 : stepCheck (tableFrame 0) source0_8 prefixes1 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 0) prefixes1 source0_8
    indices0_8 indexed0_8

def source0_9 : List (List Nat) := [[17,3,18,14],[17,3,18,15],[17,3,18,16],[17,3,18,17],[17,3,18,18]]

def indices0_9 : List (Nat × Nat) := [(86,86),(87,87),(88,88),(89,89),(90,90)]

theorem indexed0_9 : N228IndexedPrefixCertificate.check
    (tableFrame 0) prefixes1 source0_9 indices0_9 = true := by
  decide +kernel

theorem checked0_9 : stepCheck (tableFrame 0) source0_9 prefixes1 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 0) prefixes1 source0_9
    indices0_9 indexed0_9

theorem check0 : stepCheck (tableFrame 0) prefixes0 prefixes1 = true := by
  have hs : prefixes0 = source0_0 ++ source0_1 ++ source0_2 ++ source0_3 ++ source0_4 ++ source0_5 ++ source0_6 ++ source0_7 ++ source0_8 ++ source0_9 := rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (checked0_0) checked0_1) checked0_2) checked0_3) checked0_4) checked0_5) checked0_6) checked0_7) checked0_8) checked0_9

theorem step0 (Q Z : List Nat) (hE : Accept (tableFrame 0) Q Z)
    (hp : HasPrefix prefixes0 Q) : HasPrefix prefixes1 Z :=
  transfer (tableFrame 0) prefixes0 prefixes1 Q Z (by decide)
    (by decide) (by decide) check0 hp hE

#print axioms step0
end N228RootPrefix173Third

import P196.N228RootPrefix856744545.Data
import P196.N228IndexedPrefixCertificate.Basic
import P196.N76LiteralBridge.Adapter

namespace N228RootPrefix856744545
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

def source12_00 : List (List Nat) := [[0,2,15,16,2,15,6,18],[0,2,15,16,2,15,7,0],[0,2,15,16,2,15,7,1],[0,2,15,16,2,15,7,6],[0,2,15,16,2,15,7,7],[0,2,15,16,2,15,7,8],[0,2,15,16,2,15,7,9],[0,2,15,16,2,15,7,10],[0,2,15,16,2,15,7,11],[0,2,15,16,2,15,7,12],[0,2,15,16,2,15,7,13],[0,2,15,16,2,15,7,14],[0,2,15,16,2,15,7,15],[0,2,15,16,2,15,7,16],[0,2,15,16,2,15,7,17],[0,2,15,16,2,15,8,0],[0,2,15,16,2,15,8,1],[0,2,15,16,2,15,8,2],[0,2,15,16,2,15,8,3],[0,2,15,16,2,15,8,4],[0,2,15,16,2,15,8,5],[0,2,15,16,2,15,8,6],[0,2,15,16,2,15,8,7],[0,2,15,16,2,15,8,8],[0,2,15,16,2,15,8,9],[0,2,15,16,2,15,8,10],[0,2,15,16,2,15,8,11],[0,2,15,16,2,15,8,12],[0,2,15,16,2,15,8,13],[0,2,15,16,2,15,8,14],[0,2,15,16,2,15,8,15],[0,2,15,16,2,16,5,13]]
def indices12_00 : List (Nat × Nat) := [(0,0),(1,1),(2,2),(7,7),(8,8),(9,9),(10,11),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(9,9),(12,12),(13,13),(14,14),(15,15),(16,16),(17,17),(18,18),(19,19),(20,20),(21,22),(13,13),(14,14),(15,15),(16,16),(17,17),(18,18),(23,23)]

theorem indexed12_00 : N228IndexedPrefixCertificate.check
    (tableFrame 12) prefixes13 source12_00 indices12_00 = true := by
  decide +kernel

theorem check12_00 : stepCheck (tableFrame 12) source12_00 prefixes13 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 12) prefixes13
    source12_00 indices12_00 indexed12_00

def source12_01 : List (List Nat) := [[0,2,15,16,2,16,5,14],[0,2,15,16,2,16,5,15],[0,2,15,16,2,16,5,16],[0,2,15,16,2,16,5,17],[0,2,15,16,2,16,5,18],[0,3,17,0,2,10,14,8],[0,3,17,0,2,10,14,9],[0,3,17,0,2,10,14,10],[0,3,17,0,2,10,14,11],[0,3,17,0,2,10,14,12],[0,3,17,0,2,10,14,13],[0,3,17,0,2,10,14,14],[0,3,17,0,2,10,14,15],[0,3,17,0,2,10,14,16],[0,3,17,0,2,10,14,17],[0,3,17,0,2,10,14,18],[0,3,17,0,2,10,15,0],[0,3,17,0,2,10,15,1],[0,3,17,0,2,10,15,2],[0,3,17,0,2,10,15,3],[0,3,17,0,2,10,15,4],[0,3,17,0,2,10,15,5],[0,3,17,0,2,10,15,9],[0,3,17,0,2,10,16,6],[0,3,17,0,2,10,16,7],[0,3,17,0,2,10,16,8],[0,3,17,0,2,10,16,9],[0,3,17,0,2,10,16,10],[0,3,17,0,2,10,16,11],[0,3,17,0,2,10,16,16],[0,3,17,0,2,10,16,17],[0,3,17,0,2,10,16,18]]
def indices12_01 : List (Nat × Nat) := [(24,24),(25,25),(26,26),(27,27),(28,28),(38,38),(29,30),(31,31),(32,32),(33,33),(34,34),(35,35),(36,36),(37,37),(38,38),(39,39),(41,41),(42,42),(43,43),(44,44),(45,45),(46,46),(40,41),(51,51),(52,52),(53,53),(47,48),(49,49),(50,50),(52,52),(53,53),(54,54)]

theorem indexed12_01 : N228IndexedPrefixCertificate.check
    (tableFrame 12) prefixes13 source12_01 indices12_01 = true := by
  decide +kernel

theorem check12_01 : stepCheck (tableFrame 12) source12_01 prefixes13 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 12) prefixes13
    source12_01 indices12_01 indexed12_01

def source12_02 : List (List Nat) := [[0,3,17,0,2,10,17,0],[0,3,17,0,2,10,17,1],[0,3,17,0,2,10,17,2],[0,3,17,0,2,10,17,3],[0,3,17,0,2,10,17,4],[0,3,17,0,2,10,17,5],[0,3,17,0,2,10,17,9],[0,3,17,0,4,16,14,4],[0,3,17,0,4,16,14,5],[0,3,17,0,4,16,14,6],[0,3,17,0,4,16,14,7],[0,3,17,0,4,16,14,8],[0,3,17,0,4,16,14,9],[0,3,17,0,4,16,14,10],[0,3,17,0,4,16,14,11],[0,3,17,0,4,16,14,12],[0,3,17,0,4,16,14,13],[0,3,17,0,4,16,14,14],[0,3,17,0,4,16,14,15],[0,3,17,0,4,16,14,16],[0,3,17,0,4,16,14,17],[0,3,17,0,4,16,15,0],[0,3,17,0,4,16,15,1],[0,3,17,0,4,16,15,2],[0,3,17,0,4,16,15,3],[0,3,17,0,6,10,17,0],[0,3,17,0,6,10,17,1],[0,3,17,0,6,10,17,2],[0,3,17,0,6,10,17,3],[0,3,17,0,6,10,17,4],[0,3,17,0,6,10,17,5],[0,3,17,0,6,10,17,6]]
def indices12_02 : List (Nat × Nat) := [(56,56),(57,57),(58,58),(59,59),(60,60),(61,61),(55,56),(67,67),(68,68),(69,69),(70,70),(71,71),(62,63),(64,64),(65,65),(66,66),(67,67),(68,68),(69,69),(70,70),(71,71),(72,72),(73,73),(74,74),(75,75),(76,76),(77,77),(78,78),(79,79),(80,80),(81,81),(82,82)]

theorem indexed12_02 : N228IndexedPrefixCertificate.check
    (tableFrame 12) prefixes13 source12_02 indices12_02 = true := by
  decide +kernel

theorem check12_02 : stepCheck (tableFrame 12) source12_02 prefixes13 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 12) prefixes13
    source12_02 indices12_02 indexed12_02

def source12_03 : List (List Nat) := [[0,3,17,0,6,10,17,7],[0,3,17,0,6,11,0,9],[0,3,17,0,6,11,1,0],[0,3,17,0,6,11,1,1],[0,3,17,0,6,11,1,2],[0,3,17,0,6,11,1,3],[0,3,17,0,6,11,1,4],[0,3,17,0,6,11,1,5],[0,3,17,0,6,11,1,6],[0,3,17,0,6,11,1,7],[0,3,17,0,6,11,1,8],[0,3,17,0,6,11,1,9],[0,3,17,0,6,11,1,10],[0,3,17,0,6,11,3,13],[0,3,17,0,6,11,3,14],[0,3,17,0,6,11,3,15],[0,3,17,0,6,11,3,16],[0,3,17,0,6,11,3,17],[0,3,17,0,6,11,3,18],[0,3,17,0,6,12,4,18],[0,3,17,0,6,12,5,9],[0,3,17,0,6,12,6,0],[0,3,17,0,6,12,6,1],[0,3,17,0,8,12,17,10],[0,3,17,0,8,12,17,11],[0,3,17,0,8,12,18,12],[0,3,17,0,8,12,18,13],[0,3,17,0,8,12,18,14],[0,3,17,0,8,12,18,15],[0,3,17,0,8,12,18,16],[0,3,17,0,8,12,18,17],[0,3,17,0,8,12,18,18]]
def indices12_03 : List (Nat × Nat) := [(83,83),(84,85),(86,86),(87,87),(88,88),(89,89),(90,90),(91,91),(92,92),(93,93),(94,94),(95,96),(87,87),(97,97),(98,98),(99,99),(100,100),(101,101),(102,102),(103,103),(104,105),(106,106),(107,107),(108,108),(109,109),(110,110),(111,111),(112,112),(113,113),(114,114),(115,115),(116,116)]

theorem indexed12_03 : N228IndexedPrefixCertificate.check
    (tableFrame 12) prefixes13 source12_03 indices12_03 = true := by
  decide +kernel

theorem check12_03 : stepCheck (tableFrame 12) source12_03 prefixes13 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 12) prefixes13
    source12_03 indices12_03 indexed12_03

def source12_04 : List (List Nat) := [[0,3,17,0,8,13,9,0],[0,3,17,0,8,13,9,1],[0,3,17,0,8,13,9,2],[0,3,17,0,8,13,9,3],[0,3,17,0,8,13,9,4],[0,3,17,0,8,13,9,5],[0,3,17,0,8,13,9,9]]
def indices12_04 : List (Nat × Nat) := [(118,118),(119,119),(120,120),(121,121),(122,122),(123,123),(117,124)]

theorem indexed12_04 : N228IndexedPrefixCertificate.check
    (tableFrame 12) prefixes13 source12_04 indices12_04 = true := by
  decide +kernel

theorem check12_04 : stepCheck (tableFrame 12) source12_04 prefixes13 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 12) prefixes13
    source12_04 indices12_04 indexed12_04

theorem check12 : stepCheck (tableFrame 12) prefixes12 prefixes13 = true := by
  change stepCheck (tableFrame 12) (((((source12_00 ++ source12_01) ++ source12_02) ++ source12_03) ++ source12_04)) prefixes13 = true
  simpa only [stepCheck,List.all_append,Bool.and_eq_true] using
    And.intro (And.intro (And.intro (And.intro (check12_00) check12_01) check12_02) check12_03) check12_04

theorem step12 (Q Z : List Nat) (hE : Accept (tableFrame 12) Q Z)
    (hp : HasPrefix prefixes12 Q) : HasPrefix prefixes13 Z :=
  transfer (tableFrame 12) prefixes12 prefixes13 Q Z
    (by decide) (by decide) (by decide) check12 hp hE

def source13_00 : List (List Nat) := [[2,2,8,13,9,8,12,15],[2,2,8,13,9,8,13,7],[2,2,8,13,9,8,13,8],[2,2,8,13,9,8,13,9],[2,2,8,13,9,8,13,10],[2,2,8,13,9,8,13,11],[2,2,8,13,9,8,13,12],[2,2,8,13,9,8,13,13],[2,2,8,13,9,8,13,14],[2,2,8,13,9,8,13,15],[2,2,8,13,9,8,13,16],[2,2,8,13,9,8,13,17],[2,2,8,13,9,8,14,8],[2,2,8,13,9,8,14,9],[2,2,8,13,9,8,14,10],[2,2,8,13,9,8,14,11],[2,2,8,13,9,8,14,12],[2,2,8,13,9,8,14,13],[2,2,8,13,9,8,14,14],[2,2,8,13,9,8,14,15],[2,2,8,13,9,8,14,16],[2,2,8,13,9,8,14,17],[2,2,8,13,9,8,14,18],[2,2,8,13,9,9,12,9],[2,2,8,13,9,9,12,10],[2,2,8,13,9,9,12,11],[2,2,8,13,9,9,12,12],[2,2,8,13,9,9,12,13],[2,2,8,13,9,9,12,14],[2,3,11,8,2,3,6,4],[2,3,11,8,2,3,6,5],[2,3,11,8,2,3,6,6]]
def indices13_00 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(2,2),(2,2),(2,2)]

theorem indexed13_00 : N228IndexedPrefixCertificate.check
    (tableFrame 13) prefixes14 source13_00 indices13_00 = true := by
  decide +kernel

theorem check13_00 : stepCheck (tableFrame 13) source13_00 prefixes14 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 13) prefixes14
    source13_00 indices13_00 indexed13_00

def source13_01 : List (List Nat) := [[2,3,11,8,2,3,6,7],[2,3,11,8,2,3,6,8],[2,3,11,8,2,3,6,9],[2,3,11,8,2,3,6,10],[2,3,11,8,2,3,6,11],[2,3,11,8,2,3,6,12],[2,3,11,8,2,3,6,13],[2,3,11,8,2,3,6,14],[2,3,11,8,2,3,7,5],[2,3,11,8,2,3,7,6],[2,3,11,8,2,3,7,7],[2,3,11,8,2,3,7,8],[2,3,11,8,2,3,7,9],[2,3,11,8,2,3,7,10],[2,3,11,8,2,3,7,11],[2,3,11,8,2,3,8,6],[2,3,11,8,2,3,8,7],[2,3,11,8,2,3,8,8],[2,3,11,8,2,3,8,9],[2,3,11,8,2,3,8,13],[2,3,11,8,2,3,8,14],[2,3,11,8,2,3,8,15],[2,3,11,8,2,3,8,16],[2,3,11,8,2,3,9,7],[2,3,11,8,2,3,9,8],[2,3,11,8,2,3,9,9],[2,3,11,8,2,3,9,10],[2,3,11,8,2,3,9,11],[2,3,11,8,2,3,9,12],[2,3,11,8,2,3,9,13],[2,3,11,8,4,11,12,4],[2,3,11,8,4,11,12,5]]
def indices13_01 : List (Nat × Nat) := [(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,3),(3,3),(3,3),(3,3),(3,3),(4,4),(4,4)]

theorem indexed13_01 : N228IndexedPrefixCertificate.check
    (tableFrame 13) prefixes14 source13_01 indices13_01 = true := by
  decide +kernel

theorem check13_01 : stepCheck (tableFrame 13) source13_01 prefixes14 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 13) prefixes14
    source13_01 indices13_01 indexed13_01

def source13_02 : List (List Nat) := [[2,3,11,8,4,11,12,6],[2,3,11,8,4,11,12,7],[2,3,11,8,4,11,12,8],[2,3,11,8,4,11,12,9],[2,3,11,8,4,11,12,10],[2,3,11,8,4,11,12,11],[2,3,11,8,4,11,12,12],[2,3,11,8,4,11,12,13],[2,3,11,8,4,11,13,6],[2,3,11,8,4,11,13,7],[2,3,11,8,4,11,13,8],[2,3,11,8,4,11,13,9],[2,3,11,8,6,7,9,8],[2,3,11,8,6,7,9,9],[2,3,11,8,6,7,9,10],[2,3,11,8,6,7,9,11],[2,3,11,8,6,7,9,12],[2,3,11,8,6,7,9,13],[2,3,11,8,6,7,9,14],[2,3,11,8,6,7,9,15],[2,3,11,8,6,8,2,9],[2,3,11,8,6,8,2,10],[2,3,11,8,6,8,3,1],[2,3,11,8,6,8,3,2],[2,3,11,8,6,8,3,3],[2,3,11,8,6,8,3,4],[2,3,11,8,6,8,3,5],[2,3,11,8,6,8,3,6],[2,3,11,8,6,8,3,7],[2,3,11,8,6,8,3,8],[2,3,11,8,6,8,3,9],[2,3,11,8,6,8,3,10]]
def indices13_02 : List (Nat × Nat) := [(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(5,5),(5,6),(6,6),(6,6),(6,6),(6,6),(6,6),(6,6),(7,7),(7,7),(7,7),(7,7),(7,7),(7,7),(7,7),(7,7),(7,7),(7,7),(7,7),(7,7)]

theorem indexed13_02 : N228IndexedPrefixCertificate.check
    (tableFrame 13) prefixes14 source13_02 indices13_02 = true := by
  decide +kernel

theorem check13_02 : stepCheck (tableFrame 13) source13_02 prefixes14 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 13) prefixes14
    source13_02 indices13_02 indexed13_02

def source13_03 : List (List Nat) := [[2,3,11,8,6,8,3,11],[2,3,11,8,6,8,5,7],[2,3,11,8,6,8,5,8],[2,3,11,8,6,8,5,9],[2,3,11,8,6,8,5,10],[2,3,11,8,6,8,5,11],[2,3,11,8,6,8,5,12],[2,3,11,8,6,9,7,13],[2,3,11,8,6,9,8,14],[2,3,11,8,6,9,8,15],[2,3,11,8,6,9,9,6],[2,3,11,8,6,9,9,7],[2,3,11,8,8,11,11,9],[2,3,11,8,8,11,11,10],[2,3,11,8,8,11,12,12],[2,3,11,8,8,11,12,13],[2,3,11,8,8,11,12,14],[2,3,11,8,8,11,12,15],[2,3,11,8,8,11,12,16],[2,3,11,8,8,11,12,17],[2,3,11,8,8,11,12,18],[2,3,11,8,8,12,3,9],[2,3,11,8,8,12,3,10],[2,3,11,8,8,12,3,11],[2,3,11,8,8,12,3,12],[2,3,11,8,8,12,3,13],[2,3,11,8,8,12,3,14],[2,3,11,8,8,12,3,15],[2,3,11,8,8,12,4,0]]
def indices13_03 : List (Nat × Nat) := [(7,7),(7,7),(7,7),(7,7),(7,7),(7,7),(7,7),(8,8),(8,8),(8,8),(8,8),(8,8),(9,9),(9,9),(9,9),(9,9),(9,9),(9,9),(9,9),(9,9),(9,9),(10,10),(10,10),(10,10),(10,10),(10,10),(10,10),(10,10),(10,10)]

theorem indexed13_03 : N228IndexedPrefixCertificate.check
    (tableFrame 13) prefixes14 source13_03 indices13_03 = true := by
  decide +kernel

theorem check13_03 : stepCheck (tableFrame 13) source13_03 prefixes14 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 13) prefixes14
    source13_03 indices13_03 indexed13_03

theorem check13 : stepCheck (tableFrame 13) prefixes13 prefixes14 = true := by
  change stepCheck (tableFrame 13) ((((source13_00 ++ source13_01) ++ source13_02) ++ source13_03)) prefixes14 = true
  simpa only [stepCheck,List.all_append,Bool.and_eq_true] using
    And.intro (And.intro (And.intro (check13_00) check13_01) check13_02) check13_03

theorem step13 (Q Z : List Nat) (hE : Accept (tableFrame 13) Q Z)
    (hp : HasPrefix prefixes13 Q) : HasPrefix prefixes14 Z :=
  transfer (tableFrame 13) prefixes13 prefixes14 Q Z
    (by decide) (by decide) (by decide) check13 hp hE

def source14_00 : List (List Nat) := [[4,4,17,6,9,18],[4,4,17,7,0,0],[4,7,2,17,4,6],[4,7,2,17,4,7],[4,7,2,17,9,3],[4,7,2,17,12,14],[4,7,2,17,12,15],[4,7,2,17,12,16],[4,7,2,17,12,18],[4,7,2,17,17,3],[4,7,2,17,17,4]]
def indices14_00 : List (Nat × Nat) := [(0,0),(1,1),(7,7),(8,8),(2,2),(3,3),(4,4),(5,5),(6,6),(9,9),(10,10)]

theorem indexed14_00 : N228IndexedPrefixCertificate.check
    (tableFrame 14) prefixes15 source14_00 indices14_00 = true := by
  decide +kernel

theorem check14_00 : stepCheck (tableFrame 14) source14_00 prefixes15 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 14) prefixes15
    source14_00 indices14_00 indexed14_00

theorem check14 : stepCheck (tableFrame 14) prefixes14 prefixes15 = true :=
  check14_00

theorem step14 (Q Z : List Nat) (hE : Accept (tableFrame 14) Q Z)
    (hp : HasPrefix prefixes14 Q) : HasPrefix prefixes15 Z :=
  transfer (tableFrame 14) prefixes14 prefixes15 Q Z
    (by decide) (by decide) (by decide) check14 hp hE

def source15_00 : List (List Nat) := [[11,8,12,14,16,8],[11,8,12,15,7,0],[11,11,9,10,7,13],[11,11,9,10,11,8],[11,11,9,10,11,9],[11,11,9,10,11,10],[11,11,9,10,11,12],[11,11,9,10,12,10],[11,11,9,10,12,11],[11,11,9,10,16,11],[11,11,9,10,16,12]]
def indices15_00 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(1,1),(1,2),(2,2),(2,2),(3,3),(3,3),(4,4),(4,4)]

theorem indexed15_00 : N228IndexedPrefixCertificate.check
    (tableFrame 15) prefixes16 source15_00 indices15_00 = true := by
  decide +kernel

theorem check15_00 : stepCheck (tableFrame 15) source15_00 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16
    source15_00 indices15_00 indexed15_00

theorem check15 : stepCheck (tableFrame 15) prefixes15 prefixes16 = true :=
  check15_00

theorem step15 (Q Z : List Nat) (hE : Accept (tableFrame 15) Q Z)
    (hp : HasPrefix prefixes15 Q) : HasPrefix prefixes16 Z :=
  transfer (tableFrame 15) prefixes15 prefixes16 Q Z
    (by decide) (by decide) (by decide) check15 hp hE

end N228RootPrefix856744545

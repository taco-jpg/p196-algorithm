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

def source8_00 : List (List Nat) := [[7,6,3,14,1,5,18,2],[7,6,3,14,1,5,18,3],[7,6,3,14,1,5,18,4],[7,6,3,14,1,5,18,5],[7,6,3,14,1,5,18,6],[7,6,3,14,1,5,18,7],[7,6,3,14,1,5,18,8],[7,6,3,14,1,5,18,9],[7,6,3,15,4,2,4,8],[7,6,3,15,4,2,4,9],[7,6,3,15,4,2,4,10],[7,6,3,15,4,2,4,11],[7,6,3,15,4,2,4,12],[7,6,3,15,4,2,4,13],[7,6,3,15,4,2,4,14],[7,6,3,15,4,2,4,15],[7,6,3,15,4,17,11,11],[7,6,3,15,4,17,11,12],[7,6,3,15,4,17,11,13],[7,6,3,15,4,17,11,14],[7,6,3,15,5,0,16,14],[7,6,3,15,5,0,16,15],[7,6,3,15,5,0,17,16],[7,6,3,15,5,0,17,17],[7,6,3,15,5,0,17,18],[7,6,3,15,5,0,18,9],[7,6,3,15,5,9,17,1],[7,6,3,15,5,9,17,2],[7,6,3,15,5,9,17,3],[7,6,3,15,5,9,17,4]]
def indices8_00 : List (Nat × Nat) := [(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(0,1),(15,15),(16,17),(9,9),(10,10),(11,11),(12,12),(13,13),(14,14),(18,18),(19,19),(20,20),(21,21),(22,22),(23,23),(24,24),(25,25),(26,26),(27,28),(29,29),(30,30),(31,31),(32,32)]

theorem indexed8_00 : N228IndexedPrefixCertificate.check
    (tableFrame 8) prefixes9 source8_00 indices8_00 = true := by
  decide +kernel

theorem check8_00 : stepCheck (tableFrame 8) source8_00 prefixes9 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 8) prefixes9
    source8_00 indices8_00 indexed8_00

theorem check8 : stepCheck (tableFrame 8) prefixes8 prefixes9 = true :=
  check8_00

theorem step8 (Q Z : List Nat) (hE : Accept (tableFrame 8) Q Z)
    (hp : HasPrefix prefixes8 Q) : HasPrefix prefixes9 Z :=
  transfer (tableFrame 8) prefixes8 prefixes9 Q Z
    (by decide) (by decide) (by decide) check8 hp hE

def source9_00 : List (List Nat) := [[15,13,9,8,6,6,14,8],[15,13,9,8,6,6,14,9],[15,13,9,8,6,6,14,11],[15,13,9,8,6,6,14,12],[15,13,9,8,6,6,14,13],[15,13,9,8,6,6,14,14],[15,13,9,8,6,6,14,15],[15,13,9,8,6,6,14,16],[15,13,9,8,6,6,14,17],[15,13,9,9,10,6,6,5],[15,13,9,9,10,6,6,6],[15,13,9,9,10,6,6,7],[15,13,9,9,10,6,6,8],[15,13,9,9,10,6,6,9],[15,13,9,9,10,6,6,10],[15,13,9,9,10,6,6,12],[15,13,9,9,10,6,6,13],[15,13,9,9,10,6,6,14],[15,13,9,9,10,12,10,4],[15,13,9,9,10,12,10,5],[15,13,9,9,10,12,10,6],[15,13,9,9,10,12,10,7],[15,13,9,9,11,5,7,12],[15,13,9,9,11,5,7,13],[15,13,9,9,11,5,8,15],[15,13,9,9,11,5,8,16],[15,13,9,9,11,5,8,17],[15,13,9,9,11,5,9,8],[15,13,9,9,11,5,9,9],[15,13,9,9,11,15,7,9],[15,13,9,9,11,15,7,10],[15,13,9,9,11,15,7,11]]
def indices9_00 : List (Nat × Nat) := [(1,2),(0,3),(4,5),(6,7),(8,9),(10,11),(12,13),(14,15),(16,17),(18,19),(20,21),(22,23),(24,25),(26,34),(27,28),(29,30),(31,32),(33,34),(35,36),(37,38),(39,40),(41,42),(43,44),(45,46),(47,48),(49,50),(51,52),(53,54),(55,56),(57,64),(58,59),(60,61)]

theorem indexed9_00 : N228IndexedPrefixCertificate.check
    (tableFrame 9) prefixes10 source9_00 indices9_00 = true := by
  decide +kernel

theorem check9_00 : stepCheck (tableFrame 9) source9_00 prefixes10 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 9) prefixes10
    source9_00 indices9_00 indexed9_00

def source9_01 : List (List Nat) := [[15,13,9,9,11,15,7,12]]
def indices9_01 : List (Nat × Nat) := [(62,63)]

theorem indexed9_01 : N228IndexedPrefixCertificate.check
    (tableFrame 9) prefixes10 source9_01 indices9_01 = true := by
  decide +kernel

theorem check9_01 : stepCheck (tableFrame 9) source9_01 prefixes10 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 9) prefixes10
    source9_01 indices9_01 indexed9_01

theorem check9 : stepCheck (tableFrame 9) prefixes9 prefixes10 = true := by
  change stepCheck (tableFrame 9) ((source9_00 ++ source9_01)) prefixes10 = true
  simpa only [stepCheck,List.all_append,Bool.and_eq_true] using
    And.intro (check9_00) check9_01

theorem step9 (Q Z : List Nat) (hE : Accept (tableFrame 9) Q Z)
    (hp : HasPrefix prefixes9 Q) : HasPrefix prefixes10 Z :=
  transfer (tableFrame 9) prefixes9 prefixes10 Q Z
    (by decide) (by decide) (by decide) check9 hp hE

def source10_00 : List (List Nat) := [[12,7,9,17,12,13,8,9],[12,7,9,17,12,13,8,17],[12,7,9,17,12,13,8,18],[12,7,9,17,12,13,9,0],[12,7,9,17,12,13,9,3],[12,7,9,17,12,13,9,4],[12,7,9,17,12,13,9,5],[12,7,9,17,12,13,9,6],[12,7,9,17,12,13,9,7],[12,7,9,17,12,13,9,8],[12,7,9,17,12,13,9,9],[12,7,9,17,12,13,9,10],[12,7,9,17,12,13,9,11],[12,7,9,17,12,13,9,12],[12,7,9,17,12,13,9,13],[12,7,9,17,12,13,9,14],[12,7,9,17,12,13,9,15],[12,7,9,17,12,13,9,16],[12,8,0,0,1,13,12,10],[12,8,0,0,1,13,12,11],[12,8,0,0,1,13,12,12],[12,8,0,0,1,13,12,13],[12,8,0,0,1,13,12,14],[12,8,0,0,1,13,12,15],[12,8,0,0,1,13,12,16],[12,8,0,0,1,13,12,17],[12,8,0,0,1,13,12,18],[12,8,0,0,1,13,13,0],[12,8,0,0,1,13,13,1],[12,8,0,0,1,13,13,4],[12,8,0,0,1,13,13,5],[12,8,0,0,1,13,13,6]]
def indices10_00 : List (Nat × Nat) := [(17,18),(16,16),(17,17),(1,1),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(0,8),(9,9),(10,10),(11,11),(12,12),(13,13),(14,14),(15,15),(19,19),(20,20),(21,21),(22,22),(23,23),(24,24),(25,25),(26,26),(27,27),(29,29),(30,30),(31,31),(32,32),(33,33)]

theorem indexed10_00 : N228IndexedPrefixCertificate.check
    (tableFrame 10) prefixes11 source10_00 indices10_00 = true := by
  decide +kernel

theorem check10_00 : stepCheck (tableFrame 10) source10_00 prefixes11 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 10) prefixes11
    source10_00 indices10_00 indexed10_00

def source10_01 : List (List Nat) := [[12,8,0,0,1,13,13,7],[12,8,0,0,1,13,13,8],[12,8,0,0,1,13,13,9],[12,8,0,0,2,6,1,9],[12,8,0,0,2,6,1,10],[12,8,0,0,2,6,1,11],[12,8,0,0,2,6,1,12],[12,8,0,0,2,6,1,13],[12,8,0,0,2,6,1,14],[12,8,0,0,2,6,1,15],[12,8,0,0,2,6,1,16],[12,8,0,0,3,11,15,4],[12,8,0,0,3,11,15,5],[12,8,0,0,3,11,15,6],[12,8,0,0,3,11,15,7],[12,8,0,0,3,11,17,10],[12,8,0,0,3,11,17,11],[12,8,0,0,3,11,17,12],[12,8,0,0,3,11,17,13],[12,8,0,0,3,11,17,14],[12,8,0,0,3,11,17,15],[12,8,0,0,3,11,18,16],[12,8,0,0,3,11,18,17],[12,8,0,0,3,11,18,18],[12,8,0,0,3,12,9,9],[12,8,0,0,4,11,15,18],[12,8,0,0,4,11,16,0],[12,8,0,0,4,11,16,1],[12,8,0,0,4,11,16,2],[12,8,0,0,4,11,16,3],[12,8,0,0,4,11,16,4],[12,8,0,0,4,11,16,5]]
def indices10_01 : List (Nat × Nat) := [(34,34),(35,35),(28,29),(43,44),(36,36),(37,37),(38,38),(39,39),(40,40),(41,41),(42,42),(45,45),(46,46),(47,47),(48,48),(49,49),(50,50),(51,51),(52,52),(53,53),(54,54),(55,55),(56,56),(57,57),(58,59),(60,60),(62,62),(63,63),(64,64),(65,65),(66,66),(67,67)]

theorem indexed10_01 : N228IndexedPrefixCertificate.check
    (tableFrame 10) prefixes11 source10_01 indices10_01 = true := by
  decide +kernel

theorem check10_01 : stepCheck (tableFrame 10) source10_01 prefixes11 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 10) prefixes11
    source10_01 indices10_01 indexed10_01

def source10_02 : List (List Nat) := [[12,8,0,0,4,11,16,9]]
def indices10_02 : List (Nat × Nat) := [(61,62)]

theorem indexed10_02 : N228IndexedPrefixCertificate.check
    (tableFrame 10) prefixes11 source10_02 indices10_02 = true := by
  decide +kernel

theorem check10_02 : stepCheck (tableFrame 10) source10_02 prefixes11 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 10) prefixes11
    source10_02 indices10_02 indexed10_02

theorem check10 : stepCheck (tableFrame 10) prefixes10 prefixes11 = true := by
  change stepCheck (tableFrame 10) (((source10_00 ++ source10_01) ++ source10_02)) prefixes11 = true
  simpa only [stepCheck,List.all_append,Bool.and_eq_true] using
    And.intro (And.intro (check10_00) check10_01) check10_02

theorem step10 (Q Z : List Nat) (hE : Accept (tableFrame 10) Q Z)
    (hp : HasPrefix prefixes10 Q) : HasPrefix prefixes11 Z :=
  transfer (tableFrame 10) prefixes10 prefixes11 Q Z
    (by decide) (by decide) (by decide) check10 hp hE

def source11_00 : List (List Nat) := [[9,10,17,7,11,7,3,9],[9,10,17,7,11,7,3,10],[9,10,17,7,11,7,3,13],[9,10,17,7,11,7,3,14],[9,10,17,7,11,7,3,15],[9,10,17,7,11,7,3,16],[9,10,17,7,11,7,3,17],[9,10,17,7,11,7,3,18],[9,10,17,7,11,7,4,0],[9,10,17,7,11,7,4,1],[9,10,17,7,11,7,4,2],[9,10,17,7,11,7,4,3],[9,10,17,7,11,7,4,4],[9,10,17,7,11,7,4,5],[9,10,17,7,11,7,4,6],[9,10,17,7,11,7,4,7],[9,10,17,7,11,7,12,16],[9,10,17,7,11,7,12,17],[9,10,17,7,11,7,12,18],[9,11,8,0,1,5,7,4],[9,11,8,0,1,5,7,5],[9,11,8,0,1,5,7,6],[9,11,8,0,1,5,7,7],[9,11,8,0,1,5,7,8],[9,11,8,0,1,5,7,9],[9,11,8,0,1,5,7,10],[9,11,8,0,1,5,7,11],[9,11,8,0,1,5,7,12],[9,11,8,0,1,5,8,3],[9,11,8,0,1,5,8,4],[9,11,8,0,1,5,8,5],[9,11,8,0,1,5,8,8]]
def indices11_00 : List (Nat × Nat) := [(0,6),(1,2),(3,4),(5,6),(7,8),(9,10),(11,12),(13,14),(15,16),(17,18),(19,20),(21,22),(23,24),(25,26),(27,28),(29,30),(31,32),(33,34),(35,36),(37,38),(39,40),(41,42),(43,44),(45,46),(47,54),(48,49),(50,51),(52,53),(55,56),(57,58),(59,60),(61,62)]

theorem indexed11_00 : N228IndexedPrefixCertificate.check
    (tableFrame 11) prefixes12 source11_00 indices11_00 = true := by
  decide +kernel

theorem check11_00 : stepCheck (tableFrame 11) source11_00 prefixes12 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 11) prefixes12
    source11_00 indices11_00 indexed11_00

def source11_01 : List (List Nat) := [[9,11,8,0,1,5,8,9],[9,11,8,0,1,5,8,10],[9,11,8,0,1,5,8,11],[9,11,8,0,1,5,8,12],[9,11,8,0,2,8,7,2],[9,11,8,0,2,8,7,3],[9,11,8,0,2,8,7,4],[9,11,8,0,2,8,7,5],[9,11,8,0,2,8,7,6],[9,11,8,0,2,8,7,7],[9,11,8,0,2,8,7,8],[9,11,8,0,2,8,7,10],[9,11,8,0,2,8,7,11],[9,11,8,0,3,5,8,10],[9,11,8,0,3,5,8,11],[9,11,8,0,3,5,8,12],[9,11,8,0,3,5,8,13],[9,11,8,0,3,5,10,9],[9,11,8,0,3,5,10,10],[9,11,8,0,3,5,10,11],[9,11,8,0,3,5,10,12],[9,11,8,0,3,5,10,13],[9,11,8,0,3,5,10,14],[9,11,8,0,3,5,11,16],[9,11,8,0,3,5,11,17],[9,11,8,0,3,5,11,18],[9,11,8,0,3,6,2,9],[9,11,8,0,3,6,3,0],[9,11,8,0,4,6,8,15],[9,11,8,0,4,6,9,6],[9,11,8,0,4,6,9,7],[9,11,8,0,4,6,9,8]]
def indices11_01 : List (Nat × Nat) := [(63,70),(64,65),(66,67),(68,69),(71,72),(73,74),(75,76),(77,78),(79,80),(81,82),(83,84),(85,86),(87,88),(89,90),(91,92),(93,94),(95,96),(97,98),(99,100),(101,102),(103,104),(105,106),(107,108),(109,110),(111,112),(113,114),(115,116),(117,118),(119,120),(121,122),(123,124),(125,126)]

theorem indexed11_01 : N228IndexedPrefixCertificate.check
    (tableFrame 11) prefixes12 source11_01 indices11_01 = true := by
  decide +kernel

theorem check11_01 : stepCheck (tableFrame 11) source11_01 prefixes12 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 11) prefixes12
    source11_01 indices11_01 indexed11_01

def source11_02 : List (List Nat) := [[9,11,8,0,4,6,9,9],[9,11,8,0,4,6,9,10],[9,11,8,0,4,6,9,11],[9,11,8,0,4,6,9,12]]
def indices11_02 : List (Nat × Nat) := [(127,134),(128,129),(130,131),(132,133)]

theorem indexed11_02 : N228IndexedPrefixCertificate.check
    (tableFrame 11) prefixes12 source11_02 indices11_02 = true := by
  decide +kernel

theorem check11_02 : stepCheck (tableFrame 11) source11_02 prefixes12 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 11) prefixes12
    source11_02 indices11_02 indexed11_02

theorem check11 : stepCheck (tableFrame 11) prefixes11 prefixes12 = true := by
  change stepCheck (tableFrame 11) (((source11_00 ++ source11_01) ++ source11_02)) prefixes12 = true
  simpa only [stepCheck,List.all_append,Bool.and_eq_true] using
    And.intro (And.intro (check11_00) check11_01) check11_02

theorem step11 (Q Z : List Nat) (hE : Accept (tableFrame 11) Q Z)
    (hp : HasPrefix prefixes11 Q) : HasPrefix prefixes12 Z :=
  transfer (tableFrame 11) prefixes11 prefixes12 Q Z
    (by decide) (by decide) (by decide) check11 hp hE

end N228RootPrefix856744545

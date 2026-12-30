import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix17_4_13_9.Phase04
import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix17_4_13_2.Basic

namespace N228RootPrefix174139
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def indices8 : List (Nat × Nat) := [(23,32),(24,24),(25,25),(26,26),(27,27),(28,28),(29,29),(30,30),(31,31),(9,9),(0,1),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(9,9),(10,10),(11,11),(12,12),(13,13),(14,14),(15,15),(16,16),(17,17),(20,20),(21,21),(22,22),(18,19),(33,33),(34,34),(35,35),(36,36),(37,37),(38,38),(39,39),(40,40),(41,41),(42,43),(34,34)]

theorem indexed8 : N228IndexedPrefixCertificate.check
    (tableFrame 8) prefixes9 prefixes8 indices8 = true := by
  decide +kernel

theorem step8 (Q Z : List Nat) (hE : Accept (tableFrame 8) Q Z)
    (hp : HasPrefix prefixes8 Q) : HasPrefix prefixes9 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 8)
    prefixes8 prefixes9 indices8 Q Z
    (by decide) (by decide) (by decide) indexed8 hp hE

def indices9 : List (Nat × Nat) := [(5,6),(7,8),(9,10),(11,12),(13,23),(14,15),(16,17),(18,19),(20,21),(22,23),(1,2),(3,4),(0,24),(25,26),(27,28),(29,30),(31,32),(33,34),(36,37),(35,38),(39,40),(41,42),(43,44),(45,46),(47,48),(49,50),(51,52),(53,54),(55,56),(57,58),(59,60),(61,62),(53,63),(64,65),(66,67),(68,69),(70,71),(72,73),(74,75),(76,77),(78,79),(80,81),(82,85),(83,84)]

theorem indexed9 : N228IndexedPrefixCertificate.check
    (tableFrame 9) prefixes10 prefixes9 indices9 = true := by
  decide +kernel

theorem step9 (Q Z : List Nat) (hE : Accept (tableFrame 9) Q Z)
    (hp : HasPrefix prefixes9 Q) : HasPrefix prefixes10 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 9)
    prefixes9 prefixes10 indices9 Q Z
    (by decide) (by decide) (by decide) indexed9 hp hE

def indices10 : List (Nat × Nat) := [(19,24),(20,20),(21,21),(22,22),(23,23),(0,0),(1,1),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(10,10),(11,11),(12,12),(13,13),(14,14),(15,15),(16,16),(17,17),(18,18),(9,10),(25,25),(26,26),(27,27),(28,28),(29,29),(30,30),(31,31),(32,32),(33,33),(34,35),(26,26),(37,38),(36,36),(37,37),(39,39),(40,40),(41,41),(42,42),(43,43),(44,44),(45,45),(46,46),(47,47),(50,50),(51,51),(52,52),(53,53),(54,54),(55,55),(56,57),(48,48),(49,49),(50,50),(51,51),(52,52),(53,53),(54,54),(55,55),(56,56),(58,58),(59,59),(60,60),(61,61),(62,62),(63,63),(64,64),(65,65),(66,66),(67,67),(68,69),(60,60),(61,61),(62,62),(63,63),(64,64),(65,65),(66,66),(67,67),(68,68),(70,70),(71,71),(72,73)]

theorem indexed10 : N228IndexedPrefixCertificate.check
    (tableFrame 10) prefixes11 prefixes10 indices10 = true := by
  decide +kernel

theorem step10 (Q Z : List Nat) (hE : Accept (tableFrame 10) Q Z)
    (hp : HasPrefix prefixes10 Q) : HasPrefix prefixes11 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 10)
    prefixes10 prefixes11 indices10 Q Z
    (by decide) (by decide) (by decide) indexed10 hp hE

/-- The exact phase12 target family is the already checked old family. -/
def indices11 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(1,2),(3,4),(0,5),(6,7),(8,9),(10,11),(12,13),(14,15),(16,17),(18,19),(20,21),(23,24),(22,25),(26,27),(28,29)]

theorem indexed11 : N228IndexedPrefixCertificate.check
    (tableFrame 11) N228RootPrefix174132.prefixes12 prefixes11 indices11 = true := by
  decide +kernel

theorem step11 (Q Z : List Nat) (hE : Accept (tableFrame 11) Q Z)
    (hp : HasPrefix prefixes11 Q) : HasPrefix N228RootPrefix174132.prefixes12 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 11)
    prefixes11 N228RootPrefix174132.prefixes12 indices11 Q Z
    (by decide) (by decide) (by decide) indexed11 hp hE

#print axioms step11
end N228RootPrefix174139

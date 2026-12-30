import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix17_4_13_5_9.Phase12
import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix17_4_13_2.Basic

namespace N228RootPrefix1741359
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def indices16 : List (Nat × Nat) := [(0,0),(1,1),(2,2),(3,3),(10,11),(4,4),(5,5),(6,6),(7,7),(8,8),(9,9),(10,10),(12,12),(13,13),(14,14),(15,15),(16,16),(17,17),(18,18),(19,19),(20,20),(21,22),(13,13),(23,23),(24,24),(25,25),(26,26),(27,27),(28,28)]

theorem indexed16 : N228IndexedPrefixCertificate.check
    (tableFrame 16) prefixes17 prefixes16 indices16 = true := by
  decide +kernel

theorem step16 (Q Z : List Nat) (hE : Accept (tableFrame 16) Q Z)
    (hp : HasPrefix prefixes16 Q) : HasPrefix prefixes17 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 16)
    prefixes16 prefixes17 indices16 Q Z
    (by decide) (by decide) (by decide) indexed16 hp hE

def indices17 : List (Nat × Nat) := [(0,1),(2,3),(4,7),(5,6),(8,9),(10,11),(12,13),(14,23),(15,16),(17,18),(19,20),(21,22),(24,25),(26,27),(28,29),(30,31),(32,33),(34,44),(35,36),(37,38),(39,40),(41,42),(43,44),(45,48),(46,47),(49,50),(51,52),(53,54),(55,56)]

theorem indexed17 : N228IndexedPrefixCertificate.check
    (tableFrame 17) prefixes18 prefixes17 indices17 = true := by
  decide +kernel

theorem step17 (Q Z : List Nat) (hE : Accept (tableFrame 17) Q Z)
    (hp : HasPrefix prefixes17 Q) : HasPrefix prefixes18 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 17)
    prefixes17 prefixes18 indices17 Q Z
    (by decide) (by decide) (by decide) indexed17 hp hE

def indices18 : List (Nat × Nat) := [(46,46),(47,47),(48,48),(49,49),(50,50),(1,1),(2,2),(0,3),(10,10),(4,5),(6,6),(7,7),(8,8),(9,9),(11,11),(13,13),(14,14),(15,15),(16,16),(17,17),(18,18),(19,19),(20,20),(12,13),(30,30),(21,22),(23,23),(24,24),(25,25),(26,26),(27,27),(28,28),(29,29),(30,30),(31,31),(33,33),(34,34),(35,35),(36,36),(37,37),(38,38),(39,39),(40,40),(41,41),(32,33),(42,42),(44,44),(45,45),(43,44),(51,51),(52,52),(53,53),(54,54),(55,55),(56,56),(57,57),(58,58)]

theorem indexed18 : N228IndexedPrefixCertificate.check
    (tableFrame 18) prefixes19 prefixes18 indices18 = true := by
  decide +kernel

theorem step18 (Q Z : List Nat) (hE : Accept (tableFrame 18) Q Z)
    (hp : HasPrefix prefixes18 Q) : HasPrefix prefixes19 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 18)
    prefixes18 prefixes19 indices18 Q Z
    (by decide) (by decide) (by decide) indexed18 hp hE

/-- The indexed checker permits a shorter target prefix; every surviving
    phase20 triple begins [2,12], already in the checked old family. -/
def indices19 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(32,32),(32,32),(32,32),(32,32),(32,32),(32,32),(32,32),(32,32)]

theorem indexed19 : N228IndexedPrefixCertificate.check
    (tableFrame 19) N228RootPrefix174132.prefixes20 prefixes19 indices19 = true := by
  decide +kernel

theorem step19 (Q Z : List Nat) (hE : Accept (tableFrame 19) Q Z)
    (hp : HasPrefix prefixes19 Q) : HasPrefix N228RootPrefix174132.prefixes20 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 19)
    prefixes19 N228RootPrefix174132.prefixes20 indices19 Q Z
    (by decide) (by decide) (by decide) indexed19 hp hE

#print axioms step19
end N228RootPrefix1741359

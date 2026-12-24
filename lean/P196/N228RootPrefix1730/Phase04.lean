import P196.N228RootPrefix1730.Data
import P196.N228IndexedPrefixCertificate.Basic

namespace N228RootPrefix1730
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def indices4 : List (Nat × Nat) := [(3,4),(0,0),(1,1),(2,2),(3,3),(5,5),(6,6),(7,7),(8,8),(9,9),(10,10),(11,11),(12,12),(13,13),(14,15),(6,6),(7,7),(8,8),(9,9),(10,10),(11,11),(12,12),(17,18),(16,16),(17,17),(19,19),(20,20),(21,21),(22,22),(23,23)]

theorem indexed4 : N228IndexedPrefixCertificate.check
    (tableFrame 4) prefixes5 prefixes4 indices4 = true := by
  decide +kernel

theorem check4 : stepCheck (tableFrame 4) prefixes4 prefixes5 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 4) prefixes5 prefixes4 indices4 indexed4

theorem step4 (Q Z : List Nat) (hE : Accept (tableFrame 4) Q Z)
    (hp : HasPrefix prefixes4 Q) : HasPrefix prefixes5 Z :=
  transfer (tableFrame 4) prefixes4 prefixes5 Q Z (by decide)
    (by decide) (by decide) check4 hp hE

def indices5 : List (Nat × Nat) := [(0,1),(2,3),(4,9),(5,6),(7,8),(10,11),(12,13),(14,15),(16,17),(18,19),(20,21),(22,23),(24,31),(25,26),(27,28),(29,30),(32,33),(34,35),(36,37),(38,39),(40,41),(42,43),(44,45),(46,47)]

theorem indexed5 : N228IndexedPrefixCertificate.check
    (tableFrame 5) prefixes6 prefixes5 indices5 = true := by
  decide +kernel

theorem check5 : stepCheck (tableFrame 5) prefixes5 prefixes6 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 5) prefixes6 prefixes5 indices5 indexed5

theorem step5 (Q Z : List Nat) (hE : Accept (tableFrame 5) Q Z)
    (hp : HasPrefix prefixes5 Q) : HasPrefix prefixes6 Z :=
  transfer (tableFrame 5) prefixes5 prefixes6 Q Z (by decide)
    (by decide) (by decide) check5 hp hE

def indices6 : List (Nat × Nat) := [(0,0),(1,1),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(9,10),(14,14),(15,15),(16,16),(17,17),(18,18),(19,20),(11,11),(12,12),(13,13),(14,14),(15,15),(16,16),(17,17),(18,18),(19,19),(21,21),(22,22),(23,23),(24,24),(25,25),(26,26),(27,28),(29,29),(30,30),(31,31),(32,32),(33,33),(34,34),(35,35),(36,37),(38,38),(39,39),(40,40),(41,41),(42,42),(43,43),(44,44),(45,45)]

theorem indexed6 : N228IndexedPrefixCertificate.check
    (tableFrame 6) prefixes7 prefixes6 indices6 = true := by
  decide +kernel

theorem check6 : stepCheck (tableFrame 6) prefixes6 prefixes7 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 6) prefixes7 prefixes6 indices6 indexed6

theorem step6 (Q Z : List Nat) (hE : Accept (tableFrame 6) Q Z)
    (hp : HasPrefix prefixes6 Q) : HasPrefix prefixes7 Z :=
  transfer (tableFrame 6) prefixes6 prefixes7 Q Z (by decide)
    (by decide) (by decide) check6 hp hE

def indices7 : List (Nat × Nat) := [(9,10),(11,12),(13,18),(14,15),(16,17),(19,20),(21,22),(23,24),(25,26),(27,28),(29,30),(31,32),(33,34),(35,36),(37,38),(39,49),(40,41),(42,43),(44,45),(46,47),(48,49),(1,2),(3,4),(5,6),(7,8),(0,50),(51,52),(53,54),(55,56),(57,58),(59,60),(61,62),(63,64),(65,66),(67,68),(69,70),(71,72),(73,74),(75,76),(77,78),(79,80),(81,82),(83,84),(85,86),(87,88),(89,90)]

theorem indexed7 : N228IndexedPrefixCertificate.check
    (tableFrame 7) prefixes8 prefixes7 indices7 = true := by
  decide +kernel

theorem check7 : stepCheck (tableFrame 7) prefixes7 prefixes8 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 7) prefixes8 prefixes7 indices7 indexed7

theorem step7 (Q Z : List Nat) (hE : Accept (tableFrame 7) Q Z)
    (hp : HasPrefix prefixes7 Q) : HasPrefix prefixes8 Z :=
  transfer (tableFrame 7) prefixes7 prefixes8 Q Z (by decide)
    (by decide) (by decide) check7 hp hE

#print axioms step7
end N228RootPrefix1730
